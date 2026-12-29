//! What the interpreter asks of the operating system. runtime.c does the same for native code,
//! and the two must give the same answers. Failure is None or false, never a stop.
use std::ffi::OsString;
use std::path::Path;

/// None for text no system call can take.
fn os(b: &[u8]) -> Option<OsString> {
    if b.contains(&0) { return None; }
    #[cfg(unix)]
    { Some(std::os::unix::ffi::OsStringExt::from_vec(b.to_vec())) }
    #[cfg(not(unix))]
    { Some(String::from_utf8_lossy(b).into_owned().into()) }
}
fn bytes(s: OsString) -> Vec<u8> {
    #[cfg(unix)]
    { std::os::unix::ffi::OsStringExt::into_vec(s) }
    #[cfg(not(unix))]
    { s.to_string_lossy().into_owned().into_bytes() }
}
fn path(b: &[u8]) -> Option<OsString> { os(b).filter(|p| !p.is_empty()) }

/// Names only, sorted by bytes: the order a system lists them in means nothing.
pub fn list_dir(p: &[u8]) -> Option<Vec<Vec<u8>>> {
    let mut v = vec![];
    for e in std::fs::read_dir(path(p)?).ok()? { v.push(bytes(e.ok()?.file_name())); }
    v.sort();
    Some(v)
}
pub fn exists(p: &[u8]) -> bool { path(p).is_some_and(|p| Path::new(&p).exists()) }
pub fn try_read(p: &[u8]) -> Option<Vec<u8>> { std::fs::read(path(p)?).ok() }
pub fn env(n: &[u8]) -> Option<Vec<u8>> {
    if n.contains(&b'=') { return None; }
    std::env::var_os(path(n)?).map(bytes)
}
pub fn now() -> i64 {
    match std::time::SystemTime::now().duration_since(std::time::UNIX_EPOCH) {
        Ok(d) => d.as_secs() as i64,
        Err(e) => { let d = e.duration(); -(d.as_secs() as i64) - (d.subsec_nanos() > 0) as i64 }
    }
}

/// Start a program and leave it. A path is looked up from the current folder, not from `dir`.
#[cfg(unix)]
pub fn run(file: &[u8], args: &[Vec<u8>], dir: &[u8]) -> bool {
    use std::os::unix::process::CommandExt;
    use std::process::{Command, Stdio};
    let go = || {
        let mut f = path(file)?;
        if file.contains(&b'/') && file[0] != b'/' { f = std::env::current_dir().ok()?.join(f).into_os_string(); }
        let mut c = Command::new(f);
        for a in args { c.arg(os(a)?); }
        if !dir.is_empty() { c.current_dir(os(dir)?); }
        c.process_group(0).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
        c.spawn().ok()
    };
    let Some(mut child) = go() else { return false };
    // Someone has to collect the exit status, or the dead process stays in the table.
    std::thread::spawn(move || { let _ = child.wait(); });
    true
}
#[cfg(unix)]
pub fn open(url: &[u8]) -> bool {
    run(if cfg!(target_os = "macos") { b"open" } else { b"xdg-open" }, &[url.to_vec()], b"")
}

/// Join arguments the way C programs split them; see `join` in runtime.c.
#[cfg(any(windows, test))]
fn join(args: &[String], exe: bool) -> Option<String> {
    let mut o = String::new();
    for a in args {
        // cmd.exe reads the line again for batch files, and nothing makes these safe there.
        if !exe && a.contains(['"', '%', '\r', '\n']) { return None; }
        if !o.is_empty() { o.push(' '); }
        let quote = a.is_empty() || a.bytes().any(|c| if exe { b" \t\n\x0b\"".contains(&c) } else { !(c.is_ascii_alphanumeric() || b"-_./\\:".contains(&c)) });
        if !quote { o.push_str(a); continue; }
        o.push('"');
        let mut back = 0;
        for c in a.chars() {
            if c == '"' { o.push_str(&"\\".repeat(back + 1)); }
            back = if c == '\\' { back + 1 } else { 0 };
            o.push(c);
        }
        o.push_str(&"\\".repeat(back));
        o.push('"');
    }
    Some(o)
}

#[cfg(windows)]
pub fn run(file: &[u8], args: &[Vec<u8>], dir: &[u8]) -> bool {
    use std::os::windows::process::CommandExt;
    use std::process::{Command, Stdio};
    let go = || {
        let mut f = path(file)?;
        if file.iter().any(|c| b"/\\".contains(c)) { f = std::path::absolute(f).ok()?.into_os_string(); }
        let d = if dir.is_empty() { None } else { Some(std::path::absolute(os(dir)?).ok().filter(|d| d.is_dir())?.into_os_string()) };
        let low = file.to_ascii_lowercase();
        let exe = low.ends_with(b".exe") || low.ends_with(b".com");
        if args.iter().any(|a| a.contains(&0)) { return None; }
        let args: Vec<String> = args.iter().map(|a| String::from_utf8_lossy(a).into_owned()).collect();
        let line = join(&args, exe)?;
        if exe {
            let mut c = Command::new(&f);
            c.raw_arg(&line).stdin(Stdio::null()).stdout(Stdio::null()).stderr(Stdio::null());
            c.creation_flags(0x10); // CREATE_NEW_CONSOLE
            if let Some(d) = &d { c.current_dir(d); }
            if c.spawn().is_ok() { return Some(true); }
        }
        // Shortcuts, batch files and programs that ask for administrator rights.
        Some(shell(&f, line, d))
    };
    go().unwrap_or(false)
}
#[cfg(windows)]
pub fn open(url: &[u8]) -> bool { os(url).is_some_and(|u| shell(&u, String::new(), None)) }

/// ShellExecuteEx, which safe Rust can only reach through another program. Values travel in
/// the environment so that nothing in them is read as a command.
#[cfg(windows)]
fn shell(file: &OsString, args: String, dir: Option<OsString>) -> bool {
    const SCRIPT: &str = "$i = New-Object Diagnostics.ProcessStartInfo; $i.UseShellExecute = $true; \
        $i.FileName = $env:JUBO_SH_F; $i.Arguments = $env:JUBO_SH_A; $i.WorkingDirectory = $env:JUBO_SH_D; \
        Remove-Item Env:JUBO_SH_*; try { [void][Diagnostics.Process]::Start($i); [Console]::Write('ok') } catch {}";
    let mut c = std::process::Command::new("powershell.exe");
    c.args(["-NoProfile", "-NonInteractive", "-Command", SCRIPT]);
    c.env("JUBO_SH_F", file).env("JUBO_SH_A", args).env("JUBO_SH_D", dir.unwrap_or_default());
    c.output().is_ok_and(|o| o.stdout == b"ok")
}

#[cfg(not(any(unix, windows)))]
pub fn run(_: &[u8], _: &[Vec<u8>], _: &[u8]) -> bool { false }
#[cfg(not(any(unix, windows)))]
pub fn open(_: &[u8]) -> bool { false }

#[cfg(test)]
mod tests {
    use super::join;
    fn j(a: &[&str], exe: bool) -> Option<String> { join(&a.iter().map(|s| s.to_string()).collect::<Vec<_>>(), exe) }
    #[test]
    fn windows_quoting() {
        assert_eq!(j(&["/select,C:\\a", "a b", "", "c\\"], true).unwrap(), r#"/select,C:\a "a b" "" c\"#);
        assert_eq!(j(&[r"a b\", r#"q"q"#, r#"x\"y"#], true).unwrap(), r#""a b\\" "q\"q" "x\\\"y""#);
        assert_eq!(j(&["a&b", "-x", "한글"], false).unwrap(), "\"a&b\" -x \"한글\"");
        assert_eq!(j(&["%PATH%"], false), None);
        assert_eq!(j(&["a\"b"], false), None);
    }
}
