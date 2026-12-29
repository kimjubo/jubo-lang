#!/bin/sh
# process.jubo가 부른다.
case $1 in */*) o=$1 ;; *) o=child ;; esac
echo "$1" | sed "s,.*/,," > "$o.tmp" && mv "$o.tmp" "$o"
