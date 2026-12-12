#!/bin/sh
# Lean files are standalone and use only the standard library.
set -eu
cd "$(dirname "$0")"
lean --version
count=0
for file in ./*.lean
do
    printf 'Checking %s\n' "$file"
    lean -DwarningAsError=true "$file"
    count=$((count + 1))
done
printf 'Checked %s Lean files.\n' "$count"
python3 -E decoder.py
python3 -E ordinal_demo.py
