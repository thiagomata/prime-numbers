#!/bin/sh
set -eu

usage() {
    printf '%s\n' 'Usage: check-lean [PrimeNumbers/Module.lean]'
}

if [ "$#" -eq 0 ]; then
    exec lake build
fi
if [ "$#" -ne 1 ]; then
    usage >&2
    exit 2
fi
case "$1" in
    --help|-h) usage; exit 0 ;;
esac

source_file=${1#lean/}
case "$source_file" in
    /*|../*|*/../*|*/..|./*|*/./*|*//*|*[!A-Za-z0-9_./]*)
        usage >&2
        exit 2 ;;
esac
case "$source_file" in
    PrimeNumbers.lean|PrimeNumbers/*.lean) ;;
    *) usage >&2; exit 2 ;;
esac
if [ ! -f "$source_file" ]; then
    printf 'Lean source does not exist: %s\n' "$source_file" >&2
    exit 2
fi

module_path=${source_file%.lean}
module_name=$(printf '%s' "$module_path" | tr '/' '.')
exec lake build "+$module_name"
