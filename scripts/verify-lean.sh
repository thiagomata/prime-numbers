#!/usr/bin/env bash
set -euo pipefail

print_usage() {
  printf '%s\n' \
    'Usage: just verify-lean [PrimeNumbers/Module.lean] [--docker]' \
    'Checks all proofs by default; a module also builds its imports.' \
    'Native execution requires lake on PATH; --docker uses Docker Compose.'
}

repository_directory="$(cd "$(dirname "${BASH_SOURCE[0]}")/.." && pwd)"
use_docker=false
source_file=""

for argument in "$@"; do
  case "$argument" in
    "") ;;
    --docker) use_docker=true ;;
    --help|-h) print_usage; exit 0 ;;
    -*) printf 'Unknown option: %s\n' "$argument" >&2; print_usage >&2; exit 2 ;;
    *)
      if [[ -n "$source_file" ]]; then
        printf '%s\n' 'Specify at most one Lean source file.' >&2
        print_usage >&2
        exit 2
      fi
      source_file="$argument"
      ;;
  esac
done

set --
if [[ -n "$source_file" ]]; then
  set -- "$source_file"
fi

if "$use_docker"; then
  if ! command -v docker >/dev/null 2>&1; then
    printf '%s\n' 'Docker is not on PATH. Install Docker with Compose v2 to use --docker.' >&2
    exit 127
  fi
  exec docker compose -f "$repository_directory/docker-compose.yaml" \
    run -T --build --rm lean "$@"
fi

if ! command -v lake >/dev/null 2>&1; then
  printf '%s\n' 'Lake is not on PATH. Install Lean through elan, or run just verify-lean --docker.' >&2
  exit 127
fi
cd "$repository_directory/lean"
exec sh "$repository_directory/lean/docker/check.sh" "$@"
