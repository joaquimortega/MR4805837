#!/usr/bin/env bash
# Create a git worktree for a task, with its own `.lake/packages` and a copy of the build of the main folder.
# Usage, from the root of the paper: scripts/new_worktree.sh NAME [BASE] [PREFIX]
#   creates ../wt-<paper>/NAME on the branch PREFIX/NAME (default prefix: impl) from BASE (default: HEAD)
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
name="${1:?usage: new_worktree.sh NAME [BASE] [PREFIX]}"; base="$(git rev-parse --verify "${2:-HEAD}^{commit}")"; prefix="${3:-impl}"
root="$(git rev-parse --path-format=absolute --git-common-dir | xargs dirname)"
wt="$(dirname "$root")/wt-$(basename "$root")/$name"
"$here/set_identity.sh"
tag="$(cd "$root" && python3 "$here/project.py" tag)"
mkdir -p "$(dirname "$wt")"
git -C "$root" worktree add -q -b "$prefix/$name" "$wt" "$base"
(cd "$wt" && "$here/setup_packages.sh" "$tag" > /dev/null)
if [ -d "$root/.lake/build" ]; then cp -r "$root/.lake/build" "$wt/.lake/build"; fi
# These folders are not in the repository: the agents of the worktree read the paper through a link.
if [ -d "$root/literature" ]; then ln -s "$root/literature" "$wt/literature"; fi
mkdir -p "$wt/scratch"
# A line `literature/` of .gitignore does not cover a link.
exclude="$(git -C "$root" rev-parse --path-format=absolute --git-common-dir)/info/exclude"; mkdir -p "$(dirname "$exclude")"
for x in /literature /scratch; do grep -qxF "$x" "$exclude" 2>/dev/null || echo "$x" >> "$exclude"; done
echo "$wt"
