#!/usr/bin/env bash
# Squash-merge a task branch into the present branch, build, and check the statements.
# Usage, from the root of the paper: scripts/merge_impl.sh NAME "commit message" [PREFIX]
#   (branch PREFIX/NAME, worktree ../wt-<paper>/NAME; default prefix: impl)
# REF is the commit with the reviewed statements (default: scaffold-reviewed). The worktree and the branch are removed
# only if the build has no errors and no public statement changed: otherwise the merge stays, and they stay.
set -euo pipefail
here="$(cd "$(dirname "$0")" && pwd)"
t="${1:?usage: merge_impl.sh NAME MESSAGE [PREFIX]}"; msg="${2:?commit message}"; prefix="${3:-impl}"
branch="$prefix/$t"; lib="$(python3 "$here/project.py" root)"; ref="${REF:-scaffold-reviewed}"
wt="../wt-$(basename "$PWD")/$t"
"$here/set_identity.sh"
[ -z "$(git status --porcelain --untracked-files=no)" ] || { echo "REFUSED: there are changes that are not committed"; exit 1; }
if [ -d "$wt" ] && [ -n "$(git -C "$wt" status --porcelain)" ]; then
  echo "REFUSED: $wt has changes that are not committed:"; git -C "$wt" status --short; exit 1; fi
echo "== files changed:"; git diff --stat "HEAD...$branch"
if git diff --name-only "HEAD...$branch" | grep -E '^(literature|fixed|STATE\.md|scratch)(/|$)'; then
  echo "REFUSED: the branch has files that stay local"; exit 1; fi
if ! git merge -q --squash "$branch"; then
  # Two branches that add modules change the same lines of the root file, which is generated.
  if [ "$(git diff --name-only --diff-filter=U)" = "$lib.lean" ]; then git checkout -q --ours -- "$lib.lean"
  else echo "CONFLICT in: $(git diff --name-only --diff-filter=U | tr '\n' ' ')"
       echo "correct them and commit, or undo the merge with: git reset --merge"; exit 1; fi
fi
python3 "$here/gen_root.py" "$lib"; git add "$lib.lean"
git commit -q -m "$msg

Co-Authored-By: ${COAUTHOR:-Claude Opus 5.6 <noreply@anthropic.com>}"
log="$(mktemp)"; trap 'rm -f "$log"' EXIT; ok=1
"$here/lbuild" "$lib" > "$log" 2>&1 || { ok=0; echo "BUILD FAILED"; }
grep -v 'declaration uses .sorry.' "$log" | grep -iE '^(warning|error)' | head -20 || true
tail -1 "$log"
if git rev-parse -q --verify "$ref^{commit}" > /dev/null; then python3 "$here/check_statements.py" "$ref" || ok=0
else echo "statements not compared: there is no $ref"; fi
python3 "$here/check_binders.py" "$lib" | tail -1
echo "remaining sorries: $(grep -rw --include='*.lean' sorry "$lib" | wc -l)"
if [ $ok = 1 ]; then
  if [ -d "$wt" ]; then git worktree remove --force "$wt"; fi
  git branch -q -D "$branch"
else echo "merged, but look at the messages: the branch $branch and its worktree were not removed"; exit 1; fi
