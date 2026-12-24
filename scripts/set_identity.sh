#!/usr/bin/env bash
# The commits show the address of their author to everybody: use the no-reply address of GitHub, only in this
# repository (its worktrees share the setting). Run it after `git init`, before the first commit; `new_worktree.sh`
# and `merge_impl.sh` run it too.  Another address: TOOLKIT_GIT_EMAIL.
set -euo pipefail
case "$(git config user.email || true)" in
  *@users.noreply.github.com) ;;
  *) git config --local user.email "${TOOLKIT_GIT_EMAIL:-15201697+joaquimortega@users.noreply.github.com}"
     echo "commits of this repository use $(git config user.email)" ;;
esac
