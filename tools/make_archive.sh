#!/usr/bin/env bash
# make_archive.sh: refresh data/ (run-log summaries and values.csv), write SHA256SUMS, pack the release.
#
# Usage: tools/make_archive.sh [--sources FILE] [--gpu-tsv FILE] [--logs DIR]... [--no-pdf] [--date YYYY-MM-DD]
#   --logs DIR      a directory of per-m production logs (*.txt, e.g. 183.txt or rfg_199.txt); each is trimmed to its
#                   summary lines (lines starting with "m=", "START", "rc=", "RESULT", "ok=", "#", or an rfg tab result
#                   "P<TAB>P-1<TAB>F...") and written to data/logs/<name>.txt. Host names, pids, user names and absolute
#                   paths are removed from the kept lines. Only finished runs are kept. Repeatable.
#   --sources FILE  the working table (n,m,F,method,verified_by): data/values.csv is rebuilt from it, data/logs and
#   --gpu-tsv FILE  (optional) the zsg production table, by tools/build_values.py. Without --sources the committed
#                   data/values.csv is packed as it is.
# Refresh README coverage and recompile both preprints with Tectonic
# (TECTONIC=path, default: tectonic on PATH or $HOME/.local/bin/tectonic; --no-pdf skips).
# Output: SHA256SUMS (every packed file), dist/a002956-<date>.tar.gz and dist/a002956-<date>.tar.gz.sha256.
# Refuses to pack if a packed text file contains a home path, a host field or a host/user name.
set -euo pipefail
root=$(cd "$(dirname "$0")/.." && pwd); cd "$root"
sources=""; tsv=""; logdirs=(); date=$(date +%F); pdf=1
while [ $# -gt 0 ]; do
    case $1 in
        --sources) sources=$2; shift 2;;
        --gpu-tsv) tsv=$2; shift 2;;
        --logs) logdirs+=("$2"); shift 2;;
        --date) date=$2; shift 2;;
        --no-pdf) pdf=0; shift;;
        *) echo "unknown argument $1"; exit 2;;
    esac
done

# 1. trimmed production logs
mkdir -p data/logs
for d in "${logdirs[@]}"; do
    for f in "$d"/*.txt; do
        [ -f "$f" ] || continue
        out=data/logs/$(basename "$f")
        grep -P '^(m=|START|rc=|RESULT|#|ok=)|^\d+\t\d+\t\d+\t' "$f" \
          | sed -E 's/ host=[^ ]+//g; s/ pid=[0-9]+//g; s#(/home|/Users)/[^ ]*/([^/ ]+)#<path>/\2#g; s#~/[^ ]*/([^/ ]+)#<path>/\1#g' > "$out" || true
        grep -qP '^(m=|ok=|rc=0)|^\d+\t\d+\t\d+\t' "$out" || rm -f "$out"   # keep only finished runs
    done
done

# 2. data/values.csv
if [ -n "$sources" ]; then python3 tools/build_values.py --sources "$sources" ${tsv:+--gpu-tsv "$tsv"}; fi

# 3. README coverage and both articles
python3 tools/fill_values.py
if [ $pdf = 1 ]; then
    tt=${TECTONIC:-$(command -v tectonic || echo "$HOME/.local/bin/tectonic")}
    [ -x "$tt" ] || { echo "tectonic not found (set TECTONIC or pass --no-pdf)"; exit 1; }
    (cd paper && "$tt" A002956-preprint.tex)
    (cd divisor-recovery/paper && "$tt" Divisor-recovery.tex)
fi

[ "$(readlink divisor-recovery/lean/A002956 || true)" = ../../lean/A002956 ] && [ -d divisor-recovery/lean/A002956 ] || {
    echo "Restore the divisor-recovery/lean/A002956 link to ../../lean/A002956 before packaging." >&2
    exit 1
}

# Record the files owned by Paper II. Its counting-source symlink is
# preserved by tar and the original files are in the top-level manifest.
(
    cd divisor-recovery
    git ls-files -z --cached -- . | while IFS= read -r -d '' f; do
        if [ "$f" != verification/SHA256SUMS ] && [ -f "$f" ]; then
            printf './%s\0' "$f"
        fi
    done | LC_ALL=C sort -z | xargs -0 -r sha256sum > verification/SHA256SUMS
)

# 4. file list, publication check, SHA256SUMS, pack
files=$(git ls-files --cached | grep -vxE 'SHA256SUMS' | while read -r f; do [ -f "$f" ] && echo "$f"; done | sort)
bad=$(echo "$files" | grep -v '^tools/make_archive.sh$' | xargs grep -IlE "${PUBLISH_DENY:-/home/|/Users/}" 2>/dev/null || true)
[ -z "$bad" ] || { echo "refusing to pack: personal or host data in:"; echo "$bad"; exit 1; }
echo "$files" | xargs sha256sum > SHA256SUMS
name=a002956-$date; mkdir -p dist
{ echo "$files"; echo SHA256SUMS; echo divisor-recovery/lean/A002956; } | tar --transform "flags=rh;s,^,$name/," -czf "dist/$name.tar.gz" -T -
(cd dist && sha256sum "$name.tar.gz" > "$name.tar.gz.sha256")
echo "wrote dist/$name.tar.gz ($(du -h "dist/$name.tar.gz" | cut -f1)), $(echo "$files" | wc -l) files, sha256 $(cut -c1-16 "dist/$name.tar.gz.sha256")..."
