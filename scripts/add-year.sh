#!/usr/bin/env bash
#
# Usage: scripts/add-year.sh UNIV YEAR [COURSE:COUNT ...]
#
# 例：scripts/add-year.sh Tokyo 2027
#     scripts/add-year.sh Kyoto 2025 Science:6 Humanities:5
#     scripts/add-year.sh Waseda 2025 SciEng:5 Commerce:3
#     scripts/add-year.sh Hokkaido 2025 Science:5 LateScience:4
#
# 後期日程はコース名に Late を前置する。
# COURSE:COUNT を省略できるのは既定値のある大学だけ。

set -euo pipefail

cd "$(dirname "$0")/.."

univ="${1:?Usage: $0 UNIV YEAR [COURSE:COUNT ...]}"
year="${2:?Usage: $0 UNIV YEAR [COURSE:COUNT ...]}"
shift 2

# 大学名とコースの表示名は metadata.json で管理する。
if ! univ_label="$(jq -er --arg univ "$univ" \
    '.universities[] | select(.id == $univ) | .name' metadata.json)"; then
    echo "unknown university: $univ (add it to metadata.json)" >&2
    exit 1
fi

if [[ $# -eq 0 ]]; then
    case "$univ" in
        Tokyo) set -- Science:6 Humanities:4 ;;
        *) echo "COURSE:COUNT is required for $univ" >&2; exit 1 ;;
    esac
fi

course_label() {
    if [[ "$1" == Late?* ]]; then
        local base
        base="$(course_label "${1#Late}")" || return 1
        echo "後期 $base"
        return
    fi
    # 大学の courses（その大学だけの表示名）を，共通の courses より優先する。
    if ! jq -er --arg univ "$univ" --arg course "$1" \
        '(.universities[] | select(.id == $univ) | .courses[$course]?)
            // (.courses[] | select(.id == $course) | .name)' metadata.json; then
        echo "unknown course: $1 (add it to metadata.json)" >&2
        return 1
    fi
}

for spec in "$@"; do
    course="${spec%%:*}"
    count="${spec#*:}"
    label="$(course_label "$course")"

    for ((i=1; i<=count; i++)); do
        number=$(printf "%02d" "$i")
        dir="NyushiMath/${univ}/Y${year}/${course}/Problem${number}"
        namespace="${dir//\//.}"

        mkdir -p "$dir"
        touch "$dir/README.md"

        if [[ ! -e "$dir/Solution.lean" ]]; then
            cat > "$dir/Solution.lean" <<EOF
module

public import Mathlib

/-!
# ${univ_label} ${year}年度入試 ${label} 第${i}問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/${dir}/README.md)
-/

@[expose] public section

namespace ${namespace}

end ${namespace}
EOF
        fi
    done
done

scripts/update-imports.sh
