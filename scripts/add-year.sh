#!/usr/bin/env bash

set -euo pipefail

cd "$(dirname "$0")/.."

year="${1:?Usage: $0 YEAR}"

for course in Science Humanities; do
    if [[ "$course" == "Science" ]]; then
        count=6
        course_label=理科
    else
        count=4
        course_label=文科
    fi

    for ((i=1; i<=count; i++)); do
        number=$(printf "%02d" "$i")
        dir="TodaiMath/Y${year}/${course}/Problem${number}"
        namespace="${dir//\//.}"

        mkdir -p "$dir"
        touch "$dir/README.md"

        if [[ ! -e "$dir/Solution.lean" ]]; then
            cat > "$dir/Solution.lean" <<EOF
module

public import Mathlib

/-!
# ${year}年度入試 ${course_label} 第${i}問

問題文：[README.md](https://github.com/Kumasan00/TodaiMath/blob/main/${dir}/README.md)
-/

@[expose] public section

namespace ${namespace}

end ${namespace}
EOF
        fi
    done
done

find TodaiMath -name 'Solution.lean' -type f \
    | sort \
    | sed 's/\.lean$//; s/\//./g; s/^/import /' \
    > TodaiMath.lean
