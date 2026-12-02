#!/usr/bin/env bash
#
# NyushiMath.lean（全ファイルを import するルート）を生成し直す。

set -euo pipefail

cd "$(dirname "$0")/.."

{
    printf 'module\n\n'
    find NyushiMath -name '*.lean' -type f \
        | sort \
        | sed 's/\.lean$//; s/\//./g; s/^/public import /'
} > NyushiMath.lean
