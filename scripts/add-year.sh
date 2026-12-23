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

case "$univ" in
    Tokyo) univ_label=東京大学 ;;
    Kyoto) univ_label=京都大学 ;;
    Osaka) univ_label=大阪大学 ;;
    Nagoya) univ_label=名古屋大学 ;;
    Tohoku) univ_label=東北大学 ;;
    Kyushu) univ_label=九州大学 ;;
    Hokkaido) univ_label=北海道大学 ;;
    ScienceTokyo) univ_label=東京科学大学 ;;
    Hitotsubashi) univ_label=一橋大学 ;;
    Chiba) univ_label=千葉大学 ;;
    Kobe) univ_label=神戸大学 ;;
    Tsukuba) univ_label=筑波大学 ;;
    YNU) univ_label=横浜国立大学 ;;
    UEC) univ_label=電気通信大学 ;;
    HamamatsuMed) univ_label=浜松医科大学 ;;
    ShigaMed) univ_label=滋賀医科大学 ;;
    KyotoPrefMed) univ_label=京都府立医科大学 ;;
    NaraMed) univ_label=奈良県立医科大学 ;;
    WakayamaMed) univ_label=和歌山県立医科大学 ;;
    Waseda) univ_label=早稲田大学 ;;
    Keio) univ_label=慶應義塾大学 ;;
    TUS) univ_label=東京理科大学 ;;
    Jikei) univ_label=東京慈恵会医科大学 ;;
    NMS) univ_label=日本医科大学 ;;
    OMPU) univ_label=大阪医科薬科大学 ;;
    *) echo "unknown university: $univ" >&2; exit 1 ;;
esac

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
    case "$univ:$1" in
        Tokyo:Science) echo 理科 ;;
        Tokyo:Humanities) echo 文科 ;;
        ScienceTokyo:SciEng) echo 理工学系 ;;
        ScienceTokyo:Medicine) echo 医学科 ;;
        Waseda:SciEng) echo 基幹・創造・先進理工学部 ;;
        Jikei:Medicine) echo 医学科 ;;
        TUS:SciCommon) echo 理学部第一部 学部共通 ;;
        TUS:Math) echo 理学部第一部 数学科・応用数学科指定 ;;
        UEC:InfoEng) echo 情報理工学域 ;;
        *:Science) echo 理系 ;;
        *:Humanities) echo 文系 ;;
        *:General) echo 文理共通 ;;
        *:SciEng) echo 理工学部 ;;
        *:Medicine) echo 医学部 ;;
        *:Economics) echo 経済学部 ;;
        *:Commerce) echo 商学部 ;;
        *:SocialSciences) echo 社会科学部 ;;
        *:Education) echo 教育学部 ;;
        *:Pharmacy) echo 薬学部 ;;
        *) echo "unknown course: $1 (add it to course_label in $0)" >&2; return 1 ;;
    esac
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
