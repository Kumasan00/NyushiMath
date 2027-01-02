# 東北大学 2004年度入試 文系 第2問

四角形 $\mathrm{OABC}$ は辺 $\mathrm{OA}$ を下底，辺 $\mathrm{CB}$ を上底とし，$\angle\mathrm{AOC}$ と $\angle\mathrm{OAB}$ が等しい等脚台形である。$a = |\overrightarrow{\mathrm{OA}}|$，$c = |\overrightarrow{\mathrm{OC}}|$，$m = \overrightarrow{\mathrm{OA}} \cdot \overrightarrow{\mathrm{OC}}$ とおく。

(1) $m < \dfrac{a^2}{2}$ がなりたつことを示せ。

(2) 等脚台形 $\mathrm{OABC}$ の面積 $S$ を $a$，$c$，$m$ を用いて表せ。

(3) 対角線 $\mathrm{OB}$ と $\mathrm{AC}$ の交点を $\mathrm{D}$ とするとき，$\overrightarrow{\mathrm{OD}}$ を $\overrightarrow{\mathrm{OA}}$，$\overrightarrow{\mathrm{OC}}$ を用いて表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $S = \dfrac{(a^2 - m)\sqrt{a^2c^2 - m^2}}{a^2}$

(3) $\overrightarrow{\mathrm{OD}} = \dfrac{a^2 - 2m}{2(a^2 - m)}\overrightarrow{\mathrm{OA}} + \dfrac{a^2}{2(a^2 - m)}\overrightarrow{\mathrm{OC}}$
