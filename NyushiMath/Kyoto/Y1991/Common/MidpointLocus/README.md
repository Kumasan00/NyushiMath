# 円と直線の交点を中点とする線分（京都大学 1991年度入試 理系・文系 第1問）

$y$ 軸上の点 $\mathrm{P}(0, -p)$ $(p > 0)$ と定点 $\mathrm{A}(0, 2)$ に対し，$\mathrm{AP}$ を直径とする円を $C$ とする。点 $\mathrm{Q}(s, t)$ $(s \geqq 0)$ を，$\mathrm{PQ}$ の中点 ＝「$C$ と直線 $y = 1$ の交点」となるようにとる。

(1) $s$，$t$ を求めよ。

(2) $\mathrm{P}$ が $y$ 軸上の負の部分のすべてを動くとき，対応する $\mathrm{Q}$ 全体はどのような曲線になるか。また直線 $\mathrm{PQ}$ はこの曲線の，点 $\mathrm{Q}$ での，接線となっていることを示せ。

- [理系 第1問](../../Science/Problem01/README.md)
- [文系 第1問](../../Humanities/Problem01/README.md)

## 答え

(1) $s = 2\sqrt{p + 1}$，$t = p + 2$

(2) 放物線 $y = \dfrac{x^2}{4} + 1$ の $x > 2$ の部分。直線 $\mathrm{PQ}$ が接線となっていることは証明問題（[Solution.lean](Solution.lean) の `part2`）
