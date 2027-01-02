# 東北大学 2022年度入試 後期 理系 第5問

$xy$ 平面において，原点を中心とした半径 $1$ の円を $C$，直線 $x = \cos\alpha$ $(0 < \alpha < \pi)$ を $\ell$ とする。円 $C$ と直線 $\ell$ に接し，点 $(b, 0)$ $(b > 0)$ を中心とする円 $C'$ を考える。

(1) 円 $C$ と直線 $\ell$ の交点を $\mathrm{A}$，$\mathrm{B}$ とするとき，円 $C'$ の円周の長さが線分 $\mathrm{AB}$ の長さの $2$ 倍になるような $\alpha$ の値がただ $1$ つ存在することを示せ。

(2) $y > 0$，$x > \cos\alpha$，かつ，円 $C$ の内部で，円 $C'$ の外側である部分の面積 $S$ を，$\alpha$ を用いて表せ。

(3) (2) で定義された $S$ を最大にする $\alpha$ の値を $\beta$ $(0 < \beta < \pi)$ とするとき，$\cos\beta$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $S = \dfrac{\alpha}{2} - \dfrac{1}{2}\sin\alpha\cos\alpha - \dfrac{\pi}{8}(1 - \cos\alpha)^2$

(3) $\cos\beta = \dfrac{\pi^2 - 16}{\pi^2 + 16}$
