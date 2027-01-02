# 放物線と原点を通る2直線で囲まれた図形の面積（東北大学 2024年度入試 理系・文系 第1問）

$a$ を正の実数とし，$f(x) = x^2 - 2ax + 4a^2$ とする。$\mathrm{O}$ を原点とする $xy$ 平面上の放物線 $C : y = f(x)$ の頂点を $\mathrm{A}$ とする。直線 $\mathrm{OA}$ と $C$ の交点のうち $\mathrm{A}$ と異なるものを $\mathrm{P}(p, f(p))$ とし，$\mathrm{O}$ から $C$ へ引いた接線の接点を $\mathrm{Q}(q, f(q))$ とする。ただし，$q > 0$ とする。

(1) $p$，$q$ の値を $a$ を用いて表せ。また，$p > q$ であることを示せ。

(2) 放物線 $C$ の $q \leqq x \leqq p$ の部分，線分 $\mathrm{OP}$，および線分 $\mathrm{OQ}$ で囲まれた図形の面積を $S$ とおく。$S$ を $a$ を用いて表せ。

(3) (2) の $S$ に対し，$S = \dfrac{2}{3}$ となるときの $a$ の値を求めよ。

- [理系 第1問](../../Science/Problem01/README.md)
- [文系 第1問](../../Humanities/Problem01/README.md)

## 答え

(1) $p = 4a$，$q = 2a$（$p > q$ であることの証明は [Solution.lean](Solution.lean) の `part1`）

(2) $S = \dfrac{16}{3}a^3$

(3) $a = \dfrac{1}{2}$
