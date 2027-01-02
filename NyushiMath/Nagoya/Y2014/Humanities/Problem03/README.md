# 名古屋大学 2014年度入試 文系 第3問

実数 $t$ に対して $2$ 点 $\mathrm{P}(t, t^2)$，$\mathrm{Q}(t + 1, (t + 1)^2)$ を考える。

(1) $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ を通る直線 $\ell$ の方程式を求めよ。

(2) $a$ は定数とし，直線 $x = a$ と $\ell$ の交点の $y$ 座標を $t$ の関数と考えて $f(t)$ とおく。$t$ が $-1 \leqq t \leqq 0$ の範囲を動くときの $f(t)$ の最大値を $a$ を用いて表せ。

(3) $t$ が $-1 \leqq t \leqq 0$ の範囲を動くとき，線分 $\mathrm{PQ}$ が通過してできる図形を図示し，その面積を求めよ。

(3) が理系 第2問と共通。(1)(2) は文系のみの設問。[理系 第2問](../../Science/Problem02/README.md)・[共通の Lean ファイル](../../Common/SegmentSweptRegion/Solution.lean)

## 答え

(1) $y = (2t + 1)x - t^2 - t$

(2) $a < -\dfrac{1}{2}$ のとき $-a$，$-\dfrac{1}{2} \leqq a \leqq \dfrac{1}{2}$ のとき $a^2 + \dfrac{1}{4}$，$a > \dfrac{1}{2}$ のとき $a$

(3) 連立不等式 $y \geqq x^2$，$-1 \leqq x \leqq 1$ と，$|x| \leqq \dfrac{1}{2}$ では $y \leqq x^2 + \dfrac{1}{4}$，$\dfrac{1}{2} \leqq |x| \leqq 1$ では $y \leqq |x|$ をみたす点全体（境界を含む）。下側の境界は放物線 $y = x^2$ の $-1 \leqq x \leqq 1$ の部分，上側の境界は $2$ 点 $(-1, 1)$，$\left(-\dfrac{1}{2}, \dfrac{1}{2}\right)$ を結ぶ線分，放物線 $y = x^2 + \dfrac{1}{4}$ の $-\dfrac{1}{2} \leqq x \leqq \dfrac{1}{2}$ の部分，$2$ 点 $\left(\dfrac{1}{2}, \dfrac{1}{2}\right)$，$(1, 1)$ を結ぶ線分からなる。面積は $\dfrac{5}{12}$。

![線分が通過してできる図形](answer-3.svg)
