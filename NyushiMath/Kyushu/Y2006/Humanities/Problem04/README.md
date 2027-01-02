# 九州大学 2006年度入試 文系 第4問

関数

$$
  f(x) = \left| \left| \sin x - \frac{1}{2} \right| - \frac{1}{2} \right|
$$

について次の問いに答えよ。ただし，$-\pi \leqq x \leqq \pi$ とする。

(1) $f(x) = 0$ となる $x$ を求めよ。

(2) 関数 $y = f(x)$ のグラフの概形を描け。

(3) 実数 $k$ に対し，$f(x) = k$ をみたす $x$ の個数を求めよ。

(1)(2) が理系 第4問 (1)(2) と共通。(3) は文系のみの設問。[理系 第4問](../../Science/Problem04/README.md)・[共通の Lean ファイル](../../Common/NestedAbsSine/Solution.lean)

## 答え

(1) $x = -\pi$，$0$，$\dfrac{\pi}{2}$，$\pi$

(2) $-\pi \leqq x \leqq 0$ では $f(x) = -\sin x$ で，$x = -\dfrac{\pi}{2}$ のとき極大かつ最大で，値は $1$。$0 \leqq x \leqq \dfrac{\pi}{6}$，$\dfrac{5}{6}\pi \leqq x \leqq \pi$ では $f(x) = \sin x$，$\dfrac{\pi}{6} \leqq x \leqq \dfrac{5}{6}\pi$ では $f(x) = 1 - \sin x$ で，$x = \dfrac{\pi}{6}$，$\dfrac{5}{6}\pi$ のとき極大値 $\dfrac{1}{2}$（グラフはとがる），$x = 0$（グラフはとがる），$\dfrac{\pi}{2}$（グラフは $x$ 軸に接する）のとき極小値 $0$。両端では $f(-\pi) = f(\pi) = 0$。グラフは両端の点を含む。

![f(x) のグラフの概形](answer-2.svg)

(3) $k < 0$，$k > 1$ のとき $0$ 個，$k = 1$ のとき $1$ 個，$\dfrac{1}{2} < k < 1$ のとき $2$ 個，$k = 0$，$\dfrac{1}{2}$ のとき $4$ 個，$0 < k < \dfrac{1}{2}$ のとき $6$ 個
