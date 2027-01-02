# 大阪大学 1989年度入試 後期 理学部 第3問

$f(x) = (2x^2 - 5x + 2)e^x$ とおく。

(1) 関数 $y = f(x)$ の増減と極値を調べ，そのグラフの概形をかけ。

(2) 関数 $y = g(x)$ は連続で

$$
  g(-1) > 0, \quad g(1) > 0, \quad g(3) < 0
$$

である。さらに，$\mathrm{O}(0, 0)$，$\mathrm{P}(-1, 0)$ とする時，すべての実数 $x$ について，

$$
  \mathrm{OG}_x \cdot \mathrm{PF}_x = \mathrm{PG}_x \cdot \mathrm{OF}_x
$$

が成り立つ。ここで，$\mathrm{F}_x$，$\mathrm{G}_x$ はそれぞれ $(x, f(x))$，$(x, g(x))$ を座標にもつ点を表す。

このとき，関数 $y = g(x)$ を求め，定積分

$$
  \int_0^1 g(x)\, dx
$$

を計算せよ。

## 答え

(1) $f(x)$ は $x \leqq -1$ で増加，$-1 \leqq x \leqq \dfrac{3}{2}$ で減少，$x \geqq \dfrac{3}{2}$ で増加する。$x = -1$ で極大値 $\dfrac{9}{e}$，$x = \dfrac{3}{2}$ で極小値 $-e^{\frac{3}{2}}$ をとる。グラフは $x$ 軸と $2$ 点 $\left(\dfrac{1}{2}, 0\right)$，$(2, 0)$ で，$y$ 軸と点 $(0, 2)$ で交わる。$x \to -\infty$ のとき $f(x) \to 0$ で，$x$ 軸が漸近線（グラフは $x < \dfrac{1}{2}$ で $x$ 軸の上側にある），$x \to \infty$ のとき $f(x) \to \infty$ である。

![y = f(x) のグラフ](answer-1.svg)

(2)

$$
  g(x) = \begin{cases}
    (2x^2 - 5x + 2)e^x & \left(x \leqq \dfrac{1}{2}\right) \\
    -(2x^2 - 5x + 2)e^x & \left(x > \dfrac{1}{2}\right)
  \end{cases}
$$

$\displaystyle\int_0^1 g(x)\, dx = 14\sqrt{e} - 4e - 11$
