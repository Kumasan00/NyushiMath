# 一橋大学 2006年度入試 後期 文系 第4問

$a$ を定数とする。関数 $f(x)$，$g(x)$，$h(x)$ を次のように定める。

$$
  \begin{aligned}
    f(x) &= 1 - x \\
    g(x) &= |x| \\
    h(x) &= \int_0^x \{f(t) - g(t - a)\} \, dt
  \end{aligned}
$$

(1) $a = \dfrac{1}{2}$ のとき，$x \geqq 0$ における関数 $y = h(x)$ のグラフをかけ。

(2) $x \geqq 0$ における $h(x)$ の最大値を $a$ で表せ。

## 答え

(1) グラフは，$0 \leqq x \leqq \dfrac{1}{2}$ では原点と点 $\left(\dfrac{1}{2}, \dfrac{1}{4}\right)$ を結ぶ線分 $y = \dfrac{1}{2}x$，$x \geqq \dfrac{1}{2}$ では上に凸の放物線 $y = -x^2 + \dfrac{3}{2}x - \dfrac{1}{4}$ の一部で，点 $\left(\dfrac{1}{2}, \dfrac{1}{4}\right)$ でなめらかにつながる。$0 \leqq x \leqq \dfrac{3}{4}$ で増加，$x \geqq \dfrac{3}{4}$ で減少し，$x = \dfrac{3}{4}$ で最大値 $\dfrac{5}{16}$ をとる。$x$ 軸との共有点は原点と点 $\left(\dfrac{3 + \sqrt{5}}{4}, 0\right)$。

![y = h(x) のグラフ](answer-1.svg)

(2) $a \leqq -1$ または $a \geqq 1$ のとき $0$，$-1 < a < 0$ のとき $\dfrac{(1 + a)^2}{4}$，$0 \leqq a < 1$ のとき $\dfrac{(1 - a)(1 + 3a)}{4}$
