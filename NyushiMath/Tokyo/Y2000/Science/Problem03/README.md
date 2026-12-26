# 東京大学 2000年度入試 理科 第3問

$a > 0$ とする。正の整数 $n$ に対して，区間 $0 \leqq x \leqq a$ を $n$ 等分する点の集合

$$
  \left\{ 0, \frac{a}{n}, \ldots, \frac{n - 1}{n}a, a \right\}
$$

の上で定義された関数 $f_n(x)$ があり，次の方程式を満たす。

$$
  \begin{cases}
    f_n(0) = c, \\
    \dfrac{f_n((k + 1)h) - f_n(kh)}{h} = \{1 - f_n(kh)\} f_n((k + 1)h) \quad (k = 0, 1, \ldots, n - 1)
  \end{cases}
$$

ただし，$h = \dfrac{a}{n}$，$c > 0$ である。

このとき，以下の問いに答えよ。

(1) $p_k = \dfrac{1}{f_n(kh)}$ $(k = 0, 1, \ldots, n)$ とおいて $p_k$ を求めよ。

(2) $g(a) = \displaystyle\lim_{n \to \infty} f_n(a)$ とおく。$g(a)$ を求めよ。

(3) $c = 2$，$1$，$\dfrac{1}{4}$ それぞれの場合について，$y = g(x)$ の $x > 0$ でのグラフをかけ。

## 答え

(1) $p_k = 1 + \left(\dfrac{1}{c} - 1\right)\left(1 - \dfrac{a}{n}\right)^k$

(2) $g(a) = \dfrac{c}{c + (1 - c)e^{-a}}$

(3) いずれの場合も直線 $y = 1$ が漸近線（$c = 1$ のときはグラフと一致する）で，$x > 0$ なので $x = 0$ に対応する端の点は含まない。

- $c = 2$ のとき，$g(x) = \dfrac{2}{2 - e^{-x}}$。$x > 0$ で減少し，下に凸。$x \to +0$ のとき点 $(0, 2)$ に近づき，$x \to \infty$ のとき $y \to 1$（上側から近づく）。
- $c = 1$ のとき，$g(x) = 1$。直線 $y = 1$ の $x > 0$ の部分。
- $c = \dfrac{1}{4}$ のとき，$g(x) = \dfrac{1}{1 + 3e^{-x}}$。$x > 0$ で増加し，$0 < x < \log 3$ で下に凸，$x > \log 3$ で上に凸，変曲点は $\left(\log 3, \dfrac{1}{2}\right)$。$x \to +0$ のとき点 $\left(0, \dfrac{1}{4}\right)$ に近づき，$x \to \infty$ のとき $y \to 1$（下側から近づく）。

![c = 2，1，1/4 のときの y = g(x) のグラフ](answer-3.svg)
