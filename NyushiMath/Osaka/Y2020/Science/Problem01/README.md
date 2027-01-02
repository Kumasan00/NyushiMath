# 大阪大学 2020年度入試 理系 第1問

関数

$$
  f(x) = (x + 1)^{\frac{1}{x+1}} \quad (x \geqq 0)
$$

について，以下の問いに答えよ。

(1) $f(x)$ の最大値を求めよ。

(2) $f(x)$ とその導関数の極限

$$
  \lim_{x \to \infty} f(x), \quad \lim_{x \to \infty} f'(x)
$$

をそれぞれ求めよ。ただし，

$$
  \lim_{x \to \infty} \frac{\log x}{x} = 0
$$

であることを用いてもよい。

(3) $y = f(x)$ のグラフの概形をかけ。ただし，グラフの凹凸を調べる必要はない。

## 答え

(1) $e^{\frac{1}{e}}$

(2) $\displaystyle\lim_{x \to \infty} f(x) = 1$，$\displaystyle\lim_{x \to \infty} f'(x) = 0$

(3) 点 $(0, 1)$ を端点として含み，$0 \leqq x \leqq e - 1$ で増加，$x \geqq e - 1$ で減少する曲線。$x = e - 1$ で最大値 $e^{\frac{1}{e}}$ をとる。$x > 0$ では $f(x) > 1$ で，$x \to \infty$ のとき直線 $y = 1$ に上から近づく（直線 $y = 1$ が漸近線）。点 $(0, 1)$ における接線の傾きは $1$ である。

![y = f(x) のグラフ](answer-3.svg)
