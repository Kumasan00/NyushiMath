# 筑波大学 2025年度入試 文理共通 第5問

$f(x) = \dfrac{\sin(\log x)}{x}$（$x > 1$）について以下の問いに答えよ。

(1) $f'(x)$，$f''(x)$ を求めよ。

(2) $n$ を正の整数とする。関数 $f(x)$ が極大値をとる $x$ で，$e^{2(n-1)\pi} < x < e^{2n\pi}$ となるものがただ $1$ つ存在することを示せ。また，関数 $f(x)$ が極小値をとる $x$ で，$e^{2(n-1)\pi} < x < e^{2n\pi}$ となるものがただ $1$ つ存在することを示せ。

(3) 正の整数 $n$ に対して，(2) の極大値をとる $x$ を $\alpha_n$，極小値をとる $x$ を $\beta_n$ とする。このとき，

$$
  \frac{1}{\pi}\left\{\log\left|\sum_{n=1}^{\infty} f''(\alpha_n)\right|-\log\left|\sum_{n=1}^{\infty} f''(\beta_n)\right|\right\}
$$

は整数となる。その値を求めよ。

## 答え

(1) $f'(x) = \dfrac{\cos(\log x)-\sin(\log x)}{x^2}$，$f''(x) = \dfrac{\sin(\log x)-3\cos(\log x)}{x^3}$。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $3$。
