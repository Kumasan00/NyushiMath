# 大阪大学 2005年度入試 後期 理系 第5問

関数 $y = f(x)$ は，実数全体で微分可能で導関数 $f'(x)$ は連続とする。$f(x)$ は $x = \dfrac{1}{4}$ で極大値 $\dfrac{2}{3}$，$x = \dfrac{1}{2}$ で極小値 $-\dfrac{1}{6}$，$x = \dfrac{3}{4}$ で極大値 $1$ をとり，その他の $x$ では極値をとらないとする。また

$$
  f(0) = f(1) = \frac{1}{3}, \quad \lim_{x \to -\infty} f(x) = \lim_{x \to \infty} f(x) = 0
$$

であるとする。このとき，以下の問いに答えよ。

(1) $y = f(x)$ のグラフの概形を $-1 < x < 3$ の範囲で描け。

(2) $F(x) = \displaystyle\int_0^x f(t)\, dt$ とおくとき，$y = F(x)$ のグラフの概形を $0 \leqq x \leqq 1$ の範囲で描け。

(3) $F(x)$ の第 $2$ 次導関数 $F''(x)$ の $x = \dfrac{1}{4}$ における値を求めよ。

## 答え

(1) なめらかな曲線で，$-1 < x \leqq \dfrac{1}{4}$ で増加，$\dfrac{1}{4} \leqq x \leqq \dfrac{1}{2}$ で減少，$\dfrac{1}{2} \leqq x \leqq \dfrac{3}{4}$ で増加，$\dfrac{3}{4} \leqq x < 3$ で減少する。点 $\left(\dfrac{1}{4}, \dfrac{2}{3}\right)$ で極大，点 $\left(\dfrac{1}{2}, -\dfrac{1}{6}\right)$ で極小，点 $\left(\dfrac{3}{4}, 1\right)$ で極大となり，$3$ 点での接線は $x$ 軸に平行である。$2$ 点 $\left(0, \dfrac{1}{3}\right)$，$\left(1, \dfrac{1}{3}\right)$ を通り，$x$ 軸とは $\dfrac{1}{4} < x < \dfrac{1}{2}$ と $\dfrac{1}{2} < x < \dfrac{3}{4}$ でそれぞれ $1$ 回交わる。$x \leqq 0$ と $x \geqq 1$ では $y > 0$ で，左右の端に向かって $x$ 軸に近づいていく。両端の $x = -1$，$x = 3$ の点は含まない。

![f(x) のグラフの概形](answer-1.svg)

(2) $f(x) = 0$ となる $x$ を $\alpha$，$\beta$ $\left(\dfrac{1}{4} < \alpha < \dfrac{1}{2} < \beta < \dfrac{3}{4}\right)$ とする。グラフは原点 $(0, 0)$ から始まり，$0 \leqq x \leqq \alpha$ で増加，$\alpha \leqq x \leqq \beta$ で減少，$\beta \leqq x \leqq 1$ で増加する。$x = \alpha$ で極大，$x = \beta$ で極小となる。極小値について $F(\beta) > 0$ であり，$0 < x \leqq 1$ で $F(x) > 0$ である。また $F(\alpha) < F(1)$ で，$F(x)$ は $x = 1$ で最大となる。$0 \leqq x \leqq \dfrac{1}{4}$ と $\dfrac{1}{2} \leqq x \leqq \dfrac{3}{4}$ で下に凸，$\dfrac{1}{4} \leqq x \leqq \dfrac{1}{2}$ と $\dfrac{3}{4} \leqq x \leqq 1$ で上に凸で，$x = \dfrac{1}{4}$，$\dfrac{1}{2}$，$\dfrac{3}{4}$ の点が変曲点である。接線の傾きは，$x = 0$，$1$ で $\dfrac{1}{3}$，$x = \dfrac{1}{4}$ で $\dfrac{2}{3}$，$x = \dfrac{1}{2}$ で $-\dfrac{1}{6}$，$x = \dfrac{3}{4}$ で $1$ である（$\alpha$，$\beta$ と $F(x)$ の極値は，与えられた条件だけでは定まらない）。

![F(x) のグラフの概形](answer-2.svg)

(3) $F''\left(\dfrac{1}{4}\right) = 0$
