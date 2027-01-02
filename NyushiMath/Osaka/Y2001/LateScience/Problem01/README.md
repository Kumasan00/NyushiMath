# 大阪大学 2001年度入試 後期 理系 第1問

座標平面上の点で，$x$ 座標と $y$ 座標がともに整数である点を格子点という。

点 $\mathrm{P}$ は，原点から出発し，直線 $y = x$ に沿って $x$ 座標が増加する向きに動き始める。点 $\mathrm{P}$ が格子点に達すると，動く方向を変えることも変えないこともあるが，常にその格子点を通る傾き $1$ または $-1$ の直線に沿って $x$ 座標が増加する向きに進む。ただし，$\mathrm{P}$ の $y$ 座標は常に $0 \leqq y \leqq 3$ の範囲にあるとする。

$n$ を自然数とする。上の条件にしたがって $\mathrm{P}$ が原点から点 $(2n, 0)$ に到達するとき $\mathrm{P}$ がたどりうる経路の総数を $a_n$ とおく。同様に，点 $(2n, 2)$ に到達するとき $\mathrm{P}$ がたどりうる経路の総数を $b_n$ とおく。次の問いに答えよ。

(1) $a_{n+1}$ および $b_{n+1}$ を $a_n$ と $b_n$ を用いて表せ。

(2) $a_n + tb_n \quad (n = 1, 2, 3, \ldots)$ が等比数列となるような数 $t$ をすべて求めよ。

(3) 数列 $\{a_n\}$ と $\{b_n\}$ の一般項を求めよ。

(4) $\displaystyle\lim_{n \to \infty} \frac{a_n}{b_n}$ の値を求めよ。

## 答え

(1) $a_{n+1} = a_n + b_n$，$b_{n+1} = a_n + 2b_n$

(2) $t = \dfrac{1 \pm \sqrt{5}}{2}$

(3) $a_n = \dfrac{5 - \sqrt{5}}{10}\left(\dfrac{3 + \sqrt{5}}{2}\right)^n + \dfrac{5 + \sqrt{5}}{10}\left(\dfrac{3 - \sqrt{5}}{2}\right)^n$，$b_n = \dfrac{1}{\sqrt{5}}\left\{\left(\dfrac{3 + \sqrt{5}}{2}\right)^n - \left(\dfrac{3 - \sqrt{5}}{2}\right)^n\right\}$

(4) $\displaystyle\lim_{n \to \infty} \frac{a_n}{b_n} = \frac{\sqrt{5} - 1}{2}$
