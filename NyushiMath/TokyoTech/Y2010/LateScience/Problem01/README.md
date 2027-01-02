# 東京工業大学 2010年度入試 後期 理系 第1問

$a$，$b$，$t$ は実数で，$a \geqq 0 > b$ とする。次の漸化式により，数列 $a_n$，$b_n$ $(n = 1, 2, \ldots)$ を定める。

$$
  a_1 = a, \quad b_1 = b
$$

$$
  a_{n+1} = \left(\frac{t}{2} + \frac{5}{t^2 + 1}\right)a_n + \left(\frac{t}{2} - \frac{5}{t^2 + 1}\right)b_n
$$

$$
  b_{n+1} = \left(\frac{t}{2} - \frac{5}{t^2 + 1}\right)a_n + \left(\frac{t}{2} + \frac{5}{t^2 + 1}\right)b_n
$$

(1) $a_n$ を $a$，$b$，$t$，$n$ を用いて表せ。

(2) $n \to \infty$ とするとき，$a_n$ が収束するための $a$，$b$，$t$ についての必要十分条件を求めよ。

## 答え

(1) $a_n = \dfrac{1}{2}\left\{(a + b)t^{n-1} + (a - b)\left(\dfrac{10}{t^2 + 1}\right)^{n-1}\right\}$（$n = 1$ のとき $t^{n-1} = 1$ とする）

(2) 「$a + b = 0$ かつ $|t| \geqq 3$」または「$a = 0$ かつ $t = 2$」
