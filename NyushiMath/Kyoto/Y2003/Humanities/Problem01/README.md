# 京都大学 2003年度入試 文系 第1問

$\dfrac{23}{111}$ を $0.a_1 a_2 a_3 a_4 \ldots$ のように小数で表す。すなわち小数第 $k$ 位の数を $a_k$ とする。このとき $\displaystyle\sum_{k=1}^{n} \frac{a_k}{3^k}$ を求めよ。

## 答え

$m$ を $0$ 以上の整数として

$$
  \sum_{k=1}^{n} \frac{a_k}{3^k} =
  \begin{cases}
    \dfrac{25}{26}\left(1 - \dfrac{1}{3^n}\right) & (n = 3m) \\[2ex]
    \dfrac{1}{26}\left(25 - \dfrac{23}{3^n}\right) & (n = 3m + 1) \\[2ex]
    \dfrac{1}{26}\left(25 - \dfrac{69}{3^n}\right) & (n = 3m + 2)
  \end{cases}
$$
