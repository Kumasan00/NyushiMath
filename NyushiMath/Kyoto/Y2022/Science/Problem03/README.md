# 京都大学 2022年度入試 理系 第3問

$n$ を自然数とする。$3$ つの整数 $n^2 + 2$，$n^4 + 2$，$n^6 + 2$ の最大公約数 $A_n$ を求めよ。

## 答え

$n$ を $6$ で割った余りによって次のようになる。

$$
  A_n =
  \begin{cases}
    1 & (n \equiv 3 \pmod 6) \\
    2 & (n \equiv 0 \pmod 6) \\
    3 & (n \equiv 1, 5 \pmod 6) \\
    6 & (n \equiv 2, 4 \pmod 6)
  \end{cases}
$$
