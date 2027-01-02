# 絶対値を含む漸化式で定まる数列の和（九州大学 1986年度入試 理系・文系 第3問）

$a$ は $9 < a < 10$ を満たす実数とする。数列 $\{a_n\}$ を

$$
  a_1 = a, \quad a_{n+1} = |a_n| - 1 \quad (n \geqq 1)
$$

で定め，$S_n = \displaystyle\sum_{k=1}^{n} a_k$ とおく。このとき，次の(1)，(2)に答えよ。

(1) $S_n$ を $n$ と $a$ で表せ。

(2) $S_n = 0$ が成り立つ $n$ が存在するような $a$ の最大値を求めよ。

- [理系 第3問](../../Science/Problem03/README.md)
- [文系 第3問](../../Humanities/Problem03/README.md)

## 答え

(1)

$$
  S_n = \begin{cases}
    na - \dfrac{n(n - 1)}{2} & (1 \leqq n \leqq 10) \\
    10a - 40 - \dfrac{n}{2} & (n \geqq 11 \text{，} n \text{ は偶数}) \\
    11a - \dfrac{n + 99}{2} & (n \geqq 11 \text{，} n \text{ は奇数})
  \end{cases}
$$

(2) $\dfrac{109}{11}$
