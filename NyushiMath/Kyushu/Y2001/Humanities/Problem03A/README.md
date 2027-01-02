# 九州大学 2001年度入試 文系 第3問 [A]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

数列 $\{a_n\}$ を

$$
  a_1 = 2, \quad a_{n+1} = a_n^2 - a_n + 1 \quad (n = 1, 2, 3, \ldots)
$$

で与える。$a_1, \ldots, a_n$ の積を $P_n$ とおく。

(1) 各 $n$ について $a_n > 0$ であることを示せ。

(2) 各 $n$ について $a_{n+1} = P_n + 1$ であることを示せ。

(3)

$$
  S_n = \frac{1}{a_1} + \cdots + \frac{1}{a_n}
$$

とおく。$S_1$，$S_2$，$S_3$，$S_4$ を求めよ。

(4) 各 $n$ について $S_n$ を $P_n$ で表せ。

ほかの選択問題は [第3問 [B]](../Problem03B/README.md)，[第3問 [C]](../Problem03C/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $S_1 = \dfrac{1}{2}$，$S_2 = \dfrac{5}{6}$，$S_3 = \dfrac{41}{42}$，$S_4 = \dfrac{1805}{1806}$

(4) $S_n = 1 - \dfrac{1}{P_n}$
