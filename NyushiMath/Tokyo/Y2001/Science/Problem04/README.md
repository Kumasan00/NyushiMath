# 東京大学 2001年度入試 理科 第4問

複素数平面上の点 $a_1$，$a_2$，$\ldots$，$a_n$，$\ldots$ を

$$
  \begin{cases}
    a_1 = 1, \quad a_2 = i, \\
    a_{n+2} = a_{n+1} + a_n \quad (n = 1, 2, \ldots)
  \end{cases}
$$

により定め

$$
  b_n = \frac{a_{n+1}}{a_n} \quad (n = 1, 2, \ldots)
$$

とおく。ただし，$i$ は虚数単位である。

(1) $3$ 点 $b_1$，$b_2$，$b_3$ を通る円 $C$ の中心と半径を求めよ。

(2) すべての点 $b_n$（$n = 1, 2, \ldots$）は円 $C$ の周上にあることを示せ。

## 答え

(1) 中心は点 $\dfrac{1}{2}$，半径は $\dfrac{\sqrt{5}}{2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
