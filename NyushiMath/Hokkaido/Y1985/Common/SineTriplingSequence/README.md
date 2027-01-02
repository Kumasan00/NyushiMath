# 3倍角の関係で定まる数列（北海道大学 1985年度入試 理II・III系 第4問・文系 第3問）

数列 $x_0$，$x_1$，$x_2$，$\ldots$，$x_n$，$\ldots$ は $\sin 3x_{n+1} = \sin x_n$ $(n = 0, 1, 2, \ldots)$ を満たすとし，$a_n = \sin x_n$ $(n = 0, 1, 2, \ldots)$ とおく。

(1) $a_n$ と $a_{n+1}$ の間の関係式を求めよ。

(2) $\displaystyle S_n = \sum_{k=1}^{n} 3^{k-1}{a_k}^3$ $(n = 1, 2, 3, \ldots)$ とおく。すべての自然数 $n$ に対して，$S_n = \dfrac{3^n}{4}a_n - \dfrac{1}{4}a_0$ が成り立つことを数学的帰納法で示せ。

- [理II・III系 第4問](../../ScienceIIAndIII/Problem04/README.md)
- [文系 第3問](../../Humanities/Problem03/README.md)

## 答え

(1) $a_n = 3a_{n+1} - 4{a_{n+1}}^3$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
