# 一橋大学 2022年度入試 後期 文系 第4問

大小 $2$ つのさいころを同時に投げる試行を $n$ 回行う。$k$ 回目の試行で出た，大きいさいころの目を $a_k$，小さいさいころの目を $b_k$ とし，$x_k$，$y_k$ を

$$
  \begin{cases}
    a_k = 1, 2 \text{ のとき } x_k = 1 \\
    a_k = 3, 4 \text{ のとき } x_k = 0 \\
    a_k = 5, 6 \text{ のとき } x_k = -1
  \end{cases}
  \qquad
  \begin{cases}
    b_k = 1, 2, 3 \text{ のとき } y_k = 1 \\
    b_k = 4, 5, 6 \text{ のとき } y_k = -1
  \end{cases}
$$

で定める。このとき，$A_n = \displaystyle\sum_{k=1}^{n} x_k y_k$ の値が $\alpha$ となる確率を $P(A_n = \alpha)$ で表す。

(1) $P(A_3 = 0)$ を求めよ。

(2) $n \geqq 2$ のとき $P(A_n = n)$，$P(A_n = n - 1)$，$P(A_n = n - 2)$ をそれぞれ求めよ。

## 答え

(1) $P(A_3 = 0) = \dfrac{7}{27}$

(2) $P(A_n = n) = \dfrac{1}{3^n}$，$P(A_n = n - 1) = \dfrac{n}{3^n}$，$P(A_n = n - 2) = \dfrac{n(n + 1)}{2 \cdot 3^n}$
