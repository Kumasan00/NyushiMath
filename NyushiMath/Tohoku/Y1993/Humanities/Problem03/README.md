# 東北大学 1993年度入試 文系 第3問

数列 $\{a_n\}$ $(n = 1, 2, \ldots)$ を

$$
  a_1 = 1, \quad a_n = \frac{(n - 1)^3 (n - 2)^3 (n - 3)^3 \cdots (2 - 1)^3}{(n^3 - 1)\{(n - 1)^3 - 1\}\{(n - 2)^3 - 1\} \cdots \{2^3 - 1\}} \quad (n \geqq 2)
$$

で定め，$\displaystyle S_n = \sum_{k=1}^{n} a_k$ とおく。

(1) $a_n$ を $n$ と $a_{n-1}$ の式として表せ。

(2) $\dfrac{S_1}{a_1}$，$\dfrac{S_2}{a_2}$，$\dfrac{S_3}{a_3}$ を求めよ。

(3) (2) から $\dfrac{S_n}{a_n}$ が $n$ のどのような式になるかを予想し，その式を証明せよ。

## 答え

(1) $a_n = \dfrac{(n - 1)^3}{n^3 - 1} a_{n-1} \quad (n \geqq 2)$

(2) $\dfrac{S_1}{a_1} = 1$，$\dfrac{S_2}{a_2} = 8$，$\dfrac{S_3}{a_3} = 27$

(3) $\dfrac{S_n}{a_n} = n^3$（証明は [Solution.lean](Solution.lean) の `part3`）
