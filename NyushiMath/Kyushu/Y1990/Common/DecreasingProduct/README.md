# 1から少しずつ減る数列の評価（九州大学 1990年度入試 理系・文系 第2問）

数列 $\{a_n\}$ を

$$
  a_1 = 1, \quad a_{n+1} = a_n \times \left(1 - \frac{1}{10^n}\right) \quad (n \geqq 1)
$$

で定める。

1\. $a_2$，$a_3$ を計算し，答えを小数で書け。

2\. $n \geqq 2$ のとき

$$
  a_n \leqq 0.9 \quad \text{かつ} \quad a_n - a_{n+1} \leqq \frac{9}{10^{n+1}}
$$

が成り立つことを示せ。

3\. すべての $n$ に対して

$$
  a_n > 0.89
$$

が成り立つことを示せ。

- [理系 第2問](../../Science/Problem02/README.md)
- [文系 第2問](../../Humanities/Problem02/README.md)

## 答え

1\. $a_2 = 0.9$，$a_3 = 0.891$

2\. 証明問題（[Solution.lean](Solution.lean) の `part2`）

3\. 証明問題（[Solution.lean](Solution.lean) の `part3`）
