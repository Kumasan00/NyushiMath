# 東北大学 1998年度入試 後期 文系 第4問 [B]

次の [4A]，[4B] は選択問題である。どちらか一問を選択し，解答せよ。

$n$ は $2$ 以上の自然数とする。

(1) 数列 $a_1, a_2, \ldots, a_{n+1}$ において，$2 \leqq j \leqq n$ を満たすすべての $j$ に対して，不等式

$$
  \text{(A)} \quad a_j \geqq \frac{a_{j-1} + a_{j+1}}{2}
$$

が成り立つとき，$2 \leqq k \leqq n$ を満たすすべての $k$ に対して，不等式

$$
  \text{(B)} \quad a_k \geqq \frac{a_1 + (k - 1)a_{k+1}}{k}
$$

が成り立つことを数学的帰納法を用いて示せ。

(2) $1 \leqq j \leqq n + 1$ を満たす $j$ に対して，$b_j = 1 + \dfrac{j - 1}{n(n - 1)}$ とし，$a_j = \log_2 b_j$ とすると，数列 $a_1, a_2, \ldots, a_{n+1}$ は不等式 (A) を満たすことを示せ。

(3) 次の不等式が成り立つことを示せ。

$$
  \left(1 + \frac{1}{n}\right)^n \geqq \left(1 + \frac{1}{n - 1}\right)^{n-1}
$$

もう一方の選択問題は [第4問 [A]](../Problem04A/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
