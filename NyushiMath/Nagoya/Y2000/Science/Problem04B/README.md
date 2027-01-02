# 名古屋大学 2000年度入試 理系 第4問 (b)

第 $4$ 問は選択問題である。つぎの $\boxed{4}$ (b) または別紙の $\boxed{4}$ (a) のいずれか一方を選んで解答せよ。

実数を係数とする $3$ 次方程式

$$
  x^3 + px^2 + qx + r = 0
$$

は，相異なる虚数解 $\alpha$，$\beta$ と実数解 $\gamma$ をもつとする。

(1) $\beta = \overline{\alpha}$ が成り立つことを証明せよ。ここで，$\overline{\alpha}$ は $\alpha$ と共役な複素数を表す。

(2) $\alpha$，$\beta$，$\gamma$ が等式 $\alpha\beta + \beta\gamma + \gamma\alpha = 3$ を満たし，さらに複素数平面上で $\alpha$，$\beta$，$\gamma$ を表す $3$ 点は $1$ 辺の長さが $\sqrt{3}$ の正三角形をなすものとする。このとき，実数の組 $(p, q, r)$ をすべて求めよ。

もう一方の選択問題は [第4問 (a)](../Problem04A/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $(p, q, r) = (3, 3, 0)$，$(-3, 3, 0)$，$(3, 3, 2)$，$(-3, 3, -2)$
