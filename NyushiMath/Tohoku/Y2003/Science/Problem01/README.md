# 東北大学 2003年度入試 理系 第1問

実数 $a$，$b$，$c$，$d$ に対し，$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$，$E = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$ とおく。

(1) $A^2 = \begin{pmatrix} \alpha & \beta \\ \gamma & \delta \end{pmatrix}$ のとき，$\alpha\delta - \beta\gamma \geqq 0$ を示せ。

(2) $A$ が $A^4 = E$ を満たすならば，$A^2 = E$ または $A^2 = -E$ となることを示せ。

(3) $B = \begin{pmatrix} 0 & 1 \\ 1 & 0 \end{pmatrix}$ とする。$A$ が $A^2 = -E$ および $BA = -AB$ を満たすとき，$b$，$c$，$d$ を $a$ の式で表せ。また，このとき

$$
  AB = A^m B A^n
$$

が成立するような整数の組 $(m, n)$ で $1 \leqq m \leqq 3$，$1 \leqq n \leqq 3$ の範囲にあるものをすべて求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $b = \pm\sqrt{a^2 + 1}$，$c = \mp\sqrt{a^2 + 1}$，$d = -a$（複号同順）。$(m, n) = (2, 1)$，$(3, 2)$
