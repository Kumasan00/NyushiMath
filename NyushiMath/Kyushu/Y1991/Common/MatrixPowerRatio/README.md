# 行列のn乗と√3に近づく比（九州大学 1991年度入試 文系・文学部 第1問）

行列 $A = \begin{pmatrix} 1 & 3 \\ 1 & 1 \end{pmatrix}$，$P = \begin{pmatrix} \sqrt{3} & -\sqrt{3} \\ 1 & 1 \end{pmatrix}$ について次の問に答えよ。

(1) $P^{-1}AP$ を求めよ。

(2) 正整数 $m$ に対し，$A^m$ を求めよ。

(3) $x_1 = y_1 = 1$，$x_{n+1} = x_n + 3y_n$，$y_{n+1} = x_n + y_n$，$r_n = \dfrac{x_n}{y_n}$，$n = 1, 2, 3, \ldots$ とおく。このとき $r_{2n} > r_{2(n+1)} > \sqrt{3}$ を示せ。

- [文系 第1問](../../Humanities/Problem01/README.md)
- [文学部 第1問](../../FacultyOfLetters/Problem01/README.md)

## 答え

(1) $\begin{pmatrix} 1 + \sqrt{3} & 0 \\ 0 & 1 - \sqrt{3} \end{pmatrix}$

(2) $\alpha = 1 + \sqrt{3}$，$\beta = 1 - \sqrt{3}$ として，$A^m = \dfrac{1}{2}\begin{pmatrix} \alpha^m + \beta^m & \sqrt{3}(\alpha^m - \beta^m) \\ \dfrac{1}{\sqrt{3}}(\alpha^m - \beta^m) & \alpha^m + \beta^m \end{pmatrix}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
