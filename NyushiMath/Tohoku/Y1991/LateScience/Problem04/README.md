# 東北大学 1991年度入試 後期 理系 第4問

$1$ 次変換 $f$ を表す行列 $P$ が

$$
  P^3 = E, \quad P \neq E \quad (E \text{ は単位行列})
$$

を満たしている。また，相異なる $3$ 点 $\mathrm{A}(1, 0)$，$\mathrm{B}(0, 2)$，$\mathrm{C}(a, b)$ の $f$ による像 $f(\mathrm{A})$，$f(\mathrm{B})$，$f(\mathrm{C})$ はそれぞれ $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ のいずれかに一致しているとする。

(i) $f(\mathrm{A})$，$f(\mathrm{B})$，$f(\mathrm{C})$ は相異なることを示せ。

(ii) $f(\mathrm{A}) \neq \mathrm{A}$，$f(\mathrm{B}) \neq \mathrm{B}$，$f(\mathrm{C}) \neq \mathrm{C}$ であることを示せ。

(iii) $a$，$b$ および $P$ を求めよ。

## 答え

(i) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(ii) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(iii) $a = -1$，$b = -2$，$P = \begin{pmatrix} 0 & -\dfrac{1}{2} \\ 2 & -1 \end{pmatrix}$ または $P = \begin{pmatrix} -1 & \dfrac{1}{2} \\ -2 & 0 \end{pmatrix}$
