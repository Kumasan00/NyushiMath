# 東京大学 2009年度入試 理科 第2問

実数を成分にもつ行列 $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ と実数 $r$，$s$ が下の条件 (i)，(ii)，(iii) をみたすとする。

(i) $s > 1$

(ii) $A \begin{pmatrix} r \\ 1 \end{pmatrix} = s \begin{pmatrix} r \\ 1 \end{pmatrix}$

(iii) $A^n \begin{pmatrix} 1 \\ 0 \end{pmatrix} = \begin{pmatrix} x_n \\ y_n \end{pmatrix} \quad (n = 1, 2, \ldots)$ とするとき，$\displaystyle\lim_{n \to \infty} x_n = \lim_{n \to \infty} y_n = 0$

このとき以下の問に答えよ。

(1) $B = \begin{pmatrix} 1 & r \\ 0 & 1 \end{pmatrix}^{-1} A \begin{pmatrix} 1 & r \\ 0 & 1 \end{pmatrix}$ を $a$，$c$，$r$，$s$ を用いて表せ。

(2) $B^n \begin{pmatrix} 1 \\ 0 \end{pmatrix} = \begin{pmatrix} z_n \\ w_n \end{pmatrix} \quad (n = 1, 2, \ldots)$ とするとき，$\displaystyle\lim_{n \to \infty} z_n = \lim_{n \to \infty} w_n = 0$ を示せ。

(3) $c = 0$ かつ $|a| < 1$ を示せ。

## 答え

(1) $B = \begin{pmatrix} a - rc & 0 \\ c & s \end{pmatrix}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
