# 京都大学 2009年度入試 理系・乙 第4問

$A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ を $ad - bc = 1$ をみたす行列とする（$a$，$b$，$c$，$d$ は実数）。自然数 $n$ に対して平面上の点 $\mathrm{P}_n(x_n, y_n)$ を

$$
  \begin{pmatrix} x_n \\ y_n \end{pmatrix} = A^n \begin{pmatrix} 1 \\ 0 \end{pmatrix}
$$

により定める。$\overrightarrow{\mathrm{OP}_1}$ と $\overrightarrow{\mathrm{OP}_2}$ の長さが $1$ のとき，すべての $n$ に対して $\overrightarrow{\mathrm{OP}_n}$ の長さが $1$ であることを示せ。ここで $\mathrm{O}$ は原点である。

## 答え

証明問題（[Solution.lean](Solution.lean) の `main`）
