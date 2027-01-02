# 名古屋大学 1995年度入試 文系 第3問 (b)

次の (a)，(b) のうちいずれか一方を選んで解答せよ。

$2$ 次の行列 $A = \begin{pmatrix} 1 & a \\ b & ab \end{pmatrix}$ が条件：$A^2\begin{pmatrix} 1 \\ -1 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix}$ を満たしているとする。

(1) $A\begin{pmatrix} 1 \\ -1 \end{pmatrix} \neq \begin{pmatrix} 0 \\ 0 \end{pmatrix}$ ならば，$A^2 = O$ であることを示せ。（ただし，$O$ は零行列）

(2) $A\begin{pmatrix} 1 \\ -1 \end{pmatrix} = \begin{pmatrix} 0 \\ 0 \end{pmatrix}$ かつ $A^3 - 4A = O$ であるとき，$A$，$A^2$ を求めよ。

もう一方の選択問題は [第3問 (a)](../Problem03A/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $A = \begin{pmatrix} 1 & 1 \\ 1 & 1 \end{pmatrix}$，$A^2 = \begin{pmatrix} 2 & 2 \\ 2 & 2 \end{pmatrix}$ または $A = \begin{pmatrix} 1 & 1 \\ -3 & -3 \end{pmatrix}$，$A^2 = \begin{pmatrix} -2 & -2 \\ 6 & 6 \end{pmatrix}$
