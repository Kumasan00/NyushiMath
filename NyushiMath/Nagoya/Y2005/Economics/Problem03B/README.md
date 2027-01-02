# 名古屋大学 2005年度入試 経済学部 第3問 (b)

次の (a)，(b) のうちいずれか一方を選んで解答せよ。

$p$，$q$，$r$，$s$ を実数として，行列 $A = \begin{pmatrix} 1 & p \\ q & 1 \end{pmatrix}$，$B = \begin{pmatrix} 1 & r \\ s & 1 \end{pmatrix}$ を考える。

(1) $AB - BA = \begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$ となるための条件を求めよ。

(2) (1) が成り立つとき，$A^2 B - BA^2 = \begin{pmatrix} 2 & 0 \\ 0 & -2 \end{pmatrix}$ を示し，$A^3 - B^3 - (A - B)(A^2 + AB + B^2)$ を求めよ。

もう一方の選択問題は [第3問 (a)](../Problem03A/README.md)。

## 答え

(1) $ps - qr = 1$

(2) $A^3 - B^3 - (A - B)(A^2 + AB + B^2) = \begin{pmatrix} -3 & -r \\ s & 3 \end{pmatrix}$（等式 $A^2 B - BA^2 = \begin{pmatrix} 2 & 0 \\ 0 & -2 \end{pmatrix}$ は証明問題（[Solution.lean](Solution.lean) の `part2`））
