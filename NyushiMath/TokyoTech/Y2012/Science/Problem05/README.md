# 東京工業大学 2012年度入試 理系 第5問

行列 $A = \begin{pmatrix} a & b \\ c & d \end{pmatrix}$ で定まる $1$ 次変換を $f$ とする。原点 $\mathrm{O}(0, 0)$ と異なる任意の $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ に対して $\dfrac{\mathrm{OP}'}{\mathrm{OP}} = \dfrac{\mathrm{OQ}'}{\mathrm{OQ}}$ が成り立つ。ただし，$\mathrm{P}'$，$\mathrm{Q}'$ はそれぞれ $\mathrm{P}$，$\mathrm{Q}$ の $f$ による像を表す。

(1) $a^2 + c^2 = b^2 + d^2$ を示せ。

(2) $1$ 次変換 $f$ により，点 $(1, \sqrt{3})$ が点 $(-4, 0)$ に移るとき，$A$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $A = \begin{pmatrix} -1 & -\sqrt{3} \\ \sqrt{3} & -1 \end{pmatrix}$，$\begin{pmatrix} -1 & -\sqrt{3} \\ -\sqrt{3} & 1 \end{pmatrix}$
