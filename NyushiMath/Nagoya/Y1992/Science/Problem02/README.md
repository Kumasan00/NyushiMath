# 名古屋大学 1992年度入試 理系 第2問

行列 $X = \begin{pmatrix} t & 1 \\ -1 & t \end{pmatrix}$（$t$ は実数）による $xy$ 平面上の $1$ 次変換を考える。中心 $(0, \alpha)$，半径 $1$ の円をこの変換で移した図形を $C$ とする。ただし $\alpha > 1$ とする。

(1) $C$ が $x$ 軸と交わるような $t$ の範囲を $\alpha$ を用いて表せ。

(2) $C$ が $x$ 軸，$y$ 軸のいずれとも接するような $\alpha$ と $t$ の値を求めよ。

(2) が文系 第2問 (2) と共通。(1) は理系のみの設問。[文系 第2問](../../Humanities/Problem02/README.md)・[共通の Lean ファイル](../../Common/CircleImageTangentToAxes/Solution.lean)

## 答え

(1) $-\dfrac{1}{\sqrt{\alpha^2 - 1}} \leqq t \leqq \dfrac{1}{\sqrt{\alpha^2 - 1}}$（等号は $C$ が $x$ 軸に接する場合で，これも交わる場合に含めた）

(2) $\alpha = \sqrt{2}$，$t = \pm 1$
