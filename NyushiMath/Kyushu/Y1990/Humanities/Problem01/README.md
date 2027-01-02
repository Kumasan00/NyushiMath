# 九州大学 1990年度入試 文系 第1問

平面上で，点 $(1, 0)$ を点 $(2, 1)$ に，点 $(0, 1)$ を点 $(1, 2)$ に移す $1$ 次変換を $f$ とし，原点のまわりの角度 $45^\circ$ の回転を $g$ とする。

1\. $f$ と $g$ を表す行列をそれぞれ求めよ。

2\. 合成変換 $g \circ f$ を表す行列とその逆行列を求めよ。

3\. $g \circ f$ によって，円 $x^2 + y^2 = 1$ が移される曲線の方程式を求めよ。

3\. が文学部 第1問 3\. と共通。1\. と 2\. は文系のみの設問。[文学部 第1問](../../FacultyOfLetters/Problem01/README.md)・[共通の Lean ファイル](../../Common/EllipseByLinearMap/Solution.lean)

## 答え

1\. $f$：$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$，$g$：$\dfrac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$

2\. $g \circ f$：$\dfrac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 3 & 3 \end{pmatrix}$，逆行列：$\dfrac{\sqrt{2}}{6}\begin{pmatrix} 3 & 1 \\ -3 & 1 \end{pmatrix}$

3\. $x^2 + \dfrac{y^2}{9} = 1$
