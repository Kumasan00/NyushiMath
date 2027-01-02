# 九州大学 1990年度入試 文学部 第1問

平面上で，点 $(1, 0)$ を点 $(2, 1)$ に，点 $(0, 1)$ を点 $(1, 2)$ に移す $1$ 次変換を $f$ とし，原点のまわりの角度 $45^\circ$ の回転を $g$ とする。

1\. $f$，$g$ および合成変換 $g \circ f$ を表す行列をそれぞれ求めよ。

2\. $f$ によって自分自身に移されるような原点を通る直線を求めよ。

3\. $g \circ f$ によって，円 $x^2 + y^2 = 1$ が移される曲線の方程式を求めよ。

3\. が文系 第1問 3\. と共通。1\. と 2\. は文学部のみの設問。[文系 第1問](../../Humanities/Problem01/README.md)・[共通の Lean ファイル](../../Common/EllipseByLinearMap/Solution.lean)

## 答え

1\. $f$：$\begin{pmatrix} 2 & 1 \\ 1 & 2 \end{pmatrix}$，$g$：$\dfrac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 1 & 1 \end{pmatrix}$，$g \circ f$：$\dfrac{1}{\sqrt{2}}\begin{pmatrix} 1 & -1 \\ 3 & 3 \end{pmatrix}$

2\. $y = x$，$y = -x$

3\. $x^2 + \dfrac{y^2}{9} = 1$
