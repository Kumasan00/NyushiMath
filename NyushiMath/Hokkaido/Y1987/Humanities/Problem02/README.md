# 北海道大学 1987年度入試 文系 第2問

平面上に $2$ 直線

$$
  \ell_1 : y\cos\alpha - x\sin\alpha = 0, \quad \ell_2 : y\cos\beta - x\sin\beta = 0
$$

が与えられている。直線 $\ell_1$，$\ell_2$ に関する対称移動を表す行列をそれぞれ $A$，$B$ とする。

(1) 行列 $A$ を求めよ。

(2) $\alpha - \beta = \theta$ とおくとき，積 $AB$ を $\theta$ を用いて表せ。

全体が理I系・理II・III系 第2問 (1)(2) と共通（理系の (3) は理系のみの設問）。[理I系・理II・III系 第2問](../../Common/ReflectionProduct/README.md)・[共通の Lean ファイル](../../Common/ReflectionProduct/Solution.lean)

## 答え

(1) $A = \begin{pmatrix} \cos 2\alpha & \sin 2\alpha \\ \sin 2\alpha & -\cos 2\alpha \end{pmatrix}$

(2) $AB = \begin{pmatrix} \cos 2\theta & -\sin 2\theta \\ \sin 2\theta & \cos 2\theta \end{pmatrix}$
