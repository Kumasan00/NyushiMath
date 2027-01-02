# 九州大学 2011年度入試 後期 理系 第2問

以下の問いに答えよ。

(1) 原点のまわりの角 $\theta$ の回転移動を表す行列を $R_\theta$ とする。回転 $R_\theta$ によって点 $(2, 1)$ に移されるもとの点 $(a, b)$ を求めよ。

(2) 原点を通り，傾き $\tan\theta$ $\left(0 < \theta < \dfrac{\pi}{2}\right)$ の直線を $\ell$ とする。また，点 $\mathrm{P}(x, y)$ を直線 $\ell$ に関して対称移動した点を $\mathrm{P}'(x', y')$ とする。このとき，$x'$ と $y'$ を $x$，$y$ および $\theta$ を用いて表し，この移動を表す行列 $A_\theta$ を求めよ。

(3) $x$ 軸に関する対称移動を表す行列を $B$ とする。このとき，$R_\theta B R_\theta^{-1} = A_\theta$ となることを示せ。

(4) $0 < \alpha < \dfrac{\pi}{2}$，$0 < \beta < \dfrac{\pi}{2}$，$0 < \gamma < \dfrac{\pi}{2}$ とする。$2$ つの行列の積 $A_\alpha A_\beta$ はある角の回転移動を表すことを示せ。また $3$ つの行列の積 $A_\alpha A_\beta A_\gamma$ によって表される移動は決して回転移動を表さないことを示せ。

## 答え

(1) $(a, b) = (2\cos\theta + \sin\theta, \cos\theta - 2\sin\theta)$

(2) $x' = x\cos 2\theta + y\sin 2\theta$，$y' = x\sin 2\theta - y\cos 2\theta$，$A_\theta = \begin{pmatrix} \cos 2\theta & \sin 2\theta \\ \sin 2\theta & -\cos 2\theta \end{pmatrix}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
