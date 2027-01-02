# 東北大学 1987年度入試 理系 第1問

行列 $\begin{pmatrix} a & b \\ 0 & c \end{pmatrix}$ $(a^2 + b^2 = c^2, \ b \neq 0)$ に対し，実数 $x$，$y$，$\theta$ $\left(-\dfrac{\pi}{2} < \theta < \dfrac{\pi}{2}\right)$ が存在して

$$
  \begin{pmatrix} a & b \\ 0 & c \end{pmatrix} = \begin{pmatrix} x & y \\ y & x \end{pmatrix} \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}
$$

と表せることを示せ。さらに，このときの $x$，$y$ を $a$，$b$，$c$ で表せ。

## 答え

表せることは証明問題（[Solution.lean](Solution.lean) の `main`）。$x = \dfrac{c}{|c|}\sqrt{\dfrac{c(c + a)}{2}}$，$y = \dfrac{b}{|b|}\sqrt{\dfrac{c(c - a)}{2}}$。
