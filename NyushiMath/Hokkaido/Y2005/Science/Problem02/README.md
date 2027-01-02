# 北海道大学 2005年度入試 理系 第2問

$x$，$y$ は $-\dfrac{\pi}{2} \leqq x \leqq \dfrac{\pi}{2}$，$-\dfrac{\pi}{2} \leqq y \leqq \dfrac{\pi}{2}$ を満たすとする。数列 $\{a_n\}$ および $\{b_n\}$ を次で定める。

$$
  \begin{pmatrix} a_1 \\ b_1 \end{pmatrix} = \begin{pmatrix} 1 \\ 0 \end{pmatrix}
$$

$$
  \begin{pmatrix} a_{n+1} \\ b_{n+1} \end{pmatrix} = \begin{pmatrix} \cos x + \cos y & \sin x - \sin y \\ -\sin x + \sin y & \cos x + \cos y \end{pmatrix} \begin{pmatrix} a_n \\ b_n \end{pmatrix} \quad (n = 1, 2, \ldots)
$$

(1) $c_n = a_n^2 + b_n^2 \ (n = 1, 2, \ldots)$ を求めよ。

(2) (1) の $c_n$ に対して，$\displaystyle\lim_{n \to \infty} c_n = 0$ となるような $(x, y)$ の範囲を図示せよ。

## 答え

(1) $c_1 = 1$，$c_n = \{2 + 2\cos(x + y)\}^{n-1} \quad (n = 2, 3, \ldots)$

(2) 正方形 $-\dfrac{\pi}{2} \leqq x \leqq \dfrac{\pi}{2}$，$-\dfrac{\pi}{2} \leqq y \leqq \dfrac{\pi}{2}$ のうち，$x + y > \dfrac{2\pi}{3}$ または $x + y < -\dfrac{2\pi}{3}$ を満たす部分。次の $2$ つの直角二等辺三角形の内部と周からなる。ただし，境界のうち，直線 $x + y = \pm\dfrac{2\pi}{3}$ 上の点（斜辺とその両端）は含まず，それ以外の点は含む。

- $3$ 点 $\left(\dfrac{\pi}{2}, \dfrac{\pi}{2}\right)$，$\left(\dfrac{\pi}{2}, \dfrac{\pi}{6}\right)$，$\left(\dfrac{\pi}{6}, \dfrac{\pi}{2}\right)$ を頂点とする三角形
- $3$ 点 $\left(-\dfrac{\pi}{2}, -\dfrac{\pi}{2}\right)$，$\left(-\dfrac{\pi}{2}, -\dfrac{\pi}{6}\right)$，$\left(-\dfrac{\pi}{6}, -\dfrac{\pi}{2}\right)$ を頂点とする三角形

![点 (x, y) の範囲の図](answer-2.svg)
