# 東京科学大学 2026年度入試 理工学系 第4問

$i$ を虚数単位とする。実数 $\theta$ に対して複素数 $e(\theta)$ を

$$
  e(\theta) = \cos\theta + i\sin\theta
$$

で定める。正の整数 $n$ に対し，複素数平面上の点 $e\left(\dfrac{n-1}{3}\pi\right)$ と点 $e\left(\dfrac{n}{3}\pi\right)$ を通る直線を $\ell_n$ とする。複素数 $z$ に対し，直線 $\ell_n$ に関して点 $z$ と対称な位置にある点を表す複素数を $R_n(z)$ とする。

(1) 複素数 $z$ と共役な複素数を $\overline{z}$ とする。このとき，

$$
  R_n(z) = e(\theta_1)\overline{z} + \sqrt{3}\,e(\theta_2)
$$

をみたす実数 $\theta_1$，$\theta_2$ をそれぞれ $n$ を用いて表せ。

(2) 実数 $a$，$b$ に対して，

$$
  z_1 = a + bi, \quad z_{n+1} = R_n(z_n) \quad (n = 1, 2, 3, \ldots)
$$

で定められる複素数の列 $\{z_n\}$ の一般項を求めよ。

## 答え

(1) $\theta_1 = \dfrac{2n - 4}{3}\pi + 2k_1\pi$，$\theta_2 = \dfrac{2n - 1}{6}\pi + 2k_2\pi$（$k_1$，$k_2$ は整数）

(2) $n$ が奇数のとき $z_n = \left\{a + \left(b - \dfrac{\sqrt{3}}{2}(n - 1)\right)i\right\} e\left(\dfrac{n - 1}{3}\pi\right)$，$n$ が偶数のとき $z_n = \left\{a - \dfrac{3}{2} + \left(\dfrac{\sqrt{3}}{2}(n - 1) - b\right)i\right\} e\left(\dfrac{n + 2}{3}\pi\right)$
