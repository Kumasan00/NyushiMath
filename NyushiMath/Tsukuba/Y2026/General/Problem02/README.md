# 筑波大学 2026年度入試 文理共通 第2問

$a$，$b$，$c$，$d$ を実数とし，数列 $\{x_n\}$，$\{y_n\}$ を以下で定める。

$$
  x_1 = 0, \quad y_1 = 1,
$$

$$
  x_{n+1} = ax_n + by_n, \quad y_{n+1} = cx_n + dy_n \quad (n = 1, 2, 3, \ldots)
$$

また，$\theta$ を実数とする。

$$
  x_2 = -2\sin\theta, \quad y_2 = 2\cos\theta,
$$

$$
  x_3 = -4\sin(2\theta), \quad y_3 = 4\cos(2\theta)
$$

が成り立つとき，以下の問いに答えよ。

(1) $\theta = \dfrac{\pi}{2}$ のとき，$a$，$b$，$c$，$d$ を求めよ。

以下では $0 < \theta < \pi$ とする。

(2) $a$，$b$，$c$，$d$ を $\theta$ を用いて表せ。

(3) 一般項 $x_n$，$y_n$ を推測し，その推測が正しいことを数学的帰納法を用いて示せ。

(4) $x_n = 256$，$y_n = 0$ を満たす自然数 $n$ と $\theta$（$0 < \theta < \pi$）の組をすべて求めよ。

## 答え

(1) $a = 0$，$b = -2$，$c = 2$，$d = 0$。

(2) $a = 2\cos\theta$，$b = -2\sin\theta$，$c = 2\sin\theta$，$d = 2\cos\theta$。

(3) $x_n = -2^{n-1}\sin((n-1)\theta)$，$y_n = 2^{n-1}\cos((n-1)\theta)$。推測の証明は [Solution.lean](Solution.lean) の `part3`。

(4) $(n,\theta) = \left(9,\dfrac{3\pi}{16}\right)$，$\left(9,\dfrac{7\pi}{16}\right)$，$\left(9,\dfrac{11\pi}{16}\right)$，$\left(9,\dfrac{15\pi}{16}\right)$。
