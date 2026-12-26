# 東京大学 2005年度入試 後期 理科 第3問

$a$ は実数で，$-\dfrac{1}{2} \leqq a < 2$ を満たすとする。$xy$ 平面の領域 $D$，$E$ を

$$
  D : 1 \leqq x^2 + y^2 \leqq 4, \quad E : a \leqq x \leqq a + 1
$$

で定める。領域 $D$ と $E$ の共通部分の面積を $a$ の関数と考えて $S(a)$ とおく。

(1) $S(a)$ を定積分で表せ。

(2) 導関数 $S'(a)$ を $a$ の関数として求めよ。

(3) $S(a)$ を最大にするような実数 $a$ を解にもつ $4$ 次方程式

$$
  3x^4 + px^3 + qx^2 + rx + s = 0 \quad (p, q, r, s \text{ は整数})
$$

を求めよ。

(4) (3) で求めた方程式で，$x = \sqrt{2}t$ とおき，さらに

$$
  z = t - \frac{1}{t}
$$

とすることにより，この方程式を $z$ についての $2$ 次方程式として表せ。

(5) $S(a)$ を最大にするような $a$ の値を求めよ。

## 答え

(1)

$$
  S(a) = \begin{cases}
    \displaystyle 2\int_a^{a+1} \sqrt{4 - x^2} \, dx - 2\int_a^{a+1} \sqrt{1 - x^2} \, dx & \left(-\dfrac{1}{2} \leqq a \leqq 0\right) \\
    \displaystyle 2\int_a^{a+1} \sqrt{4 - x^2} \, dx - 2\int_a^1 \sqrt{1 - x^2} \, dx & (0 \leqq a \leqq 1) \\
    \displaystyle 2\int_a^2 \sqrt{4 - x^2} \, dx & (1 \leqq a < 2)
  \end{cases}
$$

(2)

$$
  S'(a) = \begin{cases}
    2\left(\sqrt{3 - 2a - a^2} - \sqrt{4 - a^2} - \sqrt{-2a - a^2} + \sqrt{1 - a^2}\right) & \left(-\dfrac{1}{2} \leqq a \leqq 0\right) \\
    2\left(\sqrt{3 - 2a - a^2} - \sqrt{4 - a^2} + \sqrt{1 - a^2}\right) & (0 \leqq a \leqq 1) \\
    -2\sqrt{4 - a^2} & (1 \leqq a < 2)
  \end{cases}
$$

(3) $3x^4 + 4x^3 - 20x^2 - 8x + 12 = 0$

(4) $3z^2 + 2\sqrt{2}z - 4 = 0$

(5) $a = \dfrac{-1 - \sqrt{7} + \sqrt{26 + 2\sqrt{7}}}{3}$
