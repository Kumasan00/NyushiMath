# 大阪大学 2012年度入試 後期 理系 第3問

$2$ つの関数を

$$
  f(t) = \frac{1}{2}\left(t + \frac{1}{t}\right), \quad g(t) = t^2 - 2\log t
$$

で定める。実数 $t$ が $t > 0$ の範囲を動くとき，点 $(f(t), g(t))$ が $xy$ 平面上を描く曲線を $C$ とする。

(1) $t > 1$ のとき $g(t) > g\left(\dfrac{1}{t}\right)$ であることを示せ。

(2) $s$ を $1$ 以上の実数とする。直線 $x = \dfrac{1}{2}\left(s + \dfrac{1}{s}\right)$ と曲線 $C$ の共有点の個数を求めよ。

(3) $a$ を $1$ より大きい実数とする。直線 $x = \dfrac{1}{2}\left(a + \dfrac{1}{a}\right)$ と曲線 $C$ で囲まれる部分の面積を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $s = 1$ のとき $1$ 個，$s > 1$ のとき $2$ 個

(3) $\dfrac{1}{6}\left(a^3 - \dfrac{1}{a^3}\right) + \dfrac{3}{2}\left(a - \dfrac{1}{a}\right) - 2\left(a + \dfrac{1}{a}\right)\log a$
