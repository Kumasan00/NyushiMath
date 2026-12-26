# 東京大学 1994年度入試 文科 第1問

$xy$ 平面上で，次の条件をみたす点 $(x, y)$ の範囲を $D$ とする。

$$
  \log_2 x \leqq 2 + \log_2 y \leqq \log_2 x + \log_2 (4 - 2x)
$$

(1) $D$ を $xy$ 平面上に図示せよ。

(2) $s < 1$ のとき，$y - sx$ の $D$ 上での最大値 $f(s)$ を求め，関数 $t = f(s)$ のグラフを $st$ 平面上に図示せよ。

## 答え

(1) $0 < x \leqq \dfrac{3}{2}$，$\dfrac{x}{4} \leqq y \leqq x - \dfrac{x^2}{2}$ の表す範囲。すなわち，直線 $y = \dfrac{x}{4}$ と放物線 $y = x - \dfrac{x^2}{2}$ で囲まれた部分で，境界は原点を除いて含む。直線と放物線は原点と点 $\left(\dfrac{3}{2}, \dfrac{3}{8}\right)$ で交わり，放物線の頂点は $\left(1, \dfrac{1}{2}\right)$ である。

![D の図](answer-1.svg)

(2) $s \leqq -\dfrac{1}{2}$ のとき $f(s) = \dfrac{3}{8} - \dfrac{3}{2}s$，$-\dfrac{1}{2} \leqq s < 1$ のとき $f(s) = \dfrac{(1 - s)^2}{2}$

グラフは，$s \leqq -\dfrac{1}{2}$ では点 $\left(-\dfrac{1}{2}, \dfrac{9}{8}\right)$ を端点とする傾き $-\dfrac{3}{2}$ の半直線，$-\dfrac{1}{2} \leqq s < 1$ では放物線 $t = \dfrac{(s - 1)^2}{2}$ の一部で，点 $\left(-\dfrac{1}{2}, \dfrac{9}{8}\right)$ でなめらかにつながり，減少する。$t$ 軸と点 $\left(0, \dfrac{1}{2}\right)$ で交わり，$s \to 1$ のとき点 $(1, 0)$ に近づくが，この点は含まない。

![t = f(s) のグラフ](answer-2.svg)
