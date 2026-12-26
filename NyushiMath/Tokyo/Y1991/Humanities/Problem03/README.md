# 東京大学 1991年度入試 文科 第3問

二辺の長さが $1$ と $a$ の長方形の頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ および対角線の共有点 $\mathrm{E}$ を中心として，半径 $r$ の円を $5$ つえがく。どの $2$ つの円の内部も共通部分をもたないようにして半径 $r$ を最大にするとき，$5$ つの円が長方形から切りとる面積を $S(a)$ とする。

$a$ の関数 $\dfrac{S(a)}{a}$ のグラフの概形をえがけ。

## 答え

$$
  \frac{S(a)}{a} = \begin{cases}
    \dfrac{\pi a}{2} & \left(0 < a \leqq \dfrac{1}{\sqrt{3}}\right) \\[1ex]
    \dfrac{\pi}{8}\left(a + \dfrac{1}{a}\right) & \left(\dfrac{1}{\sqrt{3}} \leqq a \leqq \sqrt{3}\right) \\[1ex]
    \dfrac{\pi}{2a} & \left(\sqrt{3} \leqq a\right)
  \end{cases}
$$

グラフは連続な曲線で，次のようになる。

- $0 < a \leqq \dfrac{1}{\sqrt{3}}$ では，原点と点 $\left(\dfrac{1}{\sqrt{3}}, \dfrac{\pi}{2\sqrt{3}}\right)$ を結ぶ線分（原点は含まない）。
- $\dfrac{1}{\sqrt{3}} \leqq a \leqq \sqrt{3}$ では下に凸で，$a \leqq 1$ で減少し，$a \geqq 1$ で増加する。$a = 1$ で極小値 $\dfrac{\pi}{4}$ をとる。
- $a \geqq \sqrt{3}$ では，点 $\left(\sqrt{3}, \dfrac{\pi}{2\sqrt{3}}\right)$ から減少する双曲線の一部（下に凸）で，$a$ 軸が漸近線である。
- $a = \dfrac{1}{\sqrt{3}}$ と $a = \sqrt{3}$ で極大かつ最大となり，最大値は $\dfrac{\pi}{2\sqrt{3}}$ である。この $2$ 点でグラフは折れ曲がる（微分可能でない）。

![S(a)/a のグラフ](answer.svg)
