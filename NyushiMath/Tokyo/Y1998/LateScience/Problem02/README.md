# 東京大学 1998年度入試 後期 理科 第2問

パラメータ $r$，$\theta$ $\left(r > 0, \ 0 \leqq \theta \leqq \dfrac{\pi}{4}\right)$ に対して $x$ の関数

$$
  f(x) = r\sin(x + \theta)
$$

を考える。

(1) $r$，$\theta$ が等式

$$
  \int_0^{2\pi} (\sin x - f(x))^2 \, dx = \int_0^{2\pi} \sin^2 x \, dx \quad \ldots\ldots (\mathrm{E})
$$

をみたしているとき，$r$ を $\theta$ の関数として表せ。

(2) 式 $(\mathrm{E})$ をみたしながら，$r$，$\theta$ を動かしたとき，$0 \leqq x \leqq \pi$ における $y = f(x)$ のグラフは $xy$ 平面上を動く。これらのグラフが動く範囲 $D$ を求め，図示せよ。

(3) 図形 $D$ の面積を求めよ。

## 答え

(1) $r = 2\cos\theta$

(2) $D$ は，次の $2$ つの曲線にはさまれた $0 \leqq x \leqq \pi$ の部分で，境界をすべて含む。

- 上側の境界：$0 \leqq x \leqq \dfrac{\pi}{2}$ では $y = \sin x + 1$，$\dfrac{\pi}{2} \leqq x \leqq \pi$ では $y = 2\sin x$
- 下側の境界：$0 \leqq x \leqq \dfrac{\pi}{4}$ では $y = 2\sin x$，$\dfrac{\pi}{4} \leqq x \leqq \pi$ では $y = \sin x + \cos x$

左端は $y$ 軸上の線分 $0 \leqq y \leqq 1$，右端は直線 $x = \pi$ 上の線分 $-1 \leqq y \leqq 0$ である。上側の境界は点 $\left(\dfrac{\pi}{2}, 2\right)$ で最も高くなる。下側の境界は点 $\left(\dfrac{\pi}{4}, \sqrt{2}\right)$ で最も高くなり，点 $\left(\dfrac{3}{4}\pi, 0\right)$ で $x$ 軸と交わって点 $(\pi, -1)$ に至る。

![D の図](answer-2.svg)

(3) $\dfrac{\pi}{2} + \sqrt{2}$
