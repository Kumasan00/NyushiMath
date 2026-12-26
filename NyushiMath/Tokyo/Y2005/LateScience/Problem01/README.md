# 東京大学 2005年度入試 後期 理科 第1問

$xy$ 平面の原点を $\mathrm{O}$ として，$2$ 点 $\mathrm{P}(\cos\theta, \sin\theta)$，$\mathrm{Q}(1, 0)$ をとる。ただし，$0 < \theta < \pi$ とする。点 $\mathrm{A}$ は線分 $\mathrm{PQ}$ 上を，また点 $\mathrm{B}$ は線分 $\mathrm{OQ}$ 上を動き，線分 $\mathrm{AB}$ は $\triangle\mathrm{OPQ}$ の面積を二等分しているとする。このような線分 $\mathrm{AB}$ で最も短いものの長さを $l$ とおき，これを $\theta$ の関数と考えて

$$
  l^2 = f(\theta)
$$

と表す。

(1) 線分 $\mathrm{AQ}$ の長さを $a$，$\mathrm{BQ}$ の長さを $b$ とすると，

$$
  ab = \sin\frac{\theta}{2}
$$

が成立することを示せ。

(2) $\mathrm{PQ} \geqq \dfrac{1}{2}$，$\mathrm{PQ} < \dfrac{1}{2}$ それぞれの場合について，$f(\theta)$ を $\theta$ を用いて表せ。

(3) 関数 $f(\theta)$ は $0 < \theta < \pi$ で微分可能であることを示し，そのグラフの概形を描け。また，$f(\theta)$ の最大値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\mathrm{PQ} \geqq \dfrac{1}{2}$ のとき $f(\theta) = 2\sin\dfrac{\theta}{2} - 2\sin^2\dfrac{\theta}{2}$，$\mathrm{PQ} < \dfrac{1}{2}$ のとき $f(\theta) = \dfrac{1}{4} + 2\sin^2\dfrac{\theta}{2}$

(3) 微分可能であることは証明問題（[Solution.lean](Solution.lean) の `part3`）。$f(\theta)$ の最大値は $\dfrac{1}{2}$（$\theta = \dfrac{\pi}{3}$ のとき）。

グラフの概形は次のようになる。ただし，$\theta_0$ は $\sin\dfrac{\theta_0}{2} = \dfrac{1}{4}$，$0 < \theta_0 < \pi$ をみたす角，$\theta_1$ は $\sin\dfrac{\theta_1}{2} = \dfrac{1 + \sqrt{33}}{8}$，$0 < \theta_1 < \pi$ をみたす角で，$\theta_0 < \dfrac{\pi}{3} < \theta_1$ である。

- $0 < \theta \leqq \dfrac{\pi}{3}$ で増加，$\dfrac{\pi}{3} \leqq \theta < \pi$ で減少し，$\theta = \dfrac{\pi}{3}$ で極大値（最大値）$\dfrac{1}{2}$ をとる。
- $0 < \theta < \theta_0$ では曲線 $y = \dfrac{5}{4} - \cos\theta$，$\theta_0 \leqq \theta < \pi$ では曲線 $y = 2\sin\dfrac{\theta}{2} - 1 + \cos\theta$ で，$2$ つの曲線は点 $\left(\theta_0, \dfrac{3}{8}\right)$ で接線を共有してなめらかにつながる。
- $0 < \theta < \theta_0$ で下に凸，$\theta_0 < \theta < \theta_1$ で上に凸，$\theta_1 < \theta < \pi$ で下に凸である。
- $\theta \to +0$ のとき $f(\theta) \to \dfrac{1}{4}$，$\theta \to \pi - 0$ のとき $f(\theta) \to 0$ で，どちらの端でも接線の傾きは $0$ に近づく。端点 $\left(0, \dfrac{1}{4}\right)$，$(\pi, 0)$ は含まない。

![y = f(θ) のグラフ](answer-3.svg)
