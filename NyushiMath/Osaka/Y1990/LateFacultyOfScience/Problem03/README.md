# 大阪大学 1990年度入試 後期 理学部 第3問

図のように原点 $\mathrm{O}$ を通り $x$ 軸となす角が $\dfrac{\pi}{6}$ となる直線 $\ell$ を考える。今 $x$ 軸の正の部分に定点 $\mathrm{Q}$ をとる。光が角 $\theta$ で $\mathrm{P}_1 = \mathrm{Q}$ に入り，角 $\theta$ で出てゆく。この光が直線 $\ell$ 上の点 $\mathrm{P}_2$ で同様に反射し，続いて $x$ 軸上の点 $\mathrm{P}_3$ で反射するものとする。このように $x$ 軸および直線 $\ell$ で交互に反射をくり返す点を $\mathrm{P}_1, \mathrm{P}_2, \mathrm{P}_3, \ldots$ とする。

![x 軸と直線 ℓ の間で反射をくり返す光](figure.svg)

（図：直線 $\ell$ は原点 $\mathrm{O}$ を通り，第 $1$ 象限で $x$ 軸の正の向きと角 $\dfrac{\pi}{6}$ をなす。光は $x$ 軸と $\ell$ の間を右上から進んできて，$x$ 軸の正の向きと角 $\theta_1 = \theta$ をなして $\mathrm{P}_1 = \mathrm{Q}$ に入り，$x$ 軸の負の向き（$\mathrm{O}$ の側）と角 $\theta_1$ をなして出てゆく。次に $\ell$ 上の点 $\mathrm{P}_2$ に，$\ell$ の $\mathrm{O}$ と反対の側と角 $\theta_2$ をなして入り，$\mathrm{O}$ の側と角 $\theta_2$ をなして出て，$x$ 軸上の点 $\mathrm{P}_3$ で反射する。）

(1) このような反射は有限回しかおこらないことを示せ。

(2) これらの点 $\mathrm{P}_1, \mathrm{P}_2, \mathrm{P}_3, \ldots$ のうち原点 $\mathrm{O}$ に最も近い点を $\mathrm{P}_n$ とする。ただし，$\mathrm{O}$ に最も近い点が $2$ 点以上ある場合は番号 $n$ の最も大きい点 $\mathrm{P}_n$ をとる。$0 < \theta \leqq \dfrac{\pi}{2}$ なる $\theta$ に対して，上の点 $\mathrm{P}_n$ の $n$ を求め，さらに $\theta$ と $n$ の関係をグラフにかけ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $0 < \theta \leqq \dfrac{\pi}{12}$ のとき $n = 4$，$\dfrac{\pi}{12} < \theta \leqq \dfrac{\pi}{4}$ のとき $n = 3$，$\dfrac{\pi}{4} < \theta \leqq \dfrac{5\pi}{12}$ のとき $n = 2$，$\dfrac{5\pi}{12} < \theta \leqq \dfrac{\pi}{2}$ のとき $n = 1$

グラフは，横軸を $\theta$，縦軸を $n$ として，この $4$ つの範囲の上にある高さ $4$，$3$，$2$，$1$ の横線分からなる階段状のグラフで，各線分は左端を含まず，右端を含む。

![θ と n の関係のグラフ](answer-2.svg)
