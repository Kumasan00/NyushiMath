# 東京大学 2006年度入試 理科 第3問

$\mathrm{O}$ を原点とする座標平面上に，$y$ 軸上の点 $\mathrm{P}(0, p)$ と，直線 $m : y = (\tan\theta)x$ が与えられている。ここで，$p > 1$，$0 < \theta < \dfrac{\pi}{2}$ とする。

いま，傾きが $\alpha$ の直線 $\ell$ を対称軸とする対称移動を行うと，原点 $\mathrm{O}$ は直線 $y = 1$ 上の，第 $1$ 象限の点 $\mathrm{Q}$ に移り，$y$ 軸上の点 $\mathrm{P}$ は直線 $m$ 上の，第 $1$ 象限の点 $\mathrm{R}$ に移った。

(1) このとき，$\tan\theta$ を $\alpha$ と $p$ で表せ。

(2) 次の条件を満たす点 $\mathrm{P}$ が存在することを示し，そのときの $p$ の値を求めよ。

条件：どのような $\theta$ $\left(0 < \theta < \dfrac{\pi}{2}\right)$ に対しても，原点を通り直線 $\ell$ に垂直な直線は $y = \left(\tan\dfrac{\theta}{3}\right)x$ となる。

## 答え

(1) $\tan\theta = \dfrac{(p + 1)\alpha^2 - (p - 1)}{\alpha(2p - 1 - \alpha^2)}$

(2) 点 $\mathrm{P}$ が存在することは証明問題（[Solution.lean](Solution.lean) の `part2`）。$p = 2$
