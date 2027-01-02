# 東北大学 2010年度入試 理系 第6問

$xy$ 平面において，原点を中心とし $\mathrm{P}(1, 0)$ を頂点の $1$ つとする正 $6$ 角形を $X$ とする。$A$ を $2$ 次の正方行列とし，$X$ の各頂点 $(x, y)$ に対して，行列 $A$ の表す移動

$$
  \begin{pmatrix}
    x' \\
    y'
  \end{pmatrix}
  = A
  \begin{pmatrix}
    x \\
    y
  \end{pmatrix}
$$

で得られる点 $(x', y')$ は $X$ の辺上の点（頂点を含む）であるとする。以下の問いに答えよ。

(1) 点 $\mathrm{P}$ が行列 $A$ の表す移動で $\mathrm{P}$ 自身に移るとき，$X$ の各頂点は $X$ のいずれかの頂点に移ることを示せ。また，そのときの行列 $A$ を求めよ。

(2) 点 $\mathrm{P}$ が行列 $A$ の表す移動で $X$ のある頂点に移るとき，$X$ の各頂点は $X$ のいずれかの頂点に移ることを示せ。また，そのときの行列 $A$ を求めよ。

## 答え

(1) $A = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix}$，$\begin{pmatrix} 1 & 0 \\ 0 & -1 \end{pmatrix}$（$X$ の各頂点が $X$ の頂点に移ることの証明は [Solution.lean](Solution.lean) の `part1`）

(2) $A = \begin{pmatrix} \cos\theta & -\sin\theta \\ \sin\theta & \cos\theta \end{pmatrix}$，$\begin{pmatrix} \cos\theta & \sin\theta \\ \sin\theta & -\cos\theta \end{pmatrix}$ $\left(\theta = 0, \dfrac{\pi}{3}, \dfrac{2\pi}{3}, \pi, \dfrac{4\pi}{3}, \dfrac{5\pi}{3}\right)$ の $12$ 個（$X$ の各頂点が $X$ の頂点に移ることの証明は [Solution.lean](Solution.lean) の `part2`）
