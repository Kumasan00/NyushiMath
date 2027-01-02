# 九州大学 1988年度入試 A日程 文系 第4問

$X$ と $Y$ はたがいに独立な確率変数である。$X$ は $1$ と $5$ の値，$Y$ は $1$ と $3$ の値をとる。$X = 1$ である確率を $p$ $(0 \leqq p \leqq 1)$，$Y = 1$ である確率を $q$ $(0 \leqq q \leqq 1)$ とし，$Z = X - Y$ とする。

(1) $Z$ の確率分布を求めよ。

(2) $Z \geqq 0$ となる確率を $P(Z \geqq 0)$ とする。$P(Z \geqq 0)$ を $p$，$q$ で表せ。

(3) $Z$ の期待値（平均）を $E(Z)$ とする。$E(Z)$ を $p$，$q$ で表せ。

(4) $\begin{cases} P(Z \geqq 0) \geqq \dfrac{1}{2} \\ E(Z) \leqq 0 \end{cases}$ を満たす点 $(p, q)$ の集合を図示せよ。

## 答え

(1) $P(Z = -2) = p(1 - q)$，$P(Z = 0) = pq$，$P(Z = 2) = (1 - p)(1 - q)$，$P(Z = 4) = (1 - p)q$

(2) $P(Z \geqq 0) = 1 - p + pq$

(3) $E(Z) = 2 - 4p + 2q$

(4) $\dfrac{1}{2} \leqq p \leqq 1$，$1 - \dfrac{1}{2p} \leqq q \leqq 2p - 1$ の表す領域（境界を含む）。点 $\left(\dfrac{1}{2}, 0\right)$ と点 $(1, 1)$ を結ぶ線分 $q = 2p - 1$，点 $\left(\dfrac{1}{2}, 0\right)$ と点 $\left(1, \dfrac{1}{2}\right)$ を結ぶ曲線 $q = 1 - \dfrac{1}{2p}$（上に凸で増加し，点 $\left(\dfrac{1}{2}, 0\right)$ で直線 $q = 2p - 1$ に接する），直線 $p = 1$ で囲まれる。

![(4) の領域](answer-4.svg)
