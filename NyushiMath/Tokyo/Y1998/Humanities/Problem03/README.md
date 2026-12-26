# 東京大学 1998年度入試 文科 第3問

(1) $x$ は $0^\circ \leqq x \leqq 90^\circ$ をみたす角とする。

$$
  \begin{cases}
    \sin y = |\sin 4x| \\
    \cos y = |\cos 4x| \\
    0^\circ \leqq y \leqq 90^\circ
  \end{cases}
$$

となる $y$ を $x$ で表し，そのグラフを $xy$ 平面上に図示せよ。

(2) $\alpha$ は $0^\circ \leqq \alpha \leqq 90^\circ$ をみたす角とする。$0^\circ \leqq \theta_n \leqq 90^\circ$ をみたす角 $\theta_n$，$n = 1, 2, \ldots$ を

$$
  \begin{cases}
    \theta_1 = \alpha \\
    \sin\theta_{n+1} = |\sin 4\theta_n| \\
    \cos\theta_{n+1} = |\cos 4\theta_n|
  \end{cases}
$$

で定める。$k$ を $2$ 以上の整数として，$\theta_k = 0^\circ$ となる $\alpha$ の個数を $k$ で表せ。

## 答え

(1) $y$ は次のとおり。

$$
  y = \begin{cases}
    4x & (0^\circ \leqq x \leqq 22.5^\circ) \\
    180^\circ - 4x & (22.5^\circ \leqq x \leqq 45^\circ) \\
    4x - 180^\circ & (45^\circ \leqq x \leqq 67.5^\circ) \\
    360^\circ - 4x & (67.5^\circ \leqq x \leqq 90^\circ)
  \end{cases}
$$

グラフは，点 $(0^\circ, 0^\circ)$，$(22.5^\circ, 90^\circ)$，$(45^\circ, 0^\circ)$，$(67.5^\circ, 90^\circ)$，$(90^\circ, 0^\circ)$ をこの順に線分で結んだ折れ線で，両端の点を含む。

![y のグラフ](answer-1.svg)

(2) $2^{2k-3} + 1$ 個
