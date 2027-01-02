# 九州大学 1985年度入試 理系 第4問

行列 $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ によって定義される $1$ 次変換を $f$ とする。ある点 $\mathrm{P}_0 = (x_0, y_0)$ をとり，$\mathrm{P}_{n+1} = f(\mathrm{P}_n)$ $(n = 0, 1, 2, \ldots)$ によって順次 $\{\mathrm{P}_n\}$ を定義する。そのとき，点列 $\{\mathrm{P}_n\}$ はある直線 $m$ 上に $\mathrm{P}_0$ より順次一定間隔 $\ell$ $(> 0)$ で並んだという。次の(1)，(2)に答えよ。ただし，$\alpha$ は直線 $m$ と $x$ 軸の正の方向とのなす角とする。

(1) $\begin{pmatrix} a & b \\ c & d \end{pmatrix}$ を $x_0$，$y_0$，$\ell$ および $\alpha$ を用いて表せ。

(2) $\mathrm{P}_0$ 以外の点 $\mathrm{Q}_0 = (u_0, v_0)$ に対して，$\mathrm{Q}_{n+1} = f(\mathrm{Q}_n)$ $(n = 0, 1, 2, \ldots)$ によって定義される点列 $\{\mathrm{Q}_n\}$ はどのように並んでいるか。

## 答え

(1) $\mathrm{P}_0$ から $\mathrm{P}_1$ に向かう向きを $(\cos\alpha, \sin\alpha)$ とすると，$x_0\sin\alpha - y_0\cos\alpha \neq 0$ で，

$$
  \begin{pmatrix} a & b \\ c & d \end{pmatrix} = \begin{pmatrix} 1 & 0 \\ 0 & 1 \end{pmatrix} + \frac{\ell}{x_0\sin\alpha - y_0\cos\alpha}\begin{pmatrix} \sin\alpha\cos\alpha & -\cos^2\alpha \\ \sin^2\alpha & -\sin\alpha\cos\alpha \end{pmatrix}
$$

（逆の向きのときは $\ell$ を $-\ell$ に替える）

(2) $\mathrm{Q}_0$ が原点を通り $m$ に平行な直線の上にあるとき（$u_0\sin\alpha - v_0\cos\alpha = 0$ のとき），すべての $n$ について $\mathrm{Q}_n = \mathrm{Q}_0$ である。それ以外のとき，$\mathrm{Q}_0$ を通り $m$ に平行な直線の上に，$\mathrm{Q}_0$ より順次一定間隔 $\ell\left|\dfrac{u_0\sin\alpha - v_0\cos\alpha}{x_0\sin\alpha - y_0\cos\alpha}\right|$ で並ぶ。並ぶ向きは，$\mathrm{Q}_0$ が原点を通り $m$ に平行な直線に関して $\mathrm{P}_0$ と同じ側にあれば $\{\mathrm{P}_n\}$ と同じ，反対側にあれば逆である。
