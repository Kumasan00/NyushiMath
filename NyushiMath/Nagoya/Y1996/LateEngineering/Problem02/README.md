# 名古屋大学 1996年度入試 後期 工学部 第2問

座標平面上の変換 $f : \mathrm{P}(x, y) \to \mathrm{P}'(x', y')$ を

$$
  \begin{pmatrix} x' \\ y' \end{pmatrix} = \frac{1}{2}A\begin{pmatrix} x \\ y \end{pmatrix} + \begin{pmatrix} 1 \\ 0 \end{pmatrix}, \quad A = \begin{pmatrix} \cos\alpha & -\sin\alpha \\ \sin\alpha & \cos\alpha \end{pmatrix}
$$

で定める。ここで，$0 \leqq \alpha < 2\pi$ とする。初期点 $\mathrm{P}_0$ を原点 $\mathrm{O}$ にとり，漸化式

$$
  \mathrm{P}_{n+1} = f(\mathrm{P}_n) \quad (n \geqq 0)
$$

により，点列 $\mathrm{P}_1(x_1, y_1)$，$\mathrm{P}_2(x_2, y_2)$，$\ldots$，$\mathrm{P}_n(x_n, y_n)$，$\ldots$ をつくる。次の問いに答えよ。

(1) 変換 $f$ について，$f(\mathrm{U}) = \mathrm{U}$ となる点 $\mathrm{U}(a, b)$ を求めよ。この点を変換 $f$ の不動点という。

(2) この不動点 $\mathrm{U}$ について，

$$
  |\overrightarrow{\mathrm{UP}_{n+1}}| = \frac{1}{2}|\overrightarrow{\mathrm{UP}_n}|, \quad \angle\mathrm{P}_n\mathrm{UP}_{n+1} = \alpha \quad (n \geqq 0)
$$

を示せ。

(3) $\alpha$ を変化させたとき，不動点 $\mathrm{U}$ は円の周上を動くことを示せ。また，その円の中心と半径を求めよ。

(4) 三角形 $\mathrm{P}_n\mathrm{UP}_{n+1}$（$n \geqq 0$）の面積を $S_n$，その総和を $S = \displaystyle\sum_{n=0}^{\infty} S_n$ とする。$\alpha$ を変化させたときの $S$ の最大値を求めよ。

## 答え

(1) $\mathrm{U}\left(\dfrac{4 - 2\cos\alpha}{5 - 4\cos\alpha}, \dfrac{2\sin\alpha}{5 - 4\cos\alpha}\right)$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 円の周上を動くことは証明問題（[Solution.lean](Solution.lean) の `part3`）。中心 $\left(\dfrac{4}{3}, 0\right)$，半径 $\dfrac{2}{3}$

(4) $\dfrac{4}{9}$
