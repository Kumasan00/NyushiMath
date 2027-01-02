# 大阪大学 1985年度入試 理系 第2問

座標平面上で，点 $\mathrm{P}(x, y)$ を点 $\mathrm{P}'(x', y')$ へうつす $1$ 次変換 $f$ が

$$
  \begin{pmatrix} x' \\ y' \end{pmatrix} = \begin{pmatrix} 3 & -2 \\ -3 & 4 \end{pmatrix} \begin{pmatrix} x \\ y \end{pmatrix}
$$

で与えられている。点 $\mathrm{P}_1(x_1, y_1)$ が $x_1 \neq y_1$ を満たすとし，$\mathrm{P}_{n+1} = f(\mathrm{P}_n)$ $(n = 1, 2, \ldots)$ によって $\mathrm{P}_2$，$\mathrm{P}_3$，$\ldots$ を定め，$\mathrm{P}_n$ の座標を $(x_n, y_n)$ とする。

(1) ベクトル $\overrightarrow{\mathrm{P}_1\mathrm{P}_2}$ は，点 $\mathrm{P}_1$ の位置に無関係な，原点を通る定直線に平行であることを示せ。

(2) ベクトル $\overrightarrow{\mathrm{P}_1\mathrm{P}_n}$ を $\overrightarrow{\mathrm{P}_1\mathrm{P}_2}$ によって表せ。

(3) どの $y_n$ も $0$ とならないとき，数列 $\left\{\dfrac{x_n}{y_n}\right\}$ は収束することを示し，その極限値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）。定直線は $y = -\dfrac{3}{2}x$

(2) $\overrightarrow{\mathrm{P}_1\mathrm{P}_n} = \dfrac{6^{n-1} - 1}{5}\, \overrightarrow{\mathrm{P}_1\mathrm{P}_2}$

(3) 収束することは証明問題（[Solution.lean](Solution.lean) の `part3`）。極限値は $-\dfrac{2}{3}$
