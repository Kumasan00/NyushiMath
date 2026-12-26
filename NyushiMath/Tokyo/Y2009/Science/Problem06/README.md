# 東京大学 2009年度入試 理科 第6問

平面上の $2$ 点 $\mathrm{P}$，$\mathrm{Q}$ の距離を $d(\mathrm{P}, \mathrm{Q})$ と表すことにする。平面上に点 $\mathrm{O}$ を中心とする一辺の長さが $1000$ の正三角形 $\triangle \mathrm{A}_1\mathrm{A}_2\mathrm{A}_3$ がある。$\triangle \mathrm{A}_1\mathrm{A}_2\mathrm{A}_3$ の内部に $3$ 点 $\mathrm{B}_1$，$\mathrm{B}_2$，$\mathrm{B}_3$ を，$d(\mathrm{A}_n, \mathrm{B}_n) = 1 \quad (n = 1, 2, 3)$ となるようにとる。また，

$$
  \begin{aligned}
    & \overrightarrow{a_1} = \overrightarrow{\mathrm{A}_1\mathrm{A}_2}, \quad \overrightarrow{a_2} = \overrightarrow{\mathrm{A}_2\mathrm{A}_3}, \quad \overrightarrow{a_3} = \overrightarrow{\mathrm{A}_3\mathrm{A}_1} \\
    & \overrightarrow{e_1} = \overrightarrow{\mathrm{A}_1\mathrm{B}_1}, \quad \overrightarrow{e_2} = \overrightarrow{\mathrm{A}_2\mathrm{B}_2}, \quad \overrightarrow{e_3} = \overrightarrow{\mathrm{A}_3\mathrm{B}_3}
  \end{aligned}
$$

とおく。$n = 1, 2, 3$ のそれぞれに対して，時刻 $0$ に $\mathrm{A}_n$ を出発し，$\overrightarrow{e_n}$ の向きに速さ $1$ で直進する点を考え，時刻 $t$ におけるその位置を $\mathrm{P}_n(t)$ と表すことにする。

(1) ある時刻 $t$ で $d(\mathrm{P}_1(t), \mathrm{P}_2(t)) \leqq 1$ が成立した。ベクトル $\overrightarrow{e_1} - \overrightarrow{e_2}$ と，ベクトル $\overrightarrow{a_1}$ とのなす角度を $\theta$ とおく。このとき $|\sin \theta| \leqq \dfrac{1}{1000}$ となることを示せ。

(2) 角度 $\theta_1$，$\theta_2$，$\theta_3$ を $\theta_1 = \angle \mathrm{B}_1\mathrm{A}_1\mathrm{A}_2$，$\theta_2 = \angle \mathrm{B}_2\mathrm{A}_2\mathrm{A}_3$，$\theta_3 = \angle \mathrm{B}_3\mathrm{A}_3\mathrm{A}_1$ によって定義する。$\alpha$ を $0 < \alpha < \dfrac{\pi}{2}$ かつ $\sin \alpha = \dfrac{1}{1000}$ をみたす実数とする。(1) と同じ仮定のもとで，$\theta_1 + \theta_2$ の値のとる範囲を $\alpha$ を用いて表せ。

(3) 時刻 $t_1$，$t_2$，$t_3$ のそれぞれにおいて，次が成立した。

$$
  d(\mathrm{P}_2(t_1), \mathrm{P}_3(t_1)) \leqq 1, \quad d(\mathrm{P}_3(t_2), \mathrm{P}_1(t_2)) \leqq 1, \quad d(\mathrm{P}_1(t_3), \mathrm{P}_2(t_3)) \leqq 1
$$

このとき，時刻 $T = \dfrac{1000}{\sqrt{3}}$ において同時に

$$
  d(\mathrm{P}_1(T), \mathrm{O}) \leqq 3, \quad d(\mathrm{P}_2(T), \mathrm{O}) \leqq 3, \quad d(\mathrm{P}_3(T), \mathrm{O}) \leqq 3
$$

が成立することを示せ。

![正三角形 A₁A₂A₃ と点 P₁(t)，P₂(t)，P₃(t) の図](figure.svg)

（図：正三角形 $\mathrm{A}_1\mathrm{A}_2\mathrm{A}_3$ の上の頂点が $\mathrm{A}_1$，左下が $\mathrm{A}_2$，右下が $\mathrm{A}_3$ で，その内部に中心 $\mathrm{O}$ と $3$ 点 $\mathrm{P}_1(t)$，$\mathrm{P}_2(t)$，$\mathrm{P}_3(t)$ がある。$n = 1, 2, 3$ のそれぞれに対して，$\mathrm{A}_n$ と $\mathrm{P}_n(t)$ が線分で結ばれている。線分 $\mathrm{A}_1\mathrm{P}_1(t)$ と辺 $\mathrm{A}_1\mathrm{A}_2$，線分 $\mathrm{A}_2\mathrm{P}_2(t)$ と辺 $\mathrm{A}_2\mathrm{A}_3$，線分 $\mathrm{A}_3\mathrm{P}_3(t)$ と辺 $\mathrm{A}_3\mathrm{A}_1$ のなす角がそれぞれ $\theta_1$，$\theta_2$，$\theta_3$ である。）

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{\pi}{3} - 2\alpha \leqq \theta_1 + \theta_2 \leqq \dfrac{\pi}{3} + 2\alpha$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
