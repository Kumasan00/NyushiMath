# 一橋大学 2025年度入試 文系 第5問

$5$ 点 $\mathrm{A}, \mathrm{B}, \mathrm{C}, \mathrm{D}, \mathrm{E}$ が下図のように線分でむすばれている。点 $\mathrm{P}_1, \mathrm{P}_2, \mathrm{P}_3, \ldots$ を次のように定めていく。$\mathrm{P}_1$ を $\mathrm{A}$ とする。正の整数 $n$ に対して，$\mathrm{P}_n$ を端点とする線分をひとつ無作為にえらび，その線分の $\mathrm{P}_n$ とは異なる端点を $\mathrm{P}_{n+1}$ とする。

![5 点 A，B，C，D，E をむすぶ線分の図](figure.svg)

（図：線分は $\mathrm{AB}$，$\mathrm{BC}$，$\mathrm{BD}$，$\mathrm{CE}$，$\mathrm{DE}$ の $5$ 本。$\mathrm{B}, \mathrm{C}, \mathrm{E}, \mathrm{D}$ はこの順にひし形の頂点をなし，$\mathrm{A}$ は $\mathrm{B}$ とだけむすばれている。）

(1) $\mathrm{P}_n$ が $\mathrm{A}$ または $\mathrm{B}$ である確率 $p_n$ を求めよ。

(2) $\mathrm{P}_n$ が $\mathrm{A}$ または $\mathrm{B}$ であるとき，$k = 1, 2, \ldots, n$ のいずれに対しても $\mathrm{P}_k = \mathrm{E}$ とはならない条件付き確率 $q_n$ を求めよ。

## 答え

(1)

$$
  p_n =
  \begin{cases}
    \dfrac{1}{5} + \dfrac{4}{5}\left(\dfrac{1}{6}\right)^{\frac{n-1}{2}} & (n \text{ が奇数}) \\[2ex]
    \dfrac{3}{5} + \dfrac{2}{5}\left(\dfrac{1}{6}\right)^{\frac{n-2}{2}} & (n \text{ が偶数})
  \end{cases}
$$

(2)

$$
  q_n =
  \begin{cases}
    1 & (n = 1) \\[1ex]
    \dfrac{5 \cdot 2^{n-2}}{6^{\frac{n-1}{2}} + 4} & (n \text{ が } 3 \text{ 以上の奇数}) \\[2ex]
    \dfrac{5 \cdot 2^{n-2}}{3 \cdot 6^{\frac{n-2}{2}} + 2} & (n \text{ が偶数})
  \end{cases}
$$
