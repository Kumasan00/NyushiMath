# 名古屋大学 2017年度入試 理系 第2問

下図のような立方体を考える。この立方体の $8$ つの頂点の上を点 $\mathrm{P}$ が次の規則で移動する。時刻 $0$ では点 $\mathrm{P}$ は頂点 $\mathrm{A}$ にいる。時刻が $1$ 増えるごとに点 $\mathrm{P}$ は，今いる頂点と辺で結ばれている頂点に等確率で移動する。例えば時刻 $n$ で点 $\mathrm{P}$ が頂点 $\mathrm{H}$ にいるとすると，時刻 $n + 1$ では，それぞれ $\dfrac{1}{3}$ の確率で頂点 $\mathrm{D}$，$\mathrm{E}$，$\mathrm{G}$ のいずれかにいる。自然数 $n \geqq 1$ に対して，(i) 点 $\mathrm{P}$ が時刻 $n$ までの間一度も頂点 $\mathrm{A}$ に戻らず，かつ時刻 $n$ で頂点 $\mathrm{B}$，$\mathrm{D}$，$\mathrm{E}$ のいずれかにいる確率を $p_n$，(ii) 点 $\mathrm{P}$ が時刻 $n$ までの間一度も頂点 $\mathrm{A}$ に戻らず，かつ時刻 $n$ で頂点 $\mathrm{C}$，$\mathrm{F}$，$\mathrm{H}$ のいずれかにいる確率を $q_n$，(iii) 点 $\mathrm{P}$ が時刻 $n$ までの間一度も頂点 $\mathrm{A}$ に戻らず，かつ時刻 $n$ で頂点 $\mathrm{G}$ にいる確率を $r_n$，とする。このとき，次の問に答えよ。

(1) $p_2$，$q_2$，$r_2$ と $p_3$，$q_3$，$r_3$ を求めよ。

(2) $n \geqq 2$ のとき，$p_n$，$q_n$，$r_n$ を求めよ。

(3) 自然数 $m \geqq 1$ に対して，点 $\mathrm{P}$ が時刻 $2m$ で頂点 $\mathrm{A}$ に初めて戻る確率 $s_m$ を求めよ。

(4) 自然数 $m \geqq 2$ に対して，点 $\mathrm{P}$ が時刻 $2m$ で頂点 $\mathrm{A}$ に戻るのがちょうど $2$ 回目となる確率を $t_m$ とする。このとき，$t_m < s_m$ となる $m$ をすべて求めよ。

![立方体 ABCD-EFGH](figure.svg)

（図：立方体 $\mathrm{ABCD}\text{-}\mathrm{EFGH}$。上の面が正方形 $\mathrm{ABCD}$，下の面が正方形 $\mathrm{EFGH}$ で，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ の真下にそれぞれ $\mathrm{E}$，$\mathrm{F}$，$\mathrm{G}$，$\mathrm{H}$ がある。）

(1)(2)(3) が文系 第2問と共通。(4) は理系のみの設問。[文系 第2問](../../Humanities/Problem02/README.md)・[共通の Lean ファイル](../../Common/CubeRandomWalk/Solution.lean)

## 答え

(1) $p_2 = 0$，$q_2 = \dfrac{2}{3}$，$r_2 = 0$，$p_3 = \dfrac{4}{9}$，$q_3 = 0$，$r_3 = \dfrac{2}{9}$

(2) $n$ が偶数のとき $p_n = 0$，$q_n = \dfrac{2}{3}\left(\dfrac{7}{9}\right)^{\frac{n-2}{2}}$，$r_n = 0$，$n$ が奇数のとき $p_n = \dfrac{4}{9}\left(\dfrac{7}{9}\right)^{\frac{n-3}{2}}$，$q_n = 0$，$r_n = \dfrac{2}{9}\left(\dfrac{7}{9}\right)^{\frac{n-3}{2}}$

(3) $s_1 = \dfrac{1}{3}$，$m \geqq 2$ のとき $s_m = \dfrac{4}{27}\left(\dfrac{7}{9}\right)^{m-2}$

(4) $m = 2, 3$
