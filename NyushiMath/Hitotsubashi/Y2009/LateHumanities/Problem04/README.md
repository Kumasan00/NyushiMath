# 一橋大学 2009年度入試 後期 文系 第4問

正 $6$ 角形の $6$ 個の頂点を時計回りに $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$，$\mathrm{F}$ と名付ける。サイコロを投げて出た目の数 $X$ により，この $6$ 角形の $1$ つの頂点の上にある点 $\mathrm{P}$ を，次の規則に従って移動させる。

(a) $X$ が偶数のとき，$\mathrm{P}$ を時計回りに隣の頂点へ移す操作を $X$ 回くり返す。

(b) $X$ が奇数のとき，$\mathrm{P}$ を時計回りに隣の頂点へ移す操作を $3$ 回くり返す。

最初 $\mathrm{P}$ は $\mathrm{A}$ にあるものとし，上の試行を $n$ 回くり返したとき $\mathrm{P}$ が $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$，$\mathrm{E}$，$\mathrm{F}$ にある確率を $a_n$，$b_n$，$c_n$，$d_n$，$e_n$，$f_n$ とする。また，$s_n = a_n + d_n$，$t_n = b_n + e_n$ とする。

(1) すべての $n$ に対して，$b_n = f_n$，$c_n = e_n$ となることを示せ。

(2) $s_n - t_n$ を $n$ の式で表せ。

(3) $s_n$ を $n$ の式で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $s_n - t_n = \left(\dfrac{1}{2}\right)^n$

(3) $s_n = \dfrac{1}{3}\left\{1 + \left(\dfrac{1}{2}\right)^{n-1}\right\}$
