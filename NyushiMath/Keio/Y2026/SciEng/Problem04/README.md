# 慶應義塾大学 2026年度入試 理工学部 第4問

複素数平面上の異なる $3$ 点 $\mathrm{A}(\alpha)$，$\mathrm{B}(\beta)$，$\mathrm{C}(\gamma)$ に対して，等式

$$
  (p+i)\alpha-2p\beta+(p-i)\gamma=0
$$

が成り立つとする。ただし，$i$ は虚数単位であり，$p$ は正の数である。

(1) 線分 $\mathrm{AC}$ の中点を $\mathrm{M}$ とする。$\mathrm{M}$ を表す複素数を解答欄 (1) に印刷されている文の下線部に記入しなさい。さらに，$\mathrm{M}$ を表す複素数を用いて，線分 $\mathrm{AC}$ と直線 $\mathrm{BM}$ が垂直に交わることの証明を記述しなさい。

以下，複素数 $z_n$（$n=1,2,3,\ldots$）は，$z_1=\beta$，$z_2=\gamma$ であり，等式

$$
  (p+i)\alpha -2pz_n+(p-i)z_{n+1}=0 \quad (n=1,2,3,\ldots)
$$

を満たすとする。このとき，$3$ 点 $\alpha$，$z_n$，$z_{n+1}$ を頂点とする三角形の面積を $S_n$ とする。

(2) $|\alpha-\gamma|=p$ のとき，$S_1$ と $S_2$ をそれぞれ $p$ の式で表すと，$S_1=\boxed{\text{(チ)}}$，$S_2=\boxed{\text{(ツ)}}$ となる。

さらに，$p=\sqrt{3}$，$|\alpha-\gamma|=\sqrt{3}$ とする。

(3) $\dfrac{S_n}{S_1}$ を $n$ のみを用いた式で表すと，$\dfrac{S_n}{S_1}=\boxed{\text{(テ)}}$ となる。

(4) $\alpha$ と $\beta$ が，$\alpha<\beta$ を満たす実数である場合を考える。また，$N$ を $z_{N+1}$ が実数となるような最小の正の整数とする。このとき，$z_1$，$z_2$，$\ldots$，$z_N$，$z_{N+1}$ を頂点とする多角形の面積は $\boxed{\text{(ト)}}$ である。

## 答え

(1) $\mathrm{M}$ を表す複素数は $\dfrac{\alpha+\gamma}{2}$。垂直性は証明問題（[Solution.lean](Solution.lean) の `part1`）。

(2) (チ) $\dfrac{p}{4}$，(ツ) $\dfrac{p^3}{p^2+1}$。

(3) (テ) $3^{n-1}$。

(4) (ト) $91\sqrt{3}$。
