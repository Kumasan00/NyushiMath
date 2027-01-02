# 大阪大学 2016年度入試 理学部数学科 専門数学 第2問

座標平面において，$x$ 座標と $y$ 座標がともに整数である点を格子点という。

(1) 平行四辺形 $\mathrm{ABCD}$ の頂点のうち，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ が格子点であるならば，$\mathrm{D}$ も格子点であることを示せ。

(2) $r$ を正の実数とし，$n$ を $5$ 以上の自然数とする。正 $n$ 角形 $P$ は，原点 $\mathrm{O}$ を中心とし半径が $r$ の円 $S$ に内接するとし，$P$ の $1$ つの頂点 $\mathrm{B}$ をとる。また，円周 $S$ 上で $\mathrm{B}$ の両隣にある $P$ の頂点をそれぞれ $\mathrm{A}$，$\mathrm{C}$ とし，四角形 $\mathrm{ABCD}$ が平行四辺形となるような点 $\mathrm{D}$ をとる。$\mathrm{OD}$ の長さを $r$ と $n$ を用いて表せ。

(3) 実数 $\theta$ に対して，$\tan\theta$ が有理数であるならば，任意の整数 $k$ に対して，$\cos(2k\theta)$ および $\sin(2k\theta)$ が有理数であることを示せ。

(4) $\tan\left(\dfrac{\pi}{n}\right)$ が有理数となるような自然数 $n$ をすべて求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\mathrm{OD} = r\left|2\cos\dfrac{2\pi}{n} - 1\right|$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $n = 1$，$4$
