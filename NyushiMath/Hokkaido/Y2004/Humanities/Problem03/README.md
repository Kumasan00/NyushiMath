# 北海道大学 2004年度入試 文系 第3問

$1$ 辺の長さが $1$ の立方体 $\mathrm{ABCD}$-$\mathrm{EFGH}$ がある。$3$ 点 $\mathrm{A}$，$\mathrm{C}$，$\mathrm{F}$ を含む平面と直線 $\mathrm{BH}$ の交点を $\mathrm{P}$，$\mathrm{P}$ から面 $\mathrm{ABCD}$ に下ろした垂線の足を $\mathrm{Q}$ とする。

![立方体 ABCD-EFGH](figure.svg)

（図：面 $\mathrm{ABCD}$ を下の面，面 $\mathrm{EFGH}$ を上の面とする立方体の見取図。$\mathrm{E}$，$\mathrm{F}$，$\mathrm{G}$，$\mathrm{H}$ はそれぞれ $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ の真上にある。$\mathrm{A}$ が手前，$\mathrm{B}$ が右，$\mathrm{C}$ が奥，$\mathrm{D}$ が左で，$\mathrm{C}$ に集まる $3$ 辺 $\mathrm{CB}$，$\mathrm{CD}$，$\mathrm{CG}$ は隠れた辺として破線で描かれている。）

(1) 長方形 $\mathrm{DBFH}$ を描き，三角形 $\mathrm{ACF}$ との交線と点 $\mathrm{P}$ を図示せよ。さらに，線分 $\mathrm{BP}$，$\mathrm{PQ}$ の長さを求めよ。

(2) 四面体 $\mathrm{ABCF}$ に内接する球の中心を $\mathrm{O}$ とする。点 $\mathrm{O}$ は線分 $\mathrm{BP}$ 上にあることを示せ。

(3) 四面体 $\mathrm{ABCF}$ に内接する球の半径を求めよ。

## 答え

(1) 長方形 $\mathrm{DBFH}$ は $\mathrm{DB} = \sqrt{2}$，$\mathrm{BF} = 1$ である。三角形 $\mathrm{ACF}$ との交線は，辺 $\mathrm{DB}$ の中点 $\mathrm{M}$ と頂点 $\mathrm{F}$ を結ぶ線分 $\mathrm{MF}$。点 $\mathrm{P}$ は対角線 $\mathrm{BH}$ と線分 $\mathrm{MF}$ の交点で，$\mathrm{BP} : \mathrm{PH} = \mathrm{MP} : \mathrm{PF} = 1 : 2$ を満たす。

![長方形 DBFH と交線 MF，点 P](answer-1.svg)

$\mathrm{BP} = \dfrac{\sqrt{3}}{3}$，$\mathrm{PQ} = \dfrac{1}{3}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\dfrac{3 - \sqrt{3}}{6}$
