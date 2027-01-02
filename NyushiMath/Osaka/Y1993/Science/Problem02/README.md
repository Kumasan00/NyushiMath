# 大阪大学 1993年度入試 理系 第2問

$1$ 辺の長さ $2$ の正四面体 $\mathrm{ABCD}$ の表面上にあって $\angle\mathrm{APB} > 90^\circ$ を満たす点 $\mathrm{P}$ 全体のなす集合を $M$ とする。

(1) $\triangle\mathrm{ABC}$ 上にある $M$ の部分を図示し，その面積を求めよ。

(2) $M$ の面積を求めよ。

(1)(2) が文系 第4問 (2)(3) と共通（(1) の図示は理系のみ）。[文系 第4問](../../Humanities/Problem04/README.md)・[共通の Lean ファイル](../../Common/TetrahedronObtuseAngle/Solution.lean)

## 答え

(1) $\triangle\mathrm{ABC}$ のうち，線分 $\mathrm{AB}$ を直径とする円の内部にある部分。辺 $\mathrm{CA}$，$\mathrm{BC}$ の中点をそれぞれ $\mathrm{E}$，$\mathrm{F}$ とすると，円は辺 $\mathrm{CA}$ と $\mathrm{A}$，$\mathrm{E}$ で，辺 $\mathrm{BC}$ と $\mathrm{B}$，$\mathrm{F}$ で交わるので，この部分は線分 $\mathrm{AB}$，$\mathrm{BF}$，$\mathrm{AE}$ と，$\mathrm{AB}$ の中点を中心とする半径 $1$ の円の弧 $\mathrm{EF}$（中心角 $60^\circ$）で囲まれる。境界は，線分 $\mathrm{AB}$，$\mathrm{BF}$，$\mathrm{AE}$ の上の点を含み，弧 $\mathrm{EF}$ と $4$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{E}$，$\mathrm{F}$ を含まない。面積は $\dfrac{\sqrt{3}}{2} + \dfrac{\pi}{6}$

![三角形 ABC 上にある M の部分](answer-1.svg)

(2) $\dfrac{4\sqrt{3}}{3} + \dfrac{5}{9}\pi$
