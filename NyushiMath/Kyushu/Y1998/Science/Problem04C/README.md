# 九州大学 1998年度入試 理系 第4問 [C]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

右図のような四角形 $\mathrm{ABCD}$ において，直線 $\mathrm{AB}$ と直線 $\mathrm{CD}$ の交点 $\mathrm{E}$，直線 $\mathrm{BC}$ と直線 $\mathrm{AD}$ の交点 $\mathrm{F}$，直線 $\mathrm{BD}$ と直線 $\mathrm{EF}$ の交点 $\mathrm{R}$，直線 $\mathrm{RC}$ と直線 $\mathrm{AB}$ の交点 $\mathrm{G}$ がえられたとする。

![四角形 ABCD と交点 E，F，R，G](figure.svg)

（図：三角形 $\mathrm{AEF}$ の辺 $\mathrm{AE}$ 上に $\mathrm{A}$ に近いほうから $\mathrm{B}$，$\mathrm{G}$ があり，辺 $\mathrm{AF}$ 上に $\mathrm{D}$ がある。線分 $\mathrm{BF}$ と線分 $\mathrm{ED}$ の交点が $\mathrm{C}$ である。$\mathrm{R}$ は辺 $\mathrm{EF}$ の $\mathrm{F}$ を越える延長上にあり，$\mathrm{B}$，$\mathrm{D}$，$\mathrm{R}$ と $\mathrm{G}$，$\mathrm{C}$，$\mathrm{R}$ がそれぞれこの順に一直線上に並ぶ。）

(1) $\dfrac{\mathrm{BG}}{\mathrm{GE}} = \dfrac{\mathrm{BA}}{\mathrm{AE}}$ が成り立つことを示せ。

(2) $\mathrm{G}$ が $\mathrm{AE}$ の中点で，$\dfrac{\mathrm{AD}}{\mathrm{DF}} = 2$ であるとき，$\mathrm{AB} = a$，$\mathrm{CD} = b$ とおく。次の条件をみたす $x$，$y$，$z$ の値を求めよ。

① $\mathrm{EB} = xa$

② $\mathrm{EC} = yb$

③ 四角形 $\mathrm{ABCD}$ が円に内接するとき，$a = zb$

ほかの選択問題は [第4問 [A]](../Problem04A/README.md)，[第4問 [B]](../Problem04B/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2)

① $x = 2$

② $y = 6$

③ $z = \sqrt{7}$
