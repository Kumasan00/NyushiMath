# 筑波大学 2025年度入試 文理共通 第3問

座標平面において円 $(x - 1)^2 + (y - 1)^2 = 1$ を $C$ とする。$a$ を $1$ より大きい実数とし，$2$ 点 $\mathrm{A}(2a,0)$，$\mathrm{B}(-a,0)$ をとる。点 $\mathrm{A}$ を通る円 $C$ の $2$ 本の接線のうち傾きが小さい方を $\ell_1$ とし，点 $\mathrm{B}$ を通る円 $C$ の $2$ 本の接線のうち傾きが大きい方を $\ell_2$ とする。$\ell_1$ と $\ell_2$ の交点を $\mathrm{D}$ とする。

(1) 直線 $\ell_1$ の方程式を $a$ を用いて表せ。

(2) 点 $\mathrm{D}$ から $x$ 軸へ下ろした垂線と $x$ 軸の交点を $\mathrm{H}$ とする。$\triangle\mathrm{BDH}$ と $\triangle\mathrm{ADH}$ の面積の比が $5:4$ であるとき，$a$ の値を求めよ。

(3) $a$ が (2) で求めた値であるとき，$\angle\mathrm{ADB} = \dfrac{\pi}{2}$ であることを示せ。また，$\triangle\mathrm{ABD}$ の外接円の中心と半径を求めよ。

## 答え

(1) $y = -\dfrac{2a-1}{2a(a-1)}(x-2a)$。

(2) $a = \dfrac{1+\sqrt{5}}{2}$。

(3) $\angle\mathrm{ADB} = \dfrac{\pi}{2}$ は証明問題（[Solution.lean](Solution.lean) の `part3`）。外接円の中心は $\left(\dfrac{1+\sqrt{5}}{4},0\right)$，半径は $\dfrac{3(1+\sqrt{5})}{4}$。
