# 九州大学 2015年度入試 後期 理系 第5問

座標平面上の直線 $\ell : y = -1$ と点 $\mathrm{F}(0, 2)$ を考える。以下の問いに答えよ。

(1) 直線 $\ell$ 上を動く点を $\mathrm{D}$ とする。点 $\mathrm{P}$ を，線分 $\mathrm{DP}$ と線分 $\mathrm{FP}$ の長さが等しく，かつ線分 $\mathrm{DP}$ が $y$ 軸と平行となるように定める。このとき，点 $\mathrm{P}$ の軌跡 $C$ を求めよ。

(2) $a$ を実数とする。点 $\mathrm{F}$ を通り，傾きが $a$ の直線 $m : y = ax + 2$ を考える。直線 $m$ と軌跡 $C$ の交点が $2$ つあることを示し，それぞれの座標を求めよ。ただし，$2$ つの交点を $\mathrm{A}$，$\mathrm{B}$ とし，点 $\mathrm{A}$ の $x$ 座標が点 $\mathrm{B}$ の $x$ 座標より小さいとする。

(3) 点 $\mathrm{A}$，$\mathrm{B}$ における軌跡 $C$ の接線をそれぞれ $\ell_{\mathrm{A}}$，$\ell_{\mathrm{B}}$ とする。接線 $\ell_{\mathrm{A}}$，$\ell_{\mathrm{B}}$ は互いに垂直であることを示せ。

(4) 接線 $\ell_{\mathrm{A}}$，$\ell_{\mathrm{B}}$ の交点を通り，$y$ 軸に平行な直線を $n$ とする。直線 $n$ は線分 $\mathrm{AB}$ と，点 $\mathrm{A}$，$\mathrm{B}$ とは異なる点で交わることを示せ。また，軌跡 $C$，直線 $m$，直線 $n$ によって囲まれる図形のうち，直線 $n$ の左側にある部分の面積を $S_{\mathrm{A}}$ とし，右側にある部分の面積を $S_{\mathrm{B}}$ とする。このとき，$S_{\mathrm{A}}$ と $S_{\mathrm{B}}$ の比を求めよ。

## 答え

(1) 放物線 $y = \dfrac{1}{6}x^2 + \dfrac{1}{2}$

(2) 交点が $2$ つあることは証明問題（[Solution.lean](Solution.lean) の `part2`）。$\mathrm{A}\left(3a - 3\sqrt{a^2 + 1}, 3a^2 + 2 - 3a\sqrt{a^2 + 1}\right)$，$\mathrm{B}\left(3a + 3\sqrt{a^2 + 1}, 3a^2 + 2 + 3a\sqrt{a^2 + 1}\right)$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) 前半は証明問題（[Solution.lean](Solution.lean) の `part4`）。$S_{\mathrm{A}} : S_{\mathrm{B}} = 1 : 1$
