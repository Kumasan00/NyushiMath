# 北海道大学 1994年度入試 理II・III系 第1問

$a$ を $0$ でない実数とし，$\mathrm{P}$ を直線 $y = ax$ 上の原点 $\mathrm{O}$ 以外の点とする。一次変換 $f$ がつぎの条件 (イ) と (ロ) をみたすとする。

(イ) $f$ は点 $(1, 0)$ を点 $(2, 0)$ にうつす。

(ロ) $\mathrm{Q} = f(\mathrm{P})$ とすると，$\angle\mathrm{POQ}$ が直角となり，$\triangle\mathrm{POQ}$ の面積が $\mathrm{OP}$ の長さの $2$ 乗に等しい。

このとき，つぎの問いに答えよ。

(1) $f$ を表す行列 $A$ を求めよ。

(2) $n$ を自然数とし，$a = 1 + \dfrac{1}{n}$ とおく。点 $(0, 1)$ の $f$ による像の $y$ 座標の絶対値を $c_n$ とする。このとき $\displaystyle\lim_{n \to \infty} \left(\dfrac{c_n}{2}\right)^n$ を求めよ。

(1) が文系 第1問と共通。(2) は理II・III系のみの設問。[文系 第1問](../../Humanities/Problem01/README.md)・[共通の Lean ファイル](../../Common/RightAngleLinearMap/Solution.lean)

## 答え

(1) $A = \begin{pmatrix} 2 & -2 - \frac{2}{a} \\ 0 & \frac{2}{a} \end{pmatrix}$ または $A = \begin{pmatrix} 2 & 2 - \frac{2}{a} \\ 0 & -\frac{2}{a} \end{pmatrix}$

(2) $\dfrac{1}{e}$
