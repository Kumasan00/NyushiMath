# 東北大学 2022年度入試 後期 理系 第1問

$a$ を正の実数とし，$xy$ 平面上の放物線 $C : y = x^2$ の上の点 $\mathrm{A}(a, a^2)$ で $C$ に接する接線を $\ell$，点 $\mathrm{A}$ を通り $\ell$ に直交する直線を $\ell'$ とする。また，直線 $\ell'$ と放物線 $C$ との交点で $\mathrm{A}$ と異なる点を $\mathrm{P}(s, s^2)$ とする。放物線 $C$ と $x$ 軸，および直線 $x = s$ で囲まれる図形の面積を $S(a)$，放物線 $C$ と直線 $\ell'$ で囲まれる図形において $x \leqq 0$ の部分の面積を $T(a)$ とする。

(1) $a$ を用いて，直線 $\ell'$ の方程式と $s$ を表せ。

(2) 極限値 $\displaystyle\lim_{a \to \infty} \frac{T(a)}{S(a)}$ および $\displaystyle\lim_{a \to +0} \frac{T(a)}{S(a)}$ を求めよ。

(1) が後期 文系 第1問 (1) と共通。(2) は後期 理系のみの設問。[後期 文系 第1問](../../LateHumanities/Problem01/README.md)・[共通の Lean ファイル](../../Common/ParabolaNormal/Solution.lean)

## 答え

(1) 直線 $\ell'$ の方程式は $y = -\dfrac{1}{2a}x + a^2 + \dfrac{1}{2}$，$s = -a - \dfrac{1}{2a}$

(2) $\displaystyle\lim_{a \to \infty} \frac{T(a)}{S(a)} = 2$，$\displaystyle\lim_{a \to +0} \frac{T(a)}{S(a)} = \frac{1}{2}$
