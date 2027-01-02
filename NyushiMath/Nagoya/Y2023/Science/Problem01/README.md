# 名古屋大学 2023年度入試 理系 第1問

実数係数の $4$ 次方程式 $x^4 - px^3 + qx^2 - rx + s = 0$ は相異なる複素数 $\alpha$，$\overline{\alpha}$，$\beta$，$\overline{\beta}$ を解に持ち，それらは全て複素数平面において，点 $1$ を中心とする半径 $1$ の円周上にあるとする。ただし，$\overline{\alpha}$，$\overline{\beta}$ はそれぞれ $\alpha$，$\beta$ と共役な複素数を表す。

(1) $\alpha + \overline{\alpha} = \alpha\overline{\alpha}$ を示せ。

(2) $t = \alpha + \overline{\alpha}$，$u = \beta + \overline{\beta}$ とおく。$p$，$q$，$r$，$s$ をそれぞれ $t$ と $u$ で表せ。

(3) 座標平面において，点 $(p, s)$ のとりうる範囲を図示せよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $p = t + u$，$q = t + u + tu$，$r = 2tu$，$s = tu$

(3) 連立不等式 $0 < p < 8$，$s > 0$，$s > 4p - 16$，$s < \dfrac{p^2}{4}$ の表す領域。$p$ 軸上の線分（$0 \leqq p \leqq 4$），直線 $s = 4p - 16$ の $4 \leqq p \leqq 8$ の部分，放物線 $s = \dfrac{p^2}{4}$ の $0 \leqq p \leqq 8$ の部分で囲まれた部分で，境界はすべて含まない。放物線は $p$ 軸と点 $(0, 0)$ で，直線 $s = 4p - 16$ と点 $(8, 16)$ で接する。

![点 (p, s) のとりうる範囲の図](answer-3.svg)
