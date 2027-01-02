# 九州大学 2011年度入試 後期 理系 第3問

座標平面上の楕円 $\dfrac{x^2}{a^2} + \dfrac{y^2}{b^2} = 1$ $(a > b > 0)$ について，以下の問いに答えよ。

(1) $x$ 座標が小さい方の焦点 $\mathrm{F}$ を極とし，$\mathrm{F}$ から $x$ 軸の正の方向へ向かう半直線を始線とする極座標 $(r, \theta)$ で表された楕円の極方程式 $r = f(\theta)$ を求めよ。

(2) 座標平面上の原点 $\mathrm{O}(0, 0)$ と楕円上の $2$ 点 $\mathrm{P}_1$，$\mathrm{P}_2$ について，線分 $\mathrm{OP}_1$ と線分 $\mathrm{OP}_2$ とが互いに直交する位置にあるとする。線分 $\mathrm{OP}_1$ および $\mathrm{OP}_2$ の長さをそれぞれ $r_1$，$r_2$ とするとき，$\dfrac{1}{r_1^2} + \dfrac{1}{r_2^2}$ の値は定数となることを示せ。

## 答え

(1) $r = \dfrac{b^2}{a - \sqrt{a^2 - b^2}\cos\theta}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
