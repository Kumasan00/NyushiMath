# 浜松医科大学 2026年度入試 医学部 第1問

以下の問いに答えよ。

(1) 方程式 $e^{-x}=x$ がただ $1$ つの解をもつことを示せ。

以下，(1) の解を $\alpha$ とする。

(2) $x>\alpha$ のとき，$e^{-x}>-\log x$ を示せ。

(3) $y=e^{-x}$，$y=-\log x$，$x$ 軸および $y$ 軸で囲まれた部分を図示し，その面積を $\alpha$ についての多項式で表せ。

(4) 不等式

$$
  \frac{-3+\sqrt{17}}{2}<\alpha
$$

を示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 第 $1$ 象限で，$(0,1)$ から交点 $(\alpha,\alpha)$ までは $y=e^{-x}$，$(\alpha,\alpha)$ から $(1,0)$ までは $y=-\log x$ を上端とし，両座標軸を下端および左端とする部分。面積は $-\alpha^2-2\alpha+2$。

![囲まれた部分](answer-3.svg)

(4) 証明問題（[Solution.lean](Solution.lean) の `part4`）
