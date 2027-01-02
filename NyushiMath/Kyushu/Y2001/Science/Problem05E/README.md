# 九州大学 2001年度入試 理系 第5問 [E]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

(1) $e$ を自然対数の底とし，

$$
  f(x) = e^x - \left(1 + x + \frac{1}{2}x^2\right)
$$

とおく。$0 < x < 1$ においては $0 < f(x) < x^3$ が成り立つことを示せ。また

$$
  \lim_{n \to \infty} n^2 f\left(\frac{1}{n}\right) = 0
$$

を示せ。必要であれば $e < 3$ を使ってよい。

(2) 関数 $g(x) = e^x$ を考える。区間 $0 \leqq x \leqq 1$ を $n$ 個の小区間に等分して，各小区間を底辺，小区間の左端の点における関数 $g(x)$ の値を高さとする長方形の面積の和を $K_n$ とする。$n \to \infty$ のとき，

$$
  n^k \left|\int_0^1 g(x) \, dx - K_n\right|
$$

が有限の値に収束するような最大の自然数 $k$ とそのときの極限値を求めよ。

ほかの選択問題は [第5問 [D]](../Problem05D/README.md)，[第5問 [F]](../Problem05F/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $k = 1$，極限値は $\dfrac{e - 1}{2}$
