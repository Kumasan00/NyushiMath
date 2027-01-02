# 北海道大学 1992年度入試 理II・III系 第3問

$x \geqq 0$ における関数 $f(x)$ を，

$$
  f(x) = -x\log x \quad (x > 0), \quad f(0) = 0
$$

で定義する。ただし，対数は自然対数であり，その底 $e$ の値は $2.718\ldots$ である。

(1) $0 < x \leqq 1$ のとき $\dfrac{1}{\sqrt{x}} \geqq -\log x$ が成立することを示し，$\displaystyle\lim_{x \to +0} f(x)$ を求めよ。

(2) 関数 $g(x) = f(x) + f(1 - x)$ の $0 \leqq x \leqq 1$ における最大値と最小値を求めよ。

## 答え

(1) 不等式は証明問題（[Solution.lean](Solution.lean) の `part1`）。$\displaystyle\lim_{x \to +0} f(x) = 0$

(2) 最大値は $\log 2$，最小値は $0$。
