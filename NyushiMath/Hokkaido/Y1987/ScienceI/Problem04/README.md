# 北海道大学 1987年度入試 理I系 第4問

実数全体で定義された連続な関数 $f(x)$ に対して，$\displaystyle F(x) = \int_0^x f(t)\sin(x - t)\, dt$ とする。

(1) $F''(x) + F(x) = f(x)$ となることを証明せよ。

(2) $F(x) = f(x) - xe^{-x}$ が成り立つ $f(x)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $f(x) = 2(x + 1)e^{-x} + x - 2$
