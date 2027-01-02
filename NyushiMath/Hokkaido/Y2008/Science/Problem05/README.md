# 北海道大学 2008年度入試 理系 第5問

関数 $f(x)$ と $g(x)$ を $0 \leqq x \leqq 1$ の範囲で定義された連続関数とする。

(1) $f(x) = \displaystyle\int_0^1 e^{x+t}f(t) \, dt$ を満たす $f(x)$ は定数関数 $f(x) = 0$ のみであることを示せ。

(2) $g(x) = \displaystyle\int_0^1 e^{x+t}g(t) \, dt + x$ を満たす $g(x)$ を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $g(x) = x + \dfrac{2e^x}{3 - e^2}$
