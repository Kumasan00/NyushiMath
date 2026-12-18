# 神戸大学 2026年度入試 理系 第4問

$0 \leqq a \leqq \pi$ とする。関数 $f(x)$ は $x$ の連続関数とし，

$$
  g(x) = \int_a^x f(t)\sin(x-t)\, dt
$$

とおく。以下の問に答えよ。

(1) $g'(a)$ を求めよ。

(2) $g''(x)$ を $f(x)$ と $g(x)$ を用いて表せ。

(3) 条件「$g(x) = \sin x-\sin^2x$」は，条件「$f(x) = \sin^2x-2\cos^2x$ かつ $a = \dfrac{\pi}{2}$」であるための必要十分条件であることを証明せよ。

## 答え

(1) $g'(a) = 0$。

(2) $g''(x) = f(x)-g(x)$。

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
