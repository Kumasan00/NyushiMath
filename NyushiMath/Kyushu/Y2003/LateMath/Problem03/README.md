# 九州大学 2003年度入試 後期 理学部数学科 第3問

関数 $f(x)$ は $x \geqq 0$ で定義されており，$f(0) = 0$ かつ $x > 0$ で $f'(x) > 0$ をみたすとする。また $f^{-1}(x)$ を $f(x)$ の逆関数とする。

(1) $b = f(a)$，$a > 0$ であるとき

$$
  \int_0^a f(x) \, dx + \int_0^b f^{-1}(x) \, dx = ab
$$

を示せ。

(2) $a > 0$，$b > 0$ であるとき

$$
  \int_0^a f(x) \, dx + \int_0^b f^{-1}(x) \, dx \geqq ab
$$

が成立することを示せ。また等号が成立するのは $b = f(a)$ のときに限ることを示せ。

(3) $s > 0$，$t > 0$，$n > 0$ とするとき

$$
  \frac{1}{n + 1}(s^{n+1} + nt^{n+1}) \geqq st^n
$$

を示せ。また等号はいつ成立するか。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 前半は証明問題（[Solution.lean](Solution.lean) の `part3`）。等号が成立するのは $s = t$ のとき
