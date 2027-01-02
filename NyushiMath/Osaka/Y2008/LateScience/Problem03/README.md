# 大阪大学 2008年度入試 後期 理系 第3問

媒介変数 $t$ によって

$$
  x = \cos t, \quad y = \cos nt \quad (0 \leqq t \leqq \pi)
$$

と表される曲線を $y = f_n(x)$ $(-1 \leqq x \leqq 1)$ とする。ただし，$n$ は自然数である。

(1) $f_1(x)$，$f_2(x)$，$f_3(x)$ を求めよ。

(2) $n \geqq 2$ のとき $f_{n+1}(x) = 2xf_n(x) - f_{n-1}(x)$ を示せ。

(3) $\cos\dfrac{\pi}{4n}$ は無理数であることを示せ。ただし，$\sqrt{2}$ が無理数であることを証明なしで用いてよい。

## 答え

(1) $f_1(x) = x$，$f_2(x) = 2x^2 - 1$，$f_3(x) = 4x^3 - 3x$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
