# 東京大学 1999年度入試 後期 理科 第1問

(1) $n$ を正の整数とする。$-\dfrac{\pi}{2} \leqq x \leqq \dfrac{\pi}{2}$ の範囲において

$$
  f_n(x) =
  \begin{cases}
    \dfrac{\sin nx}{\sin x} & \left(-\dfrac{\pi}{2} \leqq x \leqq \dfrac{\pi}{2}, \ x \neq 0\right) \\
    c_n & (x = 0)
  \end{cases}
$$

とおくことにより定義される関数 $f_n(x)$ が，連続関数となるように定数 $c_n$ の値を求めよ。

(2) $f_3(x)$ は $\cos x$，$\cos 2x$ 等を用いて表せることを示し，定積分

$$
  \int_{-\frac{\pi}{2}}^{\frac{\pi}{2}} f_3(x) \, dx
$$

の値を求めよ。

(3) 任意の正の整数 $n$ に対して，定積分

$$
  \int_{-\frac{\pi}{2}}^{\frac{\pi}{2}} f_{2n+1}(x) \, dx
$$

の値を求めよ。

## 答え

(1) $c_n = n$

(2) $f_3(x) = 1 + 2\cos 2x$ と表せる（証明は [Solution.lean](Solution.lean) の `part2`）。定積分の値は $\pi$

(3) $\pi$
