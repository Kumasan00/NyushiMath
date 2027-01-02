# 北海道大学 2015年度入試 後期 理系 第2問

$p$ を $3$ 以上の奇数，$\theta$ を $\cos\theta = \dfrac{1}{p} \quad \left(0 < \theta < \dfrac{\pi}{2}\right)$ をみたす実数とし，数列 $\{a_n\}$ を $a_n = p^n\cos(n\theta) \quad (n = 1, 2, 3, \ldots)$ で定める。

(1) $a_2$ を $p$ で表せ。

(2) $a_{n+2}$ を $a_{n+1}$，$a_n$，$p$ で表せ。

(3) すべての $n$ について $a_n$ は $p$ で割り切れない整数であることを示せ。

## 答え

(1) $a_2 = 2 - p^2$

(2) $a_{n+2} = 2a_{n+1} - p^2 a_n$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
