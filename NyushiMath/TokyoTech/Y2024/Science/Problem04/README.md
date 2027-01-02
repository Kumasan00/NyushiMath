# 東京工業大学 2024年度入試 理系 第4問

$n$ を正の整数とし，$C_1$，$\ldots$，$C_n$ を $n$ 枚の硬貨とする。各 $k = 1$，$\ldots$，$n$ に対し，硬貨 $C_k$ を投げて表が出る確率を $p_k$，裏が出る確率を $1 - p_k$ とする。この $n$ 枚の硬貨を同時に投げ，表が出た硬貨の枚数が奇数であれば成功，というゲームを考える。

(1) $p_k = \dfrac{1}{3} \quad (k = 1, \ldots, n)$ のとき，このゲームで成功する確率 $X_n$ を求めよ。

(2) $p_k = \dfrac{1}{2(k + 1)} \quad (k = 1, \ldots, n)$ のとき，このゲームで成功する確率 $Y_n$ を求めよ。

(3) $n = 3m$（$m$ は正の整数）で，$k = 1$，$\ldots$，$3m$ に対して

$$
  p_k = \begin{cases}
    \dfrac{1}{3m} & (k = 1, \ldots, m) \\
    \dfrac{2}{3m} & (k = m + 1, \ldots, 2m) \\
    \dfrac{1}{m} & (k = 2m + 1, \ldots, 3m)
  \end{cases}
$$

とする。このゲームで成功する確率を $Z_{3m}$ とするとき，$\displaystyle \lim_{m \to \infty} Z_{3m}$ を求めよ。

## 答え

(1) $X_n = \dfrac{1}{2}\left\{1 - \left(\dfrac{1}{3}\right)^n\right\}$

(2) $Y_n = \dfrac{n}{2(n + 1)}$

(3) $\dfrac{1}{2}\left(1 - \dfrac{1}{e^4}\right)$
