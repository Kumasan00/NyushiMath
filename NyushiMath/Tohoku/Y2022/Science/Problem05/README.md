# 東北大学 2022年度入試 理系 第5問

座標空間内において，ベクトル

$$
  \vec{a} = (1, 2, 1), \quad \vec{b} = (1, 1, -1), \quad \vec{c} = (0, 0, 1)
$$

が定める $2$ 直線

$$
  \ell : s\vec{a}, \quad \ell' : t\vec{b} + \vec{c} \quad (s, t \text{ は実数})
$$

を考える。点 $\mathrm{A}_1$ を原点 $(0, 0, 0)$ とし，点 $\mathrm{A}_1$ から直線 $\ell'$ に下ろした垂線を $\mathrm{A}_1\mathrm{B}_1$ とおく。次に，点 $\mathrm{B}_1(t_1\vec{b} + \vec{c})$ から直線 $\ell$ に下ろした垂線を $\mathrm{B}_1\mathrm{A}_2$ とおく。同様に，点 $\mathrm{A}_k(s_k\vec{a})$ から直線 $\ell'$ に下ろした垂線を $\mathrm{A}_k\mathrm{B}_k$，点 $\mathrm{B}_k(t_k\vec{b} + \vec{c})$ から直線 $\ell$ に下ろした垂線を $\mathrm{B}_k\mathrm{A}_{k+1}$ とする手順を繰り返して，点 $\mathrm{A}_n(s_n\vec{a})$，$\mathrm{B}_n(t_n\vec{b} + \vec{c})$（$n$ は正の整数）を定める。

(1) $s_n$ を用いて $s_{n+1}$ を表せ。

(2) 極限値 $\displaystyle S = \lim_{n \to \infty} s_n$，$\displaystyle T = \lim_{n \to \infty} t_n$ を求めよ。

(3) (2) で求めた $S$，$T$ に対して，点 $\mathrm{A}$，$\mathrm{B}$ をそれぞれ $\mathrm{A}(S\vec{a})$，$\mathrm{B}(T\vec{b} + \vec{c})$ とおくと，直線 $\mathrm{AB}$ は $2$ 直線 $\ell$，$\ell'$ の両方と直交することを示せ。

## 答え

(1) $s_{n+1} = \dfrac{2}{9}s_n + \dfrac{5}{18}$

(2) $S = \dfrac{5}{14}$，$T = \dfrac{4}{7}$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
