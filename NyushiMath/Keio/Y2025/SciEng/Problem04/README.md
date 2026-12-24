# 慶應義塾大学 2025年度入試 理工学部 第4問

以下の設問では，区間 $[a,b]$ で連続な関数 $f(x)$，$g(x)$，$h(x)$ に対して，区間 $[a,b]$ で $f(x)\leqq g(x)$ ならば $\displaystyle\int_a^b f(x)\,dx\leqq\int_a^b g(x)\,dx$ であること，および $\displaystyle\left|\int_a^b h(x)\,dx\right|\leqq\int_a^b |h(x)|\,dx$ であることをことわりなしに用いてよい。

(1) 自然数 $n$ に対して $\displaystyle I_n=\int_1^n\left(\dfrac{1}{x}\right)^{\frac{3}{2}}\,dx$ とする。このとき，$\displaystyle\lim_{n\to\infty}I_n=\boxed{\text{(ト)}}$ である。

(2) 自然数 $n$ に対して $\displaystyle S_n=\sum_{k=1}^n\left(\dfrac{1}{k}\right)^{\frac{3}{2}}$ とする。すべての $n$ に対して不等式

$$
  S_n<1+\frac{5\sqrt{2}}{4}
$$

を証明しなさい。

(3) $\displaystyle\int_0^{\frac{\pi}{2}}x\cos 5x\,dx=\boxed{\text{(ナ)}}$ である。

(4) $k$ を自然数とするとき，$\displaystyle\int_0^{2\pi}|\sin kx|\,dx=\boxed{\text{(ニ)}}$ である。

(5) $f(x)$ を微分可能な関数とし，$M$ を正の定数とする。区間 $[0,2\pi]$ で，$f'(x)$ は連続かつ $|f'(x)|\leqq M$ と仮定する。自然数 $k$，$n$ に対して，$\displaystyle a_k=\int_0^{2\pi} f(x)\cos kx\,dx$ とし，$\displaystyle T_n=\sum_{k=1}^{n}|a_k|^{\frac{3}{2}}$ とする。このとき，すべての $n$ に対して不等式

$$
  T_n<23M^{\frac{3}{2}}
$$

を証明しなさい。ただし，必要であれば (2) の不等式と (4) の等式を証明なしに用いてよい。

## 答え

(1) (ト) $2$。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) (ナ) $\dfrac{\pi}{10}-\dfrac{1}{25}$。

(4) (ニ) $4$。

(5) 証明問題（[Solution.lean](Solution.lean) の `part5`）
