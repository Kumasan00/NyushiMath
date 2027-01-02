# 九州大学 2022年度入試 文系 第4問

定積分について述べた次の文章を読んで，後の問いに答えよ。

> $f(x)$ を整式とする。$F'(x) = f(x)$ となる関数 $F(x)$ を $1$ つ選び，$f(x)$ の $a$ から $b$ までの定積分を
>
> $$
>   \int_a^b f(x) \, dx = F(b) - F(a) \tag*{①}
> $$
>
> で定義する。定積分の値は $F(x)$ の選び方によらずに定まる。定積分は次の性質 (A)，(B)，(C) をもつ。
>
> (A) $\displaystyle\int_a^b \{kf(x) + lg(x)\} \, dx = k\int_a^b f(x) \, dx + l\int_a^b g(x) \, dx$
>
> (B) $a \leqq c \leqq b$ のとき，$\displaystyle\int_a^c f(x) \, dx + \int_c^b f(x) \, dx = \int_a^b f(x) \, dx$
>
> (C) 区間 $a \leqq x \leqq b$ において $g(x) \geqq h(x)$ ならば，$\displaystyle\int_a^b g(x) \, dx \geqq \int_a^b h(x) \, dx$
>
> ただし，$f(x)$，$g(x)$，$h(x)$ は整式，$k$，$l$ は定数である。
>
> 以下，$f(x)$ が区間 $0 \leqq x \leqq 1$ 上で増加関数になる場合を考える。$n$ を自然数とする。<ins>定積分の性質 $\boxed{\text{ア}}$ を用い，定数関数に対する定積分の計算を行う</ins>と，
>
> $$
>   \frac{1}{n}f\left(\frac{i - 1}{n}\right) \leqq \int_{\frac{i-1}{n}}^{\frac{i}{n}} f(x) \, dx \leqq \frac{1}{n}f\left(\frac{i}{n}\right) \quad (i = 1, 2, \ldots, n) \tag*{②}
> $$
>
> が成り立つことがわかる。$S_n = \dfrac{1}{n}\displaystyle\sum_{i=1}^{n} f\left(\frac{i - 1}{n}\right)$ とおくと，不等式 ② と定積分の性質 $\boxed{\text{イ}}$ より次の不等式が成り立つ。
>
> $$
>   0 \leqq \int_0^1 f(x) \, dx - S_n \leqq \frac{f(1) - f(0)}{n} \tag*{③}
> $$
>
> よって，$n$ を限りなく大きくすると，$S_n$ は $\displaystyle\int_0^1 f(x) \, dx$ に限りなく近づく。

(1) 関数 $F(x)$，$G(x)$ が微分可能であるとき，

$$
  \{F(x) + G(x)\}' = F'(x) + G'(x)
$$

が成り立つことと定積分の定義 ① を用いて，性質 (A) で $k = l = 1$ とした場合の等式

$$
  \int_a^b \{f(x) + g(x)\} \, dx = \int_a^b f(x) \, dx + \int_a^b g(x) \, dx
$$

を示せ。

(2) 定積分の定義 ① と，関数の増減と導関数の関係を用いて，次を示せ。

$a < b$ のとき，区間 $a \leqq x \leqq b$ において $g(x) > 0$ ならば，$\displaystyle\int_a^b g(x) \, dx > 0$

(3) (A)，(B)，(C) のうち，空欄 $\boxed{\text{ア}}$ に入る記号として最もふさわしいものを $1$ つ選び答えよ。また文章中の下線部の内容を詳しく説明することで，不等式 ② を示せ。

(4) (A)，(B)，(C) のうち，空欄 $\boxed{\text{イ}}$ に入る記号として最もふさわしいものを $1$ つ選び答えよ。また，不等式 ③ を示せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\boxed{\text{ア}}$ は (C)。不等式 ② は証明問題（[Solution.lean](Solution.lean) の `part3`）。

(4) $\boxed{\text{イ}}$ は (B)。不等式 ③ は証明問題（[Solution.lean](Solution.lean) の `part4`）。
