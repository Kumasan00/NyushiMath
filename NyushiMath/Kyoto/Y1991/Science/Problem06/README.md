# 京都大学 1991年度入試 理系 第6問

関数 $y = f(x)$ $(x \geqq 0)$ は次の条件 ①，② を満たしている。

① $f(x)$ は微分可能で $f'(x)$ は連続，かつ $f(x) > 0$

② 正の定数 $a$ があって $\displaystyle\int_0^x (f(t))^{-a}\, dt = \int_a^{f(x)} \left(e^{-\frac{t^2}{2}} + t^{-a}\right) dt$

(1) ② の等式の両辺を $x$ について微分して得られる（$y$ の満たす）微分方程式を書け。また $f(0)$ の値を求めよ。

(2) 正の定数 $b$，$c$ があって次の不等式 (イ)，(ロ) を満たしていることを示せ。

(イ) $b \leqq f'(x) \leqq 1$

(ロ) $0 \leqq f(x)\left(\dfrac{1}{f'(x)} - 1\right) \leqq c$

(3) $\displaystyle\lim_{x \to \infty} f'(x)$ を求めよ。また $f'(x)$ の最小値を求めよ。

## 答え

(1) $y^{-a} = \left(e^{-\frac{y^2}{2}} + y^{-a}\right)y'$，すなわち $y' = \dfrac{1}{1 + y^a e^{-\frac{y^2}{2}}}$。$f(0) = a$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\displaystyle\lim_{x \to \infty} f'(x) = 1$。$f'(x)$ の最小値は

$$
  \begin{cases}
    \dfrac{1}{1 + \left(\dfrac{a}{e}\right)^{\frac{a}{2}}} & (0 < a \leqq 1) \\[4ex]
    \dfrac{1}{1 + a^a e^{-\frac{a^2}{2}}} & (a \geqq 1)
  \end{cases}
$$
