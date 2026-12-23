# 電気通信大学 2026年度入試 後期 情報理工学域 第4問

$1$ 以上の整数 $n$ に対して，関数 $f_n(x)$ を次で定める。

$$
  f_n(x)=
  \begin{cases}
    1 & (n=1\text{ のとき}) \\
    \dfrac{(x-x^2)^{n-1}}{(n-1)!} & (n\geqq 2\text{ のとき})
  \end{cases}
$$

定積分

$$
  I_n=\int_0^1 f_n(x)\sin x \, dx \quad (n=1,2,3,\ldots)
$$

を考える。このとき，以下の問いに答えよ。

(1) 定積分 $I_1$ を $\cos 1$ を用いて表せ。また，定積分 $I_2$ を $\sin 1$，$\cos 1$ を用いて表せ。

(2) 極限値 $\displaystyle\lim_{n\to\infty}I_n$ を求めよ。

(3) 等式

$$
  \frac{d^2}{dx^2}f_{n+2}(x)=a_nf_{n+1}(x)+bf_n(x) \quad (n=1,2,3,\ldots)
$$

を満たす整数 $a_n$，整数 $b$ を求めよ。必要なら，等式

$$
  \frac{d}{dx}f_{n+1}(x)=(1-2x)f_n(x) \quad (n=1,2,3,\ldots)
$$

が成り立つことを利用してもよい。

(4) $I_{n+2}$ を $I_{n+1}$，$I_n$ を用いて表せ。

(5) 等式

$$
  \frac{I_n}{\sin 1}=p_n+q_n\tan\frac{1}{2} \quad (n=1,2,3,\ldots)
$$

を満たす整数 $p_n$，整数 $q_n$ が存在することを数学的帰納法によって証明せよ。

(6) (2) と (5) の結果を利用して，$\tan\dfrac{1}{2}$ は無理数であることを証明せよ。

## 答え

(1) $I_1=1-\cos 1$，$I_2=2-2\cos 1-\sin 1$。

(2) $0$。

(3) $a_n=-4n-2$，$b=1$。

(4) $I_{n+2}=(4n+2)I_{n+1}-I_n$。

(5) 証明問題（[Solution.lean](Solution.lean) の `part5`）

(6) 証明問題（[Solution.lean](Solution.lean) の `part6`）
