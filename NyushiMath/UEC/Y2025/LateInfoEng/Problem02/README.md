# 電気通信大学 2025年度入試 後期 情報理工学域 第2問

$2$ つの関数

$$
  f(t)=\log(1+|1-t^2|), \quad g(t)=\frac{1}{3}t(4-t^2)
$$

を用いて媒介変数表示された曲線

$$
  C:
  \begin{cases}
    x=f(t) \\
    y=g(t)
  \end{cases}
  \quad (-2\leqq t\leqq 2)
$$

を考える。ただし，$\log$ は自然対数を表す。以下の問いに答えよ。

(i) 実数 $\alpha$，$\beta$ が

$$
  0\leqq\alpha<1, \quad 1<\beta\leqq 2, \quad f(\alpha)=f(\beta)
$$

をみたすとき，$\alpha^2+\beta^2$ の値を求めよ。

(ii) (i) の $\alpha$，$\beta$ に対して，$\gamma=\beta-\alpha$ とおく。$3\{g(\beta)-g(\alpha)\}$ を $\gamma$ の式で表せ。

(iii) 曲線 $C$ の $0\leqq t\leqq 1$ に対応する部分を $C_1$ とし，$1\leqq t\leqq 2$ に対応する部分を $C_2$ とする。このとき，$C_1$ と $C_2$ は点 $(f(1),g(1))$ 以外に共有点をもたないことを示せ。

(iv) 曲線 $C_1$ と $x$ 軸および $y$ 軸で囲まれた部分 $D_1$ の面積 $S_1$ を求めよ。

(v) 曲線 $C_2$ と $x$ 軸および $y$ 軸で囲まれた部分 $D_2$ の面積 $S_2$ を求めよ。

(vi) 曲線 $C$ で囲まれた部分 $E$ の面積 $T$ を求めよ。

## 答え

(i) $2$。

(ii) $\gamma+\dfrac{1}{2}\gamma^3$。

(iii) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(iv) $S_1=\dfrac{4\sqrt{2}}{3}\log(1+\sqrt{2})-\dfrac{10}{9}$。

(v) $S_2=\dfrac{10}{9}$。

(vi) $T=\dfrac{40}{9}-\dfrac{8\sqrt{2}}{3}\log(1+\sqrt{2})$。
