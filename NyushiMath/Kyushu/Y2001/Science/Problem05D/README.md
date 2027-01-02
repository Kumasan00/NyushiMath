# 九州大学 2001年度入試 理系 第5問 [D]

次の問 $\boxed{\text{D}}$，$\boxed{\text{E}}$，$\boxed{\text{F}}$ より $1$ 問を選択して解答しなさい。

関数 $f(x)$ の第 $2$ 次導関数はつねに正とし，関数 $y = f(x)$ のグラフ $G$ 上の点 $\mathrm{P}(t, f(t))$ における接線と $x$ 軸のなす角を $\theta(t)$ とする。ただし $\theta(t)$ は $-\dfrac{\pi}{2} < \theta(t) < \dfrac{\pi}{2}$ で接線の傾きが正，負，$0$ に従って正，負，$0$ の値をとるものとする。また，点 $\mathrm{P}$ における $G$ の法線上に $\mathrm{P}$ から距離 $1$ の点 $\mathrm{Q}(\alpha(t), \beta(t))$ を $G$ の下側にとる。

(1) $\theta(t)$ はつねに増加することを示せ。

(2) $\alpha(t)$，$\beta(t)$ を求めよ。

(3) $t$ が $a$ から $b$（$a < b$）まで変化するとき，点 $\mathrm{P}$，$\mathrm{Q}$ が描く曲線の長さをそれぞれ $L_1$，$L_2$ とする。$L_2 - L_1$ を $\theta(a)$ と $\theta(b)$ を用いて表せ。

ほかの選択問題は [第5問 [E]](../Problem05E/README.md)，[第5問 [F]](../Problem05F/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\alpha(t) = t + \dfrac{f'(t)}{\sqrt{1 + f'(t)^2}}$，$\beta(t) = f(t) - \dfrac{1}{\sqrt{1 + f'(t)^2}}$（$\theta(t)$ を用いると $\alpha(t) = t + \sin\theta(t)$，$\beta(t) = f(t) - \cos\theta(t)$）

(3) $L_2 - L_1 = \theta(b) - \theta(a)$
