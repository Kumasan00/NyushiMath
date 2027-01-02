# 北海道大学 2023年度入試 後期 理系 第1問

以下で $e$ は自然対数の底である。必要ならば $\displaystyle\lim_{x \to \infty}\left(1 + \dfrac{1}{x}\right)^x = e$ を用いてもよい。

(1) $t > 0$ のとき，$e$ と $\left(1 + \dfrac{1}{t}\right)^t$ の大小を判定し，その結果が正しいことを示せ。

(2) $t > 0$ のとき，$e^{1 - \frac{1}{2t}}$ と $\left(1 + \dfrac{1}{t}\right)^t$ の大小を判定し，その結果が正しいことを示せ。

## 答え

(1) $\left(1 + \dfrac{1}{t}\right)^t < e$。正しいことの証明は [Solution.lean](Solution.lean) の `part1`。

(2) $e^{1 - \frac{1}{2t}} < \left(1 + \dfrac{1}{t}\right)^t$。正しいことの証明は [Solution.lean](Solution.lean) の `part2`。
