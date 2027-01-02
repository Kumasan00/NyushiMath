# 東北大学 2022年度入試 理系 第6問

半径 $1$ の円を底面とする高さが $\sqrt{3}$ の直円柱と，半径が $r$ の球を考える。直円柱の底面の円の中心と球の中心が一致するとき，直円柱の内部と球の内部の共通部分の体積 $V(r)$ を求めよ。

## 答え

$$
  V(r) = \begin{cases}
    \dfrac{2}{3}\pi r^3 & (0 < r \leqq 1) \\
    \dfrac{2}{3}\pi\left\{r^3 - (r^2 - 1)\sqrt{r^2 - 1}\right\} & (1 \leqq r \leqq \sqrt{3}) \\
    \pi\left\{\sqrt{3}(r^2 - 1) - \dfrac{2}{3}(r^2 - 1)\sqrt{r^2 - 1}\right\} & (\sqrt{3} \leqq r \leqq 2) \\
    \sqrt{3}\pi & (r \geqq 2)
  \end{cases}
$$
