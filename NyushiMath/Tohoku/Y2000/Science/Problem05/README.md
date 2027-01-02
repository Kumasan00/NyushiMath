# 東北大学 2000年度入試 理系 第5問

$0 < t < 1$ として，頂点が $\mathrm{O}(0, 0)$，$\mathrm{A}(t, 0)$，$\mathrm{B}(0, 1)$ である三角形と，頂点が $\mathrm{O}$，$\mathrm{P}(1 - t, 0)$，$\mathrm{Q}(1 - t, 1 - t)$，$\mathrm{R}(0, 1 - t)$ である正方形の共通部分の面積を $S$ とするとき，$S$ を $t$ の式で表せ。また，$S$ を最大にする $t$ の値を求めよ。

## 答え

$$
  S = \begin{cases}
    \dfrac{t - t^3}{2} & \left(0 < t \leqq \dfrac{1}{2}\right) \\
    \dfrac{-t^4 - 3t^2 + 4t - 1}{2t} & \left(\dfrac{1}{2} \leqq t \leqq \dfrac{\sqrt{5} - 1}{2}\right) \\
    (1 - t)^2 & \left(\dfrac{\sqrt{5} - 1}{2} \leqq t < 1\right)
  \end{cases}
$$

$S$ を最大にする $t$ の値は $t = \sqrt{\dfrac{\sqrt{21} - 3}{6}}$
