# 大阪大学 2023年度入試 理系 第3問

$\mathrm{P}$ を座標平面上の点とし，点 $\mathrm{P}$ の座標を $(a, b)$ とする。$-\pi \leqq t \leqq \pi$ の範囲にある実数 $t$ のうち，曲線 $y = \cos x$ 上の点 $(t, \cos t)$ における接線が点 $\mathrm{P}$ を通るという条件をみたすものの個数を $N(\mathrm{P})$ とする。$N(\mathrm{P}) = 4$ かつ $0 < a < \pi$ をみたすような点 $\mathrm{P}$ の存在範囲を座標平面上に図示せよ。

## 答え

次の $2$ つの領域を合わせたもの

- $0 < x < \dfrac{\pi}{2}$ かつ $\cos x < y < \dfrac{\pi}{2} - x$
- $\dfrac{\pi}{2} < x < \pi$ かつ $\dfrac{\pi}{2} - x < y < \cos x$ かつ $y \geqq -1$

境界のうち，直線 $y = -1$ 上の $1 + \dfrac{\pi}{2} < x < \pi$ の部分だけを含み，ほかの境界（直線 $x = 0$，直線 $y = \dfrac{\pi}{2} - x$，曲線 $y = \cos x$ 上の部分と，点 $\left(\dfrac{\pi}{2}, 0\right)$，$\left(1 + \dfrac{\pi}{2}, -1\right)$，$(\pi, -1)$）は含まない。

![点 P の存在範囲の図](answer.svg)
