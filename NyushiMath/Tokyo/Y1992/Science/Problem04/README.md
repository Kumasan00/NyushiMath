# 東京大学 1992年度入試 理科 第4問

$xyz$ 空間において，$x$ 軸と平行な柱面

$$
  A = \{(x, y, z) \mid y^2 + z^2 = 1, \ x, y, z \text{ は実数}\}
$$

から，$y$ 軸と平行な柱面

$$
  B = \left\{(x, y, z) \;\middle|\; x^2 - \sqrt{3}xz + z^2 = \frac{1}{4}, \ x, y, z \text{ は実数}\right\}
$$

により囲まれる部分を切り抜いた残りの図形を $C$ とする。図形 $C$ の展開図をえがけ。ただし点 $(0, 1, 0)$ を通り $x$ 軸と平行な直線に沿って $C$ を切り開くものとする。

## 答え

柱面 $A$ 上の点 $(x, \cos\theta, \sin\theta)$ $(0 \leqq \theta \leqq 2\pi)$ を $\theta x$ 平面の点 $(\theta, x)$ に対応させて展開すると，$A$ の展開図は $x$ 軸方向に限りなくのびる帯 $0 \leqq \theta \leqq 2\pi$ になる。$C$ の展開図は，この帯から $2$ つの正弦曲線 $x = \sin\left(\theta + \dfrac{\pi}{6}\right)$，$x = \sin\left(\theta - \dfrac{\pi}{6}\right)$ の間にある部分を切り抜いた残りである。

- $2$ 曲線は $2$ 点 $\left(\dfrac{\pi}{2}, \dfrac{\sqrt{3}}{2}\right)$，$\left(\dfrac{3\pi}{2}, -\dfrac{\sqrt{3}}{2}\right)$ で交わる。残りは $2$ 曲線の両方の上側にある部分と両方の下側にある部分からなり，この $2$ 点だけでつながる。
- 切り開いた線にあたる帯の両端 $\theta = 0$，$\theta = 2\pi$ では，$-\dfrac{1}{2} < x < \dfrac{1}{2}$ の部分が切り抜かれる。

![図形 C の展開図](answer.svg)
