# 九州大学 1995年度入試 後期 理系 第2問

$\theta$ が $0 \leqq \theta \leqq 2\pi$ の範囲を動くとき

$$
  \begin{pmatrix} x \\ y \end{pmatrix} = \begin{pmatrix} \dfrac{1}{\sqrt{2}} & -\dfrac{1}{\sqrt{2}} \\[2ex] \dfrac{1}{\sqrt{2}} & \dfrac{1}{\sqrt{2}} \end{pmatrix} \begin{pmatrix} 2\cos\theta \\ \sin\theta \end{pmatrix}
$$

を満たす点 $(x, y)$ がえがく曲線を $C$ とし，

$$
  \begin{pmatrix} x \\ y \end{pmatrix} = \begin{pmatrix} -\dfrac{1}{\sqrt{2}} & -\dfrac{1}{\sqrt{2}} \\[2ex] \dfrac{1}{\sqrt{2}} & -\dfrac{1}{\sqrt{2}} \end{pmatrix} \begin{pmatrix} 2\cos\theta \\ \sin\theta \end{pmatrix}
$$

を満たす点 $(x, y)$ がえがく曲線を $C'$ とする。

(1) 曲線 $C$ と曲線 $C'$ の概形をかけ。

(2) 曲線 $C$ で囲まれた図形と $C'$ で囲まれた図形との共通部分を直線 $y = x$ のまわりに回転させてできる立体の体積を求めよ。

## 答え

(1) $C$ は原点を中心とし，直線 $y = x$ 上に長軸（長さ $4$），直線 $y = -x$ 上に短軸（長さ $2$）をもつ楕円 $5x^2 - 6xy + 5y^2 = 8$。長軸の両端は $(\sqrt{2}, \sqrt{2})$，$(-\sqrt{2}, -\sqrt{2})$，短軸の両端は $\left(\dfrac{\sqrt{2}}{2}, -\dfrac{\sqrt{2}}{2}\right)$，$\left(-\dfrac{\sqrt{2}}{2}, \dfrac{\sqrt{2}}{2}\right)$ である。$C'$ は $C$ を原点のまわりに $90^\circ$ 回転した楕円 $5x^2 + 6xy + 5y^2 = 8$ で，長軸は直線 $y = -x$ 上，短軸は直線 $y = x$ 上にある。$C$ と $C'$ は座標軸上の $4$ 点 $\left(\pm\dfrac{2\sqrt{10}}{5}, 0\right)$，$\left(0, \pm\dfrac{2\sqrt{10}}{5}\right)$ で交わる。

![曲線 C と C' の概形](answer-1.svg)

(2) $\dfrac{8(10 - 3\sqrt{5})}{15}\pi$
