# 大阪大学 1997年度入試 理系 第5問

関数 $f(\theta) = \sqrt{2}\sin^2\theta + \cos\theta$ に対し，次の条件をみたす正の数 $a$ を考える。

$$
  \begin{cases}
    |\theta| < a \text{ ならば } f(\theta) > 0 \\
    |\theta| = a \text{ ならば } f(\theta) = 0
  \end{cases}
$$

(1) $a$ の値を求めよ。

(2) 曲線 $C$ を媒介変数 $\theta$（$-a \leqq \theta \leqq a$）を用いて

$$
  C :
  \begin{cases}
    x = f(\theta) \\
    y = \sin\theta
  \end{cases}
$$

で定める。$x$ 軸に平行な直線 $y = t$ と曲線 $C$ が共有点をもつような実数 $t$ の範囲を求め，共有点の $x$ 座標を $t$ で表せ。

(3) 曲線 $C$ と $y$ 軸とで囲まれる図形を，$y$ 軸のまわりに $1$ 回転してできる立体の体積を求めよ。

![曲線 C の概形](figure.svg)

（図：曲線 $C$ の概形。$C$ は $x$ 軸に関して対称で，$x \geqq 0$ の範囲にある。$y$ 軸上の $y > 0$ の点から右上にのび，右上の端で折り返すように左下へ向かい，$x$ 軸の正の部分と $1$ 点で交わる。そこから右下へのび，右下の端で折り返すように左上へ向かい，$y$ 軸上の $y < 0$ の点に至る。$x$ 軸との交点の付近では左にくびれている。）

## 答え

(1) $a = \dfrac{3}{4}\pi$

(2) $-1 \leqq t \leqq 1$。共有点の $x$ 座標は，$|t| < \dfrac{\sqrt{2}}{2}$ のとき $x = \sqrt{2}t^2 + \sqrt{1 - t^2}$，$\dfrac{\sqrt{2}}{2} \leqq |t| \leqq 1$ のとき $x = \sqrt{2}t^2 \pm \sqrt{1 - t^2}$（$|t| = 1$ のときは $x = \sqrt{2}$ の $1$ つ）

(3) $\dfrac{14\sqrt{2}}{15}\pi + \dfrac{3\sqrt{2}}{8}\pi^2$
