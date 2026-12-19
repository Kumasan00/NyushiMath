# 日本医科大学 2025年度入試 後期 医学部 第3問

$\mathrm{O}$ を原点とする座標平面において，曲線 $C$ を次で定める。

$$
  C:x^2+2y^2=2 \quad (x>0,\ y<0)
$$

曲線 $C$ 上の点を $\mathrm{P}(\sqrt{2}\cos\theta,-\sin\theta)$（ただし，$0<\theta<\dfrac{\pi}{2}$）とおき，点 $\mathrm{P}$ における曲線 $C$ の法線を $L_\theta$ とおく。また，連立不等式

$$
  \begin{cases}
    0\leqq x\leqq\dfrac{1}{4}\\
    0\leqq y
  \end{cases}
$$

によって定まる座標平面上の領域を $R$ とおく。点 $\mathrm{P}$ が曲線 $C$ 上を動くとき，法線 $L_\theta$ と $R$ の共通部分からなる線分が通過する領域を $D$ とおく。このとき，以下の各問いに答えよ。

(1) 法線 $L_\theta$ の方程式を次の形で表すとき，空欄に適する $\theta$ の式を求めよ。答えのみでよい。

$$
  y=\boxed{\text{ア}}x+\boxed{\text{イ}}
$$

(2) $k$ を $0<k<1$ を満たす定数とする。関数 $f(\theta)=-k\tan\theta+\sin\theta$（$0<\theta<\dfrac{\pi}{2}$）に対して，$\theta$ の方程式 $f'(\theta)=0$ の解を $\alpha$ とし，$\theta$ の方程式 $f(\theta)=0$ の解を $\beta$ とする。このとき，$f(\alpha)$ を $k$ を用いて表し，関数 $y=f(\theta)$ のグラフの概形をかけ。ただし，グラフの凹凸は考えなくてよい。

(3) $D$ の概形を図示せよ。また，$D$ の境界を表す方程式を図中に記入せよ。

(4) $D$ の面積 $S$ を求めよ。ただし，$D$ の境界の面積は $0$ とみなしてよい。

## 答え

(1) $y=-\sqrt{2}\tan\theta\,x+\sin\theta$。

(2) $f(\alpha)=(1-k^{\frac{2}{3}})^{\frac{3}{2}}$。$\theta\to0+$ で $0$ に近づき，$\theta=\alpha$ まで増加する。その後は減少して $\theta=\beta$ で横軸と交わり，$\theta\to\dfrac{\pi}{2}-$ で $-\infty$ に発散する（図は $k=\dfrac{1}{4}$ の場合）。

![グラフの概形](answer-2.svg)

(3) $0<x\leqq\dfrac{1}{4}$ では，直線 $y=0$ から曲線 $(\sqrt{2}x)^{\frac{2}{3}}+y^{\frac{2}{3}}=1$ までの間（両端を含む）。$x=0$ では $0<y<1$。右端 $x=\dfrac{1}{4}$ では $0\leqq y\leqq\dfrac{\sqrt{2}}{4}$ となる。

![領域 D](answer-3.svg)

(4) $S=\dfrac{3\sqrt{2}}{128}\pi+\dfrac{\sqrt{2}}{32}$。
