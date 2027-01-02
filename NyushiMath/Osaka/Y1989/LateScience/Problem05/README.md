# 大阪大学 1989年度入試 後期 理系 第5問

$t$ は実数とし，$xy$ 平面において曲線 $y = e^{-|x|}$，$2$ 直線 $x = t$，$x = t + 1$，および $x$ 軸によって囲まれる図形を $y$ 軸のまわりに回転して得られる立体の体積を $V(t)$ とする。

(1) $V(t)$ を求めよ。

(2) $V(t)$ の最大値を求めよ。

## 答え

(1)

$$
  V(t) = \begin{cases}
    2\pi\{(t - 1)e^t - te^{t+1}\} & (t \leqq -1) \\
    2\pi\{1 + (t - 1)e^t\} & \left(-1 \leqq t \leqq -\dfrac{1}{2}\right) \\
    2\pi\{1 - (t + 2)e^{-t-1}\} & \left(-\dfrac{1}{2} \leqq t \leqq 0\right) \\
    2\pi\{(t + 1)e^{-t} - (t + 2)e^{-t-1}\} & (t \geqq 0)
  \end{cases}
$$

(2) $2\pi(e - 1)e^{-\frac{e}{e-1}}$（$t = \dfrac{1}{e - 1}$，$-\dfrac{e}{e - 1}$ のとき）
