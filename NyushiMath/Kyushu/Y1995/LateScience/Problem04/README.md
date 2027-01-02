# 九州大学 1995年度入試 後期 理系 第4問

右図のように，上部のみが開いている高さ $h$，幅 $b$，奥行 $1$ の直方体容器が水平な台の上に置かれていて，中に水が一杯満たしてある。図の $\mathrm{PQ}$ を軸にして容器をゆっくり回転させ，水を容器の外に流出させる。台と容器の底面とのなす角度を $\theta$ とする。

![水平な台の上に置かれた直方体容器](figure.svg)

（図：水平な台の上に直方体の容器が置かれている。底面は長方形 $\mathrm{PQRS}$ で，その真上の上面の頂点がそれぞれ $\mathrm{P}'$，$\mathrm{Q}'$，$\mathrm{R}'$，$\mathrm{S}'$ である。$\mathrm{PS} = b$，$\mathrm{PP}' = h$，$\mathrm{P}'\mathrm{Q}' = 1$ で，$\mathrm{PQ}$ は底面の左端の辺（奥行の方向）である。）

(1) 容器に残っている水の体積 $V$ を $\theta$，$b$，$h$ を用いて表せ。

(2) 時刻 $t$ における角度 $\theta$ が $\theta = \omega t$（$\omega$ は正の定数）で表されるとき，水の流出体積速度 $f = -\dfrac{dV}{dt}$ を求め，$f$ が最大となるときの値を $\omega$，$b$，$h$ を用いて表せ。

## 答え

(1) $0 \leqq \theta < \dfrac{\pi}{2}$ において，$b\tan\theta \leqq h$ のとき $V = bh - \dfrac{b^2}{2}\tan\theta$，$b\tan\theta \geqq h$ のとき $V = \dfrac{h^2}{2\tan\theta}$（$\theta = \dfrac{\pi}{2}$ のとき $V = 0$）

(2) $b\tan\omega t \leqq h$ のとき $f = \dfrac{\omega b^2}{2\cos^2 \omega t}$，$b\tan\omega t \geqq h$ のとき $f = \dfrac{\omega h^2}{2\sin^2 \omega t}$。$f$ は $\tan\omega t = \dfrac{h}{b}$ のとき最大で，最大値は $\dfrac{\omega(b^2 + h^2)}{2}$
