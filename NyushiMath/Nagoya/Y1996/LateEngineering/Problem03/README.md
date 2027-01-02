# 名古屋大学 1996年度入試 後期 工学部 第3問

$y = x^2$ で表される放物線を $y$ 軸回りに回転させて同じ形の容器を $2$ つ作る。これらの容器 $\mathrm{A}$，$\mathrm{B}$ を図に示すように，上下に配置する。容器 $\mathrm{A}$ の底には小さな穴があいており，底から流出した水が容器 $\mathrm{B}$ にたまる。時刻 $t = 0$ のとき，容器 $\mathrm{A}$ の水の深さは $H$ であり，容器 $\mathrm{B}$ は空であった。容器 $\mathrm{A}$ の水の体積の減少の割合は，毎秒 $kh_a$（$k$ は定数，$h_a$ は容器 $\mathrm{A}$ の水の深さ）であるものと仮定する。水が容器 $\mathrm{A}$ から容器 $\mathrm{B}$ に到達するまでの時間は無視する。次の問いに答えよ。

![上下に配置した容器 A，B](figure.svg)

（図：$y$ 軸を鉛直上向きにとる。高さ $H$ の容器 $\mathrm{A}$ の真下に，同じ高さ $H$ の容器 $\mathrm{B}$ がある。それぞれの底から水面までの高さが，容器 $\mathrm{A}$ では $h_a$，容器 $\mathrm{B}$ では $h_b$ である。）

(1) $t$ 秒後の容器 $\mathrm{A}$ の水の深さ $h_a$ を求め，$t$ と $h_a$ の関係を図示せよ。

(2) $t$ 秒後の容器 $\mathrm{B}$ の水の深さ $h_b$ を求め，$t$ と $h_b$ の関係を図示せよ。

(3) 容器 $\mathrm{A}$ と容器 $\mathrm{B}$ の水面の面積の和が最大になるときの時刻 $t$ を求めよ。

## 答え

(1) $0 \leqq t \leqq \dfrac{\pi H}{k}$ のとき $h_a = H - \dfrac{k}{\pi}t$，$t > \dfrac{\pi H}{k}$ のとき $h_a = 0$。グラフは，点 $(0, H)$ と点 $\left(\dfrac{\pi H}{k}, 0\right)$ を結ぶ線分と，それに続く $t$ 軸上の半直線である。

![t と h_a の関係の図](answer-1.svg)

(2) $0 \leqq t \leqq \dfrac{\pi H}{k}$ のとき $h_b = \sqrt{H^2 - \left(H - \dfrac{k}{\pi}t\right)^2}$，$t > \dfrac{\pi H}{k}$ のとき $h_b = H$。グラフは，原点から点 $\left(\dfrac{\pi H}{k}, H\right)$ まで増加する上に凸の曲線（点 $\left(\dfrac{\pi H}{k}, 0\right)$ を中心とする楕円の $4$ 分の $1$ の弧）と，それに続く半直線 $h_b = H$ である。曲線の接線は，原点では $h_b$ 軸，点 $\left(\dfrac{\pi H}{k}, H\right)$ では直線 $h_b = H$ である。

![t と h_b の関係の図](answer-2.svg)

(3) $t = \dfrac{(2 - \sqrt{2})\pi H}{2k}$
