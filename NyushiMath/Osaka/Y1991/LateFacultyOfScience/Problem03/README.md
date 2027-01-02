# 大阪大学 1991年度入試 後期 理学部 第3問

$C$ を $xy$ 平面の原点 $\mathrm{O}$ を中心とする半径 $1$ の円 $x^2 + y^2 = 1$ とする。$\alpha$ は $0 < \alpha < \dfrac{\pi}{2}$ をみたすものとする。$0 \leqq \theta \leqq \dfrac{\pi}{2} - \alpha$ に対して $C$ 上に $2$ 点

$$
  \mathrm{P}_1 = (\cos\theta, \sin\theta), \quad \mathrm{P}_2 = (\cos(\theta + \alpha), \sin(\theta + \alpha))
$$

をとる。$\mathrm{P}_1$ と原点 $\mathrm{O}$ を通り $x$ 軸を軸とする放物線を $D_1$ とし，$\mathrm{P}_2$ と $\mathrm{O}$ を通り $x$ 軸を軸にもつ放物線を $D_2$ とする。ただし，$\mathrm{P}_1$ が $x$ 軸上にあるときは $D_1$ として $x$ 軸の $x \geqq 0$ の部分をとり，$\mathrm{P}_2$ が $y$ 軸上にあるときは $D_2$ として $y$ 軸をとる。

第 $1$ 象限に含まれる円弧 $\overset{\frown}{\mathrm{P}_1 \mathrm{P}_2}$ と $D_1$，$D_2$ で囲まれる図形を，$y$ 軸の周りに $1$ 回転してできる回転体の体積を $V(\theta)$ とおく。

![円弧と 2 つの放物線で囲まれる図形](figure.svg)

（図：原点 $\mathrm{O}$ を中心とする半径 $1$ の円と，$\mathrm{O}$ を頂点とし $x$ 軸を軸とする，右に開いた $2$ つの放物線。第 $1$ 象限で，$\mathrm{P}_1$ を通る放物線が下側，$\mathrm{P}_2$ を通る放物線が上側にあり，この $2$ つの放物線の $\mathrm{O}$ からそれぞれ $\mathrm{P}_1$，$\mathrm{P}_2$ までの部分と，円弧 $\overset{\frown}{\mathrm{P}_1 \mathrm{P}_2}$ で囲まれる図形に影がついている。）

(1) 第 $2$ 次導関数 $f''(\theta) \geqq 0$ をみたす $f(\theta)$ がとれて

$$
  V(\theta) = f(\theta) - f(\theta + \alpha)
$$

と表されることを示せ。

(2) $\theta$ が区間 $0 \leqq \theta \leqq \dfrac{\pi}{2} - \alpha$ を動くとき，$V(\theta)$ の最大値と最小値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 最大値 $\pi\left(\dfrac{4}{5}\sin\alpha - \dfrac{2}{15}\sin^3\alpha\right)$（$\theta = 0$ のとき），最小値 $\pi\left(\dfrac{2}{3} - \dfrac{4}{5}\cos\alpha + \dfrac{2}{15}\cos^3\alpha\right)$（$\theta = \dfrac{\pi}{2} - \alpha$ のとき）
