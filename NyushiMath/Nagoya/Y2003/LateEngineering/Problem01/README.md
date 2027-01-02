# 名古屋大学 2003年度入試 後期 工学部 第1問

座標平面上に，原点 $\mathrm{O}$，点 $\mathrm{A}_0(l_0, 0)$，$\mathrm{O}$ からの距離が $l_0$ である点 $\mathrm{B}_0$（この点の $y$ 座標は正の値とする）の $3$ 点からなる二等辺三角形 $\mathrm{OA}_0\mathrm{B}_0$ を考える。ここで，$\angle\mathrm{A}_0\mathrm{OB}_0 = 2\theta$ とする。この二等辺三角形 $\mathrm{OA}_0\mathrm{B}_0$ に内接する円の中心を $\mathrm{I}_0$ とし，半径を $r_0$ とする。この円に外接する台形 $\mathrm{A}_0\mathrm{B}_0\mathrm{A}_1\mathrm{B}_1{}'$ を考え（点 $\mathrm{A}_1$ は辺 $\mathrm{OB}_0$ 上，点 $\mathrm{B}_1{}'$ は辺 $\mathrm{OA}_0$ 上にあるものとする），辺 $\mathrm{OB}_0$ に関して点 $\mathrm{B}_1{}'$ を対称移動した点を $\mathrm{B}_1$ とおく。つぎに $\triangle\mathrm{OA}_1\mathrm{B}_1$ の内接円を描き，その中心を $\mathrm{I}_1$，半径を $r_1$ とする。同様の作業を $n$ 回繰り返してできる $\triangle\mathrm{OA}_n\mathrm{B}_n$ およびその内接円（中心を $\mathrm{I}_n$，半径を $r_n$ とする）を考える（下図参照）。ここで，辺 $\mathrm{OA}_n$ の長さを $l_n$ とする。つぎの各問に答えよ。

![二等辺三角形の列とその内接円](figure.svg)

（図：$x$ 軸の正の部分に $\mathrm{A}_0(l_0, 0)$ と $\mathrm{B}_1{}'$，第 $1$ 象限に $\mathrm{B}_0$ があり，$\triangle\mathrm{OA}_0\mathrm{B}_0$ の内接円（中心 $\mathrm{I}_0$）に，$\mathrm{A}_0\mathrm{B}_0$ と平行な線分 $\mathrm{B}_1{}'\mathrm{A}_1$ が接している。$\mathrm{A}_0$，$\mathrm{B}_0$，$\mathrm{B}_1{}'$，$\mathrm{A}_1$ に等しい角の印が付いている。$\triangle\mathrm{OA}_1\mathrm{B}_1$ は直線 $\mathrm{OB}_0$ の $\mathrm{A}_0$ と反対側にあり，その内接円（中心 $\mathrm{I}_1$）に，辺 $\mathrm{OA}_1$ 上の $\mathrm{B}_2{}'$ と辺 $\mathrm{OB}_1$ 上の $\mathrm{A}_2$ を結ぶ線分が接している。以下同様に，$\mathrm{O}$ のまわりに反時計回りに $2\theta$ ずつ回りながら小さくなる三角形と内接円が並ぶ。）

(1) $r_0$ を $l_0$ および $\theta$ を用いて表せ。

(2) $l_n$ を $l_0$，$\theta$ および $n$ を用いて表せ。

(3) 点 $\mathrm{A}_n$ の座標 $(x_n, y_n)$ を $l_0$，$\theta$ および $n$ を用いて表せ。

(4) $\triangle\mathrm{OA}_n\mathrm{B}_n$ の内接円の面積 $S_n$ を $l_0$，$\theta$ および $n$ を用いて表せ。

(5) $\displaystyle\lim_{n \to \infty} \sum_{i=0}^{n} S_i$ を $l_0$ および $\theta$ を用いて表せ。

## 答え

(1) $r_0 = l_0 (1 - \sin\theta)\tan\theta$

(2) $l_n = l_0 \left(\dfrac{1 - \sin\theta}{1 + \sin\theta}\right)^n$

(3) $(x_n, y_n) = \left(l_0 \left(\dfrac{1 - \sin\theta}{1 + \sin\theta}\right)^n \cos 2n\theta, \ l_0 \left(\dfrac{1 - \sin\theta}{1 + \sin\theta}\right)^n \sin 2n\theta\right)$

(4) $S_n = \pi l_0^2 (1 - \sin\theta)^2 \tan^2\theta \left(\dfrac{1 - \sin\theta}{1 + \sin\theta}\right)^{2n}$

(5) $\dfrac{\pi l_0^2}{4}\sin\theta\cos^2\theta$
