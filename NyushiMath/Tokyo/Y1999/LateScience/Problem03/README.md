# 東京大学 1999年度入試 後期 理科 第3問

座標平面上にある $2$ つの四角形 $\mathrm{ABCD}$ と $\mathrm{A}'\mathrm{B}'\mathrm{C}'\mathrm{D}'$ が相似であるとは，対応する $4$ つの頂点における内角がそれぞれ等しく，かつ対応する辺の長さの比がすべて等しいこととする。このとき

$$
  \square\mathrm{ABCD} \backsim \square \mathrm{A}'\mathrm{B}'\mathrm{C}'\mathrm{D}'
$$

と書く。ただし，四角形 $\mathrm{ABCD}$ と書くときには，$4$ つの頂点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$，$\mathrm{D}$ は図のようにつねに時計と反対回りに並んでいるものとし，また四角形は周および内部を込めて考えるものとする。

![四角形 ABCD の図](figure.svg)

（図：四角形 $\mathrm{ABCD}$。左上の $\mathrm{A}$ から，左下の $\mathrm{B}$，右下の $\mathrm{C}$，右上の $\mathrm{D}$ と，頂点が時計と反対回りに並ぶ。）

四角形 $\mathrm{A}_0\mathrm{B}_0\mathrm{C}_0\mathrm{D}_0$ が与えられたとき，この四角形から出発して，任意の整数 $n$ に対して四角形 $\mathrm{A}_n\mathrm{B}_n\mathrm{C}_n\mathrm{D}_n$ を以下のように帰納的に定める。

(I) $n = 0$ のときは，与えられた四角形 $\mathrm{A}_0\mathrm{B}_0\mathrm{C}_0\mathrm{D}_0$ とする。

(II) $n > 0$ のときは，四角形 $\mathrm{A}_{n-1}\mathrm{B}_{n-1}\mathrm{C}_{n-1}\mathrm{D}_{n-1}$ まで定まったとして，四角形 $\mathrm{A}_n\mathrm{B}_n\mathrm{C}_n\mathrm{D}_n$ を

$$
  \mathrm{A}_n = \mathrm{D}_{n-1}, \quad \mathrm{B}_n = \mathrm{C}_{n-1} \quad \text{かつ} \quad \square \mathrm{A}_n\mathrm{B}_n\mathrm{C}_n\mathrm{D}_n \backsim \square \mathrm{A}_{n-1}\mathrm{B}_{n-1}\mathrm{C}_{n-1}\mathrm{D}_{n-1}
$$

となる四角形として定める。

(III) $n < 0$ のときは，$0, -1, \ldots$ と負の向きに進んで，四角形 $\mathrm{A}_{n+1}\mathrm{B}_{n+1}\mathrm{C}_{n+1}\mathrm{D}_{n+1}$ まで定まったとして，四角形 $\mathrm{A}_n\mathrm{B}_n\mathrm{C}_n\mathrm{D}_n$ を

$$
  \mathrm{D}_n = \mathrm{A}_{n+1}, \quad \mathrm{C}_n = \mathrm{B}_{n+1} \quad \text{かつ} \quad \square \mathrm{A}_n\mathrm{B}_n\mathrm{C}_n\mathrm{D}_n \backsim \square \mathrm{A}_{n+1}\mathrm{B}_{n+1}\mathrm{C}_{n+1}\mathrm{D}_{n+1}
$$

となる四角形として定める。

こうして定まった四角形 $\mathrm{A}_n\mathrm{B}_n\mathrm{C}_n\mathrm{D}_n$ を $K_n$ と書くことにする。

さて，座標平面上の $3$ 点

$$
  \mathrm{A}_0(2, 1), \quad \mathrm{B}_0(8, 4), \quad \mathrm{P}(4, 12)
$$

を考える。原点を $\mathrm{O}$ とし，線分 $\mathrm{OP}$ 上に原点以外の $1$ 点 $\mathrm{C}_0$ をとる。点 $\mathrm{A}_0$ から線分 $\mathrm{B}_0\mathrm{C}_0$ に平行にひいた直線と，線分 $\mathrm{OP}$ との交点を $\mathrm{D}_0$ とする。このようにして定まる四角形 $\mathrm{A}_0\mathrm{B}_0\mathrm{C}_0\mathrm{D}_0$ から出発して，上記のようにして得られる四角形の系列

$$
  \ldots, K_{-2}, K_{-1}, K_0, K_1, K_2, \ldots
$$

について考える。

(1) $\angle\mathrm{B}_0\mathrm{OP}$ を求めよ。

(2) 線分 $\mathrm{OP}$ 上のある点 $\mathrm{C}_0$ をえらび，それにより定まる四角形 $\mathrm{A}_0\mathrm{B}_0\mathrm{C}_0\mathrm{D}_0$ から出発して，四角形の系列 $\ldots, K_{-2}, K_{-1}, K_0, K_1, K_2, \ldots$ を作ったところ，ある $0$ でない整数 $n$ が存在して，$K_n = K_0$ となったという。このとき，点 $\mathrm{C}_0$ の座標を求めよ。また，$K_n = K_0$ となる整数 $n$ の値をすべて求めよ。

(3) 線分 $\mathrm{OP}$ 上のある点 $\mathrm{C}_0$ をえらび，それにより定まる四角形 $\mathrm{A}_0\mathrm{B}_0\mathrm{C}_0\mathrm{D}_0$ から出発して，四角形の系列 $\ldots, K_{-2}, K_{-1}, K_0, K_1, K_2, \ldots$ を作ったところ，これら四角形が座標平面から原点を除いた部分を，辺と頂点以外には互いに重なることなく，すき間なくおおったという。このような性質をもつ点 $\mathrm{C}_0$ をすべて求め，それらの座標を記せ。またそれらの場合のおのおのについて，点 $(100, 50)$ が $K_n$ に含まれるような整数 $n$ の値をすべて求めよ。

## 答え

(1) $45^\circ$

(2) $\mathrm{C}_0(2\sqrt{2}, \ 6\sqrt{2})$，$n$ の値は $8$ の倍数すべて

(3) $\mathrm{C}_0\left(2^{\frac{7}{4}}, \ 3 \cdot 2^{\frac{7}{4}}\right)$ のとき $n = 15, 16$，$\mathrm{C}_0\left(2^{\frac{5}{4}}, \ 3 \cdot 2^{\frac{5}{4}}\right)$ のとき $n = -17, -16$
