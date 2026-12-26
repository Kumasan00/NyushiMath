# 東京大学 2022年度入試 文科 第4問

$\mathrm{O}$ を原点とする座標平面上で考える。$0$ 以上の整数 $k$ に対して，ベクトル $\overrightarrow{v_k}$ を

$$
  \overrightarrow{v_k} = \left(\cos\frac{2k\pi}{3}, \sin\frac{2k\pi}{3}\right)
$$

と定める。投げたとき表と裏がどちらも $\dfrac{1}{2}$ の確率で出るコインを $N$ 回投げて，座標平面上に点 $\mathrm{X}_0$，$\mathrm{X}_1$，$\mathrm{X}_2$，$\ldots$，$\mathrm{X}_N$ を以下の規則 (i)，(ii) に従って定める。

(i) $\mathrm{X}_0$ は $\mathrm{O}$ にある。

(ii) $n$ を $1$ 以上 $N$ 以下の整数とする。$\mathrm{X}_{n-1}$ が定まったとし，$\mathrm{X}_n$ を次のように定める。

- $n$ 回目のコイン投げで表が出た場合，

  $$
    \overrightarrow{\mathrm{OX}_n} = \overrightarrow{\mathrm{OX}_{n-1}} + \overrightarrow{v_k}
  $$

  により $\mathrm{X}_n$ を定める。ただし，$k$ は $1$ 回目から $n$ 回目までのコイン投げで裏が出た回数とする。
- $n$ 回目のコイン投げで裏が出た場合，$\mathrm{X}_n$ を $\mathrm{X}_{n-1}$ と定める。

(1) $N = 5$ とする。$\mathrm{X}_5$ が $\mathrm{O}$ にある確率を求めよ。

(2) $N = 98$ とする。$\mathrm{X}_{98}$ が $\mathrm{O}$ にあり，かつ，表が $90$ 回，裏が $8$ 回出る確率を求めよ。

## 答え

(1) $\dfrac{1}{16}$

(2) $\dfrac{496^3}{2^{98}} = \dfrac{31^3}{2^{86}}$
