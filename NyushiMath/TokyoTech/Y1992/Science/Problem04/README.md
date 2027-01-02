# 東京工業大学 1992年度入試 理系 第4問

変数 $0 \leqq x < 1$ の関数 $f(x)$ を次のように定義する。

$$
  f(x) =
  \begin{cases}
    2x & \left(0 \leqq x < \dfrac{1}{2}\right) \\
    2x - 1 & \left(\dfrac{1}{2} \leqq x < 1\right)
  \end{cases}
$$

さらに $f_1(x) = f(x)$ とおき，$f_n(x)$ を $f_n(x) = f(f_{n-1}(x))$ $(n = 2, 3, 4, \ldots)$ と定義する。

(1) $f_3(x)$ のグラフを描き，$f_3(x)$ を式で表せ。

(2) $k$ と $m$ を $1 \leqq k \leqq 2^m - 1$ をみたす自然数とし $p = \dfrac{k}{2^m}$ とおく。極限値

$$
  \lim_{n \to \infty} \frac{f_1(p) + \cdots + f_n(p)}{n}
$$

を求めよ。

## 答え

(1) $\dfrac{j}{8} \leqq x < \dfrac{j + 1}{8}$ $(j = 0, 1, \ldots, 7)$ のとき $f_3(x) = 8x - j$。グラフは，各 $j = 0, 1, \ldots, 7$ について点 $\left(\dfrac{j}{8}, 0\right)$ と点 $\left(\dfrac{j + 1}{8}, 1\right)$ を結ぶ傾き $8$ の線分 $8$ 本からなり，各線分の下端は含み，上端は含まない。

![f_3(x) のグラフ](answer-1.svg)

(2) $0$
