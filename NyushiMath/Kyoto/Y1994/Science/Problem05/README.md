# 京都大学 1994年度入試 理系 第5問

$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ の $3$ 人が色のついた札を $1$ 枚ずつ持っている。はじめに，$\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ の持っている札の色はそれぞれ赤，白，青である。$\mathrm{A}$ がさいころを投げて，$3$ の倍数の目が出たら $\mathrm{A}$ は $\mathrm{B}$ と持っている札を交換し，その他の目が出たら $\mathrm{A}$ は $\mathrm{C}$ と札を交換する。この試行を $n$ 回繰り返した後に，赤い札を $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ が持っている確率を，それぞれ $a_n$，$b_n$，$c_n$ とする。

(1) $n \geqq 2$ のとき，$a_n$，$b_n$，$c_n$ を $a_{n-1}$，$b_{n-1}$，$c_{n-1}$ で表せ。

(2) $a_n$ を求めよ。

## 答え

(1) $a_n = \dfrac{1}{3}b_{n-1} + \dfrac{2}{3}c_{n-1}$，$b_n = \dfrac{1}{3}a_{n-1} + \dfrac{2}{3}b_{n-1}$，$c_n = \dfrac{2}{3}a_{n-1} + \dfrac{1}{3}c_{n-1}$

(2) $n$ が奇数のとき $a_n = \dfrac{1}{3} - \left(\dfrac{1}{3}\right)^{\frac{n+1}{2}}$，$n$ が偶数のとき $a_n = \dfrac{1}{3} + \dfrac{2}{3}\left(\dfrac{1}{3}\right)^{\frac{n}{2}}$
