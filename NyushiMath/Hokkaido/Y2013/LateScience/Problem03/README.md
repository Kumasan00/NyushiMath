# 北海道大学 2013年度入試 後期 理系 第3問

相異なる $3$ 点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ の上を動く点 $\mathrm{P}$ がある。点 $\mathrm{P}$ の $1$ 秒後の位置が以下のルールに従って定まるものとする。

(i) $\mathrm{A}$ にいるときは，確率 $\dfrac{1}{3}$ で $\mathrm{A}$ にとどまるか，確率 $\dfrac{1}{3}$ で $\mathrm{B}$ に移るか，確率 $\dfrac{1}{3}$ で $\mathrm{C}$ に移る。

(ii) $\mathrm{B}$ にいるときは，必ず $\mathrm{C}$ に移る。

(iii) $\mathrm{C}$ にいるときは，確率 $\dfrac{1}{2}$ で $\mathrm{A}$ に移るか，確率 $\dfrac{1}{2}$ で $\mathrm{B}$ に移る。

いま，点 $\mathrm{P}$ が $\mathrm{A}$ からスタートしてこのルールに従って $n$ 秒後に $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ にいる確率をそれぞれ $a_n$，$b_n$，$c_n$ とする。

(1) $a_1$，$b_1$，$c_1$，$a_2$，$b_2$，$c_2$ を求めよ。

(2) $n \geqq 2$ のとき，$a_n$ を $a_{n-1}$，$b_{n-1}$，$c_{n-1}$ を用いて表せ。

(3) $a_n$，$b_n$，$c_n$ を求めよ。

## 答え

(1) $a_1 = b_1 = c_1 = \dfrac{1}{3}$，$a_2 = b_2 = \dfrac{5}{18}$，$c_2 = \dfrac{4}{9}$

(2) $a_n = \dfrac{1}{3}a_{n-1} + \dfrac{1}{2}c_{n-1}$

(3) $a_n = b_n = \dfrac{3}{10} + \dfrac{1}{30}\left(-\dfrac{2}{3}\right)^{n-1}$，$c_n = \dfrac{2}{5} - \dfrac{1}{15}\left(-\dfrac{2}{3}\right)^{n-1} \quad (n = 1, 2, 3, \ldots)$
