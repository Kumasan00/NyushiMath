# 日本医科大学 2026年度入試 後期 医学部 第1問

相異なる $3$ 定点 $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ は，ある円周上にこの順序で時計回りに並んでいる。動点 $\mathrm{P}$ は，初めに $\mathrm{A}$ にあり，$1$ から $4$ の目が等確率で出る正四面体でできた $1$ つのさいころを $1$ 回投げたとき，次の規則にしたがって $3$ 定点間を移動する。

［規則 $1$］ $1$ の目が出たら円周上を時計回りに今ある定点の隣の定点に移動する。

［規則 $2$］ $2$，$3$ の目が出たら円周上を反時計回りに今ある定点の隣の定点に移動する。

［規則 $3$］ $4$ の目が出たら移動しない。

$\mathrm{P}$ が初めに $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ にある確率をそれぞれ $a_0$，$b_0$，$c_0$（$a_0=1$，$b_0=0$，$c_0=0$）とし，さいころを $n$（$n=1,2,3,\ldots$）回投げた後に $\mathrm{P}$ が $\mathrm{A}$，$\mathrm{B}$，$\mathrm{C}$ にある確率をそれぞれ $a_n$，$b_n$，$c_n$ とする。

(1) $a_{n+1}$，$b_{n+1}$，$c_{n+1}$ を $a_n$，$b_n$，$c_n$ で表すとき，以下の空欄に適する $1$ 以上の整数を求めよ。ただし，分数は既約分数で求めること。

$$
  \begin{aligned}
    a_{n+1}&=\frac{\boxed{\text{ア}}}{\boxed{\text{イ}}}a_n
      +\frac{\boxed{\text{ウ}}}{\boxed{\text{エ}}}b_n
      +\frac{\boxed{\text{オ}}}{\boxed{\text{カ}}}c_n,\\
    b_{n+1}&=\frac{\boxed{\text{キ}}}{\boxed{\text{ク}}}a_n
      +\frac{\boxed{\text{ケ}}}{\boxed{\text{コ}}}b_n
      +\frac{\boxed{\text{サ}}}{\boxed{\text{シ}}}c_n,\\
    c_{n+1}&=\frac{\boxed{\text{ス}}}{\boxed{\text{セ}}}a_n
      +\frac{\boxed{\text{ソ}}}{\boxed{\text{タ}}}b_n
      +\frac{\boxed{\text{チ}}}{\boxed{\text{ツ}}}c_n
  \end{aligned}
$$

(2) $a_{n+3}$ を $b_n$，$c_n$ を用いずに $a_n$ のみで表せ。答えのみでよい。

(3) $a_{3n}$ を $n$ の式で表せ。答えのみでよい。

(4) 次の不等式を満たす最小の $n$ を求めよ。答えのみでよい。

$$
  |a_{3n}-b_{3n+1}|<\left(\frac{1}{3}\right)^{99}
$$

ただし，$\log_{10}2=0.3010$，$\log_{10}3=0.4771$ とする。

## 答え

(1)

$$
  \begin{aligned}
    a_{n+1}&=\frac{1}{4}a_n+\frac{1}{2}b_n+\frac{1}{4}c_n,\\
    b_{n+1}&=\frac{1}{4}a_n+\frac{1}{4}b_n+\frac{1}{2}c_n,\\
    c_{n+1}&=\frac{1}{2}a_n+\frac{1}{4}b_n+\frac{1}{4}c_n
  \end{aligned}
$$

(2) $a_{n+3}=\dfrac{1}{64}a_n+\dfrac{21}{64}$。

(3) $a_{3n}=\dfrac{1}{3}+\dfrac{2}{3}\left(\dfrac{1}{64}\right)^n$。

(4) $n=27$。
