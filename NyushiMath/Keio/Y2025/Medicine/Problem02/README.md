# 慶應義塾大学 2025年度入試 医学部 第2問

以下の文章の空欄に適切な数または式を入れて文章を完成させなさい。ただし，空欄 (か)，(そ) には $n$ の式を入れ，それ以外の空欄には数を入れなさい。

袋が $1$ つ，赤玉 $3$ 個，白玉 $3$ 個が用意されている。赤玉が少なくとも $1$ 個袋に入った状態に対して，操作 $\mathrm{T}$ の手順を以下のように定める。

> 操作 $\mathrm{T}$：袋から玉を $1$ 個無作為に取り出し，それが赤玉であれば袋に戻し，白玉であれば袋に戻さない。

$n$ を自然数とする。

(1) 赤玉 $3$ 個と白玉 $3$ 個が袋に入った状態から始めて，操作 $\mathrm{T}$ を $n$ 回施し終えたとき，袋の中に入っている白玉の個数が $3$ 個である確率を $a_n$，$2$ 個である確率を $b_n$，$1$ 個である確率を $c_n$ とする。このとき，次の関係式

$$
  \begin{cases}
    a_{n+1}=\boxed{\text{(あ)}}a_n \\
    b_{n+1}=\boxed{\text{(い)}}a_n+\boxed{\text{(う)}}b_n \\
    c_{n+1}=\boxed{\text{(え)}}b_n+\boxed{\text{(お)}}c_n
  \end{cases}
$$

が成り立つ。これより，$a_n$，$b_n$，$c_n$ をそれぞれ $n$ の式で表すと

$$
  \begin{aligned}
    a_n&=\boxed{\text{(か)}} \\
    b_n&=\boxed{\text{(き)}}\left\{(\boxed{\text{(く)}})^n-(\boxed{\text{(け)}})^n\right\} \\
    c_n&=\boxed{\text{(こ)}}\left\{(\boxed{\text{(さ)}})^{n-1}+\boxed{\text{(し)}}(\boxed{\text{(す)}})^{n-1}+(\boxed{\text{(せ)}})^{n-1}\right\}
  \end{aligned}
$$

である。ただし，$\boxed{\text{(さ)}}>\boxed{\text{(せ)}}$ とする。

(2) 赤玉が少なくとも $1$ 個袋に入った状態に対して，ゲーム $\mathrm{T}$ のルールを以下のように定める。

> ゲーム $\mathrm{T}$：操作 $\mathrm{T}$ を $1$ 回施し，その結果，白玉が $3$ 個袋に入っている場合に限り $1$ 点を得る。

赤玉 $3$ 個と白玉 $3$ 個が袋に入った状態から始めて，ゲーム $\mathrm{T}$ を $n$ 回行い終えたとき，$1$ 回目から $n$ 回目までに得た点の合計を $X_n$ とし，$Y_n=2^{X_n}$ と定める。このとき，$Y_n$ の期待値は $\boxed{\text{(そ)}}$ であり，分散は $\boxed{\text{(た)}}2^{n-1}+\boxed{\text{(ち)}}n^2+\boxed{\text{(つ)}}n+\boxed{\text{(て)}}$ である。

## 答え

(1) $a_{n+1}=\dfrac{a_n}{2}$，$b_{n+1}=\dfrac{a_n}{2}+\dfrac{3b_n}{5}$，$c_{n+1}=\dfrac{2b_n}{5}+\dfrac{3c_n}{4}$。また，

$$
  \begin{aligned}
    a_n&=\left(\frac{1}{2}\right)^n, \\
    b_n&=5\left\{\left(\frac{3}{5}\right)^n-\left(\frac{1}{2}\right)^n\right\}, \\
    c_n&=4\left\{\left(\frac{3}{4}\right)^{n-1}-2\left(\frac{3}{5}\right)^{n-1}+\left(\frac{1}{2}\right)^{n-1}\right\}.
  \end{aligned}
$$

(2) 期待値は $\dfrac{n}{2}+1$，分散は $3\cdot 2^{n-1}-\dfrac{n^2}{4}-n-\dfrac{3}{2}$。
