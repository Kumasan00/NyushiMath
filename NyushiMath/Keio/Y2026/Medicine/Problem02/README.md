# 慶應義塾大学 2026年度入試 医学部 第2問

以下の文章の空欄に適切な数または式を入れて文章を完成させなさい。ただし，空欄 (え)，(く)，(け) には $n$ の式を入れ，それ以外の空欄には数を入れなさい。

袋が $1$ つ，赤玉 $4$ 個と白玉 $2$ 個が用意されている。$2$ 個以上の玉が袋に入った状態に対して，操作 $\mathrm{T}$ の手順を次のように定める。

> 操作 $\mathrm{T}$：袋から玉を $2$ 個同時に取り出し，それらが $2$ 個とも赤玉である場合には袋に戻さず，それ以外の場合には $2$ 個とも袋に戻す。

$n$ を自然数とする。赤玉 $4$ 個と白玉 $2$ 個が袋に入った状態から始めて，操作 $\mathrm{T}$ を $n$ 回施し終えたときに，袋に入っている赤玉の個数を $a_n$ とする。$a_n=4$ である確率を $p_n$ とし，$a_n=2$ である確率を $q_n$ とする。

(1) 次の関係式

$$
  p_{n+1}=\boxed{\text{(あ)}}p_n, \quad q_{n+1}=\boxed{\text{(い)}}p_n+\boxed{\text{(う)}}q_n
$$

が成り立つ。よって，$n$ を用いて

$$
  p_n=\boxed{\text{(え)}}, \quad q_n=\boxed{\text{(お)}}\left\{(\boxed{\text{(か)}})^n-(\boxed{\text{(き)}})^n\right\}
$$

と表される。ただし，$\boxed{\text{(か)}}>\boxed{\text{(き)}}$ とする。したがって，赤玉 $4$ 個と白玉 $2$ 個が袋に入った状態から始めて，操作 $\mathrm{T}$ を $n$ 回施し終えたときに初めて袋の中の赤玉が $0$ 個になる確率は $\boxed{\text{(く)}}$ である。

(2) $X_n$ を

$$
  a_n=4\text{ のとき }6, \quad a_n=2\text{ のとき }3.5, \quad a_n=0\text{ のとき }0
$$

という値をとる確率変数とすると，$X_n$ の期待値は $\boxed{\text{(け)}}$ であり，分散は

$$
  3\left\{\boxed{\text{(こ)}}(\boxed{\text{(さ)}})^n+\boxed{\text{(し)}}(\boxed{\text{(す)}})^n+\boxed{\text{(せ)}}(\boxed{\text{(そ)}})^n\right\}
$$

である。ただし，$\boxed{\text{(さ)}}>\boxed{\text{(す)}}>\boxed{\text{(そ)}}$ とする。

(3) $N$ を自然数とする。赤玉 $4$ 個と白玉 $2$ 個が袋に入った状態から始めて操作 $\mathrm{T}$ を $N$ 回施す。操作 $\mathrm{T}$ を $n$ 回（ただし $1\leqq n\leqq N$）施し終えたときに初めて袋の中の赤玉が $0$ 個になった場合に，$2^{N-n}$ 点を得るというゲームを考える。ただし，操作 $\mathrm{T}$ を $N$ 回施し終えたときに，袋の中に赤玉が $1$ 個以上入っている場合の得点は $0$ 点とする。このゲームの得点の期待値は，

$$
  \boxed{\text{(た)}}\left\{(\boxed{\text{(ち)}})^N+\boxed{\text{(つ)}}(\boxed{\text{(て)}})^N+\boxed{\text{(と)}}(\boxed{\text{(な)}})^N\right\}
$$

である。ただし，$\boxed{\text{(ち)}}>\boxed{\text{(て)}}>\boxed{\text{(な)}}$ とする。

## 答え

(1) $p_{n+1}=\dfrac{3}{5}p_n$，$q_{n+1}=\dfrac{2}{5}p_n+\dfrac{5}{6}q_n$。$p_n=\left(\dfrac{3}{5}\right)^n$，$q_n=\dfrac{12}{7}\left\{\left(\dfrac{5}{6}\right)^n-\left(\dfrac{3}{5}\right)^n\right\}$。初めて赤玉が $0$ 個になる確率は $\dfrac{2}{7}\left\{\left(\dfrac{5}{6}\right)^{n-1}-\left(\dfrac{3}{5}\right)^{n-1}\right\}$。

(2) 期待値は $6\left(\dfrac{5}{6}\right)^n$。分散は $3\left\{7\left(\dfrac{5}{6}\right)^n-12\left(\dfrac{25}{36}\right)^n+5\left(\dfrac{3}{5}\right)^n\right\}$。

(3) $\dfrac{2}{49}\left\{2^N-6\left(\dfrac{5}{6}\right)^N+5\left(\dfrac{3}{5}\right)^N\right\}$。
