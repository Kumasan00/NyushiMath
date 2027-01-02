# 九州大学 2002年度入試 文系 第3問 [B]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

次の問いに答えよ。

(1) $n$ を正の整数とする。どんな角度 $\theta$ に対しても

$$
  \cos n\theta = 2\cos\theta\cos(n - 1)\theta - \cos(n - 2)\theta
$$

が成り立つことを示せ。また，ある $n$ 次式 $p_n(x)$ を用いて $\cos n\theta$ は

$$
  \cos n\theta = p_n(\cos\theta)
$$

と表されることを示せ。

(2) $p_n(x)$ は $n$ が偶数ならば偶関数，奇数ならば奇関数になることを示せ。

(3) 整式 $p_n(x)$ の定数項を求めよ。また，$p_n(x)$ の $1$ 次の項の係数を求めよ。

ほかの選択問題は [第3問 [A]](../Problem03A/README.md)，[第3問 [C]](../Problem03C/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 定数項は，$n$ が偶数のとき $(-1)^{\frac{n}{2}}$，$n$ が奇数のとき $0$。$1$ 次の項の係数は，$n$ が偶数のとき $0$，$n$ が奇数のとき $(-1)^{\frac{n-1}{2}}n$
