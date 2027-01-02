# 九州大学 1997年度入試 理系 第5問 [ス]

次の問 $\boxed{\text{サ}}$，$\boxed{\text{シ}}$，$\boxed{\text{ス}}$ より $1$ 問を選択して解答しなさい。

正の数 $c$ の $k$ 乗根 $\sqrt[k]{c}$（$k$ は $2$ 以上の整数）の近似値を求めるため

$$
  f(x) = x^k - c, \quad g(x) = x - \frac{f(x)}{f'(x)} \quad (x > 0)
$$

とおき，

$$
  \sqrt[k]{c} < a_1, \quad a_{n+1} = g(a_n), \quad (n = 1, 2, 3, \ldots)
$$

とする。

(1) $\sqrt[k]{c} < a_n$ ならば，$\sqrt[k]{c} < a_{n+1} < a_n$ を示せ。

(2) $k = 3$ のとき，$\sqrt[3]{c} < a_n$ ならば，$a_{n+1} - \sqrt[3]{c} < \dfrac{1}{\sqrt[3]{c}}\left(a_n - \sqrt[3]{c}\right)^2$ を示せ。

(3) $k = 3$，$c = 2$，$a_1 = 1.3$ のとき，$a_5 - \sqrt[3]{2} < \dfrac{1}{2^5 \cdot 10^{16}}$ を示せ。

ほかの選択問題は [第5問 [サ]](../Problem05A/README.md)，[第5問 [シ]](../Problem05B/README.md)。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
