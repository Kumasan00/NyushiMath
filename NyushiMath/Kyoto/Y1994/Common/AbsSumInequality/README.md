# 和が0の3数の絶対値の不等式（京都大学 1994年度入試 後期 理系・文系 第1問）

$a + b + c = 0$ を満たす実数 $a$，$b$，$c$ について，$(|a| + |b| + |c|)^2 \geqq 2(a^2 + b^2 + c^2)$ が成り立つことを示せ。また，ここで等号が成り立つのはどんな場合か。

- [後期 理系 第1問](../../LateScience/Problem01/README.md)
- [後期 文系 第1問](../../LateHumanities/Problem01/README.md)

## 答え

前半は証明問題（[Solution.lean](Solution.lean) の `main`）。等号が成り立つのは，$a$，$b$，$c$ のうち少なくとも $1$ つが $0$ の場合（$abc = 0$ の場合）である。
