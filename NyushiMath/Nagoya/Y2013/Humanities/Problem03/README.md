# 名古屋大学 2013年度入試 文系 第3問

$k$，$m$，$n$ は整数とし，$n \geqq 1$ とする。${}_m\mathrm{C}_k$ を二項係数として，$S_k(n)$，$T_m(n)$ を以下のように定める。

$$
  S_k(n) = 1^k + 2^k + 3^k + \cdots + n^k, \quad S_k(1) = 1 \quad (k \geqq 0)
$$

$$
  T_m(n) = {}_m\mathrm{C}_1 S_1(n) + {}_m\mathrm{C}_2 S_2(n) + {}_m\mathrm{C}_3 S_3(n) + \cdots + {}_m\mathrm{C}_{m-1} S_{m-1}(n) = \sum_{k=1}^{m-1} {}_m\mathrm{C}_k S_k(n) \quad (m \geqq 2)
$$

(1) $T_m(1)$ と $T_m(2)$ を求めよ。

(2) 一般の $n$ に対して $T_m(n)$ を求めよ。

(3) $p$ が $7$ 以上の素数のとき，$S_1(p - 1)$，$S_2(p - 1)$，$S_3(p - 1)$，$S_4(p - 1)$ は $p$ の倍数であることを示せ。

(1)(2) が理系 第3問 (1)(2) と共通。(3) は $p$，$k$ の範囲が理系と異なる。[理系 第3問](../../Science/Problem03/README.md)・[共通の Lean ファイル](../../Common/PowerSumBinomial/Solution.lean)

## 答え

(1) $T_m(1) = 2^m - 2$，$T_m(2) = 3^m - 3$

(2) $T_m(n) = (n + 1)^m - (n + 1)$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
