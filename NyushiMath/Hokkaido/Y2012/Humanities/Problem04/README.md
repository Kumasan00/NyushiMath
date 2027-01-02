# 北海道大学 2012年度入試 文系 第4問

$\mathrm{A}$ と $\mathrm{B}$ の $2$ チームが試合を行い，どちらかが先に $k$ 勝するまで試合をくり返す。各試合で $\mathrm{A}$ が勝つ確率を $p$，$\mathrm{B}$ が勝つ確率を $q$ とし，$p + q = 1$ とする。$\mathrm{A}$ が $\mathrm{B}$ より先に $k$ 勝する確率を $P_k$ とおく。

(1) $P_2$ を $p$ と $q$ で表せ。

(2) $P_3$ を $p$ と $q$ で表せ。

(3) $\dfrac{1}{2} < q < 1$ のとき，$P_3 < P_2$ であることを示せ。

(1)(2) が理系 第5問 (1)(2) と共通。(3) は文系のみの設問。[理系 第5問](../../Science/Problem05/README.md)・[共通の Lean ファイル](../../Common/FirstToKWins/Solution.lean)

## 答え

(1) $P_2 = p^2(1 + 2q)$

(2) $P_3 = p^3(1 + 3q + 6q^2)$

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
