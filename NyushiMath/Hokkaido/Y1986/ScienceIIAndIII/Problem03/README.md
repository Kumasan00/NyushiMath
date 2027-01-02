# 北海道大学 1986年度入試 理II・III系 第3問

自然数 $n$ に対して，方程式 $y = \log\dfrac{x}{n}$ の表す曲線を $C_n$，原点 $\mathrm{O}$ から $C_n$ に引いた接線の接点を $\mathrm{A}_n$ とする。ただし，$\log$ は自然対数。

(1) 曲線 $C_2$，$x$ 軸および $2$ 直線 $x = \dfrac{1}{2}$，$x = 4$ によって囲まれる部分の面積を求めよ。

(2) $\mathrm{A}_n$ は，$n$ に関係のない定直線上に等間隔で並んでいることを示し，その定直線と間隔を求めよ。

(2) が理I系 第4問 (1) と共通。(1) は理II・III系のみの設問。[理I系 第4問](../../ScienceI/Problem04/README.md)・[共通の Lean ファイル](../../Common/LogTangentPoints/Solution.lean)

## 答え

(1) $3\log 2 - \dfrac{1}{2}$

(2) 定直線上に等間隔で並んでいることは証明問題（[Solution.lean](Solution.lean) の `part2`）。定直線は $y = 1$，間隔は $e$。
