# 北海道大学 1986年度入試 理I系 第4問

自然数 $n$ に対して，方程式 $y = \log\dfrac{x}{n}$ の表す曲線を $C_n$，原点 $\mathrm{O}$ から $C_n$ に引いた接線の接点を $\mathrm{A}_n$ とする。ただし，$\log$ は自然対数。

(1) $\mathrm{A}_n$ は，$n$ に関係のない定直線上に等間隔で並んでいることを示し，その定直線と間隔を求めよ。

(2) 線分 $\mathrm{OA}_n$，曲線 $C_n$ および $x$ 軸で囲まれる部分の面積を求めよ。

(1) が理II・III系 第3問 (2) と共通。(2) は理I系のみの設問。[理II・III系 第3問](../../ScienceIIAndIII/Problem03/README.md)・[共通の Lean ファイル](../../Common/LogTangentPoints/Solution.lean)

## 答え

(1) 定直線上に等間隔で並んでいることは証明問題（[Solution.lean](Solution.lean) の `part1`）。定直線は $y = 1$，間隔は $e$。

(2) $\dfrac{(e - 2)n}{2}$
