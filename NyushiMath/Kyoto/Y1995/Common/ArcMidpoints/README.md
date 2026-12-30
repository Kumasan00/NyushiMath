# 弧の2等分点の列（京都大学 1995年度入試 後期 理系・文系 第2問）

$\mathrm{O}$ を中心とする円周上に相異なる $3$ 点 $\mathrm{A}_0$，$\mathrm{B}_0$，$\mathrm{C}_0$ が時計回りの順に置かれている。自然数 $n$ に対し，点 $\mathrm{A}_n$，$\mathrm{B}_n$，$\mathrm{C}_n$ を次の規則で定めていく。

(イ) $\mathrm{A}_n$ は弧 $\mathrm{A}_{n-1}\mathrm{B}_{n-1}$ を $2$ 等分する点である。（ここで弧 $\mathrm{A}_{n-1}\mathrm{B}_{n-1}$ は他の点 $\mathrm{C}_{n-1}$ を含まないほうを考える。以下においても同様である。）

(ロ) $\mathrm{B}_n$ は弧 $\mathrm{B}_{n-1}\mathrm{C}_{n-1}$ を $2$ 等分する点である。

(ハ) $\mathrm{C}_n$ は弧 $\mathrm{C}_{n-1}\mathrm{A}_{n-1}$ を $2$ 等分する点である。

$\angle\mathrm{A}_n\mathrm{O}\mathrm{B}_n$ の大きさを $\alpha_n$ とする。ただし，$\angle\mathrm{A}_n\mathrm{O}\mathrm{B}_n$ は点 $\mathrm{C}_n$ を含まないほうの弧 $\mathrm{A}_n\mathrm{B}_n$ の中心角を表す。

(1) すべての自然数 $n$ に対して $4\alpha_{n+1} - 2\alpha_n + \alpha_{n-1} = 2\pi$ であることを示せ。

(2) すべての自然数 $n$ に対して $\alpha_{n+2} = \dfrac{3}{4}\pi - \dfrac{1}{8}\alpha_{n-1}$ であることを示せ。

(3) $\alpha_{3n}$ を $\alpha_0$ で表せ。

- [後期 理系 第2問](../../LateScience/Problem02/README.md)
- [後期 文系 第2問](../../LateHumanities/Problem02/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\alpha_{3n} = \dfrac{2}{3}\pi + \left(-\dfrac{1}{8}\right)^n \left(\alpha_0 - \dfrac{2}{3}\pi\right)$
