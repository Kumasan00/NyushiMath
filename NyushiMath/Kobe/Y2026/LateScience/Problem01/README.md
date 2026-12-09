# 神戸大学 2026年度入試 後期 理系 第1問

$n$ を正の整数とする。点 $\mathrm{O}$ を中心とする半径 $1$ の円に内接する正 $3\cdot 2^n$ 角形を $X$ とする。$n = 1$ のとき $X$ は正六角形であり，$n = 2$ のとき $X$ は正 $12$ 角形である。$X$ の頂点をひとつ選んでそれを $\mathrm{P}_2$ とし，$\mathrm{P}_2$ の両隣の頂点をそれぞれ $\mathrm{P}_1$，$\mathrm{P}_3$ とする。$\angle\mathrm{P}_1\mathrm{O}\mathrm{P}_2$ を $\theta_n$ とする。$\triangle\mathrm{P}_1\mathrm{P}_2\mathrm{P}_3$ の面積を $S_n$ とする。以下の問に答えよ。（配点 $30$ 点）

(1) $S_n$ を $\cos\theta_n$，$\sin\theta_n$ を用いて表せ。

(2) すべての $n$ に対して $\dfrac{S_{n+1}}{S_n} < \dfrac{1}{4}$ が成り立つことを証明せよ。

## 答え

(1) $S_n = (1-\cos\theta_n)\sin\theta_n$。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
