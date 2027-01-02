# 九州大学 2005年度入試 文系 第3問

実数 $x$ に対して，$[x]$ は $x$ を超えない最大の整数を表す。例えば，$\left[\dfrac{3}{2}\right] = 1$，$[2] = 2$ である。このとき，$0^\circ < \theta < 180^\circ$ として次の問いに答えよ。ただし，必要なら $\sin\alpha = \dfrac{1}{2\sqrt{2}}$ となる角 $\alpha$ $(0^\circ < \alpha < 90^\circ)$ を用いてよい。

(1) 不等式 $\log_2\left[\dfrac{5}{2} + \cos\theta\right] \leqq 1$ を満たす $\theta$ の範囲を求めよ。

(2) 不等式 $\left[\dfrac{3}{2} + \log_2\sin\theta\right] \geqq 1$ を満たす $\theta$ の範囲を求めよ。

(3) 不等式 $\log_2\left[\dfrac{5}{2} + \cos\theta\right] \leqq 0 \leqq \left[\dfrac{3}{2} + \log_2\sin\theta\right]$ を満たす $\theta$ の範囲を求めよ。

(1)(2) が理系 第4問 (1)(2) と共通（理系は弧度法）。(3) は文系のみの設問。[理系 第4問](../../Science/Problem04/README.md)・[共通の Lean ファイル](../../Common/FloorLogInequality/Solution.lean)

## 答え

(1) $60^\circ < \theta < 180^\circ$

(2) $45^\circ \leqq \theta \leqq 135^\circ$

(3) $120^\circ < \theta \leqq 180^\circ - \alpha$
