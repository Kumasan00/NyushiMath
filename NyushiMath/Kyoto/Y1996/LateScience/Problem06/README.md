# 京都大学 1996年度入試 後期 理系 第6問

$n$ を $3$ 以上の整数とする。円周上の $n$ 等分点のある点を出発点とし，$n$ 等分点を一定の方向に次のように進む。各点でコインを投げ，表が出れば次の点に進み，裏が出れば次の点を飛び越しその次の点に進む。

(1) 最初に $1$ 周まわったとき，出発点を飛び越す確率 $p_n$ を求めよ。

(2) $k$ は $2$ 以上の整数とする。$k - 1$ 周目までは出発点を飛び越し，$k$ 周目に初めて出発点を踏む確率を $q_{n,k}$ とする。このとき $\displaystyle\lim_{n \to \infty} q_{n,k}$ を求めよ。

(1) が後期 文系 第5問 (1) と共通。(2) は理系のみの設問。[後期 文系 第5問](../../LateHumanities/Problem05/README.md)・[共通の Lean ファイル](../../Common/CircleCoinWalk/Solution.lean)

## 答え

(1) $p_n = \dfrac{1}{3}\left\{1 - \left(-\dfrac{1}{2}\right)^n\right\}$

(2) $\displaystyle\lim_{n \to \infty} q_{n,k} = \dfrac{2}{3^k}$
