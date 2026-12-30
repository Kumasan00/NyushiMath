# 京都大学 1992年度入試 理系 第4問

サイコロをくり返し $n$ 回振って，出た目の数を掛け合わせた積を $X$ とする。すなわち，$k$ 回目に出た目の数を $Y_k$ とすると，

$$
  X = Y_1 Y_2 \cdots Y_n
$$

(1) $X$ が $3$ で割り切れる確率 $p_n$ を求めよ。

(2) $X$ が $6$ で割り切れる確率 $q_n$ を求めよ。

(1) が文系 第4問 (1) と共通。(2) は理系のみの設問。[文系 第4問](../../Humanities/Problem04/README.md)・[共通の Lean ファイル](../../Common/DiceProductDivisibility/Solution.lean)

## 答え

(1) $p_n = 1 - \left(\dfrac{2}{3}\right)^n$

(2) $q_n = 1 - \left(\dfrac{2}{3}\right)^n - \left(\dfrac{1}{2}\right)^n + \left(\dfrac{1}{3}\right)^n$
