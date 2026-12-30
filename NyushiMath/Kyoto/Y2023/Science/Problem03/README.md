# 京都大学 2023年度入試 理系 第3問

$n$ を自然数とする。$1$ 個のさいころを $n$ 回投げ，出た目を順に $X_1$，$X_2$，$\ldots$，$X_n$ とし，$n$ 個の数の積 $X_1X_2 \cdots X_n$ を $Y$ とする。

(1) $Y$ が $5$ で割り切れる確率を求めよ。

(2) $Y$ が $15$ で割り切れる確率を求めよ。

(1) が文系 第1問 問 1 と共通。(2) は理系のみの設問。[文系 第1問](../../Humanities/Problem01/README.md)・[共通の Lean ファイル](../../Common/DiceProduct/Solution.lean)

## 答え

(1) $1 - \left(\dfrac{5}{6}\right)^n$

(2) $1 - \left(\dfrac{5}{6}\right)^n - \left(\dfrac{2}{3}\right)^n + \left(\dfrac{1}{2}\right)^n$
