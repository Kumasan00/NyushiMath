# 九州大学 1997年度入試 理系 第5問 [シ]

次の問 $\boxed{\text{サ}}$，$\boxed{\text{シ}}$，$\boxed{\text{ス}}$ より $1$ 問を選択して解答しなさい。

双曲線

$$
  \frac{x^2}{a^2} - \frac{y^2}{b^2} = 1 \quad (a, b > 0)
$$

の接線 $y = mx + n$ にこの双曲線の焦点 $\mathrm{F}(c, 0)$，$\mathrm{F}'(-c, 0)$ $(c > 0)$ より垂線 $\mathrm{FH}$，$\mathrm{F}'\mathrm{H}'$ をひく。

(1) $n$ を $m$ で表せ。

(2) $\mathrm{H}$，$\mathrm{H}'$ は，原点 $\mathrm{O}$ を中心とする半径 $a$ の円周上にあることを示せ。

(3) 原点 $\mathrm{O}$ から接線 $y = mx + n$ への距離を $t$ とするとき，$\triangle\mathrm{HOH}'$ の面積 $S$ を $t$ で表せ。さらにこの接線を動かすとき，$t$ のとり得る範囲および $S$ の最大値を求めよ。

ほかの選択問題は [第5問 [サ]](../Problem05A/README.md)，[第5問 [ス]](../Problem05C/README.md)。

## 答え

(1) $n = \pm\sqrt{a^2 m^2 - b^2}$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $S = t\sqrt{a^2 - t^2}$，$0 < t < a$，$S$ の最大値は $\dfrac{a^2}{2}$
