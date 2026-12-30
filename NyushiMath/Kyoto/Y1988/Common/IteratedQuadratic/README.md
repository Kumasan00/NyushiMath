# 2次関数の2回合成（京都大学 1988年度入試 A日程 理系 第1問・A日程 文系 第3問）

実数 $a$，$b$ に対し，$f(x) = x^2 + ax + b$，$g(x) = f(f(x))$ とする。

(1) $g(x) - x$ は $f(x) - x$ で割り切れることを示せ。

(2) $g(p) = p$ かつ $f(p) \neq p$ をみたす実数 $p$ が存在するような点 $(a, b)$ の範囲を図示せよ。

- [A日程 理系 第1問](../../ScheduleAScience/Problem01/README.md)
- [A日程 文系 第3問](../../ScheduleAHumanities/Problem03/README.md)

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $b < \dfrac{1}{4}(a - 1)^2 - 1$ の表す領域。放物線 $b = \dfrac{1}{4}(a - 1)^2 - 1$ の下側で，境界は含まない。この放物線は，頂点が $(1, -1)$ で，$a$ 軸と $2$ 点 $(-1, 0)$，$(3, 0)$ で，$b$ 軸と点 $\left(0, -\dfrac{3}{4}\right)$ で交わる。

![点 (a, b) の範囲の図](answer-2.svg)
