# 一度も連勝しない確率の漸化式（北海道大学 1994年度入試 理I系・理II・III系 第5問）

勝つ確率が $a$ であるゲームがある。このゲームを $n$ 回行って一度も連勝せず $n$ 回目に負ける確率を $a_n$ とし，$n$ 回行って一度も連勝せず $n$ 回目に勝つ確率を $b_n$ とする。

(1) $a_{n+1}$，$b_{n+1}$ を $a_n$，$b_n$ で表せ。

(2) $b_{n+2} + (a - 1)b_{n+1} + a(a - 1)b_n = 0$ $(n = 1, 2, 3, \ldots)$ を示せ。

- [理I系 第5問](../../ScienceI/Problem05/README.md)
- [理II・III系 第5問](../../ScienceIIAndIII/Problem05/README.md)

## 答え

(1) $a_{n+1} = (1 - a)(a_n + b_n)$，$b_{n+1} = a\,a_n$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
