# 対称な区間の定積分で定まる関数と不等式（北海道大学 1994年度入試 理I系・理II・III系 第4問）

連続関数 $f(x)$ は $f(0) = 1$ であり，任意の実数 $x$ について

$$
  \int_{-x}^{x} f(t) \, dt = a\sin x + b\cos x
$$

をみたしているとする。

(1) 定数 $a$，$b$ の値を求めよ。

(2) $g(x) = f(x) - \cos x$ とおくとき，$g(x)$ は奇関数であることを示せ。

(3) $x \geqq 0$ のとき，不等式

$$
  \int_{-x}^{x} \{f(t)\}^2 \, dt \geqq \int_{-x}^{x} \cos^2 t \, dt
$$

を証明せよ。

- [理I系 第4問](../../ScienceI/Problem04/README.md)
- [理II・III系 第4問](../../ScienceIIAndIII/Problem04/README.md)

## 答え

(1) $a = 2$，$b = 0$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）
