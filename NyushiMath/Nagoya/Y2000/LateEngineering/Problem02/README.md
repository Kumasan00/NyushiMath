# 名古屋大学 2000年度入試 後期 工学部 第2問

$n = 0, 1, 2, \ldots$ に対して，複素数 $z_n$ から新しい複素数 $z_{n+1}$ をつぎのように定義する。

$$
  z_{n+1} = (\cos\alpha + i\sin\alpha)(z_n + E\overline{z_n})
$$

ここで，$\overline{z_n}$ は複素数 $z_n$ に共役な複素数を表し，実数 $E$，$\alpha$ はそれぞれ $E > 1$，$0 < \alpha < \pi$ とする。

複素数 $z_0$ の絶対値が $1$ であるとして，つぎの問に答えよ。

(1) $z_1$ が $z_0$ の実数倍になるような $z_0$ が存在することを示せ。

(2) (1) の条件を満たすどの $z_0$ に対しても，$\displaystyle\lim_{n \to \infty} |z_n| = 0$ となる $E$ の範囲を $\alpha$ で表せ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\dfrac{\pi}{3} < \alpha < \dfrac{2\pi}{3}$ のとき $1 < E < \sqrt{2 - 2|\cos\alpha|}$。$0 < \alpha \leqq \dfrac{\pi}{3}$，$\dfrac{2\pi}{3} \leqq \alpha < \pi$ のとき，条件を満たす $E$ は存在しない。
