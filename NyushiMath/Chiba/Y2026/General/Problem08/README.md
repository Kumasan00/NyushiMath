# 千葉大学 2026年度入試 文理共通 第8問

曲線 $y = \sin x$ $\left(0 \leqq x \leqq \dfrac{\pi}{2}\right)$，$y$ 軸，および直線 $y = 1$ で囲まれた図形を $D$ とする。また，$t$ を実数として，$D$ を直線 $x = t$ のまわりに $1$ 回転させてできる立体の体積を $V$ とおく。

(1) $0 \leqq t \leqq \dfrac{\pi}{2}$ のとき，$V$ を $t$ の式で表せ。

(2) $t$ が $0 \leqq t \leqq \dfrac{\pi}{2}$ の範囲を動くとき，$V$ が最小となる $t$ の値がただ $1$ つであることを示せ。

## 答え

(1)

$$
  V = 2\pi
  \begin{cases}
    \dfrac{t^2}{2} - t + \sin t + \dfrac{\pi^2}{8} - \dfrac{\pi t}{2} - 1 - t\cos(2t) + \sin(2t)
      & \left(0 \leqq t \leqq \dfrac{\pi}{4}\right),\\
    \dfrac{t^2}{2} - t + \sin t & \left(\dfrac{\pi}{4} < t \leqq \dfrac{\pi}{2}\right).
  \end{cases}
$$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）
