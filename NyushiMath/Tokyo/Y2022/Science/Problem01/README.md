# 東京大学 2022年度入試 理科 第1問

次の関数 $f(x)$ を考える。

$$
  f(x) = (\cos x)\log(\cos x) - \cos x + \int_0^x (\cos t)\log(\cos t)\, dt \quad \left(0 \leqq x < \frac{\pi}{2}\right)
$$

(1) $f(x)$ は区間 $0 \leqq x < \dfrac{\pi}{2}$ において最小値を持つことを示せ。

(2) $f(x)$ の区間 $0 \leqq x < \dfrac{\pi}{2}$ における最小値を求めよ。

## 答え

(1) 証明問題（[Solution.lean](Solution.lean) の `part1`）

(2) $\log(1 + \sqrt{2}) - \sqrt{2} - \dfrac{\sqrt{2}}{2}\log 2$
