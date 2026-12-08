# 北海道大学 2025年度入試 後期 理系 第3問

$m$ を実数，$\alpha$，$\beta$ を $0 < \alpha < \dfrac{\pi}{2}$，$0 < \beta < \dfrac{\pi}{2}$ を満たす実数とする。$\tan\alpha$ と $3\tan\beta$ が方程式 $x^6 + mx^3 + 27 = 0$ の解であるとき，以下の問いに答えよ。

(1) $m \leqq -6\sqrt{3}$ であることを示せ。また，等号が成立するときの $\alpha$，$\beta$ の値を求めよ。

(2) $\tan\alpha \ne 3\tan\beta$ のとき，$\alpha + \beta$ を求めよ。

(3) $\tan\alpha \ne 3\tan\beta$ のとき，$S = 2\sin\alpha\cos\beta$ がとりうる値の範囲を求めよ。

出典は[北海道大学 2025年度一般選抜の試験問題](https://www.hokudai.ac.jp/admission/faculty/general/R7examanswer.html)。問題文の表記を整え，答えは NyushiMath が作成した。

## 答え

(1) 不等式は証明問題（[Solution.lean](Solution.lean) の `part1`）。等号成立時は $\alpha = \dfrac{\pi}{3}$，$\beta = \dfrac{\pi}{6}$。

(2) $\alpha + \beta = \dfrac{\pi}{2}$

(3) $0 < S < \dfrac{3}{2}$ または $\dfrac{3}{2} < S < 2$
