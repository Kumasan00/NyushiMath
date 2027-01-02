# 九州大学 1996年度入試 理系 第3問

自然数 $n > 1$ に対して $a_n = \log[(n - 1)!] + \dfrac{1}{2}\log n$ とする。次の問いに答えよ。

1\. 曲線 $y = \log x$ 上の点 $(k, \log k)$ における接線と $2$ 直線 $x = k - \dfrac{1}{2}$ と $x = k + \dfrac{1}{2}$，および $x$ 軸で囲まれた部分の面積を求めよ。ただし，$k \geqq 2$ とする。

2\. $\log[(n - 1)!] > \left(n - \dfrac{1}{2}\right)\log\left(n - \dfrac{1}{2}\right) - \dfrac{3}{2}\log\left(\dfrac{3}{2}\right) - (n - 2)$ を示せ。

3\. $a_n > n\log n - n + \dfrac{3}{2}\left[1 - \log\left(\dfrac{3}{2}\right)\right]$ を示せ。

## 答え

1\. $\log k$

2\. 証明問題（[Solution.lean](Solution.lean) の `part2`）。ただし，$n = 2$ のときは両辺とも $0$ で等しく，不等式は $n \geqq 3$ のときに成り立つ

3\. 証明問題（[Solution.lean](Solution.lean) の `part3`）
