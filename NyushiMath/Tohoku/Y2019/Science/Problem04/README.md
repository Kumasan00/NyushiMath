# 東北大学 2019年度入試 理系 第4問

実数を係数にもつ整式 $A(x)$ を $x^2 + 1$ で割った余りとして得られる整式を $[A(x)]$ と表す。

(1) $[2x^2 + x + 3]$，$[x^5 - 1]$，$[\,[2x^2 + x + 3]\,[x^5 - 1]\,]$ をそれぞれ求めよ。

(2) 整式 $A(x)$，$B(x)$ に対して，次の等式が成り立つことを示せ。

$$
  [A(x)B(x)] = [\,[A(x)]\,[B(x)]\,]
$$

(3) 実数 $\theta$ に対して，次の等式が成り立つことを示せ。

$$
  [(x\sin\theta + \cos\theta)^2] = x\sin 2\theta + \cos 2\theta
$$

(4) 次の等式を満たす実数 $a$，$b$ の組 $(a, b)$ をすべて求めよ。

$$
  [(ax + b)^4] = -1
$$

## 答え

(1) $[2x^2 + x + 3] = x + 1$，$[x^5 - 1] = x - 1$，$[\,[2x^2 + x + 3]\,[x^5 - 1]\,] = -2$

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) 証明問題（[Solution.lean](Solution.lean) の `part3`）

(4) $(a, b) = \left(\dfrac{\sqrt{2}}{2}, \dfrac{\sqrt{2}}{2}\right)$，$\left(\dfrac{\sqrt{2}}{2}, -\dfrac{\sqrt{2}}{2}\right)$，$\left(-\dfrac{\sqrt{2}}{2}, \dfrac{\sqrt{2}}{2}\right)$，$\left(-\dfrac{\sqrt{2}}{2}, -\dfrac{\sqrt{2}}{2}\right)$
