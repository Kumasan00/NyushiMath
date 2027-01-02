# 九州大学 2001年度入試 理系 第4問 [C]

次の問 $\boxed{\text{A}}$，$\boxed{\text{B}}$，$\boxed{\text{C}}$ より $1$ 問を選択して解答しなさい。

$m$，$n$ を自然数とする。次の算法を考える。

(a) $i = m$，$j = n$，$k = 0$。

(b) $i = 1$ ならば $\mathrm{Ans} = k + j$ として終了する。

(c) $i$ の値が奇数なら $k = k + j$ とする。

(d) $i = [i / 2]$。

(e) $j = 2 * j$。

(f) (b) にもどる。

（ここで，$[x]$ は $x$ を越えない最大の整数を表す。）

(1) $m = 100$ のとき，$3$ 周目と $4$ 周目の (b) における $i$，$j$，$k$ の値を求めよ。たとえば $1$ 周目では $i = 100$，$j = n$，$k = 0$ である。

(2) 一般の $m$ に対して，(b) における $i$，$j$，$k$ の値について $i * j + k$ は $1$ 周目から最後まで一定であることを示せ。

(3) 一般の $m$ に対して，$\mathrm{Ans}$ を求めよ。

(4) $\ell$ を自然数とする。$m = 3 \cdot 2^\ell$ のとき，終了するまでに何回 (d) を実行するか。

(1)(2)(3) が文系 第4問 [F] と共通。(4) は理系のみの設問。[文系 第4問 [F]](../../Humanities/Problem04F/README.md)・[共通の Lean ファイル](../../Common/HalvingDoublingAlgorithm/Solution.lean)

ほかの選択問題は [第4問 [A]](../Problem04A/README.md)，[第4問 [B]](../Problem04B/README.md)。

## 答え

(1) $3$ 周目は $i = 25$，$j = 4n$，$k = 0$。$4$ 周目は $i = 12$，$j = 8n$，$k = 4n$。

(2) 証明問題（[Solution.lean](Solution.lean) の `part2`）

(3) $\mathrm{Ans} = mn$

(4) $\ell + 1$ 回
