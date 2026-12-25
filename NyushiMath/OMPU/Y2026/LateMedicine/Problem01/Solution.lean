module

public import Mathlib

/-!
# 大阪医科薬科大学 2026年度入試 後期 医学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/OMPU/Y2026/LateMedicine/Problem01/README.md)

1 分毎に隣の頂点のどちらへ動くかを n 回分並べた列を `ω : Fin n → Bool` で表す（`ω i` は i + 1 回目の
移動の向きで，`true` なら A → B → C → D → E → F → A の向き，`false` なら逆向き）。2ⁿ 通りの列はどれも
同様に確からしい。P がゴールに到着した後の向きは，P の位置に影響しない。
-/

@[expose] public section

namespace NyushiMath.OMPU.Y2026.LateMedicine.Problem01

open Finset

/-- 正六角形 ABCDEF の頂点。 -/
inductive Pt
  | A | B | C | D | E | F
  deriving DecidableEq, Fintype

/-- 辺で結ばれた隣の頂点のうち，A → B → C → D → E → F → A の向きにあるもの。 -/
def next : Pt → Pt
  | .A => .B
  | .B => .C
  | .C => .D
  | .D => .E
  | .E => .F
  | .F => .A

/-- 辺で結ばれた隣の頂点のうち，逆の向きにあるもの。 -/
def prev : Pt → Pt
  | .A => .F
  | .B => .A
  | .C => .B
  | .D => .C
  | .E => .D
  | .F => .E

/-- 頂点 v にある P の 1 分後の位置：向き d にある隣の頂点に移動する。ただし，ゴール D に到着して
いれば移動は終わりで，D から動かない。 -/
def move (v : Pt) (d : Bool) : Pt :=
  if v = .D then .D else if d then next v else prev v

/-- 初め A にある P の，向きの列 ds の順に移動した後の位置。 -/
def position (ds : List Bool) : Pt := ds.foldl move .A

/-- 事象 E の確率：n 分間の移動の向きの列 ω（2ⁿ 通り，どれも同様に確からしい）のうち E を満たすものの
割合。 -/
def prob (n : ℕ) (E : (Fin n → Bool) → Prop) [DecidablePred E] : ℚ := #{ω | E ω} / 2 ^ n

/-- P が n 分後にゴールに到着する：n 分後に D にあり，それより前（0 分後から n - 1 分後まで）には
D にない。n 分後までに到着し終えていることではなく，ちょうど n 分後に到着することを表す。 -/
def Arrives {n : ℕ} (ω : Fin n → Bool) : Prop :=
  position (List.ofFn ω) = .D ∧ ∀ k < n, position ((List.ofFn ω).take k) ≠ .D

instance {n : ℕ} : DecidablePred (Arrives (n := n)) :=
  fun _ ↦ inferInstanceAs (Decidable (_ ∧ _))

/-- aₙ：P が n 分後に頂点 A にある確率。 -/
def a (n : ℕ) : ℚ := prob n fun ω ↦ position (List.ofFn ω) = .A

/-- bₙ：P が n 分後に頂点 C または E にある確率。 -/
def b (n : ℕ) : ℚ :=
  prob n fun ω ↦ position (List.ofFn ω) = .C ∨ position (List.ofFn ω) = .E

/-- pₙ：P が（ちょうど）n 分後にゴールに到着する確率。 -/
def p (n : ℕ) : ℚ := prob n Arrives

/-- (1) p₃ = 1/4，p₄ = 0。 -/
theorem part1 : p 3 = 1 / 4 ∧ p 4 = 0 := by
  sorry

/-- (2) n が自然数（n ≧ 1）のとき aₙ = bₙ。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : a n = b n := by
  sorry

/-- (3) m が自然数（m ≧ 1）のとき p₂ₘ₊₁ = (1/4)(3/4)ᵐ⁻¹。 -/
theorem part3 (m : ℕ) (hm : 1 ≤ m) : p (2 * m + 1) = 1 / 4 * (3 / 4) ^ (m - 1) := by
  sorry

end NyushiMath.OMPU.Y2026.LateMedicine.Problem01
