module

public import Mathlib
import NyushiMath.Lib.Combinatorics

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

/-- 同じ条件を表す事象の確率は等しい。 -/
theorem prob_congr {n : ℕ} {E E' : (Fin n → Bool) → Prop} [DecidablePred E] [DecidablePred E']
    (h : ∀ ω, E ω ↔ E' ω) : prob n E = prob n E' := by
  simp only [prob, h]

/-- 確率の加法定理：排反な事象 E，E' について P(E または E') = P(E) + P(E')。 -/
theorem prob_or {n : ℕ} {E E' : (Fin n → Bool) → Prop} [DecidablePred E] [DecidablePred E']
    (h : ∀ ω, E ω → ¬ E' ω) : prob n (fun ω ↦ E ω ∨ E' ω) = prob n E + prob n E' := by
  have hd : Disjoint (univ.filter E) (univ.filter E') := disjoint_filter.2 fun ω _ ↦ h ω
  rw [prob, prob, prob, filter_or, card_union_of_disjoint hd]
  push_cast
  ring

/-- 最後の 1 分の向きで場合分けする：n + 1 分間の事象の確率は，最後の向きのそれぞれについての
n 分間の事象の確率の和の 1/2 倍。 -/
theorem prob_succ {n : ℕ} (E : (Fin (n + 1) → Bool) → Prop) [DecidablePred E] :
    prob (n + 1) E =
      (prob n (fun τ ↦ E (Fin.snoc τ true)) + prob n fun τ ↦ E (Fin.snoc τ false)) / 2 := by
  simp only [prob]
  rw [NyushiMath.card_filter_snoc, Fintype.sum_bool]
  push_cast
  ring

/-- n 分後の位置から，最後の向き d に 1 分間移動した位置が n + 1 分後の位置。 -/
theorem position_snoc {n : ℕ} (τ : Fin n → Bool) (d : Bool) :
    position (List.ofFn (Fin.snoc τ d : Fin (n + 1) → Bool)) =
      move (position (List.ofFn τ)) d := by
  rw [NyushiMath.ofFn_snoc, position, List.foldl_append]
  rfl

/-- cₙ：P が n 分後に頂点 B または F にある確率。 -/
def c (n : ℕ) : ℚ :=
  prob n fun ω ↦ position (List.ofFn ω) = .B ∨ position (List.ofFn ω) = .F

/-- n + 1 分後に A にあるのは，n 分後に B または F にあって A の方へ動くとき：aₙ₊₁ = cₙ/2。 -/
theorem a_succ (n : ℕ) : a (n + 1) = c n / 2 := by
  have ht : ∀ v, move v true = .A ↔ v = .F := by decide
  have hf : ∀ v, move v false = .A ↔ v = .B := by decide
  rw [a, prob_succ, c, prob_or fun ω h ↦ by simp [h]]
  simp only [position_snoc, ht, hf]
  ring

/-- n + 1 分後に C または E にあるのは，n 分後に B にあって C へ動くか，F にあって E へ動くとき：
bₙ₊₁ = cₙ/2。 -/
theorem b_succ (n : ℕ) : b (n + 1) = c n / 2 := by
  have ht : ∀ v, move v true = .C ∨ move v true = .E ↔ v = .B := by decide
  have hf : ∀ v, move v false = .C ∨ move v false = .E ↔ v = .F := by decide
  rw [b, prob_succ, c]
  simp only [position_snoc, ht, hf]
  rw [prob_or fun ω h ↦ by simp [h]]

/-- n + 1 分後に B または F にあるのは，n 分後に A にあるか，C または E にあって D でない方へ
動くとき：cₙ₊₁ = aₙ + bₙ/2。 -/
theorem c_succ (n : ℕ) : c (n + 1) = a n + b n / 2 := by
  have ht : ∀ v, move v true = .B ∨ move v true = .F ↔ v = .A ∨ v = .E := by decide
  have hf : ∀ v, move v false = .B ∨ move v false = .F ↔ v = .A ∨ v = .C := by decide
  rw [c, prob_succ, a, b]
  simp only [position_snoc, ht, hf]
  rw [prob_or fun ω h ↦ by simp [h], prob_or fun ω h ↦ by simp [h],
    prob_or fun ω h ↦ by simp [h]]
  ring

/-- ゴールに到着した後は動かない：途中で D にあれば，その後も D にある。 -/
theorem position_eq_D_of_take {l : List Bool} {k : ℕ} (h : position (l.take k) = .D) :
    position l = .D := by
  have hD (ds : List Bool) : ds.foldl move .D = .D := by
    induction ds with
    | nil => rfl
    | cons d ds ih => exact ih
  rw [← List.take_append_drop k l, position, List.foldl_append]
  rw [position] at h
  rw [h, hD]

/-- ちょうど n + 1 分後に到着するのは，n 分後に D になく，次の移動で D に着くとき。 -/
theorem arrives_snoc {n : ℕ} (τ : Fin n → Bool) (d : Bool) :
    Arrives (Fin.snoc τ d : Fin (n + 1) → Bool) ↔
      move (position (List.ofFn τ)) d = .D ∧ position (List.ofFn τ) ≠ .D := by
  rw [Arrives, position_snoc, NyushiMath.ofFn_snoc]
  refine and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h k hk hD ↦ h ?_⟩
  · simpa using h n n.lt_succ_self
  · rw [List.take_append_of_le_length (by simpa using Nat.le_of_lt_succ hk)] at hD
    exact position_eq_D_of_take hD

/-- ちょうど n + 1 分後に到着するのは，n 分後に C または E にあって D の方へ動くとき：
pₙ₊₁ = bₙ/2。 -/
theorem p_succ (n : ℕ) : p (n + 1) = b n / 2 := by
  have ht : ∀ v, move v true = .D ∧ v ≠ .D ↔ v = .C := by decide
  have hf : ∀ v, move v false = .D ∧ v ≠ .D ↔ v = .E := by decide
  rw [p, prob_succ, b, prob_or fun ω h ↦ by simp [h]]
  simp only [prob_congr fun τ ↦ (arrives_snoc τ _).trans (ht _),
    prob_congr fun τ ↦ (arrives_snoc τ _).trans (hf _)]

/-- 初め P は A にある：a₀ = 1，b₀ = 0，c₀ = 0。 -/
theorem initial : a 0 = 1 ∧ b 0 = 0 ∧ c 0 = 0 := by
  simp [a, b, c, prob, position]

/-- 2 分後の確率：b₂ = 1/2。 -/
theorem b_two : b 2 = 1 / 2 := by
  obtain ⟨ha, hb, _⟩ := initial
  rw [b_succ, c_succ, ha, hb]
  norm_num

/-- (1) p₃ = 1/4，p₄ = 0。 -/
theorem part1 : p 3 = 1 / 4 ∧ p 4 = 0 := by
  obtain ⟨_, _, hc⟩ := initial
  constructor
  · rw [p_succ, b_two]
    norm_num
  · rw [p_succ, b_succ, c_succ, a_succ, b_succ, hc]
    norm_num

/-- (2) n が自然数（n ≧ 1）のとき aₙ = bₙ。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) : a n = b n := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [a_succ, b_succ]

/-- n ≧ 1 のとき bₙ₊₂ = cₙ₊₁/2 = (aₙ + bₙ/2)/2 = (3/4)bₙ（(2) より aₙ = bₙ）。 -/
theorem b_add_two (n : ℕ) (hn : 1 ≤ n) : b (n + 2) = 3 / 4 * b n := by
  rw [b_succ, c_succ, part2 n hn]
  ring

/-- m ≧ 1 のとき b₂ₘ は初項 1/2，公比 3/4 の等比数列：b₂ₘ = (1/2)(3/4)ᵐ⁻¹。 -/
theorem b_two_mul (m : ℕ) (hm : 1 ≤ m) : b (2 * m) = 1 / 2 * (3 / 4) ^ (m - 1) := by
  induction m, hm using Nat.le_induction with
  | base => simpa using b_two
  | succ m hm ih =>
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
    rw [mul_add_one, b_add_two _ (by omega), ih, Nat.add_sub_cancel, Nat.add_sub_cancel, pow_succ]
    ring

/-- (3) m が自然数（m ≧ 1）のとき p₂ₘ₊₁ = (1/4)(3/4)ᵐ⁻¹。 -/
theorem part3 (m : ℕ) (hm : 1 ≤ m) : p (2 * m + 1) = 1 / 4 * (3 / 4) ^ (m - 1) := by
  rw [p_succ, b_two_mul m hm]
  ring

namespace Alt.TwoSteps

/-- 1 分後には必ず B または F にある：c₁ = 1。 -/
theorem c_one : c 1 = 1 := by
  have h : ∀ d, move .A d = .B ∨ move .A d = .F := by decide
  have h₀ (τ : Fin 0 → Bool) : position (List.ofFn τ) = .A := by simp [position]
  rw [c, prob_succ]
  simp only [position_snoc, h₀, h]
  norm_num [prob]

/-- B または F にある状態から 2 分後に再び B または F にあるのは，2 分間の向き 4 通りのうち
D に着く 1 通りを除く 3 通り：cₙ₊₂ = (3/4)cₙ（A，C，D，E からは 2 分後に B，F に来ない）。 -/
theorem c_add_two (n : ℕ) : c (n + 2) = 3 / 4 * c n := by
  have htt : ∀ v, move (move v true) true = .B ∨ move (move v true) true = .F ↔ v = .F := by
    decide
  have htf : ∀ v, move (move v true) false = .B ∨ move (move v true) false = .F ↔
      v = .B ∨ v = .F := by decide
  have hft : ∀ v, move (move v false) true = .B ∨ move (move v false) true = .F ↔
      v = .B ∨ v = .F := by decide
  have hff : ∀ v, move (move v false) false = .B ∨ move (move v false) false = .F ↔ v = .B := by
    decide
  rw [c, prob_succ, prob_succ, prob_succ, c]
  simp only [position_snoc, htt, htf, hft, hff]
  rw [prob_or fun ω h ↦ by simp [h]]
  ring

/-- ちょうど n + 2 分後に到着するのは，n 分後に B または F にあって，2 分間の向き 4 通りのうち
D に着く 1 通りのとき：pₙ₊₂ = (1/4)cₙ。 -/
theorem p_add_two (n : ℕ) : p (n + 2) = 1 / 4 * c n := by
  have htt : ∀ v, move (move v true) true = .D ∧ move v true ≠ .D ↔ v = .B := by decide
  have htf : ∀ v, ¬ (move (move v true) false = .D ∧ move v true ≠ .D) := by decide
  have hft : ∀ v, ¬ (move (move v false) true = .D ∧ move v false ≠ .D) := by decide
  have hff : ∀ v, move (move v false) false = .D ∧ move v false ≠ .D ↔ v = .F := by decide
  have h₀ : prob n (fun _ ↦ False) = 0 := by simp [prob]
  rw [p, prob_succ, prob_succ, prob_succ, c, prob_or fun ω h ↦ by simp [h]]
  simp only [arrives_snoc, position_snoc, htt, htf, hft, hff, h₀]
  ring

/-- 奇数分後に B または F にある（まだゴールしていない）確率：c₂ₖ₊₁ = (3/4)ᵏ。 -/
theorem c_odd (k : ℕ) : c (2 * k + 1) = (3 / 4) ^ k := by
  induction k with
  | zero => simpa using c_one
  | succ k ih => rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, c_add_two, ih, pow_succ']

/-- (3) 別解（2分ごとにまとめる）：m が自然数（m ≧ 1）のとき p₂ₘ₊₁ = (1/4)(3/4)ᵐ⁻¹。 -/
theorem part3 (m : ℕ) (hm : 1 ≤ m) : p (2 * m + 1) = 1 / 4 * (3 / 4) ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hm
  rw [show 2 * (k + 1) + 1 = 2 * k + 1 + 2 by ring, p_add_two, c_odd, Nat.add_sub_cancel]

end Alt.TwoSteps

end NyushiMath.OMPU.Y2026.LateMedicine.Problem01
