module

public import Mathlib
import NyushiMath.Lib.Combinatorics
import NyushiMath.Lib.Recurrence

/-!
# 慶應義塾大学 2025年度入試 理工学部 第3問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Keio/Y2025/SciEng/Problem03/README.md)

さいころを n 回投げた結果を `ω : Fin n → Fin 6` で表す（`ω i` は i + 1 回目の結果で，出た目は
`ω i + 1`）。6ⁿ 通りの結果はどれも同様に確からしい。P と Q の距離が 2 となったらそれ以降は
投げないので，「n 回さいころを投げて…となる確率」は，6ⁿ 通りのうち，n 回目より前に距離が 2 と
なることがなく，かつ n 回目のあとに…となっているものの割合とする。
-/

@[expose] public section

namespace NyushiMath.Keio.Y2025.SciEng.Problem03

open Finset

/-- さいころの目：`Fin 6` の d = 0，1，…，5 が目 1，2，…，6 を表す。 -/
def eye (d : Fin 6) : ℕ := d + 1

/-- k 回目のあとの P の位置：原点を出発し，偶数の目が出るたびに正の向きに 1 だけ動く。 -/
def posP {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ :=
  ∑ i : Fin n with i.val < k, if Even (eye (ω i)) then 1 else 0

/-- k 回目のあとの Q の位置：原点を出発し，5 または 6 の目が出るたびに正の向きに 1 だけ動く。 -/
def posQ {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ :=
  ∑ i : Fin n with i.val < k, if eye (ω i) = 5 ∨ eye (ω i) = 6 then 1 else 0

/-- k 回目のあとの P と Q の距離。 -/
def distPQ {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) : ℤ := |posP ω k - posQ ω k|

/-- n 回目までさいころを投げる：n 回目より前に，P と Q の距離が 2 となって投げるのをやめることが
ない。 -/
def Thrown {n : ℕ} (ω : Fin n → Fin 6) : Prop := ∀ k < n, distPQ ω k ≠ 2

instance {n : ℕ} : DecidablePred (Thrown (n := n)) := fun _ ↦ by unfold Thrown; infer_instance

/-- 事象 E の確率：n 回投げた結果の 6ⁿ 通りの列 ω（どれも同様に確からしい）のうち E を満たすものの
割合。 -/
noncomputable def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℝ :=
  #{ω | E ω} / 6 ^ n

/-- n 回さいころを投げて P と Q の距離が（初めて）2 となる確率 p_n。 -/
noncomputable def p (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ distPQ ω n = 2

/-- n 回さいころを投げて，P が Q よりも正の向きに 1 だけ進んでいる確率 x_n。 -/
noncomputable def x (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ posP ω n = posQ ω n + 1

/-- n 回さいころを投げて，P と Q が同じ位置にある確率 y_n。 -/
noncomputable def y (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ posP ω n = posQ ω n

/-- n 回さいころを投げて，Q が P よりも正の向きに 1 だけ進んでいる確率 z_n。 -/
noncomputable def z (n : ℕ) : ℝ := prob n fun ω ↦ Thrown ω ∧ posQ ω n = posP ω n + 1

/-- (3) の対象：関係式 z_{n+1} + αy_{n+1} = β(z_n + αy_n) をすべての n ≧ 1 で満たす定数の組
(α, β)。 -/
def constPairs : Set (ℝ × ℝ) :=
  {(α, β) | ∀ n ≥ 1, z (n + 1) + α * y (n + 1) = β * (z n + α * y n)}

/-- n + 1 回の結果は，n 回の結果 τ と最後の目 d の組で表され，P の位置は n 回目までは τ の位置と同じで，
n 回目より後は τ の位置に d による変化を足したもの。 -/
theorem posP_snoc {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) (k : ℕ) :
    posP (Fin.snoc τ d : Fin (n + 1) → Fin 6) k =
      posP τ k + if n < k then (if Even (eye d) then 1 else 0) else 0 := by
  unfold posP
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- Q の位置についても `posP_snoc` と同様。 -/
theorem posQ_snoc {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) (k : ℕ) :
    posQ (Fin.snoc τ d : Fin (n + 1) → Fin 6) k =
      posQ τ k + if n < k then (if eye d = 5 ∨ eye d = 6 then 1 else 0) else 0 := by
  unfold posQ
  rw [sum_filter, sum_filter, Fin.sum_univ_castSucc]
  simp [Fin.snoc_castSucc, Fin.snoc_last]

/-- n + 1 回目のあとの P の位置は，n 回目のあとの位置に最後の目 d による変化を足したもの。 -/
theorem posP_snoc_succ {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) :
    posP (Fin.snoc τ d : Fin (n + 1) → Fin 6) (n + 1) =
      posP τ n + if Even (eye d) then 1 else 0 := by
  have h : posP τ (n + 1) = posP τ n := by
    unfold posP
    rw [filter_true_of_mem fun i _ ↦ (by omega : i.val < n + 1),
      filter_true_of_mem fun i _ ↦ (by omega : i.val < n)]
  rw [posP_snoc, ite_eq_left (by omega), h]

/-- n + 1 回目のあとの Q の位置は，n 回目のあとの位置に最後の目 d による変化を足したもの。 -/
theorem posQ_snoc_succ {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) :
    posQ (Fin.snoc τ d : Fin (n + 1) → Fin 6) (n + 1) =
      posQ τ n + if eye d = 5 ∨ eye d = 6 then 1 else 0 := by
  have h : posQ τ (n + 1) = posQ τ n := by
    unfold posQ
    rw [filter_true_of_mem fun i _ ↦ (by omega : i.val < n + 1),
      filter_true_of_mem fun i _ ↦ (by omega : i.val < n)]
  rw [posQ_snoc, ite_eq_left (by omega), h]

/-- n + 1 回目を投げるのは，n 回目を投げて，そのあとの距離が 2 でないとき。 -/
theorem thrown_snoc {n : ℕ} (τ : Fin n → Fin 6) (d : Fin 6) :
    Thrown (Fin.snoc τ d : Fin (n + 1) → Fin 6) ↔ Thrown τ ∧ distPQ τ n ≠ 2 := by
  have h (k : ℕ) (hk : k ≤ n) :
      distPQ (Fin.snoc τ d : Fin (n + 1) → Fin 6) k = distPQ τ k := by
    simp [distPQ, posP_snoc, posQ_snoc, not_lt.2 hk]
  constructor
  · intro H
    exact ⟨fun k hk ↦ h k hk.le ▸ H k (by omega), h n le_rfl ▸ H n (by omega)⟩
  · rintro ⟨H, H'⟩ k hk
    rw [h k (by omega)]
    rcases (Nat.lt_succ_iff.1 hk).lt_or_eq with hk | rfl
    · exact H k hk
    · exact H'

/-- 1 回で P と Q の座標の差は高々 1 しか変わらないので，n 回目を投げたあとの距離は 2 以下。 -/
theorem distPQ_le_two {n : ℕ} (ω : Fin n → Fin 6) (h : Thrown ω) : distPQ ω n ≤ 2 := by
  induction n with
  | zero => simp [distPQ, posP, posQ]
  | succ n ih =>
    rw [← Fin.snoc_init_self ω] at h ⊢
    obtain ⟨h₁, h₂⟩ := (thrown_snoc _ _).1 h
    have h₃ := ih _ h₁
    unfold distPQ at h₂ h₃ ⊢
    rw [posP_snoc_succ, posQ_snoc_succ]
    split_ifs <;> grind

/-- n 回目を投げたあとの P と Q の座標の差は 2，1，0，-1，-2 のいずれか。 -/
theorem posP_cases {n : ℕ} {ω : Fin n → Fin 6} (h : Thrown ω) :
    posP ω n = posQ ω n + 2 ∨ posP ω n = posQ ω n + 1 ∨ posP ω n = posQ ω n ∨
      posP ω n = posQ ω n - 1 ∨ posP ω n = posQ ω n - 2 := by
  have := abs_le.1 (distPQ_le_two ω h)
  omega

/-- n + 1 回目のあとに P が Q より 1 だけ進んでいるのは，n 回目のあとに P が 1 だけ進んでいて差が
変わらない（1，3，6 の 3 通り）か，同じ位置にあって P だけが動く（2，4 の 2 通り）とき。 -/
theorem card_x_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | Thrown ω ∧ posP ω (n + 1) = posQ ω (n + 1) + 1} =
      3 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n + 1} +
        2 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n} := by
  rw [NyushiMath.card_filter_snoc, Fin.sum_univ_six]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [thrown_snoc, posP_snoc_succ, posQ_snoc_succ, distPQ]
  by_cases hc : Thrown τ
  · rcases posP_cases hc with h | h | h | h | h <;> simp [hc, h, eye] <;> grind
  · simp [hc]

/-- n + 1 回目のあとに P と Q が同じ位置にあるのは，n 回目のあとに P が 1 だけ進んでいて Q だけが動く
（5 の 1 通り）か，同じ位置にあって差が変わらない（1，3，6 の 3 通り）か，Q が 1 だけ進んでいて P だけが
動く（2，4 の 2 通り）とき。 -/
theorem card_y_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | Thrown ω ∧ posP ω (n + 1) = posQ ω (n + 1)} =
      #{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n + 1} +
        3 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n} +
          2 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posQ ω n = posP ω n + 1} := by
  rw [NyushiMath.card_filter_snoc, Fin.sum_univ_six]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [thrown_snoc, posP_snoc_succ, posQ_snoc_succ, distPQ]
  by_cases hc : Thrown τ
  · rcases posP_cases hc with h | h | h | h | h <;> simp [hc, h, eye] <;> grind
  · simp [hc]

/-- n + 1 回目のあとに Q が P より 1 だけ進んでいるのは，n 回目のあとに同じ位置にあって Q だけが動く
（5 の 1 通り）か，Q が 1 だけ進んでいて差が変わらない（1，3，6 の 3 通り）とき。 -/
theorem card_z_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | Thrown ω ∧ posQ ω (n + 1) = posP ω (n + 1) + 1} =
      #{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n} +
        3 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posQ ω n = posP ω n + 1} := by
  rw [NyushiMath.card_filter_snoc, Fin.sum_univ_six]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [thrown_snoc, posP_snoc_succ, posQ_snoc_succ, distPQ]
  by_cases hc : Thrown τ
  · rcases posP_cases hc with h | h | h | h | h <;> simp [hc, h, eye] <;> grind
  · simp [hc]

/-- n + 1 回目に初めて距離が 2 となるのは，n 回目のあとに P が 1 だけ進んでいて P だけが動く
（2，4 の 2 通り）か，Q が 1 だけ進んでいて Q だけが動く（5 の 1 通り）とき。 -/
theorem card_p_succ (n : ℕ) :
    #{ω : Fin (n + 1) → Fin 6 | Thrown ω ∧ distPQ ω (n + 1) = 2} =
      2 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n + 1} +
        #{ω : Fin n → Fin 6 | Thrown ω ∧ posQ ω n = posP ω n + 1} := by
  rw [NyushiMath.card_filter_snoc, Fin.sum_univ_six]
  simp only [card_filter, mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun τ _ ↦ ?_
  simp only [thrown_snoc, posP_snoc_succ, posQ_snoc_succ, distPQ]
  by_cases hc : Thrown τ
  · rcases posP_cases hc with h | h | h | h | h <;> simp [hc, h, eye] <;> grind
  · simp [hc]

/-- x_{n+1} = (1/2)x_n + (1/3)y_n（n = 0 も含む）。 -/
theorem x_succ (n : ℕ) : x (n + 1) = 1 / 2 * x n + 1 / 3 * y n := by
  unfold x y prob
  rw [card_x_succ]
  push_cast
  ring

/-- y_{n+1} = (1/6)x_n + (1/2)y_n + (1/3)z_n（n = 0 も含む）。 -/
theorem y_succ (n : ℕ) : y (n + 1) = 1 / 6 * x n + 1 / 2 * y n + 1 / 3 * z n := by
  unfold x y z prob
  rw [card_y_succ]
  push_cast
  ring

/-- z_{n+1} = (1/6)y_n + (1/2)z_n（n = 0 も含む）。 -/
theorem z_succ (n : ℕ) : z (n + 1) = 1 / 6 * y n + 1 / 2 * z n := by
  unfold y z prob
  rw [card_z_succ]
  push_cast
  ring

/-- p_{n+1} = (1/3)x_n + (1/6)z_n（n = 0 も含む）。 -/
theorem p_succ (n : ℕ) : p (n + 1) = 1 / 3 * x n + 1 / 6 * z n := by
  unfold p x z prob
  rw [card_p_succ]
  push_cast
  ring

/-- 投げる前は P と Q はともに原点にあるので x₀ = 0，y₀ = 1，z₀ = 0。 -/
theorem init_zero : x 0 = 0 ∧ y 0 = 1 ∧ z 0 = 0 := by
  simp [x, y, z, prob, Thrown, posP, posQ]

/-- 1 回目の目を考えて x₁ = 1/3，y₁ = 1/2，z₁ = 1/6。 -/
theorem init_one : x 1 = 1 / 3 ∧ y 1 = 1 / 2 ∧ z 1 = 1 / 6 := by
  obtain ⟨hx, hy, hz⟩ := init_zero
  rw [x_succ 0, y_succ 0, z_succ 0, hx, hy, hz]
  norm_num

/-- 2 回で距離が 2 となるのは，2 回とも P だけが動く（2 か 4 の目）か，2 回とも Q だけが動く
（5 の目）とき。 -/
theorem dist_two_iff : ∀ ω : Fin 2 → Fin 6, Thrown ω ∧ distPQ ω 2 = 2 ↔
    ((eye (ω 0) = 2 ∨ eye (ω 0) = 4) ∧ (eye (ω 1) = 2 ∨ eye (ω 1) = 4)) ∨
      (eye (ω 0) = 5 ∧ eye (ω 1) = 5) := by
  decide

/-- (1) (シ) p₂ = 5/36。 -/
theorem part1 : p 2 = 5 / 36 := by
  have h : #{ω : Fin 2 → Fin 6 | Thrown ω ∧ distPQ ω 2 = 2} = 5 := by
    -- 2² + 1² = 5 通り
    rw [filter_congr fun ω _ ↦ dist_two_iff ω]
    decide
  rw [p, prob, h]
  norm_num

/-- x_{n+1} - 2z_{n+1} = (1/2)(x_n - 2z_n) なので {x_n - 2z_n} は等比数列で，x₁ - 2z₁ = 0 より
n ≧ 1 で x_n = 2z_n。 -/
theorem x_eq {n : ℕ} (hn : 1 ≤ n) : x n = 2 * z n := by
  have h := NyushiMath.eq_mul_pow_of_succ_of_one_le (a := fun n ↦ x n - 2 * z n) (r := 1 / 2)
    (fun n _ ↦ by simp only [x_succ, z_succ]; ring) hn
  obtain ⟨hx, -, hz⟩ := init_one
  norm_num [hx, hz] at h
  linarith

/-- (2) (ス) 1/6，(セ) 1/2，(ソ) 1/3，(タ) 2：
y_{n+1} = (1/6)x_n + (1/2)y_n + (1/3)z_n，x_n = 2z_n。
x_n = 2z_n なので，この等式を満たす係数は1通りではない。(ス)(セ)(ソ) には，P と Q の位置関係ごとに，
次の1回で同じ位置になる確率を答える。 -/
theorem part2 (n : ℕ) (hn : 1 ≤ n) :
    y (n + 1) = 1 / 6 * x n + 1 / 2 * y n + 1 / 3 * z n ∧ x n = 2 * z n := by
  exact ⟨y_succ n, x_eq hn⟩

/-- (2) より，n ≧ 1 で y_{n+1} = (1/2)y_n + (2/3)z_n。 -/
theorem y_succ_of_one_le {n : ℕ} (hn : 1 ≤ n) : y (n + 1) = 1 / 2 * y n + 2 / 3 * z n := by
  obtain ⟨h, hx⟩ := part2 n hn
  rw [h, hx]
  ring

/-- 関係式がすべての n ≧ 1 で成り立つのは，y_n，z_n だけの式に直したときの両辺の z_n，y_n の係数が
それぞれ等しいとき（必要性は n = 1，2 の場合による）。 -/
theorem mem_constPairs_iff (α β : ℝ) :
    (α, β) ∈ constPairs ↔ 1 / 2 + 2 / 3 * α = β ∧ 1 / 6 + 1 / 2 * α = α * β := by
  simp only [constPairs, Set.mem_ofPred_eq]
  constructor
  · intro h
    obtain ⟨-, hy₁, hz₁⟩ := init_one
    have hy₂ := y_succ_of_one_le (le_refl 1)
    have hz₂ := z_succ 1
    have h₁ := h 1 le_rfl
    have h₂ := h 2 (by omega)
    rw [y_succ_of_one_le (by omega), z_succ, hy₂, hz₂, hy₁, hz₁] at h₂
    rw [hy₂, hz₂, hy₁, hz₁] at h₁
    constructor <;> linarith
  · rintro ⟨h₁, h₂⟩ n hn
    rw [y_succ_of_one_le hn, z_succ]
    linear_combination z n * h₁ + y n * h₂

/-- (3) (チ)(ツ) 関係式を満たす定数の組 (α, β) は (1/2, 5/6) と (-1/2, 1/6) の 2 組。 -/
theorem part3 : constPairs = {(1 / 2, 5 / 6), (-1 / 2, 1 / 6)} := by
  ext ⟨α, β⟩
  rw [mem_constPairs_iff]
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨h₁, h₂⟩
    -- β を消去して α² = 1/4
    have h : (α - 1 / 2) * (α + 1 / 2) = 0 := by
      rw [← h₁] at h₂
      linear_combination (-3 / 2) * h₂
    rcases mul_eq_zero.1 h with h | h
    · left; constructor <;> linarith
    · right; constructor <;> linarith
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> norm_num

/-- (3) より {z_n + (1/2)y_n}，{z_n - (1/2)y_n} は公比 5/6，1/6 の等比数列なので，n ≧ 1 で
z_n = (1/4){(5/6)ⁿ - (1/6)ⁿ}。 -/
theorem z_eq {n : ℕ} (hn : 1 ≤ n) : z n = 1 / 4 * ((5 / 6) ^ n - (1 / 6) ^ n) := by
  have hα : ((1 / 2, 5 / 6) : ℝ × ℝ) ∈ constPairs := by rw [part3]; simp
  have hβ : ((-1 / 2, 1 / 6) : ℝ × ℝ) ∈ constPairs := by rw [part3]; simp
  have h₁ := NyushiMath.eq_mul_pow_of_succ_of_one_le (a := fun n ↦ z n + 1 / 2 * y n) hα hn
  have h₂ := NyushiMath.eq_mul_pow_of_succ_of_one_le (a := fun n ↦ z n + -1 / 2 * y n) hβ hn
  obtain ⟨-, hy, hz⟩ := init_one
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  simp only [hy, hz, Nat.add_sub_cancel] at h₁ h₂
  rw [pow_succ, pow_succ]
  linear_combination (h₁ + h₂) / 2

/-- (4) (テ) p_n = (5/24){(5/6)ⁿ⁻¹ - (1/6)ⁿ⁻¹}。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) :
    p n = 5 / 24 * ((5 / 6) ^ (n - 1) - (1 / 6) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  rw [Nat.add_sub_cancel, p_succ]
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · -- 1 回では距離は 2 にならない
    obtain ⟨hx, -, hz⟩ := init_zero
    rw [hx, hz]
    norm_num
  · -- p_{m+1} = (1/3)x_m + (1/6)z_m = (5/6)z_m
    rw [x_eq hm, z_eq hm]
    ring

namespace Alt.Reflection

/-- 1 回の目 d による「P の座標 - Q の座標」の変化：2，4 で +1，5 で -1，1，3，6 で 0。 -/
def sgn : Fin 6 → SignType := ![0, 1, 0, 1, -1, 0]

/-- 変化が +1，0，-1 である目の個数：2，3，1。 -/
def weight (s : SignType) : ℕ := #{d | sgn d = s}

/-- 変化の列 t の k 回目までの和。 -/
def walk {n : ℕ} (t : Fin n → SignType) (k : ℕ) : ℤ := ∑ i : Fin n with i.val < k, (t i : ℤ)

/-- k 回目のあとの「P の座標 - Q の座標」は，変化の列の k 回目までの和。 -/
theorem posP_sub_posQ {n : ℕ} (ω : Fin n → Fin 6) (k : ℕ) :
    posP ω k - posQ ω k = walk (sgn ∘ ω) k := by
  have h : ∀ d : Fin 6, ((if Even (eye d) then 1 else 0) -
      (if eye d = 5 ∨ eye d = 6 then 1 else 0) : ℤ) = (sgn d : ℤ) := by decide
  simp only [posP, posQ, walk, ← sum_sub_distrib, h, Function.comp_apply]

/-- 変化の列だけで決まる条件 E を満たす目の出方の個数は，E を満たす変化の列 t ごとの，
変化の列が t である目の出方の個数（各回の目の個数の積）の和。 -/
theorem card_comp {n : ℕ} (E : (Fin n → SignType) → Prop) [DecidablePred E] :
    #{ω : Fin n → Fin 6 | E (sgn ∘ ω)} = ∑ t with E t, ∏ i, weight (t i) := by
  rw [card_eq_sum_card_fiberwise (f := fun ω ↦ sgn ∘ ω) (t := ({t | E t} : Finset _))
    fun ω hω ↦ by simpa using hω]
  refine sum_congr rfl fun t ht ↦ ?_
  unfold weight
  rw [← Fintype.card_piFinset]
  congr 1
  ext ω
  simp only [mem_filter, mem_univ, true_and, Fintype.mem_piFinset] at ht ⊢
  constructor
  · rintro ⟨-, h⟩ i
    exact congrFun h i
  · intro h
    have h' : sgn ∘ ω = t := funext h
    exact ⟨h' ▸ ht, h'⟩

/-- 変化の +1 と -1 を入れ替えると，目の出方の個数は (+1 の回数) - (-1 の回数) の分だけ 2 倍される：
t の重みは，-t の重みの 2 ^ (t の和) 倍。 -/
theorem prod_weight {n : ℕ} (t : Fin n → SignType) :
    (∏ i, weight (t i) : ℝ) = 2 ^ walk t n * ∏ i, (weight (-t i) : ℝ) := by
  have h (s : SignType) : (weight s : ℝ) = 2 ^ (s : ℤ) * (weight (-s) : ℝ) := by
    have h₁ : weight 1 = 2 := by decide
    have h₀ : weight 0 = 3 := by decide
    have h₂ : weight (-1) = 1 := by decide
    cases s
    · simp [h₀]
    · simp [h₁, h₂]
    · simp [h₁, h₂]
  have hz (S : Finset (Fin n)) :
      (2 : ℝ) ^ ∑ i ∈ S, (t i : ℤ) = ∏ i ∈ S, (2 : ℝ) ^ (t i : ℤ) := by
    induction S using Finset.induction_on with
    | empty => simp
    | insert a S ha ih => rw [sum_insert ha, prod_insert ha, zpow_add₀ two_ne_zero, ih]
  rw [walk, filter_true_of_mem fun i _ ↦ i.isLt, hz, ← prod_mul_distrib]
  exact prod_congr rfl fun i _ ↦ h (t i)

/-- 変化の +1 と -1 を入れ替えると，各回のあとの座標の差は符号が変わる。 -/
theorem walk_neg {n : ℕ} (t : Fin n → SignType) (k : ℕ) : walk (-t) k = -walk t k := by
  have h : ∀ s : SignType, ((-s : SignType) : ℤ) = -(s : ℤ) := by decide
  simp only [walk, Pi.neg_apply, h, sum_neg_distrib]

/-- P が Q より 1 だけ進んで終わる目の出方と，Q が P より 1 だけ進んで終わる目の出方は，変化の +1 と
-1 の入れ替えで対応し，個数は前者が後者の 2 倍。 -/
theorem card_x_eq (n : ℕ) :
    (#{ω : Fin n → Fin 6 | Thrown ω ∧ posP ω n = posQ ω n + 1} : ℝ) =
      2 * #{ω : Fin n → Fin 6 | Thrown ω ∧ posQ ω n = posP ω n + 1} := by
  have hx (ω : Fin n → Fin 6) : Thrown ω ∧ posP ω n = posQ ω n + 1 ↔
      (∀ k < n, |walk (sgn ∘ ω) k| ≠ 2) ∧ walk (sgn ∘ ω) n = 1 := by
    simp only [← posP_sub_posQ, sub_eq_iff_eq_add', Thrown, distPQ]
  have hz (ω : Fin n → Fin 6) : Thrown ω ∧ posQ ω n = posP ω n + 1 ↔
      (∀ k < n, |walk (sgn ∘ ω) k| ≠ 2) ∧ walk (sgn ∘ ω) n = -1 := by
    simp only [← posP_sub_posQ, Thrown, distPQ]
    refine and_congr_right fun _ ↦ ?_
    omega
  rw [filter_congr fun ω _ ↦ hx ω, filter_congr fun ω _ ↦ hz ω,
    card_comp fun t ↦ (∀ k < n, |walk t k| ≠ 2) ∧ walk t n = 1,
    card_comp fun t ↦ (∀ k < n, |walk t k| ≠ 2) ∧ walk t n = -1]
  push_cast
  rw [mul_sum]
  refine sum_nbij' (fun t ↦ -t) (fun t ↦ -t) ?_ ?_ (fun t _ ↦ neg_neg t) (fun t _ ↦ neg_neg t) ?_
  · intro t ht
    simpa [walk_neg] using ht
  · intro t ht
    simpa [walk_neg, neg_eq_iff_eq_neg] using ht
  · intro t ht
    rw [prod_weight, (mem_filter.1 ht).2.2, zpow_one]
    rfl

/-- (2) 別解（P と Q の動きの入れ替え）：
y_{n+1} = (1/6)x_n + (1/2)y_n + (1/3)z_n，x_n = 2z_n。 -/
theorem part2 (n : ℕ) (_hn : 1 ≤ n) :
    y (n + 1) = 1 / 6 * x n + 1 / 2 * y n + 1 / 3 * z n ∧ x n = 2 * z n := by
  refine ⟨y_succ n, ?_⟩
  rw [x, z, prob, prob, card_x_eq, mul_div_assoc]

end Alt.Reflection

namespace Alt.TransitionMatrix

open Matrix

/-- (x_{n+1}, y_{n+1}, z_{n+1})ᵀ = M (x_n, y_n, z_n)ᵀ（M は推移行列）。 -/
theorem vec_succ (n : ℕ) :
    ![x (n + 1), y (n + 1), z (n + 1)] =
      !![1 / 2, 1 / 3, 0; 1 / 6, 1 / 2, 1 / 3; 0, 1 / 6, 1 / 2] *ᵥ ![x n, y n, z n] := by
  rw [x_succ, y_succ, z_succ]
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three]

/-- M の固有値 5/6 の固有ベクトルは (2, 2, 1)ᵀ。 -/
theorem mulVec_five_sixths :
    !![(1 / 2 : ℝ), 1 / 3, 0; 1 / 6, 1 / 2, 1 / 3; 0, 1 / 6, 1 / 2] *ᵥ ![2, 2, 1] =
      (5 / 6 : ℝ) • ![2, 2, 1] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- M の固有値 1/6 の固有ベクトルは (2, -2, 1)ᵀ。 -/
theorem mulVec_one_sixth :
    !![(1 / 2 : ℝ), 1 / 3, 0; 1 / 6, 1 / 2, 1 / 3; 0, 1 / 6, 1 / 2] *ᵥ ![2, -2, 1] =
      (1 / 6 : ℝ) • ![2, -2, 1] := by
  ext i
  fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_three] <;> norm_num

/-- (x₀, y₀, z₀)ᵀ = (0, 1, 0)ᵀ を固有ベクトルで表して M をくり返しかけると，
(x_n, y_n, z_n)ᵀ = (1/4)(5/6)ⁿ(2, 2, 1)ᵀ - (1/4)(1/6)ⁿ(2, -2, 1)ᵀ。 -/
theorem vec_eq (n : ℕ) :
    ![x n, y n, z n] =
      (1 / 4 * (5 / 6) ^ n : ℝ) • ![2, 2, 1] - (1 / 4 * (1 / 6) ^ n : ℝ) • ![2, -2, 1] := by
  induction n with
  | zero =>
    obtain ⟨hx, hy, hz⟩ := init_zero
    rw [hx, hy, hz]
    ext i
    fin_cases i <;> norm_num
  | succ n ih =>
    rw [vec_succ, ih, mulVec_sub, mulVec_smul, mulVec_smul, mulVec_five_sixths,
      mulVec_one_sixth, smul_smul, smul_smul, pow_succ, pow_succ, mul_assoc, mul_assoc]

/-- (4) 別解（推移行列の固有ベクトル）：p_n = (5/24){(5/6)ⁿ⁻¹ - (1/6)ⁿ⁻¹}。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) :
    p n = 5 / 24 * ((5 / 6) ^ (n - 1) - (1 / 6) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  have hx : x m = 1 / 4 * (5 / 6) ^ m * 2 - 1 / 4 * (1 / 6) ^ m * 2 := congrFun (vec_eq m) 0
  have hz : z m = 1 / 4 * (5 / 6) ^ m * 1 - 1 / 4 * (1 / 6) ^ m * 1 := congrFun (vec_eq m) 2
  rw [Nat.add_sub_cancel, p_succ, hx, hz]
  ring

end Alt.TransitionMatrix

namespace Alt.ThreeTerm

/-- x_n = 2z_n（n = 0 では x₀ = z₀ = 0）なので，p_{n+1} = (5/6)z_n。 -/
theorem p_succ_eq (n : ℕ) : p (n + 1) = 5 / 6 * z n := by
  rw [p_succ]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain ⟨hx, -, hz⟩ := init_zero
    rw [hx, hz]
    norm_num
  · rw [x_eq hn]
    ring

/-- {y_n} を消去して，z_{n+2} = z_{n+1} - (5/36)z_n。 -/
theorem z_add_two (n : ℕ) : z (n + 2) = 1 * z (n + 1) + -5 / 36 * z n := by
  have hx : x n = 2 * z n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · obtain ⟨hx, -, hz⟩ := init_zero
      rw [hx, hz, mul_zero]
    · exact x_eq hn
  rw [z_succ (n + 1), y_succ, hx]
  linear_combination (-1 / 2) * z_succ n

/-- (4) 別解（3項間漸化式）：p_n = (5/24){(5/6)ⁿ⁻¹ - (1/6)ⁿ⁻¹}。 -/
theorem part4 (n : ℕ) (hn : 1 ≤ n) :
    p n = 5 / 24 * ((5 / 6) ^ (n - 1) - (1 / 6) ^ (n - 1)) := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
  -- 特性方程式 t² = t - 5/36 の解は 5/6，1/6
  have h := NyushiMath.eq_of_add_two_eq (a := z) (α := 5 / 6) (β := 1 / 6) (by norm_num)
    (by norm_num) (by norm_num) z_add_two m
  rw [init_one.2.2, init_zero.2.2] at h
  rw [Nat.add_sub_cancel, p_succ_eq, h]
  ring

end Alt.ThreeTerm

end NyushiMath.Keio.Y2025.SciEng.Problem03
