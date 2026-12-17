module

public import Mathlib

/-!
# 東京科学大学 2025年度入試 医学科 第2問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/ScienceTokyo/Y2025/MedDent/Problem02/README.md)
-/

@[expose] public section

namespace NyushiMath.ScienceTokyo.Y2025.MedDent.Problem02

/-- 座標平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 点 O(0, 0), A(2, 4), B(3, 7)。 -/
noncomputable def O : Plane := !₂[0, 0]
@[inherit_doc O] noncomputable def A : Plane := !₂[2, 4]
@[inherit_doc O] noncomputable def B : Plane := !₂[3, 7]

/-- L：OP→ = m OA→ + n OB→ となる整数 m, n が存在するような点 P 全体の集合。 -/
def L : Set Plane := {P | ∃ m n : ℤ, P - O = (m : ℝ) • (A - O) + (n : ℝ) • (B - O)}

/-- 点 P₁(1, 1), P₂(2, 1), P₃(3, 1)。 -/
noncomputable def P₁ : Plane := !₂[1, 1]
@[inherit_doc P₁] noncomputable def P₂ : Plane := !₂[2, 1]
@[inherit_doc P₁] noncomputable def P₃ : Plane := !₂[3, 1]

/-- (3) の条件：A', B' は L の要素で，L の任意の要素 P に対して OP→ = m' OA'→ + n' OB'→
となる整数 m', n' が存在する。 -/
def Cond3 (A' B' : Plane) : Prop :=
  A' ∈ L ∧ B' ∈ L ∧
    ∀ P ∈ L, ∃ m' n' : ℤ, P - O = (m' : ℝ) • (A' - O) + (n' : ℝ) • (B' - O)

/-- M：任意の L の要素 P に対して内積 OP→ · OQ→ が整数となるような点 Q 全体の集合。 -/
def M : Set Plane := {Q | ∀ P ∈ L, ∃ k : ℤ, inner ℝ (P - O) (Q - O) = k}

/-- 平面の点は x 座標と y 座標で決まる。 -/
theorem eq_iff {P : Plane} {x y : ℝ} : P = !₂[x, y] ↔ P 0 = x ∧ P 1 = y := by
  constructor
  · rintro rfl
    simp
  · rintro ⟨h₀, h₁⟩
    ext i
    fin_cases i <;> simp [h₀, h₁]

/-- O は原点なので OP→ は P の位置ベクトルそのもの。 -/
theorem sub_O (P : Plane) : P - O = P := by
  ext i
  fin_cases i <;> simp [O]

/-- OP→ = m OA→ + n OB→ を成分で書くと (x, y) = (2m + 3n, 4m + 7n)。 -/
theorem sub_O_eq_iff (P : Plane) (m n : ℝ) :
    P - O = m • (A - O) + n • (B - O) ↔ P 0 = 2 * m + 3 * n ∧ P 1 = 4 * m + 7 * n := by
  have hv : m • (A - O) + n • (B - O) = !₂[2 * m + 3 * n, 4 * m + 7 * n] := by
    ext i
    fin_cases i <;> simp [O, A, B] <;> ring
  rw [sub_O, hv, eq_iff]

/-- L は，整数 a, b を用いて (a + b, a - b) と表せる点全体（OA→ = 3(1, 1) - (1, -1)，
OB→ = 5(1, 1) - 2(1, -1) で，逆に (1, 1) = 7OA→ - 4OB→，(1, -1) = 5OA→ - 3OB→）。 -/
theorem mem_L_iff (P : Plane) : P ∈ L ↔ ∃ a b : ℤ, P 0 = a + b ∧ P 1 = a - b := by
  simp only [L, sub_O_eq_iff]
  constructor
  · rintro ⟨m, n, h₀, h₁⟩
    refine ⟨3 * m + 5 * n, -m - 2 * n, ?_, ?_⟩ <;> push_cast <;> linarith
  · rintro ⟨a, b, h₀, h₁⟩
    refine ⟨2 * a + 5 * b, -a - 3 * b, ?_, ?_⟩ <;> push_cast <;> linarith

/-- (1) P₁ は L に属し，P₂ は L に属さず，P₃ は L に属する。 -/
theorem part1 : P₁ ∈ L ∧ P₂ ∉ L ∧ P₃ ∈ L := by
  refine ⟨(mem_L_iff _).2 ⟨1, 0, by simp [P₁], by simp [P₁]⟩, fun h ↦ ?_,
    (mem_L_iff _).2 ⟨2, 1, by simp [P₃]; norm_num, by simp [P₃]; norm_num⟩⟩
  obtain ⟨a, b, h₀, h₁⟩ := (mem_L_iff _).1 h
  simp only [Fin.isValue, P₂, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
    at h₀ h₁
  have : ((2 * a : ℤ) : ℝ) = 3 := by push_cast; linarith
  have : 2 * a = 3 := by exact_mod_cast this
  omega

/-- (2) L に属する点のうち x 軸上にあるものは (2k, 0)（k は整数）の全体。 -/
theorem part2 : {P | P ∈ L ∧ P 1 = 0} = {P | ∃ k : ℤ, P = !₂[2 * (k : ℝ), 0]} := by
  ext P
  simp only [Set.mem_ofPred_eq, mem_L_iff, eq_iff]
  constructor
  · rintro ⟨⟨a, b, h₀, h₁⟩, h⟩
    exact ⟨a, by linarith, h⟩
  · rintro ⟨k, h₀, h₁⟩
    exact ⟨⟨k, k, by linarith, by linarith⟩, h₁⟩

/-- L の要素 P = (a + b, a - b) について |OP→|² = 2(a² + b²)。 -/
theorem norm_sq_of_mem_L {P : Plane} {a b : ℤ} (h₀ : P 0 = a + b) (h₁ : P 1 = a - b) :
    ‖P - O‖ ^ 2 = 2 * ((a : ℝ) ^ 2 + (b : ℝ) ^ 2) := by
  rw [sub_O, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, h₀, h₁]
  ring

/-- O と異なる L の要素 P について |OP→| ≥ √2。 -/
theorem sqrt_two_le_norm {P : Plane} (hP : P ∈ L) (hne : P ≠ O) : √2 ≤ ‖P - O‖ := by
  obtain ⟨a, b, h₀, h₁⟩ := (mem_L_iff P).1 hP
  have hab : a ≠ 0 ∨ b ≠ 0 := by
    by_contra! h
    obtain ⟨rfl, rfl⟩ := h
    exact hne (eq_iff.2 ⟨by simpa using h₀, by simpa using h₁⟩ |>.trans (by simp [O]))
  have h1 : (1 : ℝ) ≤ (a : ℝ) ^ 2 + (b : ℝ) ^ 2 := by
    have : (1 : ℤ) ≤ a ^ 2 + b ^ 2 := by
      rcases hab with h | h
      · nlinarith [sq_nonneg b, Int.one_le_abs h, sq_abs a]
      · nlinarith [sq_nonneg a, Int.one_le_abs h, sq_abs b]
    exact_mod_cast this
  rw [Real.sqrt_le_left (norm_nonneg _), norm_sq_of_mem_L h₀ h₁]
  linarith

/-- 1 つのベクトル v の整数倍だけでは L のすべての要素を表せない（(1, 1) と (1, -1) が
同時に v の整数倍になることはない）。 -/
theorem not_forall_smul (v : Plane) : ¬ ∀ P ∈ L, ∃ n : ℤ, P - O = (n : ℝ) • v := by
  intro h
  obtain ⟨n₁, h₁⟩ := h !₂[1, 1] ((mem_L_iff _).2 ⟨1, 0, by simp, by simp⟩)
  obtain ⟨n₂, h₂⟩ := h !₂[1, -1] ((mem_L_iff _).2 ⟨0, 1, by simp, by simp⟩)
  have e₁ := congrArg (· 0) h₁
  have e₂ := congrArg (· 1) h₁
  have e₃ := congrArg (· 0) h₂
  have e₄ := congrArg (· 1) h₂
  simp only [Fin.isValue, O, PiLp.sub_apply, Matrix.cons_val_zero, sub_zero, PiLp.smul_apply,
    smul_eq_mul, Matrix.cons_val_one, Matrix.cons_val_fin_one] at e₁ e₂ e₃ e₄
  have : (n₁ : ℝ) = n₂ := by linear_combination n₁ * e₃ - n₂ * e₁
  nlinarith

/-- (3) の条件は A' と B' について対称。 -/
theorem cond3_comm {A' B' : Plane} (h : Cond3 A' B') : Cond3 B' A' := by
  obtain ⟨hA, hB, h⟩ := h
  refine ⟨hB, hA, fun P hP ↦ ?_⟩
  obtain ⟨m, n, e⟩ := h P hP
  exact ⟨n, m, e.trans (add_comm _ _)⟩

/-- (3) の条件を満たす A' は O と異なる。 -/
theorem ne_O_of_cond3 {A' B' : Plane} (h : Cond3 A' B') : A' ≠ O := by
  rintro rfl
  refine not_forall_smul (B' - O) fun P hP ↦ ?_
  obtain ⟨m, n, e⟩ := h.2.2 P hP
  exact ⟨n, by simpa using e⟩

/-- A' = (1, 1)，B' = (1, -1) は (3) の条件を満たす。 -/
theorem cond3_example : Cond3 !₂[1, 1] !₂[1, -1] := by
  refine ⟨(mem_L_iff _).2 ⟨1, 0, by simp, by simp⟩, (mem_L_iff _).2 ⟨0, 1, by simp, by simp⟩,
    fun P hP ↦ ?_⟩
  obtain ⟨a, b, h₀, h₁⟩ := (mem_L_iff P).1 hP
  refine ⟨a, b, ?_⟩
  ext i
  fin_cases i <;> simp [O, h₀, h₁]
  ring

/-- (3) |OA'→| + |OB'→| の最小値は 2√2。 -/
theorem part3 :
    IsLeast ((fun X : Plane × Plane ↦ ‖X.1 - O‖ + ‖X.2 - O‖) '' {X | Cond3 X.1 X.2})
      (2 * √2) := by
  constructor
  · refine ⟨(!₂[1, 1], !₂[1, -1]), cond3_example, ?_⟩
    have h₁ := norm_sq_of_mem_L (P := !₂[1, 1]) (a := 1) (b := 0) (by simp) (by simp)
    have h₂ := norm_sq_of_mem_L (P := !₂[1, -1]) (a := 0) (b := 1) (by simp) (by simp)
    norm_num at h₁ h₂
    have n₁ : ‖!₂[1, 1] - O‖ = √2 := by rw [← h₁, Real.sqrt_sq (norm_nonneg _)]
    have n₂ : ‖!₂[1, -1] - O‖ = √2 := by rw [← h₂, Real.sqrt_sq (norm_nonneg _)]
    dsimp only
    rw [n₁, n₂]
    ring
  · rintro _ ⟨⟨A', B'⟩, h, rfl⟩
    have hA := sqrt_two_le_norm h.1 (ne_O_of_cond3 h)
    have hB := sqrt_two_le_norm h.2.1 (ne_O_of_cond3 (cond3_comm h))
    dsimp only
    linarith

/-- M は x + y，x - y がともに整数となる点 (x, y) 全体。 -/
theorem mem_M_iff (Q : Plane) :
    Q ∈ M ↔ (∃ k : ℤ, Q 0 + Q 1 = k) ∧ ∃ k : ℤ, Q 0 - Q 1 = k := by
  have hin (P : Plane) : inner ℝ (P - O) (Q - O) = P 0 * Q 0 + P 1 * Q 1 := by
    rw [sub_O, sub_O, EuclideanSpace.inner_eq_star_dotProduct]
    simp [dotProduct, Fin.sum_univ_two]
    ring
  simp only [M, Set.mem_ofPred_eq, hin]
  constructor
  · intro h
    obtain ⟨k₁, e₁⟩ := h !₂[1, 1] ((mem_L_iff _).2 ⟨1, 0, by simp, by simp⟩)
    obtain ⟨k₂, e₂⟩ := h !₂[1, -1] ((mem_L_iff _).2 ⟨0, 1, by simp, by simp⟩)
    exact ⟨⟨k₁, by simpa using e₁⟩, ⟨k₂, by simpa [sub_eq_add_neg] using e₂⟩⟩
  · rintro ⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩ P hP
    obtain ⟨a, b, h₀, h₁⟩ := (mem_L_iff P).1 hP
    refine ⟨a * k₁ + b * k₂, ?_⟩
    rw [h₀, h₁]
    push_cast
    linear_combination (a : ℝ) * e₁ + (b : ℝ) * e₂

/-- (4) M の要素のうち x 座標，y 座標の絶対値がともに 1 以下であるものは (0, 0), (±1, 0),
(0, ±1), (±1, ±1), (±1/2, ±1/2)（複号任意）の 13 点。 -/
theorem part4 :
    {Q | Q ∈ M ∧ |Q 0| ≤ 1 ∧ |Q 1| ≤ 1} =
      {!₂[0, 0], !₂[1, 0], !₂[-1, 0], !₂[0, 1], !₂[0, -1],
        !₂[1, 1], !₂[1, -1], !₂[-1, 1], !₂[-1, -1],
        !₂[1 / 2, 1 / 2], !₂[1 / 2, -1 / 2], !₂[-1 / 2, 1 / 2], !₂[-1 / 2, -1 / 2]} := by
  ext Q
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff, eq_iff, mem_M_iff]
  constructor
  · rintro ⟨⟨⟨k₁, e₁⟩, ⟨k₂, e₂⟩⟩, hx, hy⟩
    have hx' : Q 0 = (k₁ + k₂) / 2 := by linarith
    have hy' : Q 1 = (k₁ - k₂) / 2 := by linarith
    rw [hx'] at hx ⊢
    rw [hy'] at hy ⊢
    rw [abs_le] at hx hy
    have c₁ : (k₁ : ℝ) + k₂ ≤ 2 := by linarith
    have c₂ : (-2 : ℝ) ≤ k₁ + k₂ := by linarith
    have c₃ : (k₁ : ℝ) - k₂ ≤ 2 := by linarith
    have c₄ : (-2 : ℝ) ≤ k₁ - k₂ := by linarith
    have c₁' : k₁ + k₂ ≤ 2 := by exact_mod_cast c₁
    have c₂' : -2 ≤ k₁ + k₂ := by exact_mod_cast c₂
    have c₃' : k₁ - k₂ ≤ 2 := by exact_mod_cast c₃
    have c₄' : -2 ≤ k₁ - k₂ := by exact_mod_cast c₄
    obtain ⟨b₁, b₁'⟩ : -2 ≤ k₁ ∧ k₁ ≤ 2 := by omega
    obtain ⟨b₂, b₂'⟩ : -2 ≤ k₂ ∧ k₂ ≤ 2 := by omega
    interval_cases k₁ <;> interval_cases k₂ <;> first | omega | norm_num
  · rintro (⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ |
      ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩ | ⟨h₀, h₁⟩) <;>
    rw [h₀, h₁] <;>
    refine ⟨⟨?_, ?_⟩, by norm_num [abs_le], by norm_num [abs_le]⟩ <;>
    first
      | (refine ⟨0, ?_⟩; norm_num; done) | (refine ⟨1, ?_⟩; norm_num; done)
      | (refine ⟨-1, ?_⟩; norm_num; done) | (refine ⟨2, ?_⟩; norm_num; done)
      | (refine ⟨-2, ?_⟩; norm_num)

namespace Alt.LinearSystem

/-- 連立方程式 2m + 3n = x，4m + 7n = y を解くと m = (7x - 3y) / 2，n = y - 2x。 -/
theorem system_iff (x y m n : ℝ) :
    x = 2 * m + 3 * n ∧ y = 4 * m + 7 * n ↔ m = (7 * x - 3 * y) / 2 ∧ n = y - 2 * x := by
  constructor
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> ring

/-- (1) 別解（連立方程式を解く）：P₁ は L に属し，P₂ は L に属さず，P₃ は L に属する。 -/
theorem part1 : P₁ ∈ L ∧ P₂ ∉ L ∧ P₃ ∈ L := by
  simp only [L, Set.mem_ofPred_eq, sub_O_eq_iff, system_iff]
  refine ⟨⟨2, -1, ?_⟩, ?_, ⟨9, -5, ?_⟩⟩
  · -- P₁：(m, n) = (2, -1)
    norm_num [P₁]
  · -- P₂：m = 11/2 となり，整数でない
    rintro ⟨m, n, hm, -⟩
    have hm : (m : ℝ) = 11 / 2 := by
      rw [hm]
      norm_num [P₂]
    have : 2 * m = 11 := by
      have : 2 * (m : ℝ) = 11 := by linarith
      exact_mod_cast this
    omega
  · -- P₃：(m, n) = (9, -5)
    norm_num [P₃]

/-- 4m + 7n = 0 の整数解は (m, n) = (7k, -4k)（k は整数）。4 と 7 は互いに素なので，
4m = -7n から m は 7 の倍数になる。 -/
theorem four_mul_add_seven_mul_eq_zero_iff (m n : ℤ) :
    4 * m + 7 * n = 0 ↔ ∃ k : ℤ, m = 7 * k ∧ n = -4 * k := by
  constructor
  · intro h
    have hcop : IsCoprime (7 : ℤ) 4 := by norm_num
    have hdvd : (7 : ℤ) ∣ 4 * m := ⟨-n, by linarith⟩
    obtain ⟨k, rfl⟩ := hcop.dvd_of_dvd_mul_left hdvd
    exact ⟨k, rfl, by linarith⟩
  · rintro ⟨k, rfl, rfl⟩
    ring

/-- (2) 別解（連立方程式を解く）：L に属する点のうち x 軸上にあるものは
(2k, 0)（k は整数）の全体。 -/
theorem part2 : {P | P ∈ L ∧ P 1 = 0} = {P | ∃ k : ℤ, P = !₂[2 * (k : ℝ), 0]} := by
  ext P
  simp only [L, Set.mem_ofPred_eq, sub_O_eq_iff, eq_iff]
  constructor
  · rintro ⟨⟨m, n, h₀, h₁⟩, h⟩
    have hmn : 4 * m + 7 * n = 0 := by
      have : 4 * (m : ℝ) + 7 * n = 0 := by rw [← h₁, h]
      exact_mod_cast this
    obtain ⟨k, rfl, rfl⟩ := (four_mul_add_seven_mul_eq_zero_iff m n).1 hmn
    refine ⟨k, ?_, h⟩
    rw [h₀]
    push_cast
    ring
  · rintro ⟨k, h₀, h₁⟩
    refine ⟨⟨7 * k, -4 * k, ?_, ?_⟩, h₁⟩
    · rw [h₀]
      push_cast
      ring
    · rw [h₁]
      push_cast
      ring

end Alt.LinearSystem

end NyushiMath.ScienceTokyo.Y2025.MedDent.Problem02
