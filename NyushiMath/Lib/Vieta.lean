module

public import Mathlib

/-!
# 解と係数の関係

受験数学で公式として使われるが Mathlib に（その形では）ないもの。

- n 次方程式 aₙxⁿ + ⋯ + a₁x + a₀ = 0 の相異なる n 個の解 α₁, …, αₙ について，
  α₁, …, αₙ から k 個選んだ積の和は (-1)ᵏ aₙ₋ₖ/aₙ。
- 2次方程式 ax² + bx + c = 0 の相異なる2解 α, β について α + β = -b/a，αβ = c/a。
- 3次方程式 ax³ + bx² + cx + d = 0 の相異なる3解 α, β, γ について
  α + β + γ = -b/a，αβ + βγ + γα = c/a，αβγ = -d/a。
- 3次方程式 ax³ + bx² + cx + d = 0 の3つの解（2重解は2個，3重解は3個と数える）が α, β, γ であることと，
  α + β + γ = -b/a，αβ + βγ + γα = c/a，αβγ = -d/a は同値。

Mathlib には根の多重集合 `Polynomial.roots` についての一般形
（`Polynomial.coeff_eq_esymm_roots_of_card`）と，2次式の根の多重集合が {x₁, x₂} であることとの
同値（`Polynomial.roots_quadratic_eq_pair_iff_of_ne_zero'`）はあるが，相異なる解を与えた形はない。
n 次の形は `Polynomial.coeff_eq_esymm_roots_of_card` から示し，2次・3次はその特殊形として導く。
重解を含む3次の形は，Mathlib には `Cubic` の言葉で解から係数を表す向き（`Cubic.b_eq_three_roots` など）
だけがあり，多項式の式で書いた同値の形はない。
実数でも複素数でも使えるよう，体 `K` で述べる。
-/

@[expose] public section

namespace NyushiMath

open Polynomial Finset

variable {K : Type*} [Field K]

/-- 解と係数の関係（n 次方程式）：aₙ ≠ 0 のとき，aₙxⁿ + ⋯ + a₁x + a₀ = 0 の相異なる n 個の解
α₁, …, αₙ について，k ≤ n なら α₁, …, αₙ から k 個選んだ積の和は (-1)ᵏ aₙ₋ₖ/aₙ。 -/
theorem vieta_esymm {n : ℕ} {a : ℕ → K} {α : Fin n → K} (ha : a n ≠ 0)
    (hα : Function.Injective α) (h : ∀ i, ∑ j ∈ range (n + 1), a j * α i ^ j = 0) {k : ℕ}
    (hk : k ≤ n) :
    ∑ s ∈ univ.powersetCard k, ∏ i ∈ s, α i = (-1) ^ k * a (n - k) / a n := by
  -- 左辺の多項式 p = Σ aⱼXʲ は n 次で最高次の係数が aₙ。
  set p : K[X] := ∑ j ∈ range (n + 1), C (a j) * X ^ j with hp
  have hcoeff (j : ℕ) (hj : j ≤ n) : p.coeff j = a j := by
    simp [hp, coeff_C_mul, coeff_X_pow, Nat.lt_succ_of_le hj]
  have hlow : degree (∑ j ∈ range n, C (a j) * X ^ j) < n := by
    refine (degree_sum_le _ _).trans_lt
      ((Finset.sup_lt_iff (WithBot.bot_lt_coe n)).2 fun j hj ↦ ?_)
    exact (degree_C_mul_X_pow_le j _).trans_lt (WithBot.coe_lt_coe.2 (mem_range.1 hj))
  have hdeg : p.natDegree = n := by
    rw [hp, sum_range_succ, add_comm, natDegree_add_eq_left_of_degree_lt,
      natDegree_C_mul_X_pow _ _ ha]
    rwa [degree_C_mul_X_pow _ ha]
  have hlead : p.leadingCoeff = a n := by rw [leadingCoeff, hdeg, hcoeff n le_rfl]
  have hp0 : p ≠ 0 := fun h0 ↦ ha (by rw [← hlead, h0, leadingCoeff_zero])
  -- p の根は α₁, …, αₙ（n 次式の根は高々 n 個）。
  have hroots : p.roots = univ.val.map α := by
    symm
    apply Multiset.eq_of_le_of_card_le
    · rw [Multiset.le_iff_subset (univ.nodup.map hα)]
      intro x hx
      obtain ⟨i, -, rfl⟩ := Multiset.mem_map.1 hx
      rw [mem_roots hp0, IsRoot, hp, ← coe_evalRingHom, map_sum]
      simpa using h i
    · simpa [hdeg] using card_roots' p
  have hcard : Multiset.card p.roots = p.natDegree := by simp [hroots, hdeg]
  -- Mathlib の解と係数の関係：aₙ₋ₖ = aₙ (-1)ᵏ eₖ(α₁, …, αₙ)。
  have hv := coeff_eq_esymm_roots_of_card hcard (k := n - k) (by omega)
  rw [hcoeff _ (by omega), hlead, hdeg, Nat.sub_sub_self hk, hroots, Finset.esymm_map_val] at hv
  have h1 : ((-1 : K) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
  rw [hv, show (-1 : K) ^ k * (a n * (-1) ^ k * ∑ t ∈ powersetCard k univ, t.prod α) =
    a n * (((-1) ^ k) ^ 2 * ∑ t ∈ powersetCard k univ, t.prod α) by ring, h1, one_mul,
    mul_div_cancel_left₀ _ ha]

/-- 解と係数の関係（2次方程式）：a ≠ 0 のとき，ax² + bx + c = 0 の相異なる2解 α, β について
α + β = -b/a，αβ = c/a。`vieta_esymm` で n = 2 の場合。 -/
theorem vieta_quadratic {a b c α β : K} (ha : a ≠ 0) (hαβ : α ≠ β)
    (hα : a * α ^ 2 + b * α + c = 0) (hβ : a * β ^ 2 + b * β + c = 0) :
    α + β = -b / a ∧ α * β = c / a := by
  -- 係数 a₀ = c，a₁ = b，a₂ = a，解 α₁ = α，α₂ = β とする。
  have hinj : Function.Injective ![α, β] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hroot : ∀ i, ∑ j ∈ range (2 + 1),
      (fun j ↦ if j = 0 then c else if j = 1 then b else a) j * ![α, β] i ^ j = 0 := by
    intro i
    fin_cases i
    · simp [sum_range_succ]; linear_combination hα
    · simp [sum_range_succ]; linear_combination hβ
  have h1 := vieta_esymm (n := 2) (by simpa using ha) hinj hroot (k := 1) (by norm_num)
  have h2 := vieta_esymm (n := 2) (by simpa using ha) hinj hroot (k := 2) le_rfl
  rw [show (univ : Finset (Fin 2)).powersetCard 2 = {univ} from powersetCard_self _] at h2
  exact ⟨by simpa [powersetCard_one, Fin.sum_univ_two] using h1,
    by simpa [Fin.prod_univ_two] using h2⟩

/-- 解と係数の関係（3次方程式）：a ≠ 0 のとき，ax³ + bx² + cx + d = 0 の相異なる3解 α, β, γ について
α + β + γ = -b/a，αβ + βγ + γα = c/a，αβγ = -d/a。`vieta_esymm` で n = 3 の場合。 -/
theorem vieta_cubic {a b c d α β γ : K} (ha : a ≠ 0) (hαβ : α ≠ β) (hβγ : β ≠ γ) (hγα : γ ≠ α)
    (hα : a * α ^ 3 + b * α ^ 2 + c * α + d = 0) (hβ : a * β ^ 3 + b * β ^ 2 + c * β + d = 0)
    (hγ : a * γ ^ 3 + b * γ ^ 2 + c * γ + d = 0) :
    α + β + γ = -b / a ∧ α * β + β * γ + γ * α = c / a ∧ α * β * γ = -d / a := by
  -- 係数 a₀ = d，a₁ = c，a₂ = b，a₃ = a，解 α₁ = α，α₂ = β，α₃ = γ とする。
  have hinj : Function.Injective ![α, β, γ] := by
    intro i j h
    fin_cases i <;> fin_cases j <;> simp_all [eq_comm]
  have hroot : ∀ i, ∑ j ∈ range (3 + 1), (fun j ↦ if j = 0 then d else if j = 1 then c
      else if j = 2 then b else a) j * ![α, β, γ] i ^ j = 0 := by
    intro i
    fin_cases i
    · simp [sum_range_succ]; linear_combination hα
    · simp [sum_range_succ]; linear_combination hβ
    · simp [sum_range_succ]; linear_combination hγ
  have h1 := vieta_esymm (n := 3) (by simpa using ha) hinj hroot (k := 1) (by norm_num)
  have h2 := vieta_esymm (n := 3) (by simpa using ha) hinj hroot (k := 2) (by norm_num)
  have h3 := vieta_esymm (n := 3) (by simpa using ha) hinj hroot (k := 3) le_rfl
  rw [show (univ : Finset (Fin 3)).powersetCard 2 = {{0, 1}, {0, 2}, {1, 2}} by decide,
    sum_insert (by decide), sum_insert (by decide), sum_singleton, prod_pair (by decide),
    prod_pair (by decide), prod_pair (by decide)] at h2
  rw [show (univ : Finset (Fin 3)).powersetCard 3 = {univ} from powersetCard_self _] at h3
  have h2' : α * β + (α * γ + β * γ) = c / a := by simpa using h2
  have h3' : α * β * γ = (-1) ^ 3 * d / a := by simpa [Fin.prod_univ_three] using h3
  refine ⟨by simpa [powersetCard_one, Fin.sum_univ_three] using h1, by linear_combination h2',
    by linear_combination h3'⟩

/-- 解と係数の関係（3次方程式，重解を含む）：a ≠ 0 のとき，ax³ + bx² + cx + d = 0 の3つの解（2重解は2個，
3重解は3個と数える）が α, β, γ であることと，α + β + γ = -b/a，αβ + βγ + γα = c/a，αβγ = -d/a は
同値。係数の体 `K` と解の体 `L` を分けて述べる。 -/
theorem aroots_cubic_eq_iff {L : Type*} [Field L] [Algebra K L] {a b c d : K} (ha : a ≠ 0)
    {α β γ : L} :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).aroots L = {α, β, γ} ↔
      α + β + γ = algebraMap K L (-b / a) ∧ α * β + β * γ + γ * α = algebraMap K L (c / a) ∧
        α * β * γ = algebraMap K L (-d / a) := by
  have ha' : algebraMap K L a ≠ 0 := (_root_.map_ne_zero _).2 ha
  simp only [map_div₀, map_neg, eq_div_iff ha']
  constructor
  · intro h
    have h3 : (Cubic.map (algebraMap K L) ⟨a, b, c, d⟩).roots = {α, β, γ} := by
      rw [Cubic.map_roots]
      exact h
    have hb := Cubic.b_eq_three_roots ha h3
    have hc := Cubic.c_eq_three_roots ha h3
    have hd := Cubic.d_eq_three_roots ha h3
    exact ⟨by linear_combination hb, by linear_combination -hc, by linear_combination hd⟩
  · rintro ⟨h₁, h₂, h₃⟩
    -- ax³ + bx² + cx + d = a(x - α)(x - β)(x - γ) と因数分解される。
    have hf : (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).map (algebraMap K L) =
        C (algebraMap K L a) * (({α, β, γ} : Multiset L).map fun x ↦ X - C x).prod := by
      have h₁' := congrArg C h₁
      have h₂' := congrArg C h₂
      have h₃' := congrArg C h₃
      simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, map_X, map_C,
        Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton, Multiset.prod_cons,
        Multiset.prod_singleton, C_add, C_mul, C_neg] at h₁' h₂' h₃' ⊢
      linear_combination X ^ 2 * h₁' - X * h₂' + h₃'
    rw [aroots, hf, roots_C_mul _ ha', roots_multiset_prod_X_sub_C]

/-- 解と係数の関係（実数係数の3次方程式の複素数解，重解を含む）：a ≠ 0 のとき，ax³ + bx² + cx + d = 0 の
複素数の範囲での3つの解（2重解は2個，3重解は3個と数える）が α, β, γ であることと，α + β + γ = -b/a，
αβ + βγ + γα = c/a，αβγ = -d/a は同値。`aroots_cubic_eq_iff` で K = ℝ，L = ℂ の場合。 -/
theorem aroots_cubic_eq_iff_complex {a b c d : ℝ} (ha : a ≠ 0) {α β γ : ℂ} :
    (C a * X ^ 3 + C b * X ^ 2 + C c * X + C d).aroots ℂ = {α, β, γ} ↔
      α + β + γ = -b / a ∧ α * β + β * γ + γ * α = c / a ∧ α * β * γ = -d / a := by
  simpa using aroots_cubic_eq_iff (L := ℂ) ha

end NyushiMath
