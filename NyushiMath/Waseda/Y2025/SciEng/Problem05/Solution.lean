module

public import Mathlib

/-!
# 早稲田大学 2025年度入試 基幹・創造・先進理工学部 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2025/SciEng/Problem05/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2025.SciEng.Problem05

/-- 曲線 C の式の右辺：∛(x² + 2)（x² + 2 > 0 なので，1/3 乗は実数の 3 乗根）。 -/
noncomputable def g (x : ℝ) : ℝ := (x ^ 2 + 2) ^ (1 / 3 : ℝ)

/-- 曲線 C: y = ∛(x² + 2)。 -/
def C : Set (ℝ × ℝ) := {p | p.2 = g p.1}

/-- P(a, b) は C 上の (0, ∛2) 以外の点。 -/
def IsP (a b : ℝ) : Prop := (a, b) ∈ C ∧ (a, b) ≠ (0, (2 : ℝ) ^ (1 / 3 : ℝ))

/-- 直線 y = kx + c は，点 P(a, b) における C の接線 ℓ。 -/
def IsTangent (a b k c : ℝ) : Prop := ∀ x, k * x + c = deriv g a * (x - a) + b

/-- C の方程式 y³ = x² + 2 と ℓ の方程式 y = kx + c から x を消去して得られる y の多項式 f(y)：
y³ = x² + 2 の両辺に k² を掛け，kx = y - c を代入した k²y³ = (y - c)² + 2k² の両辺の差。 -/
noncomputable def f (k c : ℝ) : Polynomial ℝ :=
  Polynomial.C (k ^ 2) * Polynomial.X ^ 3 -
    ((Polynomial.X - Polynomial.C c) ^ 2 + Polynomial.C (2 * k ^ 2))

/-- 問題の設定：P(a, b) は C 上の (0, ∛2) 以外の点，ℓ: y = kx + c は P における接線で，
f(y) = 0 は b を重解としてもち，もう1つの解が b'（重複度をこめた解の全体が b，b，b'。
b が 3 重解のときは b' = b）。 -/
def Setting (a b k c b' : ℝ) : Prop :=
  IsP a b ∧ IsTangent a b k c ∧ (f k c).roots = {b, b, b'}

/-- P'(a', b') は C と ℓ: y = kx + c の共有点。 -/
def IsP' (k c a' b' : ℝ) : Prop := (a', b') ∈ C ∧ b' = k * a' + c

/-- 点 (a, b) が C 上にあることは，b³ = a² + 2 と同値。 -/
theorem mem_C_iff {a b : ℝ} : (a, b) ∈ C ↔ b ^ 3 = a ^ 2 + 2 := by
  have h₀ : 0 < a ^ 2 + 2 := by positivity
  have hg : g a ^ 3 = a ^ 2 + 2 := by
    rw [g, ← Real.rpow_natCast, ← Real.rpow_mul h₀.le]
    norm_num
  change b = g a ↔ _
  rw [← hg]
  exact ((Odd.strictMono_pow (by decide : Odd 3)).injective.eq_iff).symm

/-- C 上の点の y 座標は 0 でない。 -/
theorem ne_zero_of_mem_C {a b : ℝ} (h : (a, b) ∈ C) : b ≠ 0 := by
  rintro rfl
  have := mem_C_iff.1 h
  nlinarith [sq_nonneg a]

/-- C 上の点 P(a, b) が (0, ∛2) でないことから，a ≠ 0。 -/
theorem IsP.ne_zero {a b : ℝ} (h : IsP a b) : a ≠ 0 := by
  rintro rfl
  refine h.2 (Prod.ext rfl ?_)
  have hb : b = g 0 := h.1
  simp [hb, g]

/-- y³ = x² + 2 の両辺を x で微分して 3b²y' = 2a，よって C の点 (a, b) での微分係数は 2a/(3b²)。 -/
theorem deriv_g {a b : ℝ} (h : (a, b) ∈ C) : deriv g a = 2 * a / (3 * b ^ 2) := by
  have hb := ne_zero_of_mem_C h
  have hd : DifferentiableAt ℝ g a := by
    unfold g
    exact DifferentiableAt.rpow_const (by fun_prop) (Or.inl (by positivity))
  have hcube : (fun x ↦ g x ^ 3) = fun x ↦ x ^ 2 + 2 := funext fun x ↦ mem_C_iff.1 rfl
  have h₁ := hd.hasDerivAt.fun_pow 3
  rw [hcube] at h₁
  have h₂ := h₁.unique ((hasDerivAt_pow 2 a).add_const 2)
  rw [← show b = g a from h] at h₂
  rw [eq_div_iff (by positivity)]
  norm_num at h₂
  linarith

/-- 接線 ℓ: y = kx + c の傾きは k = 2a/(3b²) で，P(a, b) を通るので b = ka + c。 -/
theorem IsTangent.slope {a b k c : ℝ} (hP : IsP a b) (h : IsTangent a b k c) :
    k = 2 * a / (3 * b ^ 2) ∧ b = k * a + c := by
  have h₀ := h 0
  have h₁ := h 1
  have ha := h a
  rw [← deriv_g hP.1]
  constructor <;> linarith

/-- 接線 ℓ の傾き k は 0 でない（a ≠ 0 だから）。 -/
theorem IsTangent.slope_ne_zero {a b k c : ℝ} (hP : IsP a b) (h : IsTangent a b k c) :
    k ≠ 0 := by
  have hb := ne_zero_of_mem_C hP.1
  rw [(h.slope hP).1]
  exact div_ne_zero (mul_ne_zero two_ne_zero hP.ne_zero) (by positivity)

/-- f(y) = k²y³ - ((y - c)² + 2k²)。 -/
theorem eval_f (k c y : ℝ) :
    (f k c).eval y = k ^ 2 * y ^ 3 - ((y - c) ^ 2 + 2 * k ^ 2) := by
  simp [f]

/-- f(y) = 0 は x の消去になっている：k ≠ 0 のとき，f(y) = 0 の解は C と ℓ の共有点の y 座標。 -/
theorem isRoot_f_iff {k c y : ℝ} (hk : k ≠ 0) : (f k c).IsRoot y ↔ ∃ x, IsP' k c x y := by
  rw [Polynomial.IsRoot.def, eval_f]
  constructor
  · intro h
    refine ⟨(y - c) / k, mem_C_iff.2 ?_, by field_simp; ring⟩
    field_simp
    linarith
  · rintro ⟨x, hC, hl⟩
    rw [mem_C_iff] at hC
    rw [hC, hl]
    ring

/-- C 上の (0, ∛2) 以外のどの点 P(a, b) についても，接線 ℓ: y = kx + c と，
f(y) = 0 の重解 b 以外のもう1つの解 b' が存在する。 -/
theorem exists_setting {a b : ℝ} (hP : IsP a b) : ∃ k c b', Setting a b k c b' := by
  have hb := ne_zero_of_mem_C hP.1
  have hC := mem_C_iff.1 hP.1
  obtain ⟨k, hk⟩ : ∃ k, k = 2 * a / (3 * b ^ 2) := ⟨_, rfl⟩
  have hT : IsTangent a b k (b - k * a) := fun x ↦ by rw [deriv_g hP.1, ← hk]; ring
  have hk₀ := hT.slope_ne_zero hP
  have hka : 3 * b ^ 2 * k = 2 * a := by rw [hk]; field_simp
  refine ⟨k, b - k * a, 1 / k ^ 2 - 2 * b, hP, hT, ?_⟩
  -- f(y) = k²(y - b)²(y - b') と因数分解される。
  have hf : f k (b - k * a) = Polynomial.C (k ^ 2) *
      (({b, b, 1 / k ^ 2 - 2 * b} : Multiset ℝ).map fun r ↦
        Polynomial.X - Polynomial.C r).prod := by
    refine Polynomial.funext fun y ↦ ?_
    rw [eval_f]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.prod_cons, Multiset.prod_singleton, Polynomial.eval_mul, Polynomial.eval_sub,
      Polynomial.eval_C, Polynomial.eval_X]
    have hk₁ : k ^ 2 * (1 / k ^ 2) = 1 := by field_simp
    linear_combination (y - b) ^ 2 * hk₁ + (k * y - k * b) * hka + k ^ 2 * hC
  rw [hf, Polynomial.roots_C_mul _ (pow_ne_zero 2 hk₀), Polynomial.roots_multiset_prod_X_sub_C]

/-- b が重解，b' がもう1つの解なので，f(y) = k²(y - b)²(y - b') と因数分解される。 -/
theorem Setting.eval_eq {a b k c b' : ℝ} (h : Setting a b k c b') (y : ℝ) :
    k ^ 2 * y ^ 3 - ((y - c) ^ 2 + 2 * k ^ 2) = k ^ 2 * ((y - b) ^ 2 * (y - b')) := by
  have hk : k ^ 2 ≠ 0 := pow_ne_zero 2 (h.2.1.slope_ne_zero h.1)
  have hf : f k c = Polynomial.C (k ^ 2) * Polynomial.X ^ 3 + Polynomial.C (-1) * Polynomial.X ^ 2 +
      Polynomial.C (2 * c) * Polynomial.X + Polynomial.C (-(c ^ 2 + 2 * k ^ 2)) :=
    Polynomial.funext fun x ↦ by rw [eval_f]; simp; ring
  have hdeg : (f k c).natDegree = 3 := by rw [hf]; exact Polynomial.natDegree_cubic hk
  have hlead : (f k c).leadingCoeff = k ^ 2 := by rw [hf]; exact Polynomial.leadingCoeff_cubic hk
  have hprod := Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (p := f k c)
    (by rw [h.2.2, hdeg]; rfl)
  rw [← eval_f, ← hprod, hlead, h.2.2]
  simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
    Multiset.prod_cons, Multiset.prod_singleton, Polynomial.eval_mul, Polynomial.eval_sub,
    Polynomial.eval_C, Polynomial.eval_X]
  ring

/-- (1) 2b + b' = 1/k²。 -/
theorem part1 {a b k c b' : ℝ} (h : Setting a b k c b') : 2 * b + b' = 1 / k ^ 2 := by
  have hk := h.2.1.slope_ne_zero h.1
  have h₀ := h.eval_eq 0
  have h₁ := h.eval_eq 1
  have h₂ := h.eval_eq (-1)
  rw [eq_div_iff (pow_ne_zero 2 hk)]
  linarith

/-- P(a, b) は C 上の (0, ∛2) 以外の点なので，b³ - 2 = a² ≠ 0。 -/
theorem IsP.cube_sub_two_ne_zero {a b : ℝ} (h : IsP a b) : b ^ 3 - 2 ≠ 0 := by
  rw [show b ^ 3 - 2 = a ^ 2 by linarith [mem_C_iff.1 h.1]]
  exact pow_ne_zero 2 h.ne_zero

/-- (2) b' = (b⁴ + 16b)/(4(b³ - 2))。 -/
theorem part2 {a b k c b' : ℝ} (h : Setting a b k c b') :
    b' = (b ^ 4 + 16 * b) / (4 * (b ^ 3 - 2)) := by
  have hb := ne_zero_of_mem_C h.1.1
  have ha := h.1.ne_zero
  have hd := h.1.cube_sub_two_ne_zero
  have hC := mem_C_iff.1 h.1.1
  have h₁ : 1 / k ^ 2 = 9 * b ^ 4 / (4 * (b ^ 3 - 2)) := by
    rw [(h.2.1.slope h.1).1, show b ^ 3 - 2 = a ^ 2 by linarith]
    field_simp
    norm_num
  have h₂ : b' = 9 * b ^ 4 / (4 * (b ^ 3 - 2)) - 2 * b := by linarith [part1 h]
  rw [h₂]
  field_simp
  ring

/-- C と ℓ の共有点で，y 座標が b' であるもの P'(a', b') が存在する。 -/
theorem exists_isP' {a b k c b' : ℝ} (h : Setting a b k c b') : ∃ a', IsP' k c a' b' := by
  refine (isRoot_f_iff (h.2.1.slope_ne_zero h.1)).1 ?_
  rw [Polynomial.IsRoot.def, eval_f, h.eval_eq]
  ring

/-- (3) a と b が有理数ならば，P'(a', b') の a' と b' も有理数である。 -/
theorem part3 {a b k c a' b' : ℝ} (h : Setting a b k c b') (hP' : IsP' k c a' b')
    (ha : a ∈ Set.range ((↑) : ℚ → ℝ)) (hb : b ∈ Set.range ((↑) : ℚ → ℝ)) :
    a' ∈ Set.range ((↑) : ℚ → ℝ) ∧ b' ∈ Set.range ((↑) : ℚ → ℝ) := by
  have hk := h.2.1.slope_ne_zero h.1
  obtain ⟨hk', hbc⟩ := h.2.1.slope h.1
  have ha' : a' = (b' - b + k * a) / k := by
    rw [eq_div_iff hk]
    linarith [hP'.2]
  have hb' := part2 h
  obtain ⟨a, rfl⟩ := ha
  obtain ⟨b, rfl⟩ := hb
  have hbQ : b' = ((b ^ 4 + 16 * b) / (4 * (b ^ 3 - 2)) : ℚ) := by rw [hb']; push_cast; rfl
  have hkQ : k = (2 * a / (3 * b ^ 2) : ℚ) := by rw [hk']; push_cast; rfl
  refine ⟨⟨((b ^ 4 + 16 * b) / (4 * (b ^ 3 - 2)) - b + 2 * a / (3 * b ^ 2) * a) /
    (2 * a / (3 * b ^ 2)), ?_⟩, ⟨_, hbQ.symm⟩⟩
  rw [ha', hbQ, hkQ]
  push_cast
  rfl

/-- 奇数は（実数とみて）0 でない。 -/
theorem cast_ne_zero_of_odd {n : ℤ} (h : Odd n) : (n : ℝ) ≠ 0 :=
  Int.cast_ne_zero.2 fun h₀ ↦ by simp [h₀] at h

/-- (2) の結果に b = p/(2ʳq) を代入すると
b' = (p⁴ + 2³ʳ⁺⁴pq³)/(2ʳ⁺²(p³q - 2³ʳ⁺¹q⁴)) で，分子と分母の括弧の中は奇数。 -/
theorem eq_div_two_pow {a b k c b' : ℝ} (h : Setting a b k c b')
    {p q : ℤ} {r : ℕ} (hp : Odd p) (hq : Odd q) (hb : b = p / (2 ^ r * q)) :
    Odd (p ^ 4 + 2 ^ (3 * r + 4) * p * q ^ 3) ∧ Odd (p ^ 3 * q - 2 ^ (3 * r + 1) * q ^ 4) ∧
      b' = (p ^ 4 + 2 ^ (3 * r + 4) * p * q ^ 3 : ℤ) /
        (2 ^ (r + 2) * (p ^ 3 * q - 2 ^ (3 * r + 1) * q ^ 4 : ℤ)) := by
  have hnum : Odd (p ^ 4 + 2 ^ (3 * r + 4) * p * q ^ 3) :=
    hp.pow.add_even (((even_two.pow_of_ne_zero (by omega)).mul_right _).mul_right _)
  have hden : Odd (p ^ 3 * q - 2 ^ (3 * r + 1) * q ^ 4) :=
    (hp.pow.mul hq).sub_even ((even_two.pow_of_ne_zero (by omega)).mul_right _)
  refine ⟨hnum, hden, ?_⟩
  have hq₀ := cast_ne_zero_of_odd hq
  have hd₀ := cast_ne_zero_of_odd hden
  have hd := h.1.cube_sub_two_ne_zero
  have h2 : (2 : ℝ) ^ r ≠ 0 := by positivity
  rw [part2 h, div_eq_div_iff (mul_ne_zero four_ne_zero hd) (mul_ne_zero (by positivity) hd₀), hb]
  push_cast
  rw [show (2 : ℝ) ^ (3 * r + 4) = (2 ^ r) ^ 3 * 16 by ring,
    show (2 : ℝ) ^ (3 * r + 1) = (2 ^ r) ^ 3 * 2 by ring,
    show (2 : ℝ) ^ (r + 2) = 2 ^ r * 4 by ring]
  field_simp

/-- 奇数 A，B と整数 s，t について 2ˢA = 2ᵗB ならば s ≦ t（s > t なら 2ˢ⁻ᵗA = B が偶数になる）。 -/
theorem le_of_two_zpow_mul_eq {A B s t : ℤ} (hB : Odd B)
    (h : (2 : ℝ) ^ s * A = 2 ^ t * B) : s ≤ t := by
  by_contra! hlt
  obtain ⟨n, hn⟩ := Int.eq_ofNat_of_zero_le (sub_nonneg.2 hlt.le)
  have h₁ : (2 : ℝ) ^ n * A = B := by
    have ht : (2 : ℝ) ^ t ≠ 0 := by positivity
    refine mul_left_cancel₀ ht ?_
    rw [← h, show s = t + n by omega, zpow_add₀ two_ne_zero, zpow_natCast]
    ring
  have h₂ : 2 ^ n * A = B := by exact_mod_cast h₁
  rw [← h₂] at hB
  exact Int.not_even_iff_odd.2 hB ((even_two.pow_of_ne_zero (by omega)).mul_right _)

/-- p/(2ˢq) = p'/(2ᵗq')（p，q，p'，q' は奇数）ならば s = t：奇数と 2 の累乗で表すときの 2 の指数は
ただ1つに定まる。 -/
theorem two_zpow_unique {p q p' q' s t : ℤ} (hp : Odd p) (hq : Odd q) (hp' : Odd p')
    (hq' : Odd q') (h : (p : ℝ) / (2 ^ s * q) = p' / (2 ^ t * q')) : s = t := by
  rw [div_eq_div_iff (mul_ne_zero (by positivity) (cast_ne_zero_of_odd hq))
    (mul_ne_zero (by positivity) (cast_ne_zero_of_odd hq'))] at h
  have h' : (2 : ℝ) ^ s * (p' * q : ℤ) = 2 ^ t * (p * q' : ℤ) := by
    push_cast
    linarith
  exact le_antisymm (le_of_two_zpow_mul_eq (hp.mul hq') h')
    (le_of_two_zpow_mul_eq (hp'.mul hq) h'.symm)

/-- b = p/(2ʳq)（p，q は奇数，r は負でない整数）のとき，b' は奇数 p'，q' と整数 s を用いて
b' = p'/(2ˢq') と表せる。 -/
theorem exists_eq_div_two_zpow {a b k c b' : ℝ} (h : Setting a b k c b')
    {p q : ℤ} {r : ℕ} (hp : Odd p) (hq : Odd q) (hb : b = p / (2 ^ r * q)) :
    ∃ (p' q' s : ℤ), Odd p' ∧ Odd q' ∧ b' = p' / (2 ^ s * q') := by
  obtain ⟨hp', hq', hb'⟩ := eq_div_two_pow h hp hq hb
  exact ⟨_, _, ((r + 2 : ℕ) : ℤ), hp', hq', by rw [zpow_natCast]; exact hb'⟩

/-- (4) b = p/(2ʳq)，b' = p'/(2ˢq')（p，q，p'，q' は奇数，r は負でない整数，s は整数）のとき，
s = r + 2。 -/
theorem part4 {a b k c b' : ℝ} (h : Setting a b k c b')
    {p q p' q' s : ℤ} {r : ℕ} (hp : Odd p) (hq : Odd q) (hb : b = p / (2 ^ r * q))
    (hp' : Odd p') (hq' : Odd q') (hb' : b' = p' / (2 ^ s * q')) : s = r + 2 := by
  obtain ⟨hn, hd, h'⟩ := eq_div_two_pow h hp hq hb
  rw [← zpow_natCast] at h'
  have := two_zpow_unique hp' hq' hn hd (hb'.symm.trans h')
  rw [this]
  push_cast
  rfl

/-- P(5, 3) は C 上の点である。 -/
theorem five_three_mem_C : ((5, 3) : ℝ × ℝ) ∈ C := by
  rw [mem_C_iff]
  norm_num

/-- (5) の点列の各点がもつ性質：(a, b) は C 上の点で，a は有理数，b は奇数 p，q を用いて
b = p/(2ʳq) と表される。 -/
def IsRatPoint (r : ℕ) (a b : ℝ) : Prop :=
  (a, b) ∈ C ∧ a ∈ Set.range ((↑) : ℚ → ℝ) ∧
    ∃ p q : ℤ, Odd p ∧ Odd q ∧ b = p / (2 ^ r * q)

/-- b = p/(2ʳq)（p，q は奇数）である C 上の点 (a, b) は (0, ∛2) でない
（b³ = 2 なら p³ = 2³ʳ⁺¹q³ が偶数になる）。 -/
theorem IsRatPoint.isP {r : ℕ} {a b : ℝ} (h : IsRatPoint r a b) : IsP a b := by
  obtain ⟨hC, -, p, q, hp, hq, hb⟩ := h
  refine ⟨hC, fun h₀ ↦ ?_⟩
  have ha : a = 0 := congrArg Prod.fst h₀
  have hb₃ := mem_C_iff.1 hC
  have hq₀ := cast_ne_zero_of_odd hq
  rw [ha, hb, div_pow, div_eq_iff (by positivity)] at hb₃
  have h₁ : (p : ℝ) ^ 3 = 2 * ((2 ^ r * q) ^ 3) := by linarith
  have h₂ : p ^ 3 = 2 * ((2 ^ r * q) ^ 3) := by exact_mod_cast h₁
  exact Int.not_even_iff_odd.2 (hp.pow (n := 3)) (h₂ ▸ even_two_mul _)

/-- 点 (a, b) での接線と C のもう1つの共有点 (a', b') も，座標が有理数である C 上の点で，
b' の分母の 2 の指数は b より 2 だけ大きい（(3)(4) による）。 -/
theorem IsRatPoint.exists_next {r : ℕ} {a b : ℝ} (h : IsRatPoint r a b) :
    ∃ a' b', IsRatPoint (r + 2) a' b' := by
  obtain ⟨k, c, b', hS⟩ := exists_setting h.isP
  obtain ⟨a', hP'⟩ := exists_isP' hS
  obtain ⟨-, ha, p, q, hp, hq, hb⟩ := h
  obtain ⟨hp', hq', hb'⟩ := eq_div_two_pow hS hp hq hb
  have hbQ : b ∈ Set.range ((↑) : ℚ → ℝ) := ⟨p / (2 ^ r * q), by rw [hb]; push_cast; rfl⟩
  exact ⟨a', b', hP'.1, (part3 hS hP' ha hbQ).1, _, _, hp', hq', hb'⟩

/-- (5) C 上に，x 座標と y 座標がともに有理数であるような点が無数に存在する。 -/
theorem part5 : {p ∈ C | p.1 ∈ Set.range ((↑) : ℚ → ℝ) ∧
    p.2 ∈ Set.range ((↑) : ℚ → ℝ)}.Infinite := by
  have hn (n : ℕ) : ∃ P : ℝ × ℝ, IsRatPoint (2 * n) P.1 P.2 := by
    induction n with
    | zero => exact ⟨(5, 3), five_three_mem_C, ⟨5, by norm_num⟩, 3, 1, by decide, by decide,
        by norm_num⟩
    | succ n ih =>
      obtain ⟨P, hP⟩ := ih
      obtain ⟨a', b', h'⟩ := hP.exists_next
      exact ⟨(a', b'), h'⟩
  choose P hP using hn
  refine Set.infinite_of_injective_forall_mem (f := P) (fun m n hmn ↦ ?_) fun n ↦ ?_
  · -- 分母の 2 の指数 2m，2n が等しいので m = n。
    obtain ⟨-, -, p, q, hp, hq, hb⟩ := hP m
    obtain ⟨-, -, p', q', hp', hq', hb'⟩ := hP n
    rw [← hmn, hb, ← zpow_natCast, ← zpow_natCast] at hb'
    have := two_zpow_unique hp hq hp' hq' hb'
    omega
  · obtain ⟨hC, ha, p, q, -, -, hb⟩ := hP n
    exact ⟨hC, ha, p / (2 ^ (2 * n) * q), by rw [hb]; push_cast; rfl⟩

namespace Alt.Valuation

/-- 奇数 p，q と整数 s について，p/(2ˢq) の 2 進付値は -s。 -/
theorem padicValRat_div {p q s : ℤ} (hp : Odd p) (hq : Odd q) :
    padicValRat 2 ((p : ℚ) / (2 ^ s * q)) = -s := by
  have h₀ {n : ℤ} (hn : Odd n) : (n : ℚ) ≠ 0 ∧ padicValRat 2 (n : ℚ) = 0 := by
    refine ⟨Int.cast_ne_zero.2 fun h ↦ by simp [h] at hn, ?_⟩
    rw [padicValRat.of_int, padicValInt.eq_zero_of_not_dvd]
    · rfl
    · exact fun h ↦ Int.not_even_iff_odd.2 hn (even_iff_two_dvd.2 h)
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p := 2) (by norm_num)
  rw [padicValRat.div (h₀ hp).1 (mul_ne_zero (by positivity) (h₀ hq).1),
    padicValRat.mul (by positivity) (h₀ hq).1, padicValRat.zpow, (h₀ hp).2,
    (h₀ hq).2, h2]
  ring

/-- 有理数 x の 2 進付値が -r（r は負でない整数）ならば，(x⁴ + 16x)/(4(x³ - 2)) の 2 進付値は
-(r + 2)：分子の付値は x⁴ の付値 -4r，x³ - 2 の付値は x³ の付値 -3r に等しい。 -/
theorem padicValRat_next {x : ℚ} {r : ℕ} (hx : x ≠ 0) (hv : padicValRat 2 x = -r) :
    padicValRat 2 ((x ^ 4 + 16 * x) / (4 * (x ^ 3 - 2))) = -(r + 2) := by
  have h2 : padicValRat 2 (2 : ℚ) = 1 := padicValRat.self (p := 2) (by norm_num)
  have h4 : padicValRat 2 (4 : ℚ) = 2 := by
    rw [show (4 : ℚ) = 2 ^ 2 by norm_num, padicValRat.pow, h2]; rfl
  have h16 : padicValRat 2 (16 * x) = 4 - r := by
    rw [show (16 : ℚ) = 2 ^ 4 by norm_num, padicValRat.mul (by norm_num) hx,
      padicValRat.pow, h2, hv]
    push_cast
    ring
  have hx4 : padicValRat 2 (x ^ 4) = -4 * r := by
    rw [padicValRat.pow, hv]; push_cast; ring
  have hx3 : padicValRat 2 (x ^ 3) = -3 * r := by
    rw [padicValRat.pow, hv]; push_cast; ring
  have hm2 : padicValRat 2 (-2 : ℚ) = 1 := by rw [padicValRat.neg, h2]
  -- 付値の異なる2数の和は 0 でない。
  have hne {u v : ℚ} (h : padicValRat 2 u ≠ padicValRat 2 v) : u + v ≠ 0 := fun h₀ ↦
    h (by rw [eq_neg_of_add_eq_zero_left h₀, padicValRat.neg])
  have hn₀ : x ^ 4 + 16 * x ≠ 0 := hne (by rw [hx4, h16]; omega)
  have hd₀ : x ^ 3 + -2 ≠ 0 := hne (by rw [hx3, hm2]; omega)
  have hn : padicValRat 2 (x ^ 4 + 16 * x) = -4 * r := by
    rw [padicValRat.add_eq_of_lt hn₀ (pow_ne_zero 4 hx) (mul_ne_zero (by norm_num) hx)
      (by rw [hx4, h16]; omega), hx4]
  have hd : padicValRat 2 (x ^ 3 + -2) = -3 * r := by
    rw [padicValRat.add_eq_of_lt hd₀ (pow_ne_zero 3 hx) (by norm_num)
      (by rw [hx3, hm2]; omega), hx3]
  rw [sub_eq_add_neg, padicValRat.div hn₀ (mul_ne_zero four_ne_zero hd₀),
    padicValRat.mul four_ne_zero hd₀, hn, hd, h4]
  ring

/-- (4) 別解（2 進付値）：b = p/(2ʳq)，b' = p'/(2ˢq')（p，q，p'，q' は奇数，r は負でない整数，
s は整数）のとき，s = r + 2。 -/
theorem part4 {a b k c b' : ℝ} (h : Setting a b k c b')
    {p q p' q' s : ℤ} {r : ℕ} (hp : Odd p) (hq : Odd q) (hb : b = p / (2 ^ r * q))
    (hp' : Odd p') (hq' : Odd q') (hb' : b' = p' / (2 ^ s * q')) : s = r + 2 := by
  obtain ⟨x, hx⟩ : ∃ x : ℚ, x = p / (2 ^ (r : ℤ) * q) := ⟨_, rfl⟩
  have hbx : b = x := by rw [hb, hx]; push_cast; rw [zpow_natCast]
  have hx₀ : x ≠ 0 := by
    rintro rfl
    exact ne_zero_of_mem_C h.1.1 (by simpa using hbx)
  have hv : padicValRat 2 x = -r := by rw [hx, padicValRat_div hp hq]
  have h₁ : ((p' / (2 ^ s * q') : ℚ) : ℝ) = ((x ^ 4 + 16 * x) / (4 * (x ^ 3 - 2)) : ℚ) := by
    push_cast
    rw [← hb', ← hbx, part2 h]
  have h₂ := padicValRat_next hx₀ hv
  rw [← Rat.cast_injective h₁, padicValRat_div hp' hq'] at h₂
  omega

end Alt.Valuation

end NyushiMath.Waseda.Y2025.SciEng.Problem05
