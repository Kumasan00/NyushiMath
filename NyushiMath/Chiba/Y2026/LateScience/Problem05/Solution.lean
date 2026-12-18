module

public import Mathlib

/-!
# 千葉大学 2026年度入試 後期 理系 第5問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Chiba/Y2026/LateScience/Problem05/README.md)

さいころを n 回投げた結果を目の列 `s : Fin n → Fin 6` で表す（`s i` は i + 1 回目の試行 S で
出た目）。6ⁿ 通りの目の列はどれも同様に確からしい。
-/

@[expose] public section

namespace NyushiMath.Chiba.Y2026.LateScience.Problem05

open Complex Finset

/-- ω = (-1 + √3 i)/2。 -/
noncomputable def ω : ℂ := (-1 + Real.sqrt 3 * I) / 2

/-- f(w)：点 0 を中心として，w を 2π/3 だけ回転した点。 -/
noncomputable def f (w : ℂ) : ℂ := 0 + exp (↑(2 * Real.pi / 3) * I) * (w - 0)

/-- g(w)：点 1 を中心として，w を 2π/3 だけ回転した点。 -/
noncomputable def g (w : ℂ) : ℂ := 1 + exp (↑(2 * Real.pi / 3) * I) * (w - 1)

/-- h(w)：点 ω + 1 を中心として，w を 2π/3 だけ回転した点。 -/
noncomputable def h (w : ℂ) : ℂ := (ω + 1) + exp (↑(2 * Real.pi / 3) * I) * (w - (ω + 1))

/-- さいころの目：`d : Fin 6` は目 d + 1 を表す。 -/
def face (d : Fin 6) : ℕ := (d : ℕ) + 1

/-- 試行 S：出た目 d が 1 か 2 なら w を f(w) に，3 か 4 なら g(w) に，5 か 6 なら h(w) に動かす。 -/
noncomputable def S (d : Fin 6) (w : ℂ) : ℂ :=
  if face d = 1 ∨ face d = 2 then f w
  else if face d = 3 ∨ face d = 4 then g w
  else h w

/-- 最初の n 回の試行 S の目の列が s のときの点 z_n：z_0 = 0 とし，z_{n-1}（最初の n - 1 回の
目 `Fin.init s` で決まる）を n 回目の目 `s (Fin.last _)` の試行 S で動かした先の点を z_n とする。 -/
noncomputable def z : {n : ℕ} → (Fin n → Fin 6) → ℂ
  | 0, _ => 0
  | n + 1, s => S (s (Fin.last n)) (z (Fin.init s))

/-- 事象 E の確率：試行 S を n 回行った結果の 6ⁿ 通りの目の列 s（どれも同様に確からしい）のうち
E を満たすものの割合。 -/
def prob (n : ℕ) (E : (Fin n → Fin 6) → Prop) [DecidablePred E] : ℚ := #{s | E s} / 6 ^ n

/-- ω の実部は -1/2。 -/
theorem ω_re : ω.re = -1 / 2 := by simp [ω]

/-- ω の虚部は √3/2。 -/
theorem ω_im : ω.im = Real.sqrt 3 / 2 := by simp [ω]

/-- ω² + ω + 1 = 0，すなわち ω² = -ω - 1。 -/
theorem ω_sq : ω ^ 2 = -ω - 1 := by
  have h3 : ((Real.sqrt 3 : ℝ) : ℂ) ^ 2 = 3 := by
    rw [← ofReal_pow, Real.sq_sqrt (by norm_num)]
    norm_num
  unfold ω
  linear_combination (I ^ 2 / 4) * h3 + (3 / 4 : ℂ) * I_sq

/-- ω³ = 1。 -/
theorem ω_cube : ω ^ 3 = 1 := by
  linear_combination (ω - 1) * ω_sq

/-- 2π/3 の回転を表す複素数 cos(2π/3) + i sin(2π/3) は ω に等しい。 -/
theorem exp_eq_ω : exp (↑(2 * Real.pi / 3) * I) = ω := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [exp_mul_I, ← ofReal_cos, ← ofReal_sin, h, Real.cos_pi_sub, Real.sin_pi_sub,
    Real.cos_pi_div_three, Real.sin_pi_div_three, ω]
  push_cast
  ring

/-- f(w) = ωw。 -/
theorem f_eq (w : ℂ) : f w = ω * w := by
  rw [f, exp_eq_ω]
  ring

/-- g(w) = ωw - ω + 1。 -/
theorem g_eq (w : ℂ) : g w = ω * w - ω + 1 := by
  rw [g, exp_eq_ω]
  ring

/-- h(w) = ωw + ω + 2。 -/
theorem h_eq (w : ℂ) : h w = ω * w + ω + 2 := by
  rw [h, exp_eq_ω]
  linear_combination (-1 : ℂ) * ω_sq

/-- (1) f(w) = ωw，g(w) = ωw - ω + 1，h(w) = ωw + ω + 2（a, b はそれぞれ 0, 0；-1, 1；1, 2）。 -/
theorem part1 :
    (∀ w, f w = ω * w) ∧ (∀ w, g w = ω * w - ω + 1) ∧ (∀ w, h w = ω * w + ω + 2) := by
  exact ⟨f_eq, g_eq, h_eq⟩

/-- 目の列 s の後にもう1回試行して目 d が出たときの点は，z s を目 d の試行 S で動かした点。 -/
theorem z_snoc {n : ℕ} (s : Fin n → Fin 6) (d : Fin 6) :
    z (Fin.snoc (α := fun _ ↦ Fin 6) s d) = S d (z s) := by
  rw [z, Fin.snoc_last, Fin.init_snoc]

/-- 試行 S での移動は f，g，h のいずれか。 -/
theorem S_eq (d : Fin 6) (w : ℂ) : S d w = f w ∨ S d w = g w ∨ S d w = h w := by
  unfold S
  split_ifs <;> simp

/-- z_{n+1} としてとり得る点は，z_n としてとり得る点を f，g，h で動かした点。 -/
theorem range_z_succ (n : ℕ) :
    Set.range (z (n := n + 1)) =
      f '' Set.range (z (n := n)) ∪ g '' Set.range (z (n := n)) ∪ h '' Set.range (z (n := n)) := by
  ext p
  simp only [Set.mem_range, Set.mem_union, Set.mem_image, exists_exists_eq_and]
  constructor
  · rintro ⟨s, rfl⟩
    rw [z]
    rcases S_eq (s (Fin.last n)) (z (Fin.init s)) with h' | h' | h' <;> rw [h']
    exacts [Or.inl (Or.inl ⟨_, rfl⟩), Or.inl (Or.inr ⟨_, rfl⟩), Or.inr ⟨_, rfl⟩]
  · rintro ((⟨s, rfl⟩ | ⟨s, rfl⟩) | ⟨s, rfl⟩)
    · exact ⟨Fin.snoc (α := fun _ ↦ Fin 6) s 0, by rw [z_snoc]; simp [S, face]⟩
    · exact ⟨Fin.snoc (α := fun _ ↦ Fin 6) s 2, by rw [z_snoc]; simp [S, face]⟩
    · exact ⟨Fin.snoc (α := fun _ ↦ Fin 6) s 4, by rw [z_snoc]; simp [S, face]⟩

/-- 点 0 の移動先：f(0) = 0，g(0) = 1 - ω，h(0) = 2 + ω。 -/
theorem move_zero : f 0 = 0 ∧ g 0 = 1 - ω ∧ h 0 = 2 + ω := by
  rw [f_eq, g_eq, h_eq]
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- 点 1 - ω の移動先：f(1 - ω) = 1 + 2ω，g(1 - ω) = 2 + ω，h(1 - ω) = 3 + 3ω。 -/
theorem move_one_sub_ω :
    f (1 - ω) = 1 + 2 * ω ∧ g (1 - ω) = 2 + ω ∧ h (1 - ω) = 3 + 3 * ω := by
  rw [f_eq, g_eq, h_eq]
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination (-1 : ℂ) * ω_sq

/-- 点 2 + ω の移動先：f(2 + ω) = -1 + ω，g(2 + ω) = 0，h(2 + ω) = 1 + 2ω。 -/
theorem move_two_add_ω :
    f (2 + ω) = -1 + ω ∧ g (2 + ω) = 0 ∧ h (2 + ω) = 1 + 2 * ω := by
  rw [f_eq, g_eq, h_eq]
  refine ⟨?_, ?_, ?_⟩ <;> linear_combination ω_sq

/-- z_0 としてとり得る点は 0 だけ。 -/
theorem range_z_zero : Set.range (z (n := 0)) = {0} :=
  Set.range_const

/-- z_1 としてとり得る点は 0，1 - ω，2 + ω。 -/
theorem range_z_one : Set.range (z (n := 1)) = {0, 1 - ω, 2 + ω} := by
  rw [range_z_succ, range_z_zero, Set.image_singleton, Set.image_singleton, Set.image_singleton,
    move_zero.1, move_zero.2.1, move_zero.2.2]
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- z_2 としてとり得る点は 0，1 - ω，2 + ω，1 + 2ω，3 + 3ω，-1 + ω。 -/
theorem range_z_two :
    Set.range (z (n := 2)) = {0, 1 - ω, 2 + ω, 1 + 2 * ω, 3 + 3 * ω, -1 + ω} := by
  rw [range_z_succ, range_z_one]
  simp only [Set.image_insert_eq, Set.image_singleton, move_zero.1, move_zero.2.1, move_zero.2.2,
    move_one_sub_ω.1, move_one_sub_ω.2.1, move_one_sub_ω.2.2, move_two_add_ω.1,
    move_two_add_ω.2.1, move_two_add_ω.2.2]
  ext p
  simp only [Set.mem_union, Set.mem_insert_iff, Set.mem_singleton_iff]
  tauto

/-- 1 と ω は1次独立：整数 a，b について a + bω = 0 ならば a = b = 0。 -/
theorem add_mul_ω_eq_zero_iff (a b : ℤ) : (a : ℂ) + b * ω = 0 ↔ a = 0 ∧ b = 0 := by
  constructor
  · intro h
    have hb : (b : ℝ) * (Real.sqrt 3 / 2) = 0 := by
      simpa [ω_im] using congrArg Complex.im h
    have h3 : Real.sqrt 3 / 2 ≠ 0 := by positivity
    have hb' : b = 0 := by exact_mod_cast (mul_eq_zero.1 hb).resolve_right h3
    have ha : (a : ℝ) + b * (-1 / 2) = 0 := by
      simpa [ω_re] using congrArg Complex.re h
    subst hb'
    exact ⟨by simpa using ha, rfl⟩
  · rintro ⟨rfl, rfl⟩
    simp

/-- 整数 a，b について a + bω の形の表し方はただ1通り。 -/
theorem coord_injective : Function.Injective fun q : ℤ × ℤ ↦ (q.1 : ℂ) + q.2 * ω := by
  rintro ⟨a, b⟩ ⟨c, d⟩ h
  have h' : ((a - c : ℤ) : ℂ) + ((b - d : ℤ) : ℂ) * ω = 0 := by
    push_cast
    linear_combination h
  obtain ⟨h1, h2⟩ := (add_mul_ω_eq_zero_iff _ _).1 h'
  ext <;> simp <;> omega

/-- (2) z_2 としてとり得る点の個数は 6。 -/
theorem part2 : {p | ∃ s : Fin 2 → Fin 6, z s = p}.encard = 6 := by
  have h : {p | ∃ s : Fin 2 → Fin 6, z s = p} = (fun q : ℤ × ℤ ↦ (q.1 : ℂ) + q.2 * ω) ''
      ↑({(0, 0), (1, -1), (2, 1), (1, 2), (3, 3), (-1, 1)} : Finset (ℤ × ℤ)) := by
    rw [show {p | ∃ s : Fin 2 → Fin 6, z s = p} = Set.range (z (n := 2)) from rfl, range_z_two]
    simp [Set.image_insert_eq, sub_eq_add_neg]
  rw [h, coord_injective.encard_image, Set.encard_coe_eq_coe_finsetCard]
  rfl

/-- n + 1 回の目の出方は，n 回までの出方と最後の目に分けて数えられる。最後の移動は f，g，h が
それぞれ 2 通りずつ。 -/
theorem card_succ (n : ℕ) (E : ℂ → Prop) [DecidablePred E] :
    #{s : Fin (n + 1) → Fin 6 | E (z s)} =
      2 * #{s : Fin n → Fin 6 | E (f (z s))} + 2 * #{s : Fin n → Fin 6 | E (g (z s))} +
        2 * #{s : Fin n → Fin 6 | E (h (z s))} := by
  simp only [card_filter]
  rw [← Fintype.sum_equiv (Fin.snocEquiv fun _ ↦ Fin 6) _ _ (fun _ ↦ rfl),
    Fintype.sum_prod_type, Fin.sum_univ_six]
  simp only [Fin.snocEquiv_apply, z_snoc]
  simp [S, face]
  ring

/-- z_{n+1} についての確率は，z_n を f，g，h で動かした点についての確率の平均。 -/
theorem prob_succ (n : ℕ) (E : ℂ → Prop) [DecidablePred E] :
    prob (n + 1) (fun s ↦ E (z s)) =
      (prob n (fun s ↦ E (f (z s))) + prob n (fun s ↦ E (g (z s))) +
        prob n (fun s ↦ E (h (z s)))) / 3 := by
  simp only [prob, card_succ]
  push_cast
  field_simp
  ring

/-- f(w) = p となるのは w = ω²p のとき。 -/
theorem f_eq_iff (w p : ℂ) : f w = p ↔ w = ω ^ 2 * p := by
  rw [f_eq]
  constructor
  · rintro rfl
    linear_combination (-w) * ω_cube
  · rintro rfl
    linear_combination p * ω_cube

/-- g(w) = p となるのは w = ω²p + ω + 2 のとき。 -/
theorem g_eq_iff (w p : ℂ) : g w = p ↔ w = ω ^ 2 * p + ω + 2 := by
  rw [g_eq]
  constructor
  · rintro rfl
    linear_combination (1 - w) * ω_cube - ω_sq
  · rintro rfl
    linear_combination p * ω_cube + ω_sq

/-- h(w) = p となるのは w = ω²p + 2ω + 1 のとき。 -/
theorem h_eq_iff (w p : ℂ) : h w = p ↔ w = ω ^ 2 * p + 2 * ω + 1 := by
  rw [h_eq]
  constructor
  · rintro rfl
    linear_combination (-1 - w) * ω_cube - 2 * ω_sq
  · rintro rfl
    linear_combination p * ω_cube + 2 * ω_sq

/-- z_0 = 0 なので，z_0 = a + bω となる確率は (a, b) = (0, 0) のとき 1，それ以外は 0。 -/
theorem prob_z_zero (a b : ℤ) :
    prob 0 (fun s ↦ z s = a + b * ω) = if a = 0 ∧ b = 0 then 1 else 0 := by
  have hz (s : Fin 0 → Fin 6) : z s = 0 := rfl
  simp only [prob, hz, eq_comm (a := (0 : ℂ)), add_mul_ω_eq_zero_iff]
  split_ifs with hab <;> simp [hab]

/-- 確率の漸化式：z_{n+1} = a + bω となるのは，z_n が (b - a) - aω，(b - a + 2) + (1 - a)ω，
(b - a + 1) + (2 - a)ω のいずれかで，それぞれ f，g，h で動かしたとき（確率 1/3 ずつ）。 -/
theorem prob_z_succ (n : ℕ) (a b : ℤ) :
    prob (n + 1) (fun s ↦ z s = a + b * ω) =
      (prob n (fun s ↦ z s = ((b - a : ℤ) : ℂ) + ((-a : ℤ) : ℂ) * ω) +
        prob n (fun s ↦ z s = ((b - a + 2 : ℤ) : ℂ) + ((-a + 1 : ℤ) : ℂ) * ω) +
        prob n (fun s ↦ z s = ((b - a + 1 : ℤ) : ℂ) + ((-a + 2 : ℤ) : ℂ) * ω)) / 3 := by
  have hf (w : ℂ) : f w = a + b * ω ↔ w = ((b - a : ℤ) : ℂ) + ((-a : ℤ) : ℂ) * ω := by
    rw [f_eq_iff]
    have : ω ^ 2 * (a + b * ω) = ((b - a : ℤ) : ℂ) + ((-a : ℤ) : ℂ) * ω := by
      push_cast
      linear_combination (a + b * (ω - 1)) * ω_sq
    rw [this]
  have hg (w : ℂ) : g w = a + b * ω ↔ w = ((b - a + 2 : ℤ) : ℂ) + ((-a + 1 : ℤ) : ℂ) * ω := by
    rw [g_eq_iff]
    have : ω ^ 2 * (a + b * ω) + ω + 2 = ((b - a + 2 : ℤ) : ℂ) + ((-a + 1 : ℤ) : ℂ) * ω := by
      push_cast
      linear_combination (a + b * (ω - 1)) * ω_sq
    rw [this]
  have hh (w : ℂ) : h w = a + b * ω ↔ w = ((b - a + 1 : ℤ) : ℂ) + ((-a + 2 : ℤ) : ℂ) * ω := by
    rw [h_eq_iff]
    have : ω ^ 2 * (a + b * ω) + 2 * ω + 1 = ((b - a + 1 : ℤ) : ℂ) + ((-a + 2 : ℤ) : ℂ) * ω := by
      push_cast
      linear_combination (a + b * (ω - 1)) * ω_sq
    rw [this]
  rw [prob_succ n (· = (a : ℂ) + b * ω)]
  simp only [hf, hg, hh]

/-- z_1 の分布：z_1 = a + bω となる確率は，(a, b) = (0, 0)，(1, -1)，(2, 1)
（z_1 = 0，1 - ω，2 + ω）のとき 1/3，それ以外は 0。 -/
theorem prob_z_one (a b : ℤ) :
    prob 1 (fun s ↦ z s = a + b * ω) =
      if (a, b) = (0, 0) ∨ (a, b) = (1, -1) ∨ (a, b) = (2, 1) then 1 / 3 else 0 := by
  rw [prob_z_succ, prob_z_zero, prob_z_zero, prob_z_zero]
  simp only [Prod.mk.injEq]
  split_ifs <;> first | (exfalso; omega) | norm_num

/-- z_2 = 0 となる確率は 2/9（z_1 = 0 から f，z_1 = 2 + ω から g）。 -/
theorem prob_z_two_zero : prob 2 (fun s ↦ z s = 0) = 2 / 9 := by
  have h := prob_z_succ 1 0 0
  rw [prob_z_one, prob_z_one, prob_z_one] at h
  norm_num at h
  exact h

/-- z_2 = 2 + ω となる確率は 2/9（z_1 = 1 - ω から g，z_1 = 0 から h）。 -/
theorem prob_z_two_two_add_ω : prob 2 (fun s ↦ z s = 2 + ω) = 2 / 9 := by
  have h := prob_z_succ 1 2 1
  rw [prob_z_one, prob_z_one, prob_z_one] at h
  norm_num at h
  exact h

/-- z_2 = 1 + 2ω となる確率は 2/9（z_1 = 1 - ω から f，z_1 = 2 + ω から h）。 -/
theorem prob_z_two_one_add_two_mul_ω : prob 2 (fun s ↦ z s = 1 + 2 * ω) = 2 / 9 := by
  have h := prob_z_succ 1 1 2
  rw [prob_z_one, prob_z_one, prob_z_one] at h
  norm_num at h
  exact h

/-- (3) z_3 = 0 となる確率は 2/9。 -/
theorem part3 : prob 3 (fun s ↦ z s = 0) = 2 / 9 := by
  have h := prob_z_succ 2 0 0
  norm_num at h
  rw [h, prob_z_two_zero, prob_z_two_two_add_ω, prob_z_two_one_add_two_mul_ω]
  norm_num

/-- g，h，f の順に動かすと，点は -3 だけ平行移動する。 -/
theorem f_h_g (w : ℂ) : f (h (g w)) = w - 3 := by
  rw [f_eq, h_eq, g_eq]
  linear_combination (w - 1) * ω_cube + 2 * ω_sq

/-- どの目の列の後にも，3，5，1 の目を続けると点は -3 だけ動く。 -/
theorem exists_z_eq_sub_three {n : ℕ} (s : Fin n → Fin 6) :
    ∃ t : Fin (n + 3) → Fin 6, z t = z s - 3 := by
  refine ⟨Fin.snoc (α := fun _ ↦ Fin 6) (Fin.snoc (α := fun _ ↦ Fin 6)
    (Fin.snoc (α := fun _ ↦ Fin 6) s 2) 4) 0, ?_⟩
  rw [z_snoc, z_snoc, z_snoc, ← f_h_g]
  simp [S, face]

/-- 3，5，1 の目を m 回繰り返すと z_{3m} = -3m。 -/
theorem exists_z_eq_neg (m : ℕ) : ∃ s : Fin (3 * m) → Fin 6, z s = -(3 * m : ℂ) := by
  induction m with
  | zero => exact ⟨fun i ↦ i.elim0, by simp [z]⟩
  | succ m ih =>
    obtain ⟨s, hs⟩ := ih
    obtain ⟨t, ht⟩ := exists_z_eq_sub_three s
    exact ⟨t, by rw [ht, hs]; push_cast; ring⟩

/-- (4) m を正の整数とするとき，|z_{3m}| = 3m となる確率は 0 でない。 -/
theorem part4 (m : ℕ) (_hm : 0 < m) : prob (3 * m) (fun s ↦ ‖z s‖ = 3 * m) ≠ 0 := by
  obtain ⟨s, hs⟩ := exists_z_eq_neg m
  have hs' : ‖z s‖ = 3 * m := by
    rw [hs]
    simp
  rw [prob]
  exact div_ne_zero (Nat.cast_ne_zero.2 (card_ne_zero.2 ⟨s, by simpa using hs'⟩)) (by positivity)

end NyushiMath.Chiba.Y2026.LateScience.Problem05
