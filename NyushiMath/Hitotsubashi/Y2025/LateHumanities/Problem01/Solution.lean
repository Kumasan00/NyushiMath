module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.Triangle

/-!
# 一橋大学 2025年度入試 後期 文系 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Hitotsubashi/Y2025/LateHumanities/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem01

open EuclideanGeometry MeasureTheory Real

/-- a² + b² = c² のとき，a, b の少なくとも一方は偶数：ともに奇数とすると a² + b² は 4 で割って
2 余り，平方数 c² にならない。 -/
theorem even_or_even {a b c : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2) : Even a ∨ Even b := by
  by_contra hne
  rw [not_or, Int.not_even_iff_odd, Int.not_even_iff_odd] at hne
  obtain ⟨⟨A, rfl⟩, ⟨B, rfl⟩⟩ := hne
  rcases Int.even_or_odd' c with ⟨C, rfl | rfl⟩
  · have : 4 * (A ^ 2 + A + B ^ 2 + B) + 2 = 4 * C ^ 2 := by linear_combination h
    omega
  · have : 4 * (A ^ 2 + A + B ^ 2 + B) + 2 = 4 * (C ^ 2 + C) + 1 := by linear_combination h
    omega

/-- a² + b² = c² で a が偶数，b が奇数のとき，a は 4 の倍数：a = 2A，b = 2B + 1 とおくと
c は奇数 2C + 1 で，A² = C(C + 1) - B(B + 1) は偶数なので A は偶数。 -/
theorem four_dvd_of_even_of_odd {a b c : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2) (ha : Even a)
    (hb : Odd b) : 4 ∣ a := by
  obtain ⟨A, rfl⟩ := ha
  obtain ⟨B, rfl⟩ := hb
  rcases Int.even_or_odd' c with ⟨C, rfl | rfl⟩
  · have : 4 * (A ^ 2 + B ^ 2 + B) + 1 = 4 * C ^ 2 := by linear_combination h
    omega
  · have hA : A ^ 2 = C * (C + 1) - B * (B + 1) :=
      mul_left_cancel₀ (four_ne_zero (α := ℤ)) (by linear_combination h)
    have : Even (A ^ 2) := hA ▸ (Int.even_mul_succ_self C).sub (Int.even_mul_succ_self B)
    obtain ⟨D, rfl⟩ := (Int.even_pow' two_ne_zero).1 this
    exact ⟨D, by ring⟩

/-- (1) 整数 a, b, c が a² + b² = c² を満たすとき，ab は 4 の倍数。 -/
theorem part1 (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 4 ∣ a * b := by
  rcases even_or_even h with ha | hb
  · rcases Int.even_or_odd b with ⟨y, rfl⟩ | hb
    · obtain ⟨x, rfl⟩ := ha
      exact ⟨x * y, by ring⟩
    · exact (four_dvd_of_even_of_odd h ha hb).mul_right b
  · rcases Int.even_or_odd a with ⟨x, rfl⟩ | ha
    · obtain ⟨y, rfl⟩ := hb
      exact ⟨x * y, by ring⟩
    · exact (four_dvd_of_even_of_odd (c := c) (by linear_combination h) hb ha).mul_left a

namespace Alt.TripleClassification

/-- 整数 m, n について mn(m - n)(m + n) は偶数：m, n がともに奇数なら m - n が偶数，
そうでなければ mn が偶数。 -/
theorem even_mul_mul_sub_mul_add (m n : ℤ) : Even (m * n * (m - n) * (m + n)) := by
  rcases Int.even_or_odd m with hm | hm <;> rcases Int.even_or_odd n with hn | hn
  · exact ((hm.mul_right n).mul_right _).mul_right _
  · exact ((hm.mul_right n).mul_right _).mul_right _
  · exact ((hn.mul_left m).mul_right _).mul_right _
  · exact ((hm.sub_odd hn).mul_left _).mul_right _

/-- a = k(m² - n²)，b = 2kmn のとき，ab = 2k² · mn(m - n)(m + n) は 4 の倍数。 -/
theorem four_dvd_mul (k m n : ℤ) : 4 ∣ k * (m ^ 2 - n ^ 2) * (k * (2 * m * n)) := by
  obtain ⟨t, ht⟩ := even_mul_mul_sub_mul_add m n
  exact ⟨k ^ 2 * t, by linear_combination (2 * k ^ 2) * ht⟩

/-- (1) 別解（ピタゴラス数の分類）：整数 a, b, c が a² + b² = c² を満たすとき，ab は 4 の倍数。
ピタゴラス数の分類より，a, b は（入れかえて）k(m² - n²)，2kmn と書ける。 -/
theorem part1 (a b c : ℤ) (h : a ^ 2 + b ^ 2 = c ^ 2) : 4 ∣ a * b := by
  have hp : PythagoreanTriple a b c := by
    unfold PythagoreanTriple
    linear_combination h
  obtain ⟨k, m, n, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, -⟩ := PythagoreanTriple.classification.1 hp
  · exact four_dvd_mul k m n
  · rw [mul_comm]
    exact four_dvd_mul k m n

end Alt.TripleClassification

/-- 平面。 -/
abbrev Plane := EuclideanSpace ℝ (Fin 2)

/-- 直角三角形 ABC：3点 A, B, C は一直線上になく，3つの角のいずれかが直角。 -/
def IsRightTriangle (A B C : Plane) : Prop :=
  AffineIndependent ℝ ![A, B, C] ∧ (∠ B A C = π / 2 ∨ ∠ C B A = π / 2 ∨ ∠ A C B = π / 2)

/-- 3辺の長さがすべて整数。 -/
def IntSides (A B C : Plane) : Prop :=
  (∃ l : ℤ, dist B C = l) ∧ (∃ m : ℤ, dist C A = m) ∧ (∃ n : ℤ, dist A B = n)

/-- そのうちの1辺の長さが 2025。 -/
def HasSide2025 (A B C : Plane) : Prop :=
  dist B C = 2025 ∨ dist C A = 2025 ∨ dist A B = 2025

/-- 三角形 ABC（周と内部）の面積。 -/
noncomputable def area (A B C : Plane) : ℝ := (volume (convexHull ℝ {A, B, C})).toReal

/-- 3辺の長さがすべて整数で，1辺の長さが 2025 である直角三角形が存在する：A(0, 0)，
B(2025, 0)，C(0, 2700)（3辺は 2025，2700，3375）。 -/
theorem exists_triangle :
    ∃ A B C : Plane, IsRightTriangle A B C ∧ IntSides A B C ∧ HasSide2025 A B C := by
  have hBC : dist !₂[(2025 : ℝ), 0] !₂[0, 2700] = 3375 := by
    rw [EuclideanSpace.dist_eq, Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  have hCA : dist !₂[(0 : ℝ), 2700] 0 = 2700 := by
    rw [dist_zero_right, EuclideanSpace.norm_eq,
      Real.sqrt_eq_iff_mul_self_eq_of_pos (by norm_num)]
    simp [Fin.sum_univ_two]
    norm_num
  have hAB : dist (0 : Plane) !₂[2025, 0] = 2025 := by
    simp [EuclideanSpace.dist_eq, Fin.sum_univ_two]
  refine ⟨0, !₂[2025, 0], !₂[0, 2700], ⟨?_, Or.inl ?_⟩,
    ⟨⟨3375, by rw [hBC]; norm_num⟩, ⟨2700, by rw [hCA]; norm_num⟩, ⟨2025, by rw [hAB]; norm_num⟩⟩,
    Or.inr (Or.inr hAB)⟩
  · rw [affineIndependent_iff_not_collinear_set, collinear_iff_of_mem (p₀ := 0) (by simp)]
    rintro ⟨v, hv⟩
    obtain ⟨r₁, e₁⟩ := hv !₂[2025, 0] (by simp)
    obtain ⟨r₂, e₂⟩ := hv !₂[0, 2700] (by simp)
    have e₁₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₁
    have e₁₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₁
    have e₂₀ := congrArg (fun p : Plane ↦ p.ofLp 0) e₂
    have e₂₁ := congrArg (fun p : Plane ↦ p.ofLp 1) e₂
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      vadd_eq_add, add_zero, PiLp.smul_apply, smul_eq_mul] at e₁₀ e₁₁ e₂₀ e₂₁
    have hr₁ : r₁ ≠ 0 := by rintro rfl; norm_num at e₁₀
    have hr₂ : r₂ ≠ 0 := by rintro rfl; norm_num at e₂₁
    have hv₁ : v.ofLp 1 = 0 := (mul_eq_zero.1 e₁₁.symm).resolve_left hr₁
    rw [hv₁, mul_zero] at e₂₁
    norm_num at e₂₁
  · rw [EuclideanGeometry.angle, InnerProductGeometry.angle]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Fin.sum_univ_two, dotProduct]

/-- 三角形の面積公式：AB→ = (x₁, y₁), AC→ = (x₂, y₂) として面積は ½|x₁y₂ - x₂y₁|。 -/
theorem area_eq (A B C : Plane) :
    area A B C = |(B 0 - A 0) * (C 1 - A 1) - (C 0 - A 0) * (B 1 - A 1)| / 2 := by
  -- 平面の点 (x, y) を `ℝ × ℝ` の元と同一視しても面積は変わらない。
  let L' : Plane ≃ₗ[ℝ] ℝ × ℝ :=
    (EuclideanSpace.equiv (Fin 2) ℝ).toLinearEquiv.trans (LinearEquiv.finTwoArrow ℝ ℝ)
  let L : Plane →ₗ[ℝ] ℝ × ℝ := L'.toLinearMap
  have hpre : (fun p : ℝ × ℝ ↦ !₂[p.1, p.2]) ⁻¹' convexHull ℝ {A, B, C} =
      L '' convexHull ℝ {A, B, C} := by
    rw [LinearEquiv.coe_toLinearMap, L'.image_eq_preimage_symm]
    rfl
  rw [area, ← NyushiMath.volume_preimage_toLp_fin_two, hpre, LinearMap.image_convexHull]
  simp only [LinearEquiv.coe_coe, LinearEquiv.trans_apply,
    ContinuousLinearEquiv.coe_toLinearEquiv, LinearEquiv.finTwoArrow_apply, Fin.isValue,
    PiLp.continuousLinearEquiv_apply, Set.image_insert_eq, Set.image_singleton, L, L']
  rw [NyushiMath.area_triangle]

/-- 頂点を入れ替えても三角形の面積は変わらない：△ABC = △BCA。 -/
theorem area_rotate (A B C : Plane) : area A B C = area B C A := by
  rw [area, area, Set.insert_comm, Set.pair_comm]

/-- ∠QPR が直角のとき，三角形 PQR の面積は ½ PQ · PR。 -/
theorem area_of_angle_eq_pi_div_two {P Q R : Plane} (h : ∠ Q P R = π / 2) :
    area P Q R = dist P Q * dist P R / 2 := by
  have hi : (Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1) = 0 := by
    rw [EuclideanGeometry.angle,
      ← InnerProductGeometry.inner_eq_zero_iff_angle_eq_pi_div_two] at h
    simpa [PiLp.inner_apply, Fin.sum_univ_two, mul_comm] using h
  have hd (X Y : Plane) : dist X Y ^ 2 = (X 0 - Y 0) ^ 2 + (X 1 - Y 1) ^ 2 := by
    rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs,
      sq_abs]
  rw [area_eq]
  congr 1
  rw [← sq_eq_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, hd, hd]
  linear_combination (-((Q 0 - P 0) * (R 0 - P 0) + (Q 1 - P 1) * (R 1 - P 1))) * hi

/-- a² + b² = c² で c が 3 の倍数ならば，a, b はともに 3 の倍数：一方でも 3 の倍数でないと
a² + b² を 3 で割った余りは 1 か 2 になる。 -/
theorem three_dvd_of_sq_add_sq {a b c : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2) (hc : 3 ∣ c) :
    3 ∣ a ∧ 3 ∣ b := by
  have key : ∀ x y : ZMod 3, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide
  have h3 := congrArg (Int.cast : ℤ → ZMod 3) h
  push_cast at h3
  rw [(ZMod.intCast_zmod_eq_zero_iff_dvd c 3).2 hc] at h3
  obtain ⟨ha, hb⟩ := key _ _ (by simpa using h3)
  exact ⟨(ZMod.intCast_zmod_eq_zero_iff_dvd a 3).1 ha,
    (ZMod.intCast_zmod_eq_zero_iff_dvd b 3).1 hb⟩

/-- a² + b² = 2025² ならば，a, b はともに 9 の倍数：a = 3a'，b = 3b' とおくと
a'² + b'² = 675² で，675 も 3 の倍数。 -/
theorem nine_dvd_of_sq_add_sq {a b : ℤ} (h : a ^ 2 + b ^ 2 = 2025 ^ 2) : 9 ∣ a ∧ 9 ∣ b := by
  obtain ⟨⟨a', rfl⟩, ⟨b', rfl⟩⟩ := three_dvd_of_sq_add_sq h (by norm_num)
  obtain ⟨⟨a'', rfl⟩, ⟨b'', rfl⟩⟩ := three_dvd_of_sq_add_sq (a := a') (b := b') (c := 675)
    (mul_left_cancel₀ (by norm_num : (9 : ℤ) ≠ 0) (by linear_combination h)) (by norm_num)
  exact ⟨⟨a'', by ring⟩, ⟨b'', by ring⟩⟩

/-- a² + b² = c² で a, b, c のいずれかが 2025 ならば，ab は 81 の倍数：a または b が
2025 = 81 · 25 ならば明らか。c = 2025 ならば a, b はともに 9 の倍数。 -/
theorem eightyone_dvd {a b c : ℤ} (h : a ^ 2 + b ^ 2 = c ^ 2)
    (h2025 : a = 2025 ∨ b = 2025 ∨ c = 2025) : 81 ∣ a * b := by
  rcases h2025 with rfl | rfl | rfl
  · exact (show (81 : ℤ) ∣ 2025 by norm_num).mul_right b
  · exact (show (81 : ℤ) ∣ 2025 by norm_num).mul_left a
  · obtain ⟨⟨x, rfl⟩, ⟨y, rfl⟩⟩ := nine_dvd_of_sq_add_sq h
    exact ⟨x * y, by ring⟩

/-- ∠QPR が直角で，3辺の長さ PQ = x, PR = y, QR = z が整数，そのいずれかが 2025 ならば，
三角形 PQR の面積 xy/2 は 162 の倍数：x² + y² = z² より xy は 4 の倍数かつ 81 の倍数。 -/
theorem area_of_right {P Q R : Plane} (h : ∠ Q P R = π / 2) {x y z : ℤ} (hx : dist P Q = x)
    (hy : dist P R = y) (hz : dist Q R = z) (h2025 : x = 2025 ∨ y = 2025 ∨ z = 2025) :
    ∃ k : ℤ, area P Q R = 162 * k := by
  have hp : x ^ 2 + y ^ 2 = z ^ 2 := by
    have := (dist_sq_eq_dist_sq_add_dist_sq_iff_angle_eq_pi_div_two Q P R).2 h
    rw [dist_comm Q P, dist_comm R P, hx, hy, hz] at this
    exact_mod_cast (by linear_combination -this : ((x : ℝ) ^ 2 + y ^ 2 = z ^ 2))
  have : 324 ∣ x * y := by
    have h4 := part1 x y z hp
    have h81 := eightyone_dvd hp h2025
    omega
  obtain ⟨k, hk⟩ := this
  refine ⟨k, ?_⟩
  rw [area_of_angle_eq_pi_div_two h, hx, hy]
  have : ((x * y : ℤ) : ℝ) = 324 * k := by exact_mod_cast hk
  push_cast at this
  linarith

/-- (2) 3辺の長さがすべて整数で，1辺の長さが 2025 である直角三角形の面積は 162 の倍数。 -/
theorem part2 (A B C : Plane) (hABC : IsRightTriangle A B C) (hint : IntSides A B C)
    (h2025 : HasSide2025 A B C) : ∃ k : ℤ, area A B C = 162 * k := by
  obtain ⟨⟨l, hl⟩, ⟨m, hm⟩, ⟨n, hn⟩⟩ := hint
  have h' : l = 2025 ∨ m = 2025 ∨ n = 2025 := by
    rw [HasSide2025, hl, hm, hn] at h2025
    exact_mod_cast h2025
  obtain ⟨-, hA | hB | hC⟩ := hABC
  · exact area_of_right hA hn (by rw [dist_comm, hm]) hl (by tauto)
  · rw [area_rotate]
    exact area_of_right hB hl (by rw [dist_comm, hn]) hm (by tauto)
  · rw [area_rotate, area_rotate]
    exact area_of_right hC hm (by rw [dist_comm, hl]) hn (by tauto)

end NyushiMath.Hitotsubashi.Y2025.LateHumanities.Problem01
