module

public import Mathlib
import NyushiMath.Lib.ConvexHull

/-!
# 早稲田大学 2026年度入試 社会科学部 第1問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/Waseda/Y2026/SocialSciences/Problem01/README.md)
-/

@[expose] public section

namespace NyushiMath.Waseda.Y2026.SocialSciences.Problem01

/-- 不等式 |x + 2y| + |2x - y| ≦ 1 の表す領域 D。 -/
def D : Set (ℝ × ℝ) := {p | |p.1 + 2 * p.2| + |2 * p.1 - p.2| ≤ 1}

/-- x + 2y，2x - y の符号で場合分けして絶対値を外すと，D は 2 組の平行線で挟まれた部分
-1 ≦ 3x + y ≦ 1，-1 ≦ x - 3y ≦ 1。 -/
theorem mem_D_iff {x y : ℝ} :
    (x, y) ∈ D ↔ (-1 ≤ 3 * x + y ∧ 3 * x + y ≤ 1) ∧ -1 ≤ x - 3 * y ∧ x - 3 * y ≤ 1 := by
  change |x + 2 * y| + |2 * x - y| ≤ 1 ↔ _
  rcases le_total 0 (x + 2 * y) with h₁ | h₁ <;> rcases le_total 0 (2 * x - y) with h₂ | h₂ <;>
    simp only [abs_of_nonneg, abs_of_nonpos, h₁, h₂] <;>
    exact ⟨fun h ↦ ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩,
      fun ⟨⟨_, _⟩, _, _⟩ ↦ by linarith⟩

/-- (1) 領域 D は，4点 (1/5, 2/5)，(-2/5, 1/5)，(-1/5, -2/5)，(2/5, -1/5) をこの順に結んでできる
正方形の内部と周。 -/
theorem part1 :
    D = convexHull ℝ {(1 / 5, 2 / 5), (-2 / 5, 1 / 5), (-1 / 5, -2 / 5), (2 / 5, -1 / 5)} := by
  ext ⟨x, y⟩
  rw [mem_D_iff, NyushiMath.mem_convexHull_parallelogram_iff (by norm_num)]
  constructor
  -- 頂点 (1/5, 2/5) から出る 2 辺の方向の成分は (1 - (3x + y))/2，(1 + (x - 3y))/2。
  · rintro ⟨⟨h₁, h₂⟩, h₃, h₄⟩
    refine ⟨(1 - (3 * x + y)) / 2, ⟨by linarith, by linarith⟩,
      (1 + (x - 3 * y)) / 2, ⟨by linarith, by linarith⟩, ?_⟩
    ext <;> simp <;> ring
  · rintro ⟨s, ⟨hs₀, hs₁⟩, t, ⟨ht₀, ht₁⟩, h⟩
    simp only [Prod.ext_iff, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      Prod.fst_sub, Prod.snd_sub, smul_eq_mul] at h
    obtain ⟨hx, hy⟩ := h
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- 直線 x - y = k が D と共有点をもつとき k ≦ 3/5 で，k = 3/5 となるのは直線が頂点 (2/5, -1/5) を
通るとき。 -/
theorem sub_le_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) :
    x - y ≤ 3 / 5 ∧ (x - y = 3 / 5 → x = 2 / 5 ∧ y = -1 / 5) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := mem_D_iff.1 h
  exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- 直線 x - y = k が D と共有点をもつとき k ≧ -3/5 で，k = -3/5 となるのは直線が頂点 (-2/5, 1/5) を
通るとき。 -/
theorem le_sub_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) :
    -3 / 5 ≤ x - y ∧ (x - y = -3 / 5 → x = -2 / 5 ∧ y = 1 / 5) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := mem_D_iff.1 h
  exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- (2) 領域 D における x - y の最大値は 3/5 で，そのとき (x, y) = (2/5, -1/5)。最小値は -3/5 で，
そのとき (x, y) = (-2/5, 1/5)。 -/
theorem part2 :
    IsGreatest ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' D) (3 / 5) ∧
      {p ∈ D | p.1 - p.2 = 3 / 5} = {(2 / 5, -1 / 5)} ∧
    IsLeast ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' D) (-3 / 5) ∧
      {p ∈ D | p.1 - p.2 = -3 / 5} = {(-2 / 5, 1 / 5)} := by
  have hmax : ((2 / 5, -1 / 5) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmin : ((-2 / 5, 1 / 5) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  refine ⟨⟨⟨_, hmax, by norm_num⟩, ?_⟩, ?_, ⟨⟨_, hmin, by norm_num⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (sub_le_of_mem_D hp).1
  · ext p
    refine ⟨fun ⟨hp, h⟩ ↦ Prod.ext_iff.2 ((sub_le_of_mem_D hp).2 h), ?_⟩
    rintro rfl
    exact ⟨hmax, by norm_num⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (le_sub_of_mem_D hp).1
  · ext p
    refine ⟨fun ⟨hp, h⟩ ↦ Prod.ext_iff.2 ((le_sub_of_mem_D hp).2 h), ?_⟩
    rintro rfl
    exact ⟨hmin, by norm_num⟩

/-- D は原点に関して対称。 -/
theorem neg_mem_D {x y : ℝ} (h : (x, y) ∈ D) : (-x, -y) ∈ D := by
  obtain ⟨⟨_, _⟩, _, _⟩ := mem_D_iff.1 h
  exact mem_D_iff.2 ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- D の x ≧ 0 の部分では |x| - |y| ≦ 1/3 で，等号は (1/3, 0) のとき。y の符号で場合分けすると，
|x| - |y| は x - y か x + y になる。 -/
theorem abs_sub_abs_le_of_nonneg {x y : ℝ} (h : (x, y) ∈ D) (hx : 0 ≤ x) :
    |x| - |y| ≤ 1 / 3 ∧ (|x| - |y| = 1 / 3 → x = 1 / 3 ∧ y = 0) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := mem_D_iff.1 h
  rw [abs_of_nonneg hx]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩
  · rw [abs_of_nonpos hy]
    exact ⟨by linarith, fun _ ↦ ⟨by linarith, by linarith⟩⟩

/-- D の x ≧ 0 の部分では |x| - |y| ≧ -1/3 で，等号は (0, ±1/3) のとき。y の符号で場合分けすると，
|x| - |y| は x - y か x + y になる。 -/
theorem le_abs_sub_abs_of_nonneg {x y : ℝ} (h : (x, y) ∈ D) (hx : 0 ≤ x) :
    -1 / 3 ≤ |x| - |y| ∧ (|x| - |y| = -1 / 3 → x = 0 ∧ (y = 1 / 3 ∨ y = -1 / 3)) := by
  obtain ⟨⟨_, _⟩, _, _⟩ := mem_D_iff.1 h
  rw [abs_of_nonneg hx]
  rcases le_total 0 y with hy | hy
  · rw [abs_of_nonneg hy]
    exact ⟨by linarith, fun _ ↦ ⟨by linarith, Or.inl (by linarith)⟩⟩
  · rw [abs_of_nonpos hy]
    exact ⟨by linarith, fun _ ↦ ⟨by linarith, Or.inr (by linarith)⟩⟩

/-- D と |x| - |y| は原点対称なので，D 全体で |x| - |y| ≦ 1/3。等号は (±1/3, 0) のとき。 -/
theorem abs_sub_abs_le_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) :
    |x| - |y| ≤ 1 / 3 ∧ (|x| - |y| = 1 / 3 → (x = 1 / 3 ∨ x = -1 / 3) ∧ y = 0) := by
  rcases le_total 0 x with hx | hx
  · obtain ⟨hle, heq⟩ := abs_sub_abs_le_of_nonneg h hx
    exact ⟨hle, fun h ↦ ⟨Or.inl (heq h).1, (heq h).2⟩⟩
  · have := abs_sub_abs_le_of_nonneg (neg_mem_D h) (neg_nonneg.2 hx)
    rw [abs_neg, abs_neg] at this
    obtain ⟨hle, heq⟩ := this
    exact ⟨hle, fun h ↦ ⟨Or.inr (by linarith [(heq h).1]), neg_eq_zero.1 (heq h).2⟩⟩

/-- D と |x| - |y| は原点対称なので，D 全体で |x| - |y| ≧ -1/3。等号は (0, ±1/3) のとき。 -/
theorem le_abs_sub_abs_of_mem_D {x y : ℝ} (h : (x, y) ∈ D) :
    -1 / 3 ≤ |x| - |y| ∧ (|x| - |y| = -1 / 3 → x = 0 ∧ (y = 1 / 3 ∨ y = -1 / 3)) := by
  rcases le_total 0 x with hx | hx
  · exact le_abs_sub_abs_of_nonneg h hx
  · have := le_abs_sub_abs_of_nonneg (neg_mem_D h) (neg_nonneg.2 hx)
    rw [abs_neg, abs_neg] at this
    obtain ⟨hle, heq⟩ := this
    refine ⟨hle, fun h ↦ ⟨neg_eq_zero.1 (heq h).1, ?_⟩⟩
    rcases (heq h).2 with hy | hy
    · exact Or.inr (by linarith)
    · exact Or.inl (by linarith)

/-- (3) 領域 D における |x| - |y| の最大値は 1/3 で，そのとき (x, y) = (±1/3, 0)。最小値は -1/3 で，
そのとき (x, y) = (0, ±1/3)。 -/
theorem part3 :
    IsGreatest ((fun p : ℝ × ℝ ↦ |p.1| - |p.2|) '' D) (1 / 3) ∧
      {p ∈ D | |p.1| - |p.2| = 1 / 3} = {(1 / 3, 0), (-1 / 3, 0)} ∧
    IsLeast ((fun p : ℝ × ℝ ↦ |p.1| - |p.2|) '' D) (-1 / 3) ∧
      {p ∈ D | |p.1| - |p.2| = -1 / 3} = {(0, 1 / 3), (0, -1 / 3)} := by
  have hmax₁ : ((1 / 3, 0) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmax₂ : ((-1 / 3, 0) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmin₁ : ((0, 1 / 3) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmin₂ : ((0, -1 / 3) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  refine ⟨⟨⟨_, hmax₁, by norm_num⟩, ?_⟩, ?_, ⟨⟨_, hmin₁, by norm_num⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (abs_sub_abs_le_of_mem_D hp).1
  · ext p
    refine ⟨fun ⟨hp, h⟩ ↦ ?_, ?_⟩
    · obtain ⟨hx | hx, hy⟩ := (abs_sub_abs_le_of_mem_D hp).2 h
      · exact Or.inl (Prod.ext hx hy)
      · exact Or.inr (Prod.ext hx hy)
    · rintro (rfl | rfl)
      · exact ⟨hmax₁, by norm_num⟩
      · exact ⟨hmax₂, by norm_num [abs_div]⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (le_abs_sub_abs_of_mem_D hp).1
  · ext p
    refine ⟨fun ⟨hp, h⟩ ↦ ?_, ?_⟩
    · obtain ⟨hx, hy | hy⟩ := (le_abs_sub_abs_of_mem_D hp).2 h
      · exact Or.inl (Prod.ext hx hy)
      · exact Or.inr (Prod.ext hx hy)
    · rintro (rfl | rfl)
      · exact ⟨hmin₁, by norm_num⟩
      · exact ⟨hmin₂, by norm_num [abs_div]⟩

namespace Alt.TriangleInequality

/-- x - y = (3(2x - y) - (x + 2y))/5 なので，三角不等式より D で |x - y| ≦ 3/5。 -/
theorem abs_sub_le {x y : ℝ} (h : (x, y) ∈ D) : |x - y| ≤ 3 / 5 := by
  have h : |x + 2 * y| + |2 * x - y| ≤ 1 := h
  calc |x - y| = |3 * (2 * x - y) - (x + 2 * y)| / 5 := by
        rw [show 3 * (2 * x - y) - (x + 2 * y) = 5 * (x - y) by ring, abs_mul,
          abs_of_pos (by norm_num : (0 : ℝ) < 5)]
        ring
    _ ≤ (|3 * (2 * x - y)| + |x + 2 * y|) / 5 := by gcongr; exact abs_sub _ _
    _ = (3 * |2 * x - y| + |x + 2 * y|) / 5 := by
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]
    _ ≤ 3 / 5 := by linarith [abs_nonneg (x + 2 * y)]

/-- D で |x - y| = 3/5 となるのは x + 2y = 0 のときに限る。 -/
theorem add_eq_zero_of_abs_sub_eq {x y : ℝ} (h : (x, y) ∈ D) (he : |x - y| = 3 / 5) :
    x + 2 * y = 0 := by
  have h : |x + 2 * y| + |2 * x - y| ≤ 1 := h
  have h₁ : |5 * (x - y)| ≤ |3 * (2 * x - y)| + |x + 2 * y| := by
    rw [show 5 * (x - y) = 3 * (2 * x - y) - (x + 2 * y) by ring]
    exact abs_sub _ _
  rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 5),
    abs_of_pos (by norm_num : (0 : ℝ) < 3), he] at h₁
  exact abs_nonpos_iff.1 (by linarith)

/-- (2) 別解（三角不等式）：領域 D における x - y の最大値は 3/5 で，そのとき (x, y) = (2/5, -1/5)。
最小値は -3/5 で，そのとき (x, y) = (-2/5, 1/5)。 -/
theorem part2 :
    IsGreatest ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' D) (3 / 5) ∧
      {p ∈ D | p.1 - p.2 = 3 / 5} = {(2 / 5, -1 / 5)} ∧
    IsLeast ((fun p : ℝ × ℝ ↦ p.1 - p.2) '' D) (-3 / 5) ∧
      {p ∈ D | p.1 - p.2 = -3 / 5} = {(-2 / 5, 1 / 5)} := by
  have hmax : ((2 / 5, -1 / 5) : ℝ × ℝ) ∈ D := by norm_num [D]
  have hmin : ((-2 / 5, 1 / 5) : ℝ × ℝ) ∈ D := by norm_num [D]
  refine ⟨⟨⟨_, hmax, by norm_num⟩, ?_⟩, ?_, ⟨⟨_, hmin, by norm_num⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (abs_le.1 (abs_sub_le hp)).2
  · ext ⟨x, y⟩
    refine ⟨fun ⟨hp, h⟩ ↦ ?_, ?_⟩
    · have h : x - y = 3 / 5 := h
      have := add_eq_zero_of_abs_sub_eq hp (by rw [h]; norm_num)
      exact Prod.ext (by linarith : x = 2 / 5) (by linarith : y = -1 / 5)
    · rintro ⟨rfl, rfl⟩
      exact ⟨hmax, by norm_num⟩
  · rintro _ ⟨p, hp, rfl⟩
    have := (abs_le.1 (abs_sub_le hp)).1
    dsimp only
    linarith
  · ext ⟨x, y⟩
    refine ⟨fun ⟨hp, h⟩ ↦ ?_, ?_⟩
    · have h : x - y = -3 / 5 := h
      have := add_eq_zero_of_abs_sub_eq hp (by rw [h]; norm_num [abs_div])
      exact Prod.ext (by linarith : x = -2 / 5) (by linarith : y = 1 / 5)
    · rintro ⟨rfl, rfl⟩
      exact ⟨hmin, by norm_num⟩

/-- 三角不等式より 3|x| - |y| ≦ |3x + y| ≦ 1 なので，D で |x| - |y| ≦ 1/3 - 2|y|/3 ≦ 1/3。
等号は y = 0，|x| = 1/3 のとき。 -/
theorem abs_sub_abs_le {x y : ℝ} (h : (x, y) ∈ D) :
    |x| - |y| ≤ 1 / 3 ∧ (|x| - |y| = 1 / 3 → (x = 1 / 3 ∨ x = -1 / 3) ∧ y = 0) := by
  have h₁ : |3 * x + y| ≤ 1 := abs_le.2 (mem_D_iff.1 h).1
  have h₂ : 3 * |x| - |y| ≤ |3 * x + y| := by
    have := abs_sub_abs_le_abs_add (3 * x) y
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)] at this
  have hy := abs_nonneg y
  refine ⟨by linarith, fun he ↦ ⟨?_, abs_nonpos_iff.1 (by linarith)⟩⟩
  rw [neg_div]
  exact eq_or_eq_neg_of_abs_eq (by linarith)

/-- 三角不等式より 3|y| - |x| ≦ |x - 3y| ≦ 1 なので，D で |x| - |y| ≧ -1/3 + 2|x|/3 ≧ -1/3。
等号は x = 0，|y| = 1/3 のとき。 -/
theorem neg_le_abs_sub_abs {x y : ℝ} (h : (x, y) ∈ D) :
    -1 / 3 ≤ |x| - |y| ∧ (|x| - |y| = -1 / 3 → x = 0 ∧ (y = 1 / 3 ∨ y = -1 / 3)) := by
  have h₁ : |x - 3 * y| ≤ 1 := abs_le.2 (mem_D_iff.1 h).2
  have h₂ : 3 * |y| - |x| ≤ |x - 3 * y| := by
    have := abs_sub_abs_le_abs_sub (3 * y) x
    rwa [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3), abs_sub_comm] at this
  have hx := abs_nonneg x
  refine ⟨by linarith, fun he ↦ ⟨abs_nonpos_iff.1 (by linarith), ?_⟩⟩
  rw [neg_div]
  exact eq_or_eq_neg_of_abs_eq (by linarith)

/-- (3) 別解（三角不等式）：領域 D における |x| - |y| の最大値は 1/3 で，そのとき (x, y) = (±1/3, 0)。
最小値は -1/3 で，そのとき (x, y) = (0, ±1/3)。 -/
theorem part3 :
    IsGreatest ((fun p : ℝ × ℝ ↦ |p.1| - |p.2|) '' D) (1 / 3) ∧
      {p ∈ D | |p.1| - |p.2| = 1 / 3} = {(1 / 3, 0), (-1 / 3, 0)} ∧
    IsLeast ((fun p : ℝ × ℝ ↦ |p.1| - |p.2|) '' D) (-1 / 3) ∧
      {p ∈ D | |p.1| - |p.2| = -1 / 3} = {(0, 1 / 3), (0, -1 / 3)} := by
  have hmax₁ : ((1 / 3, 0) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmax₂ : ((-1 / 3, 0) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmin₁ : ((0, 1 / 3) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  have hmin₂ : ((0, -1 / 3) : ℝ × ℝ) ∈ D := mem_D_iff.2 (by norm_num)
  refine ⟨⟨⟨_, hmax₁, by norm_num⟩, ?_⟩, ?_, ⟨⟨_, hmin₁, by norm_num⟩, ?_⟩, ?_⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (abs_sub_abs_le hp).1
  · ext p
    refine ⟨fun ⟨hp, h⟩ ↦ ?_, ?_⟩
    · obtain ⟨hx | hx, hy⟩ := (abs_sub_abs_le hp).2 h
      · exact Or.inl (Prod.ext hx hy)
      · exact Or.inr (Prod.ext hx hy)
    · rintro (rfl | rfl)
      · exact ⟨hmax₁, by norm_num⟩
      · exact ⟨hmax₂, by norm_num [abs_div]⟩
  · rintro _ ⟨p, hp, rfl⟩
    exact (neg_le_abs_sub_abs hp).1
  · ext p
    refine ⟨fun ⟨hp, h⟩ ↦ ?_, ?_⟩
    · obtain ⟨hx, hy | hy⟩ := (neg_le_abs_sub_abs hp).2 h
      · exact Or.inl (Prod.ext hx hy)
      · exact Or.inr (Prod.ext hx hy)
    · rintro (rfl | rfl)
      · exact ⟨hmin₁, by norm_num⟩
      · exact ⟨hmin₂, by norm_num [abs_div]⟩

end Alt.TriangleInequality

end NyushiMath.Waseda.Y2026.SocialSciences.Problem01
