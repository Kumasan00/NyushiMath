module

public import Mathlib

/-!
# 三角形の2本のチェバ線の交点

受験数学で暗黙に前提されるが Mathlib に（その形では）ないもの。

- 三角形の2本のチェバ線は交わる：三角形 ABC の辺 BC 上の点 P と辺 CA 上の点 Q について，
  線分 AP と線分 BQ は共有点をもつ（「AP と BQ の交点を X とする」と交点を導入するときの前提）。

点が頂点と一致する場合や，A，B，C が一直線上にある場合も含めて成り立つ。Mathlib には
（Pasch の公理にあたる）この形の定理はない。
-/

@[expose] public section

namespace NyushiMath

/-- 三角形の2本のチェバ線は交わる：辺 BC 上の点 P と辺 CA 上の点 Q について，線分 AP と線分 BQ は
共有点をもつ。P = (1 - s)B + sC，Q = (1 - t)A + tC のとき，交点は
(1 - λ)A + λP = (1 - μ)B + μQ（λ = t/(s + t - st)，μ = s/(s + t - st)。s = t = 0 なら A）。 -/
theorem exists_mem_segment_inter_segment {E : Type*} [AddCommGroup E] [Module ℝ E]
    {A B C P Q : E} (hP : P ∈ segment ℝ B C) (hQ : Q ∈ segment ℝ A C) :
    ∃ X, X ∈ segment ℝ A P ∧ X ∈ segment ℝ B Q := by
  obtain ⟨s', s, hs', hs, hss, rfl⟩ := hP
  obtain ⟨t', t, ht', ht, htt, rfl⟩ := hQ
  obtain rfl : s' = 1 - s := by linarith
  obtain rfl : t' = 1 - t := by linarith
  rcases (show 0 ≤ s + t - s * t by nlinarith).eq_or_lt with hD | hD
  -- s = t = 0 のとき，P = B，Q = A で，A が共有点。
  · obtain ⟨rfl, rfl⟩ : s = 0 ∧ t = 0 := by constructor <;> nlinarith
    refine ⟨A, left_mem_segment ℝ _ _, ?_⟩
    simpa using right_mem_segment ℝ B A
  · refine ⟨(1 - t / (s + t - s * t)) • A + (t / (s + t - s * t)) • ((1 - s) • B + s • C),
      ⟨_, _, ?_, by positivity, by ring, rfl⟩,
      ⟨1 - s / (s + t - s * t), s / (s + t - s * t), ?_, by positivity, by ring, ?_⟩⟩
    · rw [sub_nonneg, div_le_one hD]
      nlinarith
    · rw [sub_nonneg, div_le_one hD]
      nlinarith
    · match_scalars <;> field_simp <;> ring

end NyushiMath
