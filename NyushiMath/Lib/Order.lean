module

public import Mathlib

/-!
# 集合の要素を小さい順に並べる

答案で暗黙に使われるが Mathlib に（その形では）ないもの。

- 要素が3個の集合は，小さい順に p < q < r と並べて {p, q, r} と書ける（「異なる3つの実数解を
  小さい順に α，β，γ とする」）。

Mathlib の `Set.encard_eq_three` は相異なる3元で {x, y, z} と書けることだけを与える。3元の大小の
場合分けと集合の等式の書き換えで示す。要素の個数は `Set.encard` で書く。
-/

@[expose] public section

namespace NyushiMath

/-- 要素が3個の集合を小さい順に並べる：全順序集合の部分集合 S の要素が3個なら，S は小さい順に
p < q < r と並べて {p, q, r} と書ける。 -/
theorem exists_lt_lt_of_encard_eq_three {α : Type*} [LinearOrder α] {S : Set α}
    (h : S.encard = 3) : ∃ p q r, p < q ∧ q < r ∧ S = {p, q, r} := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Set.encard_eq_three.1 h
  rcases hxy.lt_or_gt with hxy | hxy <;> rcases hxz.lt_or_gt with hxz | hxz <;>
    rcases hyz.lt_or_gt with hyz | hyz
  -- 8通りのうち，z < x < y < z と y < x < z < y の2通りは起こらない。
  · exact ⟨x, y, z, hxy, hyz, rfl⟩
  · exact ⟨x, z, y, hxz, hyz, congrArg (insert x) (Set.pair_comm y z)⟩
  · exact absurd (hxy.trans hyz) (not_lt.2 hxz.le)
  · refine ⟨z, x, y, hxz, hxy, ?_⟩
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · exact ⟨y, x, z, hxy, hxz, Set.insert_comm x y {z}⟩
  · exact absurd (hxz.trans hyz) (not_lt.2 hxy.le)
  · refine ⟨y, z, x, hyz, hxz, ?_⟩
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto
  · refine ⟨z, y, x, hyz, hxy, ?_⟩
    ext
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    tauto

end NyushiMath
