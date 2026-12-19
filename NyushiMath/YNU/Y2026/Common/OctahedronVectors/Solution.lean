module

public import Mathlib

/-!
# 正八面体の対頂点を結ぶベクトル（横浜国立大学 2026年度入試 後期 理系 第3問 (1)・後期 文系 第2問 (2)）

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/YNU/Y2026/Common/OctahedronVectors/README.md)
-/

@[expose] public section

namespace NyushiMath.YNU.Y2026.Common.OctahedronVectors

/-- 座標空間。 -/
abbrev Space := EuclideanSpace ℝ (Fin 3)

/-- 6 頂点 O，A，B，C，D，E からなり，各辺の長さが 1 の正八面体（辺は図のとおり，正方形の周を
なす AB，BC，CD，DA と，O，E のそれぞれと A，B，C，D を結ぶ 8 本）。6 頂点が相異なることは，
辺で結ばれた 2 頂点は長さ 1 なので相異なるから，残りの 3 組（A と C，B と D，O と E）が
相異なることで書く。 -/
def IsRegularOctahedron (O A B C D E : Space) : Prop :=
  A ≠ C ∧ B ≠ D ∧ O ≠ E ∧
    dist A B = 1 ∧ dist B C = 1 ∧ dist C D = 1 ∧ dist D A = 1 ∧
    dist O A = 1 ∧ dist O B = 1 ∧ dist O C = 1 ∧ dist O D = 1 ∧
    dist E A = 1 ∧ dist E B = 1 ∧ dist E C = 1 ∧ dist E D = 1

/-- 各辺の長さが 1 の正八面体が存在する：s = √2/2 として A(s, 0, 0)，B(0, s, 0)，C(-s, 0, 0)，
D(0, -s, 0)，O(0, 0, s)，E(0, 0, -s)。 -/
theorem exists_isRegularOctahedron : ∃ O A B C D E : Space, IsRegularOctahedron O A B C D E := by
  sorry

/-- 理系 (1)・文系 (2) OE→ = u a→ + v b→ + w c→（a→ = OA→，b→ = OB→，c→ = OC→）と表すとき，
(u, v, w) = (1, 0, 1)。 -/
theorem part1 {O A B C D E : Space} (h : IsRegularOctahedron O A B C D E) (u v w : ℝ) :
    E - O = u • (A - O) + v • (B - O) + w • (C - O) ↔ (u, v, w) = (1, 0, 1) := by
  sorry

end NyushiMath.YNU.Y2026.Common.OctahedronVectors
