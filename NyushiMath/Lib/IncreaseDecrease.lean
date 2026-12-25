module

public import Mathlib

/-!
# 増減表から最大値・最小値を読む

受験数学で（増減表を書いて最大値・最小値を読むときに）証明なしに使われるが Mathlib に（その形では）
ないもの。

- 導関数の符号と増減：連続な関数 f の導関数が，有限個の点を除いて正（負）なら，f は狭義単調増加
  （減少）。増減表で f' = 0 となる孤立点を含めて「増加」と読む。Mathlib の
  `strictMonoOn_of_deriv_pos` は区間の内部のすべての点で f' > 0 を要求する。
- 点 b の左で増加，右で減少なら，f は b でだけ最大値をとる（x ≠ b なら f(x) < f(b)）。
  左で減少，右で増加なら，b でだけ最小値をとる。Mathlib の `isMaxOn_Icc_of_mono_anti` などは
  非狭義の形で，最大値をとる点がただ1つであることは出ない。
- ただ1点 b で最大になるなら，最大値は f(b) で，最大を与える点の集合は {b}（最小も）。最大値 M がわかって
  いるとき，最大を与える点は f(x) = M となる点。
- 増加してから減少する関数の最小値は，両端の値の小さいほう。減少してから増加する関数の最大値は，
  両端の値の大きいほう。

定義域は任意の集合 D とし，b の左の部分を `D ∩ Iic b`，右の部分を `D ∩ Ici b` で表す
（x > 0 で考える，両端が開いているなど，定義域が閉区間でない場合も含める）。閉区間の形も置く。
-/

@[expose] public section

namespace NyushiMath

open Set

/-- 導関数の符号と増減：凸集合（区間）D で連続な関数 f の導関数が，D の内部の有限個の点を除いて
正なら，f は D で狭義単調増加（増減表で f' = 0 となる孤立点を含めて「増加」と読む）。
区間 [x, y] が除く点を含まなければ Mathlib の `strictMonoOn_of_deriv_pos` を使い，含めば
その点で区間を分けて，区間内の除く点の個数についての帰納法で示す。 -/
theorem strictMonoOn_of_deriv_pos_of_finite {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) {s : Set ℝ} (hs : s.Finite)
    (hf' : ∀ x ∈ interior D \ s, 0 < deriv f x) : StrictMonoOn f D := by
  suffices key : ∀ n : ℕ, ∀ x ∈ D, ∀ y ∈ D, x < y → (s ∩ Ioo x y).ncard ≤ n → f x < f y from
    fun x hx y hy hxy ↦ key _ x hx y hy hxy le_rfl
  intro n
  induction n with
  | zero =>
    intro x hx y hy hxy hn
    have hsub : Icc x y ⊆ D := hD.ordConnected.out hx hy
    have hempty : s ∩ Ioo x y = ∅ :=
      (ncard_eq_zero (hs.subset inter_subset_left)).1 (Nat.le_zero.1 hn)
    refine strictMonoOn_of_deriv_pos (convex_Icc x y) (hf.mono hsub) (fun z hz ↦ ?_)
      ⟨le_rfl, hxy.le⟩ ⟨hxy.le, le_rfl⟩ hxy
    refine hf' z ⟨interior_mono hsub hz, fun hzs ↦ ?_⟩
    rw [interior_Icc] at hz
    exact (eq_empty_iff_forall_notMem.1 hempty) z ⟨hzs, hz⟩
  | succ n ih =>
    intro x hx y hy hxy hn
    rcases (s ∩ Ioo x y).eq_empty_or_nonempty with he | ⟨z, hzs, hz⟩
    · exact ih x hx y hy hxy (by rw [he, ncard_empty]; exact Nat.zero_le n)
    have hzD : z ∈ D := hD.ordConnected.out hx hy (Ioo_subset_Icc_self hz)
    have hfin : (s ∩ Ioo x y).Finite := hs.subset inter_subset_left
    -- 区間 (x, z)・(z, y) の除く点は，(x, y) の除く点から z を除いたものに含まれる
    have hlt {u v : ℝ} (hu : x ≤ u) (hv : v ≤ y) (hz' : z ∉ Ioo u v) :
        (s ∩ Ioo u v).ncard ≤ n := by
      have hss : s ∩ Ioo u v ⊂ s ∩ Ioo x y :=
        ssubset_of_subset_not_subset
          (fun w hw ↦ ⟨hw.1, hu.trans_lt hw.2.1, hw.2.2.trans_le hv⟩)
          fun h ↦ hz' (h ⟨hzs, hz⟩).2
      have := ncard_lt_ncard hss hfin
      omega
    exact (ih x hx z hzD hz.1 (hlt le_rfl hz.2.le fun h ↦ h.2.false)).trans
      (ih z hzD y hy hz.2 (hlt hz.1.le le_rfl fun h ↦ h.1.false))

/-- 導関数の符号と増減：凸集合（区間）D で連続な関数 f の導関数が，D の内部の有限個の点を除いて
負なら，f は D で狭義単調減少。`strictMonoOn_of_deriv_pos_of_finite` を -f に使う。 -/
theorem strictAntiOn_of_deriv_neg_of_finite {D : Set ℝ} (hD : Convex ℝ D) {f : ℝ → ℝ}
    (hf : ContinuousOn f D) {s : Set ℝ} (hs : s.Finite)
    (hf' : ∀ x ∈ interior D \ s, deriv f x < 0) : StrictAntiOn f D := by
  have h := strictMonoOn_of_deriv_pos_of_finite hD hf.neg hs fun x hx ↦ by
    rw [deriv.neg]
    exact neg_pos.2 (hf' x hx)
  exact fun x hx y hy hxy ↦ neg_lt_neg_iff.1 (h hx hy hxy)

/-- 増減表から最大値を読む：定義域 D の点 b の左で f が狭義単調増加，右で狭義単調減少なら，
D の b 以外の点 x で f(x) < f(b)（f は b でだけ最大値をとる）。 -/
theorem lt_of_strictMonoOn_of_strictAntiOn {f : ℝ → ℝ} {D : Set ℝ} {b x : ℝ}
    (h₁ : StrictMonoOn f (D ∩ Iic b)) (h₂ : StrictAntiOn f (D ∩ Ici b)) (hb : b ∈ D)
    (hx : x ∈ D) (hxb : x ≠ b) : f x < f b := by
  rcases hxb.lt_or_gt with h | h
  · exact h₁ ⟨hx, h.le⟩ ⟨hb, le_rfl⟩ h
  · exact h₂ ⟨hb, le_rfl⟩ ⟨hx, h.le⟩ h

/-- 増減表から最小値を読む：定義域 D の点 b の左で f が狭義単調減少，右で狭義単調増加なら，
D の b 以外の点 x で f(b) < f(x)（f は b でだけ最小値をとる）。
`lt_of_strictMonoOn_of_strictAntiOn` を -f に使う。 -/
theorem lt_of_strictAntiOn_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ} {b x : ℝ}
    (h₁ : StrictAntiOn f (D ∩ Iic b)) (h₂ : StrictMonoOn f (D ∩ Ici b)) (hb : b ∈ D)
    (hx : x ∈ D) (hxb : x ≠ b) : f b < f x :=
  neg_lt_neg_iff.1 (lt_of_strictMonoOn_of_strictAntiOn (f := fun x ↦ -f x) h₁.neg h₂.neg hb hx hxb)

/-- 増減表から最大値を読む（閉区間）：区間 [a, b] で f が狭義単調増加，[b, c] で狭義単調減少なら，
a ≤ x ≤ c，x ≠ b のとき f(x) < f(b)。`lt_of_strictMonoOn_of_strictAntiOn` で D = [a, c] の場合。 -/
theorem lt_of_strictMonoOn_Icc_of_strictAntiOn_Icc {f : ℝ → ℝ} {a b c x : ℝ}
    (h₁ : StrictMonoOn f (Icc a b)) (h₂ : StrictAntiOn f (Icc b c)) (hb : b ∈ Icc a c)
    (hx : x ∈ Icc a c) (hxb : x ≠ b) : f x < f b :=
  lt_of_strictMonoOn_of_strictAntiOn (D := Icc a c) (h₁.mono fun _ hy ↦ ⟨hy.1.1, hy.2⟩)
    (h₂.mono fun _ hy ↦ ⟨hy.2, hy.1.2⟩) hb hx hxb

/-- 増減表から最小値を読む（閉区間）：区間 [a, b] で f が狭義単調減少，[b, c] で狭義単調増加なら，
a ≤ x ≤ c，x ≠ b のとき f(b) < f(x)。`lt_of_strictAntiOn_of_strictMonoOn` で D = [a, c] の場合。 -/
theorem lt_of_strictAntiOn_Icc_of_strictMonoOn_Icc {f : ℝ → ℝ} {a b c x : ℝ}
    (h₁ : StrictAntiOn f (Icc a b)) (h₂ : StrictMonoOn f (Icc b c)) (hb : b ∈ Icc a c)
    (hx : x ∈ Icc a c) (hxb : x ≠ b) : f b < f x :=
  lt_of_strictAntiOn_of_strictMonoOn (D := Icc a c) (h₁.mono fun _ hy ↦ ⟨hy.1.1, hy.2⟩)
    (h₂.mono fun _ hy ↦ ⟨hy.2, hy.1.2⟩) hb hx hxb

/-- 増減表から最大値をとる点を読む：定義域 D の点 b の左で f が狭義単調増加，右で狭義単調減少なら，
D で f(x) = f(b) となる x は b だけ。`lt_of_strictMonoOn_of_strictAntiOn` から。 -/
theorem sep_eq_singleton_of_strictMonoOn_of_strictAntiOn {f : ℝ → ℝ} {D : Set ℝ} {b : ℝ}
    (h₁ : StrictMonoOn f (D ∩ Iic b)) (h₂ : StrictAntiOn f (D ∩ Ici b)) (hb : b ∈ D) :
    {x ∈ D | f x = f b} = {b} := by
  ext x
  refine ⟨fun ⟨hx, hfx⟩ ↦ by_contra fun hxb ↦ ?_, ?_⟩
  · exact (lt_of_strictMonoOn_of_strictAntiOn h₁ h₂ hb hx hxb).ne hfx
  · rintro rfl
    exact ⟨hb, rfl⟩

/-- 増減表から最小値をとる点を読む：定義域 D の点 b の左で f が狭義単調減少，右で狭義単調増加なら，
D で f(x) = f(b) となる x は b だけ。`lt_of_strictAntiOn_of_strictMonoOn` から。 -/
theorem sep_eq_singleton_of_strictAntiOn_of_strictMonoOn {f : ℝ → ℝ} {D : Set ℝ} {b : ℝ}
    (h₁ : StrictAntiOn f (D ∩ Iic b)) (h₂ : StrictMonoOn f (D ∩ Ici b)) (hb : b ∈ D) :
    {x ∈ D | f x = f b} = {b} := by
  ext x
  refine ⟨fun ⟨hx, hfx⟩ ↦ by_contra fun hxb ↦ ?_, ?_⟩
  · exact (lt_of_strictAntiOn_of_strictMonoOn h₁ h₂ hb hx hxb).ne' hfx
  · rintro rfl
    exact ⟨hb, rfl⟩

/-- 増加してから減少する関数の最小値は両端の値の小さいほう：区間 [a, b] で f が増加，[b, c] で
減少するなら，a ≤ x ≤ c で min(f(a), f(c)) ≤ f(x)。 -/
theorem min_le_of_monotoneOn_of_antitoneOn {f : ℝ → ℝ} {a b c x : ℝ}
    (h₁ : MonotoneOn f (Icc a b)) (h₂ : AntitoneOn f (Icc b c)) (hx : x ∈ Icc a c) :
    min (f a) (f c) ≤ f x := by
  rcases le_total x b with h | h
  · exact (min_le_left _ _).trans (h₁ ⟨le_rfl, hx.1.trans h⟩ ⟨hx.1, h⟩ hx.1)
  · exact (min_le_right _ _).trans (h₂ ⟨h, hx.2⟩ ⟨h.trans hx.2, le_rfl⟩ hx.2)

/-- 増加してから減少する関数の最小値は両端の値の小さいほう（両端以外では真に大きい）：区間 [a, b] で
f が狭義単調増加，[b, c] で狭義単調減少なら，a < x < c で min(f(a), f(c)) < f(x)。 -/
theorem min_lt_of_strictMonoOn_of_strictAntiOn {f : ℝ → ℝ} {a b c x : ℝ}
    (h₁ : StrictMonoOn f (Icc a b)) (h₂ : StrictAntiOn f (Icc b c)) (hx : x ∈ Ioo a c) :
    min (f a) (f c) < f x := by
  rcases le_total x b with h | h
  · exact (min_le_left _ _).trans_lt (h₁ ⟨le_rfl, hx.1.le.trans h⟩ ⟨hx.1.le, h⟩ hx.1)
  · exact (min_le_right _ _).trans_lt (h₂ ⟨h, hx.2.le⟩ ⟨h.trans hx.2.le, le_rfl⟩ hx.2)

/-- 減少してから増加する関数の最大値は両端の値の大きいほう：区間 [a, b] で f が減少，[b, c] で
増加するなら，a ≤ x ≤ c で f(x) ≤ max(f(a), f(c))。`min_le_of_monotoneOn_of_antitoneOn` を
-f に使う。 -/
theorem le_max_of_antitoneOn_of_monotoneOn {f : ℝ → ℝ} {a b c x : ℝ}
    (h₁ : AntitoneOn f (Icc a b)) (h₂ : MonotoneOn f (Icc b c)) (hx : x ∈ Icc a c) :
    f x ≤ max (f a) (f c) := by
  have := min_le_of_monotoneOn_of_antitoneOn (f := fun x ↦ -f x) h₁.neg h₂.neg hx
  rw [min_neg_neg] at this
  exact neg_le_neg_iff.1 this

/-- 増加してから減少する関数の最小値は両端の値の小さいほう：区間 [a, b] で f が増加，[b, c] で
減少するなら，a ≤ x ≤ c における f の最小値は min(f(a), f(c))。
`min_le_of_monotoneOn_of_antitoneOn` から。 -/
theorem isLeast_image_Icc_of_monotoneOn_of_antitoneOn {f : ℝ → ℝ} {a b c : ℝ}
    (h₁ : MonotoneOn f (Icc a b)) (h₂ : AntitoneOn f (Icc b c)) (hac : a ≤ c) :
    IsLeast (f '' Icc a c) (min (f a) (f c)) := by
  refine ⟨?_, fun _ ⟨x, hx, hfx⟩ ↦ hfx ▸ min_le_of_monotoneOn_of_antitoneOn h₁ h₂ hx⟩
  rcases min_choice (f a) (f c) with h | h
  · exact ⟨a, ⟨le_rfl, hac⟩, h.symm⟩
  · exact ⟨c, ⟨hac, le_rfl⟩, h.symm⟩

/-! ### 最大・最小を与える点の集合 -/

/-- 最大を与える点の集合：D における f の最大値が M のとき，最大を与える点は f(x) = M となる D の点。 -/
theorem sep_isGreatest_eq {α β : Type*} [PartialOrder β] {f : α → β} {D : Set α} {M : β}
    (h : IsGreatest (f '' D) M) : {x | x ∈ D ∧ IsGreatest (f '' D) (f x)} = {x | x ∈ D ∧ f x = M} :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun hx ↦ hx.unique h, fun hx ↦ hx ▸ h⟩

/-- 最小を与える点の集合：D における f の最小値が m のとき，最小を与える点は f(x) = m となる D の点。 -/
theorem sep_isLeast_eq {α β : Type*} [PartialOrder β] {f : α → β} {D : Set α} {m : β}
    (h : IsLeast (f '' D) m) : {x | x ∈ D ∧ IsLeast (f '' D) (f x)} = {x | x ∈ D ∧ f x = m} :=
  Set.ext fun _ ↦ and_congr_right fun _ ↦ ⟨fun hx ↦ hx.unique h, fun hx ↦ hx ▸ h⟩

/-- ただ1点で最大になる場合（等号成立条件の形）：D で f(x) ≤ M で，等号が成り立つのが D の点 b のときに
限るなら，D における f の最大値は M で，最大を与える点は b だけ。`sep_isGreatest_eq` で f(x) = M となる
点が b だけの場合。 -/
theorem isGreatest_and_sep_eq_singleton_of_le {α β : Type*} [PartialOrder β] {f : α → β}
    {D : Set α} {b : α} {M : β} (hb : b ∈ D) (hfb : f b = M) (h : ∀ x ∈ D, f x ≤ M)
    (heq : ∀ x ∈ D, f x = M → x = b) :
    IsGreatest (f '' D) M ∧ {x | x ∈ D ∧ IsGreatest (f '' D) (f x)} = {b} := by
  have hM : IsGreatest (f '' D) M := ⟨⟨b, hb, hfb⟩, forall_mem_image.2 h⟩
  refine ⟨hM, (sep_isGreatest_eq hM).trans ?_⟩
  exact eq_singleton_iff_unique_mem.2 ⟨⟨hb, hfb⟩, fun x hx ↦ heq x hx.1 hx.2⟩

/-- ただ1点で最小になる場合（等号成立条件の形）：D で m ≤ f(x) で，等号が成り立つのが D の点 b のときに
限るなら，D における f の最小値は m で，最小を与える点は b だけ。
`isGreatest_and_sep_eq_singleton_of_le` で大小を逆にしたもの。 -/
theorem isLeast_and_sep_eq_singleton_of_le {α β : Type*} [PartialOrder β] {f : α → β}
    {D : Set α} {b : α} {m : β} (hb : b ∈ D) (hfb : f b = m) (h : ∀ x ∈ D, m ≤ f x)
    (heq : ∀ x ∈ D, f x = m → x = b) :
    IsLeast (f '' D) m ∧ {x | x ∈ D ∧ IsLeast (f '' D) (f x)} = {b} :=
  isGreatest_and_sep_eq_singleton_of_le (β := βᵒᵈ) hb hfb h heq

/-- ただ1点で最大になる場合：D の b 以外の点 x で f(x) < f(b) なら，D における f の最大値は f(b) で，
最大を与える点は b だけ。`isGreatest_and_sep_eq_singleton_of_le` で M = f(b) の場合。 -/
theorem isGreatest_and_sep_eq_singleton {α β : Type*} [PartialOrder β] {f : α → β} {D : Set α}
    {b : α} (hb : b ∈ D) (h : ∀ x ∈ D, x ≠ b → f x < f b) :
    IsGreatest (f '' D) (f b) ∧ {x | x ∈ D ∧ IsGreatest (f '' D) (f x)} = {b} := by
  refine isGreatest_and_sep_eq_singleton_of_le hb rfl (fun x hx ↦ ?_) fun x hx hfx ↦
    by_contra fun hxb ↦ (h x hx hxb).ne hfx
  rcases eq_or_ne x b with rfl | hxb
  · exact le_rfl
  · exact (h x hx hxb).le

/-- ただ1点で最小になる場合：D の b 以外の点 x で f(b) < f(x) なら，D における f の最小値は f(b) で，
最小を与える点は b だけ。`isGreatest_and_sep_eq_singleton` で大小を逆にしたもの。 -/
theorem isLeast_and_sep_eq_singleton {α β : Type*} [PartialOrder β] {f : α → β} {D : Set α}
    {b : α} (hb : b ∈ D) (h : ∀ x ∈ D, x ≠ b → f b < f x) :
    IsLeast (f '' D) (f b) ∧ {x | x ∈ D ∧ IsLeast (f '' D) (f x)} = {b} :=
  isGreatest_and_sep_eq_singleton (β := βᵒᵈ) hb h

end NyushiMath
