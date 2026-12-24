module

public import Mathlib
import NyushiMath.Lib.Area
import NyushiMath.Lib.RegionBetween

/-!
# 奈良県立医科大学 2026年度入試 後期 医学部 第4問

問題文：[README.md](https://github.com/Kumasan00/NyushiMath/blob/main/NyushiMath/NaraMed/Y2026/LateMedicine/Problem04/README.md)
-/

@[expose] public section

namespace NyushiMath.NaraMed.Y2026.LateMedicine.Problem04

open MeasureTheory Set

/-- f の条件：実数全体で定義された連続関数で，x₁ < x₂ ならば f(x₁) ≦ f(x₂)，
すべての実数 x に対して f(x) + f(10) = f(x + 10) + f(0)。 -/
structure IsF (f : ℝ → ℝ) : Prop where
  /-- f は実数全体で連続。 -/
  continuous : Continuous f
  /-- x₁ < x₂ ならば f(x₁) ≦ f(x₂)。 -/
  le_of_lt : ∀ x₁ x₂, x₁ < x₂ → f x₁ ≤ f x₂
  /-- すべての実数 x に対して f(x) + f(10) = f(x + 10) + f(0)。 -/
  add_eq : ∀ x, f x + f 10 = f (x + 10) + f 0

/-- (1) の条件：0 ≦ x < 10 の範囲で f(x) = log(x + 1)。 -/
def IsLogOn (f : ℝ → ℝ) : Prop := ∀ x ∈ Ico (0 : ℝ) 10, f x = Real.log (x + 1)

/-- (2) の対象：f(0) = a，f(10) = b のとき，f(10k + 5) がとり得る値全体。 -/
def values (a b : ℝ) (k : ℤ) : Set ℝ :=
  {y | ∃ f, IsF f ∧ f 0 = a ∧ f 10 = b ∧ f (10 * k + 5) = y}

/-- y = f(x) のグラフと2直線 x = 10k，y = a の和集合。 -/
def boundary (f : ℝ → ℝ) (a : ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  {p | p.2 = f p.1} ∪ {p | p.1 = 10 * k} ∪ {p | p.2 = a}

/-- y = f(x) のグラフと2直線 x = 10k，y = a で囲まれた図形：グラフ上にも2直線上にもない点のうち，
グラフと2直線を横切らずに行ける範囲（グラフと2直線の和集合の補集合の連結成分）が有界であるもの全体
の閉包（囲まれた図形は境界を含む）。 -/
def region (f : ℝ → ℝ) (a : ℝ) (k : ℤ) : Set (ℝ × ℝ) :=
  closure {p | p ∉ boundary f a k ∧
    Bornology.IsBounded (connectedComponentIn (boundary f a k)ᶜ p)}

/-- (3) の対象：f(0) = a，f(10) = b，f(5) = (a + 3b)/4 のとき，y = f(x) のグラフと
2直線 x = 10k，y = a で囲まれた図形の面積 A がとり得る値全体。 -/
def areas (a b : ℝ) (k : ℤ) : Set ℝ :=
  {A | ∃ f, IsF f ∧ f 0 = a ∧ f 10 = b ∧ f 5 = (a + 3 * b) / 4 ∧
    (volume (region f a k)).toReal = A}

/-! ### f の性質 -/

/-- f は単調増加（広義）。 -/
theorem IsF.monotone {f : ℝ → ℝ} (hf : IsF f) : Monotone f := fun x₁ x₂ h ↦ by
  rcases h.eq_or_lt with rfl | h
  · exact le_rfl
  · exact hf.le_of_lt _ _ h

/-- f から傾き (f(10) - f(0))/10 の1次関数を引くと，周期 10 の周期関数になる。 -/
theorem IsF.periodic {f : ℝ → ℝ} (hf : IsF f) :
    Function.Periodic (fun x ↦ f x - (f 10 - f 0) / 10 * x) 10 := fun x ↦ by
  linarith [hf.add_eq x]

/-- f(x + 10k) = f(x) + k(f(10) - f(0))：グラフは 10 ごとに f(10) - f(0) だけ上がるくり返し。 -/
theorem IsF.add_int_mul {f : ℝ → ℝ} (hf : IsF f) (k : ℤ) (x : ℝ) :
    f (x + 10 * k) = f x + k * (f 10 - f 0) := by
  have h := hf.periodic.int_mul k x
  rw [mul_comm (k : ℝ) 10] at h
  linarith

/-- 0 ≦ x ≦ 10 で連続かつ単調増加（広義）な g は，条件を満たす f に延長できる：
10n ≦ x < 10(n + 1) で f(x) = g(x - 10n) + n(g(10) - g(0)) とすればよい。 -/
theorem exists_isF_eqOn {g : ℝ → ℝ} (hc : ContinuousOn g (Icc 0 10))
    (hm : MonotoneOn g (Icc 0 10)) : ∃ f, IsF f ∧ EqOn f g (Icc 0 10) := by
  have hmem (x : ℝ) : 10 * Int.fract x ∈ Icc (0 : ℝ) 10 :=
    ⟨by linarith [Int.fract_nonneg x], by linarith [Int.fract_lt_one x]⟩
  have h0 : (0 : ℝ) ∈ Icc (0 : ℝ) 10 := by norm_num
  have h10 : (10 : ℝ) ∈ Icc (0 : ℝ) 10 := by norm_num
  refine ⟨fun x ↦ g (10 * Int.fract (x / 10)) + ⌊x / 10⌋ * (g 10 - g 0), ⟨?_, ?_, ?_⟩, ?_⟩
  · -- 1次関数を引いた残り h は h(0) = h(1) なので，つなぎ目でも連続
    have hh : ContinuousOn (fun t ↦ g (10 * t) - t * (g 10 - g 0)) (Icc 0 1) := by
      refine ContinuousOn.sub (hc.comp (by fun_prop) fun t ht ↦ ?_) (by fun_prop)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    have h := (hh.comp_fract'' (by simp)).comp (continuous_id.div_const 10)
    refine (h.add ((continuous_id.div_const 10).mul_const (g 10 - g 0))).congr fun x ↦ ?_
    simp only [Pi.add_apply, Function.comp_apply, id]
    linear_combination (g 10 - g 0) * (Int.floor_add_fract (x / 10)).symm
  · intro x₁ x₂ hx
    have hle : x₁ / 10 ≤ x₂ / 10 := by linarith
    have hd : g 0 ≤ g 10 := hm h0 h10 (by norm_num)
    rcases (Int.floor_le_floor hle).eq_or_lt with h | h
    · have hfr : Int.fract (x₁ / 10) ≤ Int.fract (x₂ / 10) := by
        rw [Int.fract, Int.fract, h]
        linarith
      rw [h]
      linarith [hm (hmem _) (hmem _) (mul_le_mul_of_nonneg_left hfr (by norm_num : (0 : ℝ) ≤ 10))]
    · have h' : (⌊x₁ / 10⌋ : ℝ) + 1 ≤ ⌊x₂ / 10⌋ := by exact_mod_cast h
      have h₁ := hm (hmem (x₁ / 10)) h10 (hmem _).2
      have h₂ := hm h0 (hmem (x₂ / 10)) (hmem _).1
      linarith [mul_le_mul_of_nonneg_right h' (sub_nonneg.2 hd)]
  · intro x
    have h : (x + 10) / 10 = x / 10 + 1 := by ring
    simp only [h, Int.fract_add_one, Int.floor_add_one]
    norm_num
    ring
  · intro x hx
    rcases hx.2.eq_or_lt with rfl | h
    · norm_num
    · have h' : x / 10 ∈ Ico (0 : ℝ) 1 := ⟨by linarith [hx.1], by linarith⟩
      simp only [Int.fract_eq_self.2 h', Int.floor_eq_zero_iff.2 h', Int.cast_zero, zero_mul,
        add_zero]
      congr 1
      ring

/-- (1) の条件を満たす f が存在する。 -/
theorem exists_isF_isLogOn : ∃ f, IsF f ∧ IsLogOn f := by
  obtain ⟨f, hf, h⟩ := exists_isF_eqOn (g := fun x ↦ Real.log (x + 1))
    (ContinuousOn.log (by fun_prop) fun x hx ↦ by linarith [hx.1])
    fun x hx y _ hxy ↦ Real.log_le_log (by linarith [hx.1]) (by linarith)
  exact ⟨f, hf, fun x hx ↦ h (Ico_subset_Icc_self hx)⟩

/-- (1) の f では，連続性から f(10) = log 11。 -/
theorem f_ten_of_isLogOn {f : ℝ → ℝ} (hf : IsF f) (hlog : IsLogOn f) : f 10 = Real.log 11 := by
  have h₁ : Filter.Tendsto f (nhdsWithin 10 (Iio 10)) (nhds (f 10)) :=
    hf.continuous.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have h₂ : Filter.Tendsto (fun x : ℝ ↦ Real.log (x + 1)) (nhdsWithin 10 (Iio 10))
      (nhds (Real.log (10 + 1))) :=
    ((continuousAt_id.add continuousAt_const).log (by norm_num)).tendsto.mono_left
      nhdsWithin_le_nhds
  have h₃ : f =ᶠ[nhdsWithin 10 (Iio 10)] fun x ↦ Real.log (x + 1) := by
    filter_upwards [Ico_mem_nhdsLT (by norm_num : (0 : ℝ) < 10)] with x hx using hlog x hx
  rw [tendsto_nhds_unique h₁ (h₂.congr' h₃.symm)]
  norm_num

/-- (1) 10k ≦ x < 10k + 10 の範囲では f(x) = log(11ᵏ(x - 10k + 1))。 -/
theorem part1 {f : ℝ → ℝ} (hf : IsF f) (hlog : IsLogOn f) (k : ℤ) :
    ∀ x ∈ Ico (10 * k : ℝ) (10 * k + 10), f x = Real.log (11 ^ k * (x - 10 * k + 1)) := by
  intro x hx
  have h0 : f 0 = 0 := by simpa using hlog 0 (by norm_num)
  have hx' : x - 10 * k ∈ Ico (0 : ℝ) 10 := ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have h := hf.add_int_mul k (x - 10 * k)
  rw [sub_add_cancel, hlog _ hx', f_ten_of_isLogOn hf hlog, h0, sub_zero] at h
  rw [h, Real.log_mul (zpow_ne_zero _ (by norm_num)) (by linarith [hx'.1]), Real.log_zpow,
    add_comm]

/-- (2) の f の例：a ≦ c ≦ b のとき，3点 (0, a)，(5, c)，(10, b) を結ぶ折れ線を考えると，
f(0) = a，f(5) = c，f(10) = b となる f がある。 -/
theorem exists_isF_of_mem_Icc {a b c : ℝ} (hc : c ∈ Icc a b) :
    ∃ f, IsF f ∧ f 0 = a ∧ f 5 = c ∧ f 10 = b := by
  obtain ⟨f, hf, h⟩ := exists_isF_eqOn
    (g := fun x ↦ a + (c - a) * (min x 5 / 5) + (b - c) * (max (x - 5) 0 / 5)) (by fun_prop)
    fun x _ y _ hxy ↦ by
      have h₁ : min x 5 / 5 ≤ min y 5 / 5 := by gcongr
      have h₂ : max (x - 5) 0 / 5 ≤ max (y - 5) 0 / 5 := by gcongr
      linarith [mul_le_mul_of_nonneg_left h₁ (sub_nonneg.2 hc.1),
        mul_le_mul_of_nonneg_left h₂ (sub_nonneg.2 hc.2)]
  refine ⟨f, hf, ?_, ?_, ?_⟩
  · rw [h (by norm_num)]
    norm_num
  · rw [h (by norm_num)]
    norm_num
  · rw [h (by norm_num)]
    norm_num

/-- (2) f(10k + 5) がとり得る値の範囲は a + k(b - a) ≦ f(10k + 5) ≦ b + k(b - a)。 -/
theorem part2 (a b : ℝ) (k : ℤ) :
    values a b k = Icc (a + k * (b - a)) (b + k * (b - a)) := by
  ext y
  constructor
  · rintro ⟨f, hf, rfl, rfl, rfl⟩
    rw [add_comm (10 * (k : ℝ)) 5, hf.add_int_mul]
    exact ⟨by linarith [hf.le_of_lt 0 5 (by norm_num)],
      by linarith [hf.le_of_lt 5 10 (by norm_num)]⟩
  · intro hy
    obtain ⟨f, hf, h0, h5, h10⟩ := exists_isF_of_mem_Icc (a := a) (b := b)
      (c := y - k * (b - a)) ⟨by linarith [hy.1], by linarith [hy.2]⟩
    refine ⟨f, hf, h0, h10, ?_⟩
    rw [add_comm (10 * (k : ℝ)) 5, hf.add_int_mul, h0, h5, h10]
    ring

/-! ### (3) 囲まれた図形 -/

/-- 囲まれた図形にある点の位置：グラフと2直線を横切らずに行ける範囲が有界な点 (x, y) は，
x < 10k で a < y < f(x) を満たすか，x > 10k で f(x) < y < a を満たす。それ以外の点からは
上下左右のどれかの向きに限りなく遠くへ行ける。 -/
theorem mem_of_isBounded {f : ℝ → ℝ} (hf : IsF f) {a : ℝ} {k : ℤ} {p : ℝ × ℝ}
    (hp : p ∉ boundary f a k)
    (hb : Bornology.IsBounded (connectedComponentIn (boundary f a k)ᶜ p)) :
    (p.1 < 10 * k ∧ a < p.2 ∧ p.2 < f p.1) ∨ (10 * k < p.1 ∧ f p.1 < p.2 ∧ p.2 < a) := by
  simp only [boundary, mem_union, mem_ofPred_eq, not_or] at hp
  obtain ⟨⟨hpf, hpk⟩, hpa⟩ := hp
  rcases lt_or_gt_of_ne hpf with h₁ | h₁ <;> rcases lt_or_gt_of_ne hpa with h₂ | h₂
  · -- y < f(x)，y < a なら下へ
    refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_below ?_)
    rintro q ((h | h) | h) hq <;> simp only [mem_ofPred_eq] at h
    · rwa [h, hq]
    · exact absurd (hq.symm.trans h) hpk
    · rwa [h]
  · -- a < y < f(x)，x > 10k なら右へ
    rcases lt_or_gt_of_ne hpk with h₃ | h₃
    · exact Or.inl ⟨h₃, h₂, h₁⟩
    refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_right ?_)
    rintro q ((h | h) | h) hq <;> simp only [mem_ofPred_eq] at h
    · by_contra! hle
      linarith [hf.monotone hle]
    · rwa [h]
    · exact absurd (hq.symm.trans h) hpa
  · -- f(x) < y < a，x < 10k なら左へ
    rcases lt_or_gt_of_ne hpk with h₃ | h₃
    · refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_left ?_)
      rintro q ((h | h) | h) hq <;> simp only [mem_ofPred_eq] at h
      · by_contra! hle
        linarith [hf.monotone hle]
      · rwa [h]
      · exact absurd (hq.symm.trans h) hpa
    · exact Or.inr ⟨h₃, h₁, h₂⟩
  · -- y > f(x)，y > a なら上へ
    refine absurd hb (NyushiMath.not_isBounded_connectedComponentIn_of_above ?_)
    rintro q ((h | h) | h) hq <;> simp only [mem_ofPred_eq] at h
    · rwa [h, hq]
    · exact absurd (hq.symm.trans h) hpk
    · rwa [h]

/-- グラフと2直線の面積は 0。 -/
theorem volume_boundary {f : ℝ → ℝ} (hf : IsF f) (a : ℝ) (k : ℤ) :
    volume (boundary f a k) = 0 := by
  refine measure_union_null (measure_union_null (volume_graph hf.continuous.measurable) ?_)
    (volume_graph measurable_const)
  simpa using volume_line (a := 1) (b := 0) (Or.inl one_ne_zero) (10 * k)

/-- 囲まれた部分の面積：u，v は連続で s ≦ x ≦ t で u ≦ v とし，S で囲まれた部分が s < x < t，
u(x) < y < v(x) の部分に含まれ，この部分は S と交わらず，その境界は S 上にあり，S の面積は 0 と
する。このとき，囲まれた部分（境界を含む）の面積は ∫ (v(x) - u(x)) dx（s から t まで）。
u(x) = v(x) となる区間があってもよい。 -/
theorem area_closure_enclosed {S : Set (ℝ × ℝ)} {u v : ℝ → ℝ} {s t : ℝ} (hst : s ≤ t)
    (hu : Continuous u) (hv : Continuous v) (huv : ∀ x ∈ Icc s t, u x ≤ v x)
    (hRS : regionBetween u v (Ioo s t) ⊆ Sᶜ)
    (hKS : ∀ q : ℝ × ℝ, q.1 ∈ Icc s t → q.2 ∈ Icc (u q.1) (v q.1) → q ∈ Sᶜ →
      q ∈ regionBetween u v (Ioo s t))
    (hin : ∀ p, p ∉ S → Bornology.IsBounded (connectedComponentIn Sᶜ p) →
      p ∈ regionBetween u v (Ioo s t))
    (hS : volume S = 0) :
    (volume (closure {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)})).toReal =
      ∫ x in s..t, (v x - u x) := by
  have hcl := NyushiMath.isClosed_between hu.continuousOn (hv.continuousOn (s := Icc s t))
  have hsub : regionBetween u v (Ioo s t) ⊆
      {p : ℝ × ℝ | p.1 ∈ Icc s t ∧ p.2 ∈ Icc (u p.1) (v p.1)} :=
    fun q hq ↦ ⟨Ioo_subset_Icc_self hq.1, Ioo_subset_Icc_self hq.2⟩
  -- 囲まれた部分は s < x < t，u(x) < y < v(x) の部分に一致する
  have heq : {p | p ∉ S ∧ Bornology.IsBounded (connectedComponentIn Sᶜ p)} =
      regionBetween u v (Ioo s t) := by
    refine Subset.antisymm (fun p hp ↦ hin p hp.1 hp.2) fun p hp ↦ ⟨hRS hp, ?_⟩
    exact (NyushiMath.isBounded_regionBetween hu.continuousOn hv.continuousOn).subset
      (NyushiMath.connectedComponentIn_subset_of_isOpen
        (NyushiMath.isOpen_regionBetween hu.continuousOn hv.continuousOn) hcl hsub
        (fun q hq ↦ hKS q hq.2.1 hq.2.2 hq.1) hp)
  rw [heq, ← NyushiMath.area_between hst hu.continuousOn.integrableOn_Icc
    hv.continuousOn.integrableOn_Icc huv]
  -- 境界を加えても面積は変わらない
  congr 1
  refine le_antisymm (measure_mono (closure_minimal hsub hcl)) ?_
  calc volume {p : ℝ × ℝ | p.1 ∈ Icc s t ∧ p.2 ∈ Icc (u p.1) (v p.1)}
      ≤ volume (regionBetween u v (Ioo s t) ∪ S) := measure_mono fun q hq ↦ by
        by_cases h : q ∈ S
        · exact Or.inr h
        · exact Or.inl (hKS q hq.1 hq.2 h)
    _ ≤ volume (regionBetween u v (Ioo s t)) + volume S := measure_union_le _ _
    _ ≤ volume (closure (regionBetween u v (Ioo s t))) := by
        rw [hS, add_zero]
        exact measure_mono subset_closure

/-- k > 0 のとき，囲まれた図形は 0 ≦ x ≦ 10k で直線 y = a とグラフの間の部分で，面積は
∫ (f(x) - a) dx（0 から 10k まで）。 -/
theorem area_region_of_pos {f : ℝ → ℝ} (hf : IsF f) {k : ℤ} (hk : 0 < k) :
    (volume (region f (f 0) k)).toReal = ∫ x in (0 : ℝ)..10 * k, (f x - f 0) := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  refine area_closure_enclosed (by positivity) continuous_const hf.continuous
    (fun x hx ↦ hf.monotone hx.1) ?_ ?_ (fun p hp hb ↦ ?_) (volume_boundary hf _ k)
  · rintro q ⟨hx, hy⟩ ((h | h) | h) <;> simp only [mem_ofPred_eq] at h
    · exact hy.2.ne h
    · exact hx.2.ne h
    · exact hy.1.ne' h
  · intro q hx hy hq
    simp only [boundary, mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hq
    refine ⟨⟨hx.1.lt_of_ne fun h ↦ ?_, hx.2.lt_of_ne hq.1.2⟩, hy.1.lt_of_ne' hq.2,
      hy.2.lt_of_ne hq.1.1⟩
    rw [← h] at hy
    exact hq.2 (le_antisymm hy.2 hy.1)
  · rcases mem_of_isBounded hf hp hb with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · exact ⟨⟨hf.monotone.reflect_lt (h₂.trans h₃), h₁⟩, h₂, h₃⟩
    · linarith [hf.monotone.reflect_lt (h₂.trans h₃)]

/-- k < 0 のとき，囲まれた図形は 10k ≦ x ≦ 0 でグラフと直線 y = a の間の部分で，面積は
∫ (a - f(x)) dx（10k から 0 まで）。 -/
theorem area_region_of_neg {f : ℝ → ℝ} (hf : IsF f) {k : ℤ} (hk : k < 0) :
    (volume (region f (f 0) k)).toReal = ∫ x in (10 * k : ℝ)..0, (f 0 - f x) := by
  have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
  refine area_closure_enclosed (by linarith) hf.continuous continuous_const
    (fun x hx ↦ hf.monotone hx.2) ?_ ?_ (fun p hp hb ↦ ?_) (volume_boundary hf _ k)
  · rintro q ⟨hx, hy⟩ ((h | h) | h) <;> simp only [mem_ofPred_eq] at h
    · exact hy.1.ne' h
    · exact hx.1.ne' h
    · exact hy.2.ne h
  · intro q hx hy hq
    simp only [boundary, mem_compl_iff, mem_union, mem_ofPred_eq, not_or] at hq
    refine ⟨⟨hx.1.lt_of_ne' hq.1.2, hx.2.lt_of_ne fun h ↦ ?_⟩, hy.1.lt_of_ne' hq.1.1,
      hy.2.lt_of_ne hq.2⟩
    rw [h] at hy
    exact hq.2 (le_antisymm hy.2 hy.1)
  · rcases mem_of_isBounded hf hp hb with ⟨h₁, h₂, h₃⟩ | ⟨h₁, h₂, h₃⟩
    · linarith [hf.monotone.reflect_lt (h₂.trans h₃)]
    · exact ⟨⟨h₁, hf.monotone.reflect_lt (h₂.trans h₃)⟩, h₂, h₃⟩

/-- 0 から 10k までの積分は，1周期分の積分 I = ∫ (f(x) - f(0)) dx（0 から 10 まで）で
kI + 5k(k - 1)(f(10) - f(0)) と表せる。 -/
theorem integral_eq {f : ℝ → ℝ} (hf : IsF f) (k : ℤ) :
    ∫ x in (0 : ℝ)..10 * k, (f x - f 0) =
      k * (∫ x in (0 : ℝ)..10, (f x - f 0)) + 5 * k * (k - 1) * (f 10 - f 0) := by
  -- g(x) = f(x) - (f(10) - f(0))x/10 は周期 10 なので，0 から 10k までの積分は1周期分の k 倍
  have hg : Continuous fun x ↦ f x - (f 10 - f 0) / 10 * x := by
    have := hf.continuous
    fun_prop
  have hper := hf.periodic.intervalIntegral_add_zsmul_eq k 0 fun _ _ ↦ hg.intervalIntegrable _ _
  have hsplit (t : ℝ) : ∫ x in (0 : ℝ)..t, (f x - f 0) =
      (∫ x in (0 : ℝ)..t, (f x - (f 10 - f 0) / 10 * x)) + (f 10 - f 0) / 10 * (t ^ 2 / 2)
        - t * f 0 := by
    have h₁ := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := t)
      (hf.continuous.intervalIntegrable _ _)
      ((continuous_const.mul continuous_id).intervalIntegrable (μ := volume)
        (u := fun x ↦ (f 10 - f 0) / 10 * x) 0 t)
    have h₂ := intervalIntegral.integral_sub (μ := volume) (a := 0) (b := t)
      (hf.continuous.intervalIntegrable _ _) (intervalIntegrable_const (c := f 0))
    rw [intervalIntegral.integral_const_mul, integral_id] at h₁
    rw [intervalIntegral.integral_const, smul_eq_mul] at h₂
    rw [h₁, h₂]
    ring
  simp only [zero_add, zsmul_eq_mul] at hper
  rw [mul_comm (k : ℝ) 10] at hper
  rw [hsplit, hsplit, hper]
  ring

/-- k の符号によらず，囲まれた図形の面積は A = kI + 5k(k - 1)(f(10) - f(0))。 -/
theorem area_region {f : ℝ → ℝ} (hf : IsF f) {k : ℤ} (hk : k ≠ 0) :
    (volume (region f (f 0) k)).toReal =
      k * (∫ x in (0 : ℝ)..10, (f x - f 0)) + 5 * k * (k - 1) * (f 10 - f 0) := by
  rw [← integral_eq hf]
  rcases lt_or_gt_of_ne hk with hk | hk
  · rw [area_region_of_neg hf hk, intervalIntegral.integral_symm, ← intervalIntegral.integral_neg]
    simp only [neg_sub]
  · exact area_region_of_pos hf hk

/-- 1周期分の積分 I の範囲：f(5) = (a + 3b)/4，a < b のとき (15/4)(b - a) < I < (35/4)(b - a)。
単調性から 0 ≦ x ≦ 5 で a ≦ f(x) ≦ f(5)，5 ≦ x ≦ 10 で f(5) ≦ f(x) ≦ b であり，
f は 0 ≦ x ≦ 5 で連続で定数でないので等号は成り立たない。 -/
theorem integral_mem_Ioo {f : ℝ → ℝ} (hf : IsF f) (hab : f 0 < f 10)
    (h5 : f 5 = (f 0 + 3 * f 10) / 4) :
    ∫ x in (0 : ℝ)..10, (f x - f 0) ∈
      Ioo (15 / 4 * (f 10 - f 0)) (35 / 4 * (f 10 - f 0)) := by
  have hc : Continuous fun x ↦ f x - f 0 := hf.continuous.sub continuous_const
  have hadd := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
    (hc.intervalIntegrable 0 5) (hc.intervalIntegrable 5 10)
  have h₁ : ∫ _ in (0 : ℝ)..5, (0 : ℝ) < ∫ x in (0 : ℝ)..5, (f x - f 0) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      continuousOn_const hc.continuousOn (fun x hx ↦ sub_nonneg.2 (hf.monotone hx.1.le))
      ⟨5, by norm_num, by linarith⟩
  have h₂ : ∫ x in (0 : ℝ)..5, (f x - f 0) < ∫ _ in (0 : ℝ)..5, 3 / 4 * (f 10 - f 0) :=
    intervalIntegral.integral_lt_integral_of_continuousOn_of_le_of_exists_lt (by norm_num)
      hc.continuousOn continuousOn_const (fun x hx ↦ by linarith [hf.monotone hx.2])
      ⟨0, by norm_num, by linarith⟩
  have h₃ : ∫ _ in (5 : ℝ)..10, 3 / 4 * (f 10 - f 0) ≤ ∫ x in (5 : ℝ)..10, (f x - f 0) :=
    intervalIntegral.integral_mono_on (by norm_num) intervalIntegrable_const
      (hc.intervalIntegrable _ _) fun x hx ↦ by linarith [hf.monotone hx.1]
  have h₄ : ∫ x in (5 : ℝ)..10, (f x - f 0) ≤ ∫ _ in (5 : ℝ)..10, (f 10 - f 0) :=
    intervalIntegral.integral_mono_on (by norm_num) (hc.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx ↦ by linarith [hf.monotone hx.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul] at h₁ h₂ h₃ h₄
  constructor <;> linarith

/-- r > 0 のとき ∫ (x/5)ʳ dx（0 から 5 まで）= 5/(r + 1)。 -/
theorem integral_div_rpow {r : ℝ} (hr : 0 < r) :
    ∫ x in (0 : ℝ)..5, (x / 5) ^ r = 5 / (r + 1) := by
  rw [intervalIntegral.integral_comp_div (fun x ↦ x ^ r) (by norm_num), zero_div,
    div_self (by norm_num), integral_rpow (Or.inl (by linarith)), Real.one_rpow,
    Real.zero_rpow (by linarith), sub_zero, smul_eq_mul, mul_one_div]

/-- (3) の f の例：(15/4)(b - a) < I < (35/4)(b - a) を満たす I は，1周期分の積分の値になる。
0 ≦ x ≦ 5 で f(x) = a + (3/4)(b - a)(x/5)ʳ，5 ≦ x ≦ 10 で
f(x) = a + (3/4)(b - a) + (1/4)(b - a)((x - 5)/5)ʳ（r > 0）とすると，
I = (15/4 + 5/(r + 1))(b - a) で，5/(r + 1) は 0 と 5 の間のすべての値をとる。 -/
theorem exists_isF_integral_eq {a b I : ℝ} (hab : a < b)
    (hI : I ∈ Ioo (15 / 4 * (b - a)) (35 / 4 * (b - a))) :
    ∃ f, IsF f ∧ f 0 = a ∧ f 10 = b ∧ f 5 = (a + 3 * b) / 4 ∧
      ∫ x in (0 : ℝ)..10, (f x - a) = I := by
  have hd : 0 < b - a := sub_pos.2 hab
  -- I = (15/4 + s)(b - a) とおくと 0 < s < 5 で，r = 5/s - 1 とすればよい
  obtain ⟨s, rfl⟩ : ∃ s, I = (15 / 4 + s) * (b - a) :=
    ⟨I / (b - a) - 15 / 4, by field_simp; ring⟩
  have hs0 : 0 < s := by
    by_contra! h
    linarith [hI.1, mul_nonpos_of_nonpos_of_nonneg h hd.le]
  have hs5 : s < 5 := by
    by_contra! h
    linarith [hI.2, mul_le_mul_of_nonneg_right h hd.le]
  obtain ⟨r, hr, hrs⟩ : ∃ r : ℝ, 0 < r ∧ 5 / (r + 1) = s :=
    ⟨5 / s - 1, by rw [sub_pos, one_lt_div hs0]; exact hs5, by
      rw [sub_add_cancel, div_div_cancel₀ (by norm_num)]⟩
  set g : ℝ → ℝ := fun x ↦ a + 3 / 4 * (b - a) * (min x 5 / 5) ^ r +
    1 / 4 * (b - a) * (max (x - 5) 0 / 5) ^ r with hg
  have hgc : Continuous g := by
    have h₁ : Continuous fun x : ℝ ↦ (min x 5 / 5) ^ r :=
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hr.le
    have h₂ : Continuous fun x : ℝ ↦ (max (x - 5) 0 / 5) ^ r :=
      Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hr.le
    fun_prop
  -- 0 ≦ x ≦ 5，5 ≦ x ≦ 10 での g の式
  have hg₁ {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 5) : g x - a = 3 / 4 * (b - a) * (x / 5) ^ r := by
    simp only [hg, min_eq_left hx.2, max_eq_right (sub_nonpos.2 hx.2), zero_div,
      Real.zero_rpow hr.ne']
    ring
  have hg₂ {x : ℝ} (hx : x ∈ Icc (5 : ℝ) 10) :
      g x - a = 3 / 4 * (b - a) + 1 / 4 * (b - a) * ((x - 5) / 5) ^ r := by
    simp only [hg, min_eq_right hx.1, max_eq_left (sub_nonneg.2 hx.1),
      div_self (by norm_num : (5 : ℝ) ≠ 0), Real.one_rpow]
    ring
  obtain ⟨f, hf, hfg⟩ := exists_isF_eqOn hgc.continuousOn fun x hx y _ hxy ↦ by
    have hx0 : 0 ≤ min x 5 := le_min hx.1 (by norm_num)
    have h₁ : (min x 5 / 5) ^ r ≤ (min y 5 / 5) ^ r := by gcongr
    have h₂ : (max (x - 5) 0 / 5) ^ r ≤ (max (y - 5) 0 / 5) ^ r := by gcongr
    simp only [hg]
    gcongr
  refine ⟨f, hf, ?_, ?_, ?_, ?_⟩
  · have := hg₁ (x := 0) (by norm_num)
    rw [zero_div, Real.zero_rpow hr.ne'] at this
    rw [hfg (by norm_num)]
    linarith
  · have := hg₂ (x := 10) (by norm_num)
    rw [show ((10 : ℝ) - 5) / 5 = 1 by norm_num, Real.one_rpow] at this
    rw [hfg (by norm_num)]
    linarith
  · have := hg₁ (x := 5) (by norm_num)
    rw [div_self (by norm_num), Real.one_rpow] at this
    rw [hfg (by norm_num)]
    linarith
  · have hc : Continuous fun x ↦ f x - a := hf.continuous.sub continuous_const
    rw [← intervalIntegral.integral_add_adjacent_intervals (hc.intervalIntegrable 0 5)
      (hc.intervalIntegrable 5 10)]
    have h₁ : ∫ x in (0 : ℝ)..5, (f x - a) = 3 / 4 * (b - a) * s := by
      rw [← hrs, ← integral_div_rpow hr, ← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_congr fun x hx ↦ ?_
      rw [uIcc_of_le (by norm_num)] at hx
      rw [hfg ⟨hx.1, by linarith [hx.2]⟩, hg₁ hx]
    have h₂ : ∫ x in (5 : ℝ)..10, (f x - a) =
        5 * (3 / 4 * (b - a)) + 1 / 4 * (b - a) * s := by
      have h : ∫ x in (5 : ℝ)..10, (f x - a) =
          ∫ x in (5 : ℝ)..10, (3 / 4 * (b - a) + 1 / 4 * (b - a) * ((x - 5) / 5) ^ r) := by
        refine intervalIntegral.integral_congr fun x hx ↦ ?_
        rw [uIcc_of_le (by norm_num)] at hx
        rw [hfg ⟨by linarith [hx.1], hx.2⟩, hg₂ hx]
      -- x - 5 を x におきかえて 0 から 5 までの積分にする
      rw [h, intervalIntegral.integral_comp_sub_right
        (fun x ↦ 3 / 4 * (b - a) + 1 / 4 * (b - a) * (x / 5) ^ r) 5, sub_self,
        show (10 : ℝ) - 5 = 5 by norm_num, intervalIntegral.integral_add intervalIntegrable_const
          ((Continuous.rpow_const (by fun_prop) fun _ ↦ Or.inr hr.le).const_mul _
            |>.intervalIntegrable _ _),
        intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
        integral_div_rpow hr, hrs, smul_eq_mul, sub_zero]
    rw [h₁, h₂]
    ring

/-- a = b のとき，f は定数 a。 -/
theorem eq_of_zero_eq_ten {f : ℝ → ℝ} (hf : IsF f) (h : f 0 = f 10) (x : ℝ) : f x = f 0 := by
  -- x = 10n + t（0 ≦ t < 10）とすると f(x) = f(t) で，f(0) ≦ f(t) ≦ f(10)
  have h₁ := hf.add_int_mul ⌊x / 10⌋ (10 * Int.fract (x / 10))
  rw [← mul_add, add_comm (Int.fract _), Int.floor_add_fract, mul_div_cancel₀ _ (by norm_num),
    h, sub_self, mul_zero, add_zero] at h₁
  have h₂ : f 0 ≤ f (10 * Int.fract (x / 10)) :=
    hf.monotone (by linarith [Int.fract_nonneg (x / 10)])
  have h₃ : f (10 * Int.fract (x / 10)) ≤ f 10 :=
    hf.monotone (by linarith [Int.fract_lt_one (x / 10)])
  linarith

/-- f が定数 a のとき，グラフは直線 y = a に重なり，囲まれた図形はない。 -/
theorem region_eq_empty {f : ℝ → ℝ} (hf : IsF f) {a : ℝ} (h : ∀ x, f x = a) (k : ℤ) :
    region f a k = ∅ := by
  rw [region, closure_empty_iff, eq_empty_iff_forall_notMem]
  rintro p ⟨hp, hb⟩
  rcases mem_of_isBounded hf hp hb with h' | h' <;> linarith [h p.1, h'.2.1, h'.2.2]

/-- (3) A がとり得る値の範囲は，a = b のとき A = 0，a < b のとき
(5k² + (5/4)k - (5/2)|k|)(b - a) < A < (5k² + (5/4)k + (5/2)|k|)(b - a)。 -/
theorem part3 (a b : ℝ) {k : ℤ} (hk : k ≠ 0) :
    (a = b → areas a b k = {0}) ∧
      (a < b → areas a b k =
        Ioo ((5 * k ^ 2 + 5 / 4 * k - 5 / 2 * |(k : ℝ)|) * (b - a))
          ((5 * k ^ 2 + 5 / 4 * k + 5 / 2 * |(k : ℝ)|) * (b - a))) := by
  constructor
  · rintro rfl
    ext A
    constructor
    · rintro ⟨f, hf, h0, h10, -, rfl⟩
      have h (x : ℝ) : f x = a := (eq_of_zero_eq_ten hf (h0.trans h10.symm) x).trans h0
      simp [region_eq_empty hf h k]
    · rintro rfl
      have hf : IsF fun _ ↦ a := ⟨continuous_const, fun _ _ _ ↦ le_rfl, fun _ ↦ rfl⟩
      exact ⟨fun _ ↦ a, hf, rfl, rfl, by ring, by simp [region_eq_empty hf (fun _ ↦ rfl) k]⟩
  · intro hab
    have hd : 0 < b - a := sub_pos.2 hab
    ext A
    constructor
    · -- A = kI + 5k(k - 1)(b - a) は I の1次関数
      rintro ⟨f, hf, rfl, rfl, h5, rfl⟩
      rw [area_region hf hk]
      obtain ⟨h₁, h₂⟩ := integral_mem_Ioo hf hab h5
      rcases lt_or_gt_of_ne hk with hk | hk
      · have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
        rw [abs_of_neg hk']
        constructor <;> linarith [mul_lt_mul_of_neg_left h₁ hk', mul_lt_mul_of_neg_left h₂ hk']
      · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
        rw [abs_of_pos hk']
        constructor <;> linarith [mul_lt_mul_of_pos_left h₁ hk', mul_lt_mul_of_pos_left h₂ hk']
    · rintro ⟨h₁, h₂⟩
      have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast hk
      -- A = kI + 5k(k - 1)(b - a) を I について解く
      obtain ⟨I, rfl⟩ : ∃ I, A = k * I + 5 * k * (k - 1) * (b - a) :=
        ⟨(A - 5 * k * (k - 1) * (b - a)) / k, by rw [mul_div_cancel₀ _ hk0]; ring⟩
      have hI : I ∈ Ioo (15 / 4 * (b - a)) (35 / 4 * (b - a)) := by
        rcases lt_or_gt_of_ne hk with hk | hk
        · have hk' : (k : ℝ) < 0 := by exact_mod_cast hk
          rw [abs_of_neg hk'] at h₁ h₂
          exact ⟨(mul_lt_mul_left_of_neg hk').1 (by linarith),
            (mul_lt_mul_left_of_neg hk').1 (by linarith)⟩
        · have hk' : (0 : ℝ) < k := by exact_mod_cast hk
          rw [abs_of_pos hk'] at h₁ h₂
          exact ⟨(mul_lt_mul_iff_right₀ hk').1 (by linarith),
            (mul_lt_mul_iff_right₀ hk').1 (by linarith)⟩
      obtain ⟨f, hf, rfl, rfl, h5, hInt⟩ := exists_isF_integral_eq hab hI
      exact ⟨f, hf, rfl, rfl, h5, by rw [area_region hf hk, hInt]⟩

end NyushiMath.NaraMed.Y2026.LateMedicine.Problem04
