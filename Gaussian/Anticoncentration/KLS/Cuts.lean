import Gaussian.Anticoncentration.KLS.Defs
import Gaussian.Anticoncentration.KLS.LogConcaveMeasure
import Gaussian.Anticoncentration.KLS.Maximizer
import Gaussian.Anticoncentration.KLS.CutsAux
import Gaussian.Anticoncentration.KLS.CutsAux2

/-!
# Hyperplane cuts of an indecomposable measure

Part of the Kannan–Lovász–Simonovits localization argument. A measure `ν` is `Admissible K g c`
when it is a log-concave probability measure on `K` with `∫ g dν ≥ c`, and `Indecomposable` when
it is not a nontrivial convex combination of two distinct admissible measures. Cutting `ν` by a
closed halfspace `{ℓ ≥ s}` with `ν`-null boundary gives two normalized log-concave pieces, so
for indecomposable `ν` one of them has `∫ (g - c) < 0` (`Indecomposable.cut`). Consequently
(`Indecomposable.dirac_or_line`) `ν` is a Dirac mass, or it is carried by a line, has no atoms,
and has `∫ (g - c) dν = 0`.
-/

namespace Gaussian
section
namespace CarberyWright

open _root_.MeasureTheory Filter Topology

noncomputable section

/-- `ν` is indecomposable among measures that are `Admissible K g c`: whenever
`ν = t ν₁ + (1 - t) ν₂` with `0 < t < 1` and `ν₁`, `ν₂` admissible, `ν₁ = ν₂`. -/
def Indecomposable {n : ℕ} (K : Set (Fin n → ℝ)) (g : (Fin n → ℝ) → ℝ) (c : ℝ)
    (ν : Measure (Fin n → ℝ)) : Prop :=
  ∀ (ν₁ ν₂ : Measure (Fin n → ℝ)) (t : ℝ), 0 < t → t < 1 →
    Admissible K g c ν₁ → Admissible K g c ν₂ →
    ν = ENNReal.ofReal t • ν₁ + ENNReal.ofReal (1 - t) • ν₂ → ν₁ = ν₂

/-- No cut with null boundary and both sides of positive mass can leave both pieces with
`∫ (g - c) ≥ 0`. -/
theorem Indecomposable.cut {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ}
    {ν : Measure (Fin n → ℝ)} (hν : Admissible K g c ν) (hg : Continuous g)
    (hind : Indecomposable K g c ν) (hK : IsCompact K) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ) (s : ℝ)
    (hnull : ν {x | ℓ x = s} = 0) (hpos₁ : 0 < ν {x | s ≤ ℓ x}) (hpos₂ : 0 < ν {x | ℓ x ≤ s}) :
    ¬ (0 ≤ ∫ x in {x | s ≤ ℓ x}, (g x - c) ∂ν ∧ 0 ≤ ∫ x in {x | ℓ x ≤ s}, (g x - c) ∂ν) := by
  rintro ⟨h1, h2⟩
  have : IsProbabilityMeasure ν := hν.1
  have hc : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hH₁c : IsClosed {x | s ≤ ℓ x} := isClosed_le continuous_const hc
  have hH₂c : IsClosed {x | ℓ x ≤ s} := isClosed_le hc continuous_const
  have hH₁v : Convex ℝ {x : Fin n → ℝ | s ≤ ℓ x} := convex_halfSpace_ge ℓ.isLinear s
  have hH₂v : Convex ℝ {x : Fin n → ℝ | ℓ x ≤ s} := convex_halfSpace_le ℓ.isLinear s
  have hu : {x : Fin n → ℝ | s ≤ ℓ x} ∪ {x | ℓ x ≤ s} = Set.univ := by
    ext x; simp [le_total]
  have hint : {x : Fin n → ℝ | s ≤ ℓ x} ∩ {x | ℓ x ≤ s} = {x | ℓ x = s} := by
    ext x; simp only [Set.mem_inter_iff, Set.mem_ofPred_eq]
    exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩
  obtain ⟨ht0, ht1, hsplit⟩ :=
    split_eq (ν := ν) hH₂c.measurableSet hu (by rw [hint]; exact hnull) hpos₁ hpos₂
  have a1 := normRestrict_admissible hK hg hν hH₁c hH₁v hpos₁ h1
  have a2 := normRestrict_admissible hK hg hν hH₂c hH₂v hpos₂ h2
  have heq := hind _ _ _ ht0 ht1 a1 a2 hsplit
  have z1 : normRestrict ν {x | s ≤ ℓ x} {x | ℓ x < s} = 0 :=
    normRestrict_apply_eq_zero (isOpen_lt hc continuous_const).measurableSet (by
      have : {x : Fin n → ℝ | ℓ x < s} ∩ {x | s ≤ ℓ x} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun x hx => not_le.mpr (show ℓ x < s from hx.1) (show s ≤ ℓ x from hx.2))
      rw [this]; simp)
  have z3 : normRestrict ν {x | s ≤ ℓ x} {x | ℓ x = s} = 0 :=
    normRestrict_apply_eq_zero (isClosed_eq hc continuous_const).measurableSet
      (measure_mono_null Set.inter_subset_left hnull)
  have z2 : normRestrict ν {x | ℓ x ≤ s} {x | s < ℓ x} = 0 :=
    normRestrict_apply_eq_zero (isOpen_lt continuous_const hc).measurableSet (by
      have : {x : Fin n → ℝ | s < ℓ x} ∩ {x | ℓ x ≤ s} = ∅ :=
        Set.eq_empty_of_forall_notMem (fun x hx => not_le.mpr (show s < ℓ x from hx.1) (show ℓ x ≤ s from hx.2))
      rw [this]; simp)
  rw [← heq] at z2
  have hcover : (Set.univ : Set (Fin n → ℝ)) =
      ({x | ℓ x < s} ∪ {x | ℓ x = s}) ∪ {x | s < ℓ x} := by
    ext x; simp only [Set.mem_univ, Set.mem_union, Set.mem_ofPred_eq, true_iff]
    rcases lt_trichotomy (ℓ x) s with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inl (Or.inr h)
    · exact Or.inr h
  have hone : normRestrict ν {x | s ≤ ℓ x} Set.univ = 1 := by
    have := a1.1; exact measure_univ
  rw [hcover] at hone
  have : normRestrict ν {x | s ≤ ℓ x} (({x | ℓ x < s} ∪ {x | ℓ x = s}) ∪ {x | s < ℓ x}) = 0 :=
    measure_union_null (measure_union_null z1 z3) z2
  rw [this] at hone
  exact zero_ne_one hone

/-- Hyperplane slices are null unless the measure is carried by the hyperplane. -/
theorem slice_null_of_nonconst {n : ℕ} {ν : Measure (Fin n → ℝ)} [IsFiniteMeasure ν]
    (hν : IsLogConcaveMeasure ν) (ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ)
    (hxy : ∃ x ∈ ν.support, ∃ y ∈ ν.support, ℓ x ≠ ℓ y) (s : ℝ) : ν {a | ℓ a = s} = 0 := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hxy
  by_contra hne
  have hpos : 0 < ν {a | ℓ a = s} := pos_iff_ne_zero.mpr hne
  have h0 := hν.hyperplane_null ℓ s hpos
  have hc : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hopen : IsOpen {a | ℓ a ≠ s} := isOpen_ne_fun hc continuous_const
  have hsub : {a | ℓ a ≠ s} ⊆ (ν.support)ᶜ := Measure.subset_compl_support_of_isOpen hopen h0
  have hxs : ℓ x = s := by
    by_contra h; exact hsub (show x ∈ {a | ℓ a ≠ s} from h) hx
  have hys : ℓ y = s := by
    by_contra h; exact hsub (show y ∈ {a | ℓ a ≠ s} from h) hy
  exact hxy (hxs.trans hys.symm)

/-- If `ν` has two distinct support points, then `∫ (g - c) dν = 0`. If the integral were
positive, a bisecting hyperplane cut would contradict indecomposability. -/
theorem Indecomposable.delta_zero {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ}
    {ν : Measure (Fin n → ℝ)} (hν : Admissible K g c ν) (hg : Continuous g)
    (hind : Indecomposable K g c ν) (hK : IsCompact K) {x y : Fin n → ℝ}
    (hx : x ∈ ν.support) (hy : y ∈ ν.support) (hxy : x ≠ y) :
    ∫ a, (g a - c) ∂ν = 0 := by
  have hprob : IsProbabilityMeasure ν := hν.1
  have hgi : Integrable g ν := integrable_of_continuous_of_compact hK hg hν.2.1
  have hu : Integrable (fun a => g a - c) ν := hgi.sub (integrable_const c)
  have hδ : 0 ≤ ∫ a, (g a - c) ∂ν := by
    have h1 : ν.real Set.univ = 1 := by rw [measureReal_def, measure_univ]; simp
    rw [integral_sub hgi (integrable_const c)]
    simp only [integral_const, h1, one_smul]
    linarith [hν.2.2.2]
  by_contra hne
  have hδpos : 0 < ∫ a, (g a - c) ∂ν := lt_of_le_of_ne hδ (Ne.symm hne)
  set δ := ∫ a, (g a - c) ∂ν with hδdef
  obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
    by_contra h
    push Not at h
    exact hxy (funext h)
  let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
  have hℓ : ∀ a, ℓ a = a i := fun a => rfl
  have hc : Continuous ℓ := LinearMap.continuous_of_finiteDimensional ℓ
  have hnull' : ∀ r, ν {a | ℓ a = r} = 0 := fun r =>
    slice_null_of_nonconst hν.2.2.1 ℓ ⟨x, hx, y, hy, by simpa [hℓ] using hi⟩ r
  have hnull : ∀ r, ν {a | ℓ a - r = 0} = 0 := fun r => by
    have := hnull' r
    simpa only [sub_eq_zero] using this
  let Φ : ℝ → ℝ := fun r => ∫ a in {a | 0 ≤ ℓ a - r}, (g a - c) ∂ν
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr (fun r =>
    continuousAt_setIntegral_nonneg hu (fun r a => ℓ a - r) (fun r => hc.sub continuous_const)
      (fun a => continuous_const.sub continuous_id) r (hnull r))
  obtain ⟨R, hR0, hR⟩ : ∃ R : ℝ, 0 ≤ R ∧ ∀ x ∈ K, ‖ℓ x‖ ≤ R := by
    obtain ⟨R', hR'⟩ := hK.exists_bound_of_continuousOn hc.continuousOn
    exact ⟨max R' 0, le_max_right _ _, fun x hx => (hR' x hx).trans (le_max_left _ _)⟩
  have hΦlo : Φ (-R - 1) = δ := by
    have : ν ({a | 0 ≤ ℓ a - (-R - 1)}ᶜ) = 0 := by
      refine measure_mono_null ?_ hν.2.1
      intro a ha haK
      apply ha
      have := (abs_le.mp (hR a haK)).1
      show 0 ≤ ℓ a - (-R - 1)
      linarith
    exact setIntegral_eq_integral_of_compl_null this _
  have hΦhi : Φ (R + 1) = 0 := by
    have : ν {a | 0 ≤ ℓ a - (R + 1)} = 0 := by
      refine measure_mono_null ?_ hν.2.1
      intro a ha haK
      have := (abs_le.mp (hR a haK)).2
      have ha' : 0 ≤ ℓ a - (R + 1) := ha
      linarith
    exact setIntegral_eq_zero_of_null this _
  have hmem : δ / 2 ∈ Set.Icc (Φ (R + 1)) (Φ (-R - 1)) := by
    rw [hΦlo, hΦhi]; constructor <;> linarith
  obtain ⟨r, -, hr⟩ := intermediate_value_Icc' (by linarith : -R - 1 ≤ R + 1)
    hΦc.continuousOn hmem
  have e1 : {a : Fin n → ℝ | 0 ≤ ℓ a - r} = {a | r ≤ ℓ a} := by ext a; simp [sub_nonneg]
  have e2 : {a : Fin n → ℝ | ℓ a - r ≤ 0} = {a | ℓ a ≤ r} := by ext a; simp
  have hhalves := integral_halves hu (fun a => ℓ a - r) (hc.sub continuous_const) (hnull r)
  rw [e1, e2] at hhalves
  have hA : ∫ a in {a | r ≤ ℓ a}, (g a - c) ∂ν = δ / 2 := by
    have := hr; simp only [Φ] at this; rwa [e1] at this
  have hB : ∫ a in {a | ℓ a ≤ r}, (g a - c) ∂ν = δ / 2 := by linarith
  have hp1 : 0 < ν {a | r ≤ ℓ a} := by
    by_contra h
    have h0 : ν {a | r ≤ ℓ a} = 0 := le_antisymm (not_lt.mp h) bot_le
    rw [setIntegral_eq_zero_of_null h0] at hA
    linarith
  have hp2 : 0 < ν {a | ℓ a ≤ r} := by
    by_contra h
    have h0 : ν {a | ℓ a ≤ r} = 0 := le_antisymm (not_lt.mp h) bot_le
    rw [setIntegral_eq_zero_of_null h0] at hB
    linarith
  exact hind.cut hν hg hK ℓ r (hnull' r) hp1 hp2 ⟨by linarith, by linarith⟩

/-- If `ν` has two distinct support points `x ≠ y` and `∫ (g - c) dν = 0`, then `ν` is carried by
the line through `x` and `y`. -/
theorem Indecomposable.collinear {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ}
    {ν : Measure (Fin n → ℝ)} (hν : Admissible K g c ν) (hg : Continuous g)
    (hind : Indecomposable K g c ν) (hK : IsCompact K) {x y : Fin n → ℝ}
    (hx : x ∈ ν.support) (hy : y ∈ ν.support) (hxy : x ≠ y)
    (hδ : ∫ a, (g a - c) ∂ν = 0) :
    ν {a | ∃ τ : ℝ, a = lineMap x (y - x) τ}ᶜ = 0 := by
  have hprob : IsProbabilityMeasure ν := hν.1
  have hgi : Integrable g ν := integrable_of_continuous_of_compact hK hg hν.2.1
  have hu : Integrable (fun a => g a - c) ν := hgi.sub (integrable_const c)
  by_contra hne
  have hpos : 0 < ν ({a | ∃ τ : ℝ, a = lineMap x (y - x) τ}ᶜ) := pos_iff_ne_zero.mpr hne
  obtain ⟨z, hzL, hzS⟩ := Measure.nonempty_inter_support_of_pos hpos
  have ha : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  have hb : z - x ∉ Submodule.span ℝ {y - x} := by
    intro h
    obtain ⟨t, ht⟩ := Submodule.mem_span_singleton.mp h
    apply hzL
    refine ⟨t, ?_⟩
    simp only [lineMap]
    rw [ht]; abel
  obtain ⟨ℓ₁, ℓ₂, h1, h1', h2, h2'⟩ := exists_two_functionals (y - x) (z - x) ha hb
  let L : ℝ → (Fin n → ℝ) →ₗ[ℝ] ℝ := fun θ => Real.cos θ • ℓ₁ + Real.sin θ • ℓ₂
  have hL : ∀ θ a, L θ a = Real.cos θ * ℓ₁ a + Real.sin θ * ℓ₂ a := fun θ a => by
    simp [L]
  have hLc : ∀ θ, Continuous (L θ) := fun θ => LinearMap.continuous_of_finiteDimensional _
  have hnonconst : ∀ θ, ∃ x' ∈ ν.support, ∃ y' ∈ ν.support, L θ x' ≠ L θ y' := by
    intro θ
    by_cases hcos : Real.cos θ = 0
    · have hsin : Real.sin θ ≠ 0 := by
        intro hs
        have := Real.sin_sq_add_cos_sq θ
        rw [hs, hcos] at this; norm_num at this
      refine ⟨x, hx, z, hzS, ?_⟩
      intro h
      have : L θ (z - x) = 0 := by rw [map_sub]; linarith
      rw [hL] at this
      have h3 : Real.sin θ * ℓ₂ (z - x) = 0 := by rw [hcos] at this; linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact hsin h4
      · exact h2 h4
    · refine ⟨x, hx, y, hy, ?_⟩
      intro h
      have : L θ (y - x) = 0 := by rw [map_sub]; linarith
      rw [hL, h2'] at this
      have h3 : Real.cos θ * ℓ₁ (y - x) = 0 := by linarith
      rcases mul_eq_zero.mp h3 with h4 | h4
      · exact hcos h4
      · exact h1 h4
  have hint : ∀ i, Integrable (fun a : Fin n → ℝ => a i) ν := fun i =>
    integrable_of_continuous_of_compact hK (continuous_apply i) hν.2.1
  set x₀ : Fin n → ℝ := bary ν with hx₀
  have hnullθ : ∀ θ, ν {a | L θ a - L θ x₀ = 0} = 0 := fun θ => by
    have := slice_null_of_nonconst hν.2.2.1 (L θ) (hnonconst θ) (L θ x₀)
    simpa only [sub_eq_zero] using this
  let Φ : ℝ → ℝ := fun θ => ∫ a in {a | 0 ≤ L θ a - L θ x₀}, (g a - c) ∂ν
  have hΦc : Continuous Φ := continuous_iff_continuousAt.mpr (fun θ =>
    continuousAt_setIntegral_nonneg hu (fun θ a => L θ a - L θ x₀)
      (fun θ => (hLc θ).sub continuous_const)
      (fun a => by simp only [hL]; fun_prop) θ (hnullθ θ))
  have hΦodd : ∀ θ, Φ (θ + Real.pi) = - Φ θ := by
    intro θ
    have hq : ∀ a, L (θ + Real.pi) a - L (θ + Real.pi) x₀ = -(L θ a - L θ x₀) := by
      intro a
      simp only [hL, Real.cos_add_pi, Real.sin_add_pi]; ring
    have e : {a : Fin n → ℝ | 0 ≤ L (θ + Real.pi) a - L (θ + Real.pi) x₀} =
        {a | L θ a - L θ x₀ ≤ 0} := by
      ext a; simp only [Set.mem_ofPred_eq, hq]; constructor <;> intro h <;> linarith
    have hh := integral_halves hu (fun a => L θ a - L θ x₀)
      ((hLc θ).sub continuous_const) (hnullθ θ)
    simp only [Φ]; rw [e]
    linarith
  have hmem : (0 : ℝ) ∈ Set.uIcc (Φ 0) (Φ Real.pi) := by
    have := hΦodd 0
    rw [zero_add] at this
    rw [this, Set.mem_uIcc]
    rcases le_total 0 (Φ 0) with h | h
    · exact Or.inr ⟨by linarith, h⟩
    · exact Or.inl ⟨h, by linarith⟩
  obtain ⟨θ, -, hθ⟩ := intermediate_value_uIcc hΦc.continuousOn hmem
  have e1 : {a : Fin n → ℝ | 0 ≤ L θ a - L θ x₀} = {a | L θ x₀ ≤ L θ a} := by
    ext a; simp [sub_nonneg]
  have e2 : {a : Fin n → ℝ | L θ a - L θ x₀ ≤ 0} = {a | L θ a ≤ L θ x₀} := by
    ext a; simp
  have hh := integral_halves hu (fun a => L θ a - L θ x₀) ((hLc θ).sub continuous_const)
    (hnullθ θ)
  rw [e1, e2] at hh
  have hA : ∫ a in {a | L θ x₀ ≤ L θ a}, (g a - c) ∂ν = 0 := by
    have := hθ; simp only [Φ] at this; rwa [e1] at this
  have hB : ∫ a in {a | L θ a ≤ L θ x₀}, (g a - c) ∂ν = 0 := by linarith
  have hnull' : ν {a | L θ a = L θ x₀} = 0 := by
    have := hnullθ θ; simpa only [sub_eq_zero] using this
  have hpos := pos_halfspaces_bary (ν := ν) hint (L θ) hnull'
  exact hind.cut hν hg hK (L θ) (L θ x₀) hnull' hpos.1 hpos.2 ⟨hA.ge, hB.ge⟩

/-- Structure of an admissible indecomposable measure: a Dirac mass, or a nonatomic measure on a line
with `∫ (g - c) dν = 0`. -/
theorem Indecomposable.dirac_or_line {n : ℕ} {K : Set (Fin n → ℝ)} {g : (Fin n → ℝ) → ℝ} {c : ℝ}
    {ν : Measure (Fin n → ℝ)} (hν : Admissible K g c ν) (hg : Continuous g)
    (hind : Indecomposable K g c ν) (hK : IsCompact K) :
    (∃ p, ν = Measure.dirac p) ∨
      (∃ p v : Fin n → ℝ, v ≠ 0 ∧ ν {x | ∃ τ : ℝ, x = lineMap p v τ}ᶜ = 0 ∧ (∀ x, ν {x} = 0) ∧
        ∫ x, (g x - c) ∂ν = 0) := by
  have hprob : IsProbabilityMeasure ν := hν.1
  by_cases h : ∃ x ∈ ν.support, ∃ y ∈ ν.support, x ≠ y
  · right
    obtain ⟨x, hx, y, hy, hxy⟩ := h
    have hδ := hind.delta_zero hν hg hK hx hy hxy
    refine ⟨x, y - x, sub_ne_zero.mpr hxy.symm, hind.collinear hν hg hK hx hy hxy hδ, ?_, hδ⟩
    intro z
    obtain ⟨i, hi⟩ : ∃ i, x i ≠ y i := by
      by_contra h
      push Not at h
      exact hxy (funext h)
    let ℓ : (Fin n → ℝ) →ₗ[ℝ] ℝ := LinearMap.proj i
    have hn := slice_null_of_nonconst hν.2.2.1 ℓ ⟨x, hx, y, hy, hi⟩ (ℓ z)
    exact measure_mono_null (fun a ha => by rw [Set.mem_singleton_iff] at ha; simp [ha]) hn
  · left
    push Not at h
    obtain ⟨p, hp⟩ := Measure.nonempty_support (μ := ν) hprob.ne_zero
    refine ⟨p, eq_dirac_of_compl_null ?_⟩
    exact measure_mono_null (t := ν.supportᶜ)
      (fun a ha haS => ha (h a haS p hp)) Measure.measure_compl_support

end

end CarberyWright
end
end Gaussian
