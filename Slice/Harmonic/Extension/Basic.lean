import Slice.Harmonic.Extension.Defs
import Slice.Harmonic.Polynomial.Decomp
import Slice.Harmonic.Dunkl.FilmusUniqueness

/-!
# Existence and uniqueness of harmonic extensions

Dunkl's theorem (Lemma 3.1 of Filmus, Kindler, Mossel and Wimmer, *Invariance principle on the
slice*, CCC 2016): every `f : Slice n r → ℝ` has a unique harmonic multilinear extension of degree
at most `min r (n-r)`. Uniqueness comes from the injectivity statement
`harmonic_multilinear_vanish_on_slice_eq_zero`; existence from a dimension count (harmonic
multilinear polynomials of degree `≤ d` form a space of dimension `choose n d`). The file then
defines the chosen extension `harmonicExtension f` and its basic properties.
-/

open Finset

namespace Slice
open Boolean

open BigOperators Real MeasureTheory Slice.Fourier

/-- **Injectivity on the slice (Dunkl uniqueness, bounded-degree form)**:

If `G` is harmonic and multilinear, has a polynomial representation of degree
`≤ min(r, n-r)`, and vanishes on the slice `Slice n r`, then `G = 0`.

Proof: pick the representing polynomial `q`. Harmonicity of `G` makes `q` harmonic
(`harmonicOp q = 0`), and the slice-vanishing hypothesis says `restrictSlice q = 0`.
`FilmusUniqueness.restrictSlice_eq_zero_of_harmonic_degreeLe` gives `q = 0`, hence `G = 0`.
-/
lemma harmonic_multilinear_vanish_on_slice_eq_zero {n r : ℕ} (hrn : r ≤ n)
    (G : (Fin n → ℝ) → ℝ)
    (hG_harm : IsHarmonicFn G)
    (hG_deg : ∃ q : MultilinearPoly n, q.hasDegreeAtMost (min r (n - r)) ∧ ∀ x, q.eval x = G x)
    (hG_slice : ∀ S : Slice n r, G (fun i => if i ∈ S.1 then 1 else 0) = 0) :
    G = 0 := by
  classical
  obtain ⟨q, hq_deg, hq_eval⟩ := hG_deg
  -- `q` vanishes on slice indicator vectors.
  have hq_slice_eval : ∀ S : Slice n r, q.eval (indicatorVec S.1) = 0 :=
    eval_indicatorVec_slice_eq_zero_of_slice_vanish q G hq_eval hG_slice
  have hq_slice : restrictSlice (n := n) (r := r) q = 0 := by
    ext S
    simpa [restrictSlice] using hq_slice_eval S
  -- `q` is harmonic because it represents the harmonic function `G`.
  have hq_harm : MultilinearPoly.harmonicOp q = 0 :=
    harmonicOp_eq_zero_of_isHarmonicFn_of_eval_eq q G hq_eval hG_harm
  -- Dunkl uniqueness for polynomials.
  have hq_zero : q = 0 := by
    apply FilmusUniqueness.restrictSlice_eq_zero_of_harmonic_degreeLe (n := n) (r := r)
        (d := min r (n - r)) hrn le_rfl q hq_harm hq_deg hq_slice
  ext x
  rw [← hq_eval x, hq_zero]
  simp [MultilinearPoly.eval]

/-- Uniqueness of harmonic extension: if F₁, F₂ both satisfy IsHarmonicExtension f, then F₁ = F₂. -/
lemma harmonicExtension_unique {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ)
    (F₁ F₂ : (Fin n → ℝ) → ℝ) (h₁ : IsHarmonicExtension f F₁) (h₂ : IsHarmonicExtension f F₂) :
    F₁ = F₂ := by
  let G : (Fin n → ℝ) → ℝ := fun x => F₁ x - F₂ x
  -- `G` vanishes on the slice
  have hG_slice : ∀ S : Slice n r, G (fun i => if i ∈ S.1 then 1 else 0) = 0 := by
    intro S
    simp only [G]
    rw [h₁.agree_on_slice S, h₂.agree_on_slice S, sub_self]
  -- `G` is multilinear
  have hG_multi : IsMultilinearFn G := by
    intro i x t
    simp only [G]
    rw [h₁.multilinear i x t, h₂.multilinear i x t]
    ring
  -- `G` is harmonic
  have hG_harm : IsHarmonicFn G := by
    intro x
    have h_rearrange : ∀ i : Fin n,
        (F₁ (Function.update x i 1) - F₂ (Function.update x i 1)) -
        (F₁ (Function.update x i 0) - F₂ (Function.update x i 0)) =
        (F₁ (Function.update x i 1) - F₁ (Function.update x i 0)) -
        (F₂ (Function.update x i 1) - F₂ (Function.update x i 0)) := by
      intro i; ring
    simp [G, h_rearrange, Finset.sum_sub_distrib, h₁.harmonic x, h₂.harmonic x]
  -- `G` is represented by a polynomial of degree `≤ min r (n - r)`
  have hG_deg : ∃ q : MultilinearPoly n,
      q.hasDegreeAtMost (min r (n - r)) ∧ ∀ x, q.eval x = G x := by
    obtain ⟨p₁, hp₁_deg, hp₁_eval⟩ := h₁.degree_le
    obtain ⟨p₂, hp₂_deg, hp₂_eval⟩ := h₂.degree_le
    let q : MultilinearPoly n := ⟨fun S => p₁.coeff S - p₂.coeff S⟩
    refine ⟨q, ?_, ?_⟩
    · intro S hS
      simp [q, hp₁_deg S hS, hp₂_deg S hS]
    · intro x
      simp [G]
      rw [← hp₁_eval x, ← hp₂_eval x]
      classical
      simp [q, MultilinearPoly.eval]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro S _
      simp [sub_mul]
  -- hence `G = 0`
  have hG_eq_zero : G = 0 :=
    harmonic_multilinear_vanish_on_slice_eq_zero (n := n) (r := r) hrn G hG_harm hG_deg hG_slice
  funext x
  have : G x = 0 := congrFun hG_eq_zero x
  simp [G] at this
  linarith

/-! ### Restriction to the slice and the dimension count for Dunkl existence -/

/-- If `p` has polynomial degree `≤ d`, then its restriction `restrictSlice p` to `Slice n r` lies
in the slice filtration `polyFilt n r d`. The proof expands `p` on indicator vectors into
indicator monomials and uses `polyFilt_eq_indicatorSpanLe`. -/
lemma restrictSlice_mem_polyFilt_of_hasDegreeAtMost {n r : ℕ} [DecidableEq (Fin n)]
    (p : MultilinearPoly n) (d : ℕ) (hp : p.hasDegreeAtMost d) :
    restrictSlice (n := n) (r := r) p ∈ _root_.Slice.Fourier.polyFilt n r d := by
  classical
  -- First show membership in the indicator-monomial span.
  have hmem : restrictSlice (n := n) (r := r) p ∈ indicatorSpanLe n r d := by
    -- Expand `p.eval` on indicator vectors into indicator monomials.
    have hprod :
        ∀ (I : Finset (Fin n)) (S : Slice n r),
          (∏ i ∈ I, (indicatorVec S.1 i)) =
            indicatorMonomial (m := n) (k := r) I S := by
      intro I S
      classical
      -- `∏_{i∈I} 1_S(i)` is `1` iff `I ⊆ S`, else `0`.
      simpa [indicatorMonomial, indicatorVec] using
        (prod_indicatorVec_eq_ite (n := n) I S.1)
    have hrewrite :
        (restrictSlice (n := n) (r := r) p : Slice n r → ℝ) =
          ∑ I : Finset (Fin n),
            (p.coeff I) • (indicatorMonomial (m := n) (k := r) I) := by
      ext S
      simp [restrictSlice, MultilinearPoly.eval, smul_eq_mul, hprod]
    -- Each summand lies in the span; terms with `I.card > d` vanish by the degree hypothesis.
    rw [hrewrite]
    apply Submodule.sum_mem
    intro I _hI
    by_cases hcard : I.card ≤ d
    · apply Submodule.smul_mem
      apply Submodule.subset_span
      exact ⟨I, hcard, rfl⟩
    · have hzero : p.coeff I = 0 := by
        apply hp I
        exact Nat.lt_of_not_ge hcard
      simp [hzero]
  have hEq :
      _root_.Slice.Fourier.polyFilt n r d = indicatorSpanLe n r d :=
    polyFilt_eq_indicatorSpanLe n r d
  simpa [hEq] using hmem

/-- **Filmus dimension formula**: for `2d ≤ n`, the space of harmonic multilinear polynomials of
degree ≤ d has dimension C(n,d).

More precisely: `harmonicSubmodule n ⊓ degreeLeSubmodule n d` has finrank = `Nat.choose n d`.

**Proof idea** (Lemma 2.1 of Filmus, *Orthogonal basis for functions over a slice of the Boolean
hypercube*):
- The space of multilinear polynomials of pure degree d has dimension C(n,d).
- Harmonicity imposes C(n,d-1) independent linear constraints on the coefficients.
- Therefore dim(pure-degree-d harmonic) = C(n,d) - C(n,d-1).
- Summing: dim(degree-≤d harmonic) = ∑_{k=0}^d (C(n,k) - C(n,k-1)) = C(n,d).

The proof is `MultilinearPoly.finrank_harmonic_degreeLeSubmodule'`.
-/
lemma finrank_harmonic_degreeLeSubmodule (n d : ℕ) (hd : 2 * d ≤ n) :
    Module.finrank ℝ ↥(MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.degreeLeSubmodule n d) =
      Nat.choose n d :=
  MultilinearPoly.finrank_harmonic_degreeLeSubmodule' n d hd

/-- The slice cardinality equals the binomial coefficient. -/
lemma card_slice (n r : ℕ) : Fintype.card (Slice n r) = Nat.choose n r := by
  simp [Slice]

/-- Injective plus equal dimension gives surjective: if a linear map `φ` from multilinear
polynomials to functions on `Slice n r` is injective on a submodule `H` with
`finrank H = finrank (Slice n r → ℝ)`, then every function on the slice is `φ p` for some
`p ∈ H`.
-/
lemma restrictSlice_surj_of_inj_of_finrank_eq {n r : ℕ}
    (H : Submodule ℝ (MultilinearPoly n))
    (φ : MultilinearPoly n →ₗ[ℝ] (Slice n r → ℝ))
    (h_inj : ∀ p : MultilinearPoly n, p ∈ H → φ p = 0 → p = 0)
    (h_dim_eq : Module.finrank ℝ ↥H = Module.finrank ℝ (Slice n r → ℝ)) :
    ∀ g : Slice n r → ℝ, ∃ p : MultilinearPoly n, p ∈ H ∧ φ p = g := by
  classical
  let φ_H : H →ₗ[ℝ] (Slice n r → ℝ) := φ.comp H.subtype
  have h_φ_H_inj : Function.Injective φ_H := by
    intro ⟨p₁, hp₁⟩ ⟨p₂, hp₂⟩ heq
    have heq' : φ p₁ = φ p₂ := heq
    have hdiff : φ (p₁ - p₂) = 0 := by simp only [map_sub, heq', sub_self]
    have hdiff_mem : p₁ - p₂ ∈ H := H.sub_mem hp₁ hp₂
    have hdiff_zero : p₁ - p₂ = 0 := h_inj (p₁ - p₂) hdiff_mem hdiff
    simp only [sub_eq_zero] at hdiff_zero
    exact Subtype.ext hdiff_zero
  -- Typeclass inference for `FiniteDimensional ℝ ↥H` can get stuck trying to synthesize
  -- `Module ℝ ↥H`, so the lemma is applied with explicit instance arguments, and
  -- `FiniteDimensional` for `↥H` is constructed explicitly via
  -- `FiniteDimensional.of_injective` (using the inclusion `H.subtype` into the ambient space).
  let instDiv : DivisionRing ℝ := (by infer_instance : DivisionRing ℝ)
  let instAddH : AddCommGroup (↥H) := (by infer_instance : AddCommGroup (↥H))
  let instModH : Module ℝ (↥H) := (by infer_instance : Module ℝ (↥H))
  let instAddCod : AddCommGroup (Slice n r → ℝ) := (by infer_instance : AddCommGroup (Slice n r → ℝ))
  let instModCod : Module ℝ (Slice n r → ℝ) := (by infer_instance : Module ℝ (Slice n r → ℝ))
  let instAddM : AddCommGroup (MultilinearPoly n) := (by infer_instance : AddCommGroup (MultilinearPoly n))
  let instModM : Module ℝ (MultilinearPoly n) := (by infer_instance : Module ℝ (MultilinearPoly n))
  let instFDM : @FiniteDimensional ℝ (MultilinearPoly n) instDiv instAddM instModM := (by infer_instance)
  have h_subtype_inj : Function.Injective (H.subtype : H →ₗ[ℝ] MultilinearPoly n) := by
    intro x y hxy
    exact Subtype.ext (by simpa using hxy)
  let instFDH : @FiniteDimensional ℝ (↥H) instDiv instAddH instModH :=
    @FiniteDimensional.of_injective ℝ (↥H) instDiv instAddH instModH
      (MultilinearPoly n) instAddM instModM (H.subtype) h_subtype_inj instFDM
  let instFDCod : @FiniteDimensional ℝ (Slice n r → ℝ) instDiv instAddCod instModCod :=
    (by infer_instance : @FiniteDimensional ℝ (Slice n r → ℝ) instDiv instAddCod instModCod)
  have h_φ_H_surj : Function.Surjective φ_H :=
    ( @LinearMap.injective_iff_surjective_of_finrank_eq_finrank
        ℝ (↥H) instDiv instAddH instModH (Slice n r → ℝ) instAddCod instModCod instFDH instFDCod
        h_dim_eq (f := φ_H) ).1 h_φ_H_inj
  intro g
  obtain ⟨⟨p, hp⟩, hpg⟩ := h_φ_H_surj g
  exact ⟨p, hp, hpg⟩

set_option synthInstance.maxHeartbeats 400000
/-- **Existence of harmonic extension** (non-degenerate case `r < n`).

Proof: let `H` be the space of harmonic multilinear polynomials of degree `≤ min r (n-r)`. The
restriction map from `H` to functions on `Slice n r` is injective
(`harmonic_multilinear_vanish_on_slice_eq_zero`), and both spaces have dimension `choose n r`,
so it is surjective. A preimage `p` of `f` gives the extension `F = p.eval`.

(Mathematically the extension can also be written in Filmus's harmonic Fourier basis `χ_B`,
indexed by top sets `B`, each basis function extending to a harmonic multilinear polynomial of
pure degree `|B|`.)
-/
theorem exists_harmonicExtension_nondegenerate {n r : ℕ} (hrn : r < n)
    (f : Slice n r → ℝ) :
    ∃ F : (Fin n → ℝ) → ℝ, IsHarmonicExtension f F := by
  classical
  -- `H` is the space of harmonic multilinear polynomials of degree `≤ d`. A preimage `p` of `f`
  -- under restriction gives `F := p.eval`, whose fields follow from
  -- `Boolean.MultilinearPoly.eval_update` and `MultilinearPoly.harmonicOp_eval`.
  let d : ℕ := min r (n - r)
  let H : Submodule ℝ (MultilinearPoly n) :=
    MultilinearPoly.harmonicSubmodule n ⊓ MultilinearPoly.degreeLeSubmodule n d
  let φ : MultilinearPoly n →ₗ[ℝ] (Slice n r → ℝ) := restrictSlice (n := n) (r := r)
  -- The restriction map is injective on `H`.
  have h_inj : ∀ p : MultilinearPoly n, p ∈ H → φ p = 0 → p = 0 := by
    intro p hpH hp_zero
    have hp_harm : p ∈ MultilinearPoly.harmonicSubmodule n := (Submodule.mem_inf.mp hpH).1
    have hp_deg : p ∈ MultilinearPoly.degreeLeSubmodule n d := (Submodule.mem_inf.mp hpH).2
    have hp_slice : ∀ S : Slice n r, p.eval (indicatorVec S.1) = 0 := by
      intro S
      have := congrFun hp_zero S
      simp only [φ, restrictSlice, LinearMap.coe_mk, AddHom.coe_mk, Pi.zero_apply] at this
      exact this
    have hp_eval_zero : p.eval = 0 := by
      apply harmonic_multilinear_vanish_on_slice_eq_zero (n := n) (r := r) (Nat.le_of_lt hrn) p.eval
      · -- harmonic
        intro x
        have h0 : MultilinearPoly.harmonicOp (n := n) p = 0 := by
          simpa [MultilinearPoly.harmonicSubmodule, LinearMap.mem_ker] using hp_harm
        have h0' : (MultilinearPoly.harmonicOp (n := n) p).eval x = 0 := by
          rw [h0]; simp [MultilinearPoly.eval]
        simpa [MultilinearPoly.harmonicOp_eval] using h0'
      · -- degree
        exact ⟨p, hp_deg, fun x => rfl⟩
      · -- vanishes on slice
        intro S
        have := hp_slice S
        exact this
    -- p.eval = 0 implies p = 0 by Möbius inversion uniqueness
    have h_all_zero : ∀ T : Finset (Fin n), p.eval (indicatorVec T) = 0 :=
      fun T => congrFun hp_eval_zero (indicatorVec T)
    exact MultilinearPoly.eq_zero_of_eval_indicatorVec_zero p h_all_zero
  -- `finrank H = choose n d` and `finrank (Slice n r → ℝ) = choose n r`, which agree for
  -- `d = min r (n-r)` by binomial symmetry.
  have h_d_bound : 2 * d ≤ n := by
    simp only [d]
    have h1 : 2 * min r (n - r) ≤ 2 * r := Nat.mul_le_mul_left 2 (Nat.min_le_left r (n - r))
    have h2 : 2 * min r (n - r) ≤ 2 * (n - r) := Nat.mul_le_mul_left 2 (Nat.min_le_right r (n - r))
    have h3 : r + (n - r) = n := Nat.add_sub_cancel' (le_of_lt hrn)
    omega
  have h_finrank_H : Module.finrank ℝ ↥H = Nat.choose n d := finrank_harmonic_degreeLeSubmodule n d h_d_bound
  have h_finrank_slice : Module.finrank ℝ (Slice n r → ℝ) = Nat.choose n r := by
    rw [Module.finrank_fintype_fun_eq_card]
    exact card_slice n r
  have h_dim_eq : Module.finrank ℝ ↥H = Module.finrank ℝ (Slice n r → ℝ) := by
    rw [h_finrank_H, h_finrank_slice]
    simp only [d]
    by_cases h : r ≤ n - r
    · simp [Nat.min_eq_left h]
    · push Not at h
      have h' : n - r < r := h
      simp only [Nat.min_eq_right (le_of_lt h')]
      have hrn' : r ≤ n := le_of_lt hrn
      exact Nat.choose_symm hrn'
  -- Injective with equal dimensions, hence surjective.
  have hd_le_n : d ≤ n := by
    simp only [d]
    exact le_trans (Nat.min_le_left r (n - r)) (le_of_lt hrn)
  have h_surj : ∀ g : Slice n r → ℝ, ∃ p : MultilinearPoly n, p ∈ H ∧ φ p = g :=
    restrictSlice_surj_of_inj_of_finrank_eq H φ h_inj h_dim_eq
  obtain ⟨p, hpH, hp_restrict⟩ := h_surj f
  refine ⟨p.eval, ?_⟩
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- agree_on_slice
    intro S
    have := congrArg (fun g => g S) hp_restrict
    exact this
  · -- multilinear
    intro i x t
    simpa using (MultilinearPoly.eval_update (p := p) (x := x) (i := i) (t := t))
  · -- harmonic
    intro x
    -- `p ∈ harmonicSubmodule` means `harmonicOp p = 0`, and `harmonicOp_eval` matches the
    -- harmonicity sum.
    have hp_harm_mem : p ∈ MultilinearPoly.harmonicSubmodule n := (Submodule.mem_inf.mp hpH).1
    have hp_harm : MultilinearPoly.harmonicOp (n := n) p = 0 := by
      simpa [MultilinearPoly.harmonicSubmodule, LinearMap.mem_ker] using hp_harm_mem
    have h0' : (MultilinearPoly.harmonicOp (n := n) p).eval x = 0 := by
      have h0 := congrArg (fun q : MultilinearPoly n => q.eval x) hp_harm
      have hzero : (0 : MultilinearPoly n).eval x = 0 := by
        classical
        simp [MultilinearPoly.eval]
      simpa [hzero] using h0
    simpa [MultilinearPoly.harmonicOp_eval (p := p) (x := x)] using h0'
  · -- degree_le
    have : p ∈ MultilinearPoly.degreeLeSubmodule n d := (Submodule.mem_inf.mp hpH).2
    refine ⟨p, ?_, ?_⟩
    · exact this
    · intro x
      rfl

/-- **Dunkl's Theorem: Existence and uniqueness of harmonic extension** (non-degenerate case).

This version assumes `r < n`, including `r = 0`. For `0 < r`, it covers
the FKMW regime `p = r/n ∈ (0,1)`.
-/
theorem exists_unique_harmonicExtension {n r : ℕ} (hrn : r < n)
    (f : Slice n r → ℝ) :
    ∃! F : (Fin n → ℝ) → ℝ, IsHarmonicExtension f F := by
  obtain ⟨F, hF⟩ := exists_harmonicExtension_nondegenerate hrn f
  refine ⟨F, hF, ?_⟩
  intro F' hF'
  exact harmonicExtension_unique (n := n) (r := r) (Nat.le_of_lt hrn) f F' F hF' hF

/-! ### Remarks on Dunkl's theorem

Every function f : Slice(n,r) → ℝ on the Johnson slice has a unique extension
to a harmonic multilinear polynomial F : ℝⁿ → ℝ of degree ≤ min(r, n-r)
(FKMW Lemma 3.1, citing Dunkl and Filmus). Existence is
`exists_harmonicExtension_nondegenerate`; uniqueness is `harmonicExtension_unique`, which rests on
the injectivity statement `harmonic_multilinear_vanish_on_slice_eq_zero`.

On the hypotheses:
- `IsHarmonicExtension` includes the degree bound `min r (n-r)`. At `r = 0`
  this forces degree zero, so `x 0 - x 1` is not a counterexample to uniqueness.
- `harmonicExtension_unique` assumes `r ≤ n`; `exists_unique_harmonicExtension` assumes `r < n`,
  which includes the singleton slice at `r = 0`.
- `exists_harmonicExtension` gives existence for all `n r`, including
  the empty slice when `r > n`; uniqueness is not asserted there.
-/

/-- Existence of a harmonic extension for all `n r` (degenerate cases included). -/
theorem exists_harmonicExtension {n r : ℕ} (f : Slice n r → ℝ) :
    ∃ F : (Fin n → ℝ) → ℝ, IsHarmonicExtension f F := by
  classical
  by_cases h : r < n
  · -- Nondegenerate case.
    exact exists_harmonicExtension_nondegenerate h f
  · -- Degenerate cases: the slice is empty or a singleton, so a constant extension works.
    by_cases hr0 : r = 0
    · subst hr0
      let S0 : Slice n 0 := ⟨∅, by simp⟩
      refine ⟨fun _ => f S0, ?_⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro S
        have hS : (S : Finset (Fin n)) = ∅ := by
          exact Finset.card_eq_zero.mp (by simp)
        have hS' : S = S0 := by
          ext
          simp [S0, hS]
        simp [hS']
      · intro i x t
        ring
      · intro x
        simp
      · refine ⟨MultilinearPoly.const n (f S0), ?_, ?_⟩
        · intro S hdS
          have hne : S ≠ ∅ := by
            intro hS0
            subst hS0
            simp at hdS
          simp [MultilinearPoly.const, hne]
        · intro x
          unfold MultilinearPoly.eval MultilinearPoly.const
          -- Only the `S = ∅` term survives.
          classical
          simp
    · have hrpos : 0 < r := Nat.pos_of_ne_zero hr0
      have hnot_lt : ¬ r < n := by
        intro hrn
        exact h hrn
      have hnle : n ≤ r := le_of_not_gt hnot_lt
      by_cases hre : r = n
      · let S0 : Slice n r := ⟨Finset.univ, by simp [hre, Finset.card_univ, Fintype.card_fin]⟩
        refine ⟨fun _ => f S0, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro S
          have hS : (S : Finset (Fin n)) = Finset.univ := by
            apply Finset.eq_univ_of_card
            simp [hre, Fintype.card_fin]
          have hS' : S = S0 := by
            ext
            simp [S0, hS]
          simp [hS']
        · intro i x t
          ring
        · intro x
          simp
        · refine ⟨MultilinearPoly.const n (f S0), ?_, ?_⟩
          · intro S hdS
            have hne : S ≠ ∅ := by
              intro hS0
              subst hS0
              simp at hdS
            simp [MultilinearPoly.const, hne]
          · intro x
            unfold MultilinearPoly.eval MultilinearPoly.const
            classical
            simp
      · -- Here `¬(0<r ∧ r<n)`, `r ≠ 0`, and `r ≠ n`, so `n < r` and the slice is empty.
        have hnr : n < r := lt_of_le_of_ne hnle (Ne.symm hre)
        refine ⟨fun _ => 0, ?_⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro S
          have hrle : r ≤ n := by
            have : S.1.card ≤ (Finset.univ : Finset (Fin n)).card :=
              Finset.card_le_card (Finset.subset_univ S.1)
            simpa [S.2, Finset.card_univ, Fintype.card_fin] using this
          exact (False.elim ((Nat.not_lt_of_ge hrle) hnr))
        · intro i x t
          simp
        · intro x
          simp
        · refine ⟨MultilinearPoly.zero n, ?_, ?_⟩
          · intro S _hdS
            simp [MultilinearPoly.zero]
          · intro x
            simp [MultilinearPoly.eval, MultilinearPoly.zero]

/-- **Harmonic extension of a function on the Johnson slice**: a harmonic multilinear function
`F : ℝⁿ → ℝ` of degree at most `min(r, n-r)` with `F(1_S) = f(S)` for every `S ∈ Slice(n,r)`.
For `r ≤ n` it is the unique such function (`harmonicExtension_unique`).

**Mathematical definition** (FKMW Section 3):
The harmonic extension is characterized by:
1. F is multilinear: F(x) is linear in each coordinate xᵢ
2. F is harmonic: ∑ᵢ ∂F/∂xᵢ = 0 (equivalently, F depends only on xᵢ - xⱼ differences)
3. F|_{Slice} = f: For any S ∈ Slice(n,r), F(1_S) = f(S)
4. F has degree at most min(r, n-r)

In Filmus's harmonic Fourier basis it is `F = ∑_B f̂(B) χ_B`, where `χ_B` are the harmonic basis
functions indexed by top sets `B` (FKMW Definition 3.2).

It is defined as a choice from `exists_harmonicExtension f`; its properties are
`harmonicExtension_spec`. -/
noncomputable def harmonicExtension {n r : ℕ} (f : Slice n r → ℝ) : (Fin n → ℝ) → ℝ :=
  Classical.choose (exists_harmonicExtension f)

/-- The specification of `harmonicExtension`: it satisfies `IsHarmonicExtension`.

This is the primary interface for using properties of the harmonic extension.
Use `harmonicExtension_spec f` to access the four properties:
- `.agree_on_slice`: agreement with f on the slice
- `.multilinear`: multilinearity in each coordinate
- `.harmonic`: harmonicity (sum of partial derivatives = 0)
- `.degree_le`: a representing polynomial of degree ≤ min(r, n-r) -/
lemma harmonicExtension_spec {n r : ℕ} (f : Slice n r → ℝ) :
    IsHarmonicExtension f (harmonicExtension f) :=
  Classical.choose_spec (exists_harmonicExtension f)

/-- The harmonic extension is well-defined and agrees with f on the slice.

For any S ∈ Slice(n,r), if we embed S as its indicator vector 1_S ∈ {0,1}ⁿ ⊂ ℝⁿ,
then harmonicExtension f (1_S) = f(S).

**Reference**: FKMW Lemma 3.1 (Dunkl's theorem). -/
lemma harmonicExtension_slice_eq {n r : ℕ} (f : Slice n r → ℝ) (S : Slice n r) :
    harmonicExtension f (fun i => if i ∈ S.1 then 1 else 0) = f S :=
  (harmonicExtension_spec f).agree_on_slice S

/-- The harmonic extension satisfies `IsHarmonicExtension` (same statement as
`harmonicExtension_spec`). -/
lemma harmonicExtension_isHarmonicExtension {n r : ℕ} (f : Slice n r → ℝ) :
    IsHarmonicExtension f (harmonicExtension f) :=
  harmonicExtension_spec f

/-- The harmonic extension is multilinear in each coordinate:
F(x with xᵢ = t) = (1-t)·F(x with xᵢ = 0) + t·F(x with xᵢ = 1). -/
lemma harmonicExtension_multilinear' {n r : ℕ} (f : Slice n r → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (t : ℝ) :
    harmonicExtension f (Function.update x i t) =
    (1 - t) * harmonicExtension f (Function.update x i 0) +
    t * harmonicExtension f (Function.update x i 1) :=
  (harmonicExtension_spec f).multilinear i x t

/-- Affine form of multilinearity: for `a ≠ 1`, the value of the harmonic extension at
`xᵢ = a·b + c` is `a·F(xᵢ = b) + (1-a)·F(xᵢ = c/(1-a))`. -/
lemma harmonicExtension_multilinear {n r : ℕ} (f : Slice n r → ℝ)
    (i : Fin n) (x : Fin n → ℝ) (a b c : ℝ) (ha : a ≠ 1) :
    harmonicExtension f (Function.update x i (a * b + c)) =
    a * harmonicExtension f (Function.update x i b) +
    (1 - a) * harmonicExtension f (Function.update x i (c / (1 - a))) := by
  have h : 1 - a ≠ 0 := sub_ne_zero.mpr (ne_comm.mpr ha)
  conv_lhs => rw [harmonicExtension_multilinear' f i x]
  conv_rhs => arg 1; arg 2; rw [harmonicExtension_multilinear' f i x]
  conv_rhs => arg 2; arg 2; rw [harmonicExtension_multilinear' f i x]
  field_simp [h]
  ring

/-- The harmonic extension satisfies the harmonicity condition.

The sum of partial derivatives vanishes: ∑ᵢ ∂F/∂xᵢ = 0 at every point.
Equivalently, F depends only on coordinate differences xᵢ - xⱼ.

**Reference**: FKMW Definition 3.1. -/
lemma harmonicExtension_harmonic {n r : ℕ} (f : Slice n r → ℝ) (x : Fin n → ℝ) :
    ∑ i : Fin n, (harmonicExtension f (Function.update x i 1) -
                  harmonicExtension f (Function.update x i 0)) = 0 :=
  (harmonicExtension_spec f).harmonic x

end Slice
