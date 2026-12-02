import Mathlib.LinearAlgebra.Dimension.Free
import Grassmann.Pseudorandom.Fourier.Inversion
import Grassmann.Pseudorandom.Zoom.Lemma314
import Grassmann.Pseudorandom.Zoom.LevelMeanZero
import Grassmann.Pseudorandom.Fourier.FrequencyRepresentation

/-!
# Fourier support of the zoom levels (Lemma 3.17)

This file turns the mean-zero statements of Lemma 3.14 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), proved in
`Grassmann.Pseudorandom.Zoom.Lemma314` and `Grassmann.Pseudorandom.Zoom.LevelMeanZero`, into
Fourier-support statements. Span-invariance of Fourier coefficients reduces a dependent or
low-rank frequency tuple to one padded by a zero tail, and a zero-tail coefficient is a
character-weighted average of conditional tail means, which vanish. The main result is Lemma 3.17
(`fourierCoeff_zoomLevel_eq_zero_of_not_linearIndependent`): for a basis-invariant `F`, a Fourier
coefficient of a positive zoom level vanishes at every linearly dependent frequency tuple.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open scoped BigOperators
open Boolean

universe u

/-- Tuple characters split over a first coordinate and tail. -/
theorem hCharacter_cons {r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (B : Pairing V)
    (A : V) (T : Fin r → V) (a : V) (x : HVertex (Fin r) V) :
    hCharacter B (Fin.cons A T) (Fin.cons a x) =
      walsh B A a * hCharacter B T x := by
  classical
  unfold hCharacter
  rw [Fin.prod_univ_succ]
  simp

/-- Appending a zero tail to a frequency tuple does not change its span. -/
theorem span_range_append_zeroTail_eq_span_range {s t : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (S : Fin s → V) :
    Submodule.span F2 (Set.range (Fin.append S (fun _ : Fin t => 0))) =
      Submodule.span F2 (Set.range S) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨j, rfl⟩
    refine Fin.addCases (fun i => ?_) (fun i => ?_) j
    · exact Submodule.subset_span ⟨i, by simp⟩
    · simp
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact Submodule.subset_span ⟨Fin.castAdd t i, by simp⟩

/-- The span of a first-coordinate-only frequency tuple is the singleton span. -/
theorem span_range_cons_zeroTail_eq_span_singleton {r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] (A : V) :
    Submodule.span F2 (Set.range (Fin.cons A (fun _ : Fin r => 0))) =
      Submodule.span F2 ({A} : Set V) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    refine Fin.cases ?_ ?_ i
    · exact Submodule.subset_span (by simp)
    · intro j
      simp
  · apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst v
    exact Submodule.subset_span ⟨(0 : Fin (r + 1)), by simp⟩

/--
If the coerced vectors of a basis of a submodule lie in another submodule, then
the whole source submodule lies there.
-/
theorem submodule_le_of_basis_coe_mem {ι : Type*} {V : Type u}
    [AddCommGroup V] [Module F2 V] {W P : Submodule F2 V}
    (b : Module.Basis ι F2 W) (hb : ∀ i, (b i : V) ∈ P) :
    W ≤ P := by
  intro v hv
  let w : W := ⟨v, hv⟩
  have hspan : w ∈ Submodule.span F2 (Set.range b) := by
    rw [b.span_eq]
    exact Submodule.mem_top
  change (w : V) ∈ P
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hspan
  · intro x hx
    rcases hx with ⟨i, rfl⟩
    exact hb i
  · exact P.zero_mem
  · intro x y _ _ hx hy
    exact P.add_mem hx hy
  · intro a x _ hx
    exact P.smul_mem a hx

/--
Any frequency tuple of rank at most `s` has the same span as an `s`-tuple padded
by a zero tail.  This is the finite-dimensional normal form needed to reduce the
full dependent-frequency support statement to a zero-tail coefficient statement.
-/
theorem exists_span_eq_append_zeroTail_of_frequencyRank_le {s t : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V] (T : Fin (s + t) → V)
    (hT : frequencyRank T ≤ s) :
    ∃ S : Fin s → V,
      Submodule.span F2 (Set.range T) =
        Submodule.span F2 (Set.range (Fin.append S (fun _ : Fin t => 0))) := by
  classical
  let W : Submodule F2 V := Submodule.span F2 (Set.range T)
  have : Module.Finite F2 W :=
    (Module.finite_iff_finite (R := F2) (M := W)).mpr inferInstance
  let d : ℕ := Module.finrank F2 W
  let b : Module.Basis (Fin d) F2 W := Module.finBasis F2 W
  let S : Fin s → V := fun i =>
    if hi : (i : ℕ) < d then (b ⟨i, hi⟩ : V) else 0
  have hdle : d ≤ s := by
    exact hT
  refine ⟨S, ?_⟩
  rw [span_range_append_zeroTail_eq_span_range]
  apply le_antisymm
  · have hWle : W ≤ Submodule.span F2 (Set.range S) := by
      apply submodule_le_of_basis_coe_mem b
      intro i
      exact Submodule.subset_span
        ⟨⟨i, lt_of_lt_of_le i.isLt hdle⟩, by simp [S, i.isLt]⟩
    apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    exact hWle (Submodule.subset_span ⟨i, rfl⟩)
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    by_cases hi : (i : ℕ) < d
    · rw [show S i = (b ⟨i, hi⟩ : V) by simp [S, hi]]
      exact (b ⟨i, hi⟩).2
    · rw [show S i = 0 by simp [S, hi]]
      exact Submodule.zero_mem _

/--
Span-invariance reduces low-rank Fourier support to the zero-tail case. This reduces the full
TR18-006 Lemma 3.17 to a zero-tail coefficient-vanishing theorem for the relevant zoom level.
-/
theorem fourierCoeff_eq_zero_of_frequencyRank_le_of_append_zeroTail
    {s t : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {G : HVertex (Fin (s + t)) V → ℝ} (hG : BasisInvariant G)
    (hzero : ∀ S : Fin s → V,
      fourierCoeff B G (Fin.append S (fun _ : Fin t => 0)) = 0)
    {T : Fin (s + t) → V} (hT : frequencyRank T ≤ s) :
    fourierCoeff B G T = 0 := by
  obtain ⟨S, hspan⟩ := exists_span_eq_append_zeroTail_of_frequencyRank_le T hT
  rw [fourierCoeff_eq_of_span_eq B hG hspan]
  exact hzero S

/-- A dependent `(r+1)`-tuple has frequency rank at most `r`. -/
theorem frequencyRank_le_of_not_linearIndependent_fin_succ {r : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V] {T : Fin (r + 1) → V}
    (hT : ¬ LinearIndependent F2 T) :
    frequencyRank T ≤ r := by
  have hne : frequencyRank T ≠ r + 1 := by
    intro hrank
    exact hT (linearIndependent_of_frequencyRank_eq_card (by simp [hrank]))
  have hcard := frequencyRank_le_card T
  simp at hcard
  omega

/--
For `(r+1)`-tuples, span-invariance and rank defect reduce dependent-frequency
support to the zero-last-coordinate case.
-/
theorem fourierCoeff_eq_zero_of_not_linearIndependent_of_append_zeroTail
    {r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {G : HVertex (Fin (r + 1)) V → ℝ} (hG : BasisInvariant G)
    (hzero : ∀ S : Fin r → V,
      fourierCoeff B G (Fin.append S (fun _ : Fin 1 => 0)) = 0)
    {T : Fin (r + 1) → V} (hT : ¬ LinearIndependent F2 T) :
    fourierCoeff B G T = 0 := by
  exact fourierCoeff_eq_zero_of_frequencyRank_le_of_append_zeroTail
    (s := r) (t := 1) B hG hzero (frequencyRank_le_of_not_linearIndependent_fin_succ hT)

/--
A zero-tail Fourier coefficient is the prefix-character-weighted average of the
conditional tail mean. This identity turns an arbitrary-prefix mean-zero theorem into
zero-tail Fourier support.
-/
theorem fourierCoeff_append_zeroTail_eq_avg_prefix_mul_tailAvg
    {s t : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (Fin (s + t)) V → ℝ) (S : Fin s → V) :
    fourierCoeff B G (Fin.append S (fun _ : Fin t => 0)) =
      Probability.avg (fun x : HVertex (Fin s) V =>
        hCharacter B S x * Probability.avg (fun y : HVertex (Fin t) V => G (Fin.append x y))) := by
  classical
  have : Nonempty (HVertex (Fin s) V) := ⟨fun _ => 0⟩
  have : Nonempty (HVertex (Fin t) V) := ⟨fun _ => 0⟩
  let prodFunction : HVertex (Fin s) V → HVertex (Fin t) V → ℝ := fun x y =>
    G (Fin.append x y) * hCharacter B S x
  have hcoeff :
      fourierCoeff B G (Fin.append S (fun _ : Fin t => 0)) =
        Probability.avg (fun p : HVertex (Fin s) V × HVertex (Fin t) V =>
          prodFunction p.1 p.2) := by
    unfold fourierCoeff prodFunction
    calc
      Probability.avg (fun z : HVertex (Fin (s + t)) V =>
          G z * hCharacter B (Fin.append S (fun _ : Fin t => 0)) z)
          = Probability.avg (fun p : HVertex (Fin s) V × HVertex (Fin t) V =>
              G (Fin.append p.1 p.2) *
                hCharacter B (Fin.append S (fun _ : Fin t => 0)) (Fin.append p.1 p.2)) := by
            exact (avg_comp_equiv (Fin.appendEquiv s t)
              (fun z : HVertex (Fin (s + t)) V =>
                G z * hCharacter B (Fin.append S (fun _ : Fin t => 0)) z)).symm
      _ = Probability.avg (fun p : HVertex (Fin s) V × HVertex (Fin t) V =>
            G (Fin.append p.1 p.2) * hCharacter B S p.1) := by
            apply Probability.avg_eq_of_const
            intro p
            rw [hCharacter_append]
            simp [hCharacter_zero]
  rw [hcoeff]
  rw [Probability.avg_prod_eq_avg_avg prodFunction]
  apply Probability.avg_eq_of_const
  intro x
  unfold prodFunction
  calc
    Probability.avg (fun y : HVertex (Fin t) V => G (Fin.append x y) * hCharacter B S x)
        = Probability.avg (fun y : HVertex (Fin t) V => hCharacter B S x * G (Fin.append x y)) := by
          apply Probability.avg_eq_of_const
          intro y
          ring
    _ = hCharacter B S x *
        Probability.avg (fun y : HVertex (Fin t) V => G (Fin.append x y)) := by
          rw [Probability.avg_mul_left]

/-- Conditional zero tail means imply zero-tail Fourier coefficient vanishing. -/
theorem fourierCoeff_append_zeroTail_eq_zero_of_tailAvg_eq_zero
    {s t : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (Fin (s + t)) V → ℝ) (S : Fin s → V)
    (havg : ∀ x : HVertex (Fin s) V,
      Probability.avg (fun y : HVertex (Fin t) V => G (Fin.append x y)) = 0) :
    fourierCoeff B G (Fin.append S (fun _ : Fin t => 0)) = 0 := by
  rw [fourierCoeff_append_zeroTail_eq_avg_prefix_mul_tailAvg B G S]
  trans Probability.avg (fun _ : HVertex (Fin s) V => (0 : ℝ))
  · apply Probability.avg_eq_of_const
    intro x
    rw [havg x]
    ring
  · rw [Probability.avg_const]

/--
A first-coordinate zero-tail Fourier coefficient is the first-coordinate
character weighted average of the conditional tail mean.
-/
theorem fourierCoeff_cons_zeroTail_eq_avg_head_mul_tailAvg
    {r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (Fin (r + 1)) V → ℝ) (A : V) :
    fourierCoeff B G (Fin.cons A (fun _ : Fin r => 0)) =
      Probability.avg (fun a : V =>
        walsh B A a * Probability.avg (fun x : HVertex (Fin r) V => G (Fin.cons a x))) := by
  classical
  have : Nonempty V := ⟨0⟩
  have : Nonempty (HVertex (Fin r) V) := ⟨fun _ => 0⟩
  let prodFunction : V → HVertex (Fin r) V → ℝ := fun a x =>
    G (Fin.cons a x) * walsh B A a
  have hcoeff :
      fourierCoeff B G (Fin.cons A (fun _ : Fin r => 0)) =
        Probability.avg (fun p : V × HVertex (Fin r) V => prodFunction p.1 p.2) := by
    unfold fourierCoeff prodFunction
    calc
      Probability.avg (fun x : HVertex (Fin (r + 1)) V =>
          G x * hCharacter B (Fin.cons A (fun _ : Fin r => 0)) x)
          = Probability.avg (fun p : V × HVertex (Fin r) V =>
              G (Fin.cons p.1 p.2) *
                hCharacter B (Fin.cons A (fun _ : Fin r => 0)) (Fin.cons p.1 p.2)) := by
            exact (avg_comp_equiv (Fin.consEquiv (fun _ : Fin (r + 1) => V))
              (fun x : HVertex (Fin (r + 1)) V =>
                G x * hCharacter B (Fin.cons A (fun _ : Fin r => 0)) x)).symm
      _ = Probability.avg (fun p : V × HVertex (Fin r) V =>
            G (Fin.cons p.1 p.2) * walsh B A p.1) := by
            apply Probability.avg_eq_of_const
            intro p
            rw [hCharacter_cons, hCharacter_zero]
            ring
  rw [hcoeff]
  rw [Probability.avg_prod_eq_avg_avg prodFunction]
  apply Probability.avg_eq_of_const
  intro a
  unfold prodFunction
  calc
    Probability.avg (fun x : HVertex (Fin r) V => G (Fin.cons a x) * walsh B A a)
        = Probability.avg (fun x : HVertex (Fin r) V => walsh B A a * G (Fin.cons a x)) := by
          apply Probability.avg_eq_of_const
          intro x
          ring
    _ = walsh B A a * Probability.avg (fun x : HVertex (Fin r) V => G (Fin.cons a x)) := by
          rw [Probability.avg_mul_left]

/-- Conditional first-prefix tail means imply first-coordinate zero-tail vanishing. -/
theorem fourierCoeff_cons_zeroTail_eq_zero_of_tailAvg_eq_zero
    {r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (G : HVertex (Fin (r + 1)) V → ℝ) (A : V)
    (havg : ∀ a : V, Probability.avg (fun x : HVertex (Fin r) V => G (Fin.cons a x)) = 0) :
    fourierCoeff B G (Fin.cons A (fun _ : Fin r => 0)) = 0 := by
  rw [fourierCoeff_cons_zeroTail_eq_avg_head_mul_tailAvg B G A]
  trans Probability.avg (fun _ : V => (0 : ℝ))
  · apply Probability.avg_eq_of_const
    intro a
    rw [havg a]
    ring
  · rw [Probability.avg_const]

/-- The all-zero Fourier coefficient of a positive zoom level vanishes. -/
theorem fourierCoeff_zoomLevel_zeroFrequency_eq_zero {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ) (hr : 0 < r) :
    fourierCoeff B (zoomLevel r n F) (fun _ : Fin r => 0) = 0 := by
  rw [fourierCoeff_zeroFrequency]
  exact avg_zoomLevel_eq_zero_of_pos F hr

/-- Rank-zero frequencies vanish for every positive zoom level. -/
theorem fourierCoeff_zoomLevel_eq_zero_of_frequencyRank_eq_zero {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (r + n)) V → ℝ) {T : Fin r → V}
    (hT : frequencyRank T = 0) (hr : 0 < r) :
    fourierCoeff B (zoomLevel r n F) T = 0 := by
  have hTzero : T = fun _ : Fin r => 0 := by
    funext i
    exact (frequencyRank_eq_zero_iff_forall_eq_zero T).mp hT i
  rw [hTzero]
  exact fourierCoeff_zoomLevel_zeroFrequency_eq_zero B F hr

/-- TR18-006 Lemma 3.17 in the one-coordinate case. -/
theorem fourierCoeff_zoomLevel_one_eq_zero_of_not_linearIndependent {n : ℕ}
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (F : HVertex (Fin (1 + n)) V → ℝ) {T : Fin 1 → V}
    (hT : ¬ LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel 1 n F) T = 0 := by
  have hzero : T 0 = 0 := by
    by_contra hne
    exact hT ((linearIndependent_unique_iff (R := F2) (v := T)).mpr hne)
  have hrank : frequencyRank T = 0 := by
    rw [frequencyRank_eq_zero_iff_forall_eq_zero]
    intro i
    fin_cases i
    exact hzero
  exact fourierCoeff_zoomLevel_eq_zero_of_frequencyRank_eq_zero B F hrank (by norm_num)

/--
A frequency tuple of rank at most one has the same span as a tuple supported on
the first coordinate.  This is the rank-one normal form used below before
applying span-invariance of Fourier coefficients.
-/
theorem exists_span_eq_cons_zeroTail_of_frequencyRank_le_one {r : ℕ} {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V] (T : Fin (r + 1) → V)
    (hT : frequencyRank T ≤ 1) :
    ∃ A : V,
      Submodule.span F2 (Set.range T) =
        Submodule.span F2 (Set.range (Fin.cons A (fun _ : Fin r => 0))) := by
  classical
  let W : Submodule F2 V := Submodule.span F2 (Set.range T)
  have : Module.Finite F2 W :=
    (Module.finite_iff_finite (R := F2) (M := W)).mpr inferInstance
  have hW : Module.finrank F2 W ≤ 1 := by
    exact hT
  obtain ⟨w, hw⟩ := (finrank_le_one_iff (K := F2) (V := W)).mp hW
  refine ⟨w.1, ?_⟩
  rw [span_range_cons_zeroTail_eq_span_singleton]
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro v ⟨i, rfl⟩
    have hmem : T i ∈ W := Submodule.subset_span ⟨i, rfl⟩
    obtain ⟨c, hc⟩ := hw ⟨T i, hmem⟩
    have hcV : c • w.1 = T i := congrArg Subtype.val hc
    rw [← hcV]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (by simp))
  · apply Submodule.span_le.mpr
    intro v hv
    simp only [Set.mem_singleton_iff] at hv
    subst v
    exact w.2

/-- Span-invariance reduces rank-one support over `Fin (r+1)` to the `Fin.cons` zero-tail case. -/
theorem fourierCoeff_eq_zero_of_frequencyRank_le_one_of_cons_zeroTail
    {r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {G : HVertex (Fin (r + 1)) V → ℝ} (hG : BasisInvariant G)
    (hzero : ∀ A : V, fourierCoeff B G (Fin.cons A (fun _ : Fin r => 0)) = 0)
    {T : Fin (r + 1) → V} (hT : frequencyRank T ≤ 1) :
    fourierCoeff B G T = 0 := by
  obtain ⟨A, hspan⟩ := exists_span_eq_cons_zeroTail_of_frequencyRank_le_one T hT
  rw [fourierCoeff_eq_of_span_eq B hG hspan]
  exact hzero A

/--
The fixed-first-coordinate mean-zero theorem kills Fourier coefficients whose
tail frequency is zero. This is the Fourier consequence of the fixed-first-coordinate case of
TR18-006 Lemma 3.14, and a subcase of the dependent-frequency vanishing Lemma 3.17.
-/
theorem fourierCoeff_zoomLevel_succ_cons_zeroTail_eq_zero {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin ((r + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) (A : V) (hr : 0 < r) :
    fourierCoeff B (zoomLevel (r + 1) n F) (Fin.cons A (fun _ : Fin r => 0)) = 0 := by
  exact fourierCoeff_cons_zeroTail_eq_zero_of_tailAvg_eq_zero B (zoomLevel (r + 1) n F) A
    (fun a => avg_zoomLevel_succ_cons_eq_zero_of_pos hF a hr)

/--
TR18-006 Lemma 3.17, zero-tail coefficient form.  This is the Fourier
consequence of the full prefix mean-zero Lemma 3.14.
-/
theorem fourierCoeff_zoomLevel_append_zeroTail_eq_zero {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin ((s + t) + n)) V → ℝ}
    (hF : BasisInvariant F) (S : Fin s → V) (ht : 0 < t) :
    fourierCoeff B (zoomLevel (s + t) n F) (Fin.append S (fun _ : Fin t => 0)) = 0 := by
  exact fourierCoeff_append_zeroTail_eq_zero_of_tailAvg_eq_zero B
    (zoomLevel (s + t) n F) S
    (fun x => avg_zoomLevel_append_eq_zero_of_pos hF x ht)

/--
Rank-one dependent frequencies vanish for positive zoom levels.  This combines
the rank-one normal form with the span-invariance of Fourier coefficients and
the fixed-first-coordinate mean-zero theorem above.
-/
theorem fourierCoeff_zoomLevel_succ_eq_zero_of_frequencyRank_le_one {r n : ℕ}
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin ((r + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) {T : Fin (r + 1) → V}
    (hT : frequencyRank T ≤ 1) (hr : 0 < r) :
    fourierCoeff B (zoomLevel (r + 1) n F) T = 0 := by
  exact fourierCoeff_eq_zero_of_frequencyRank_le_one_of_cons_zeroTail B
    (zoomLevel_basisInvariant hF)
    (fun A => fourierCoeff_zoomLevel_succ_cons_zeroTail_eq_zero B hF A hr) hT

/-- TR18-006 Lemma 3.17 in the two-coordinate case. -/
theorem fourierCoeff_zoomLevel_two_eq_zero_of_not_linearIndependent {n : ℕ}
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (2 + n)) V → ℝ} (hF : BasisInvariant F)
    {T : Fin 2 → V} (hT : ¬ LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel 2 n F) T = 0 := by
  exact fourierCoeff_zoomLevel_succ_eq_zero_of_frequencyRank_le_one
    (r := 1) (n := n) (V := V) B hF
    (frequencyRank_le_of_not_linearIndependent_fin_succ hT) (by norm_num)

/--
TR18-006 Lemma 3.17 for recursive zoom levels: every dependent nonempty
frequency tuple has zero Fourier coefficient.
-/
theorem fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent {r n : ℕ}
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin ((r + 1) + n)) V → ℝ}
    (hF : BasisInvariant F) {T : Fin (r + 1) → V}
    (hT : ¬ LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel (r + 1) n F) T = 0 := by
  exact fourierCoeff_eq_zero_of_not_linearIndependent_of_append_zeroTail B
    (zoomLevel_basisInvariant hF)
    (fun S =>
      fourierCoeff_zoomLevel_append_zeroTail_eq_zero (s := r) (t := 1) B hF S
        (by norm_num))
    hT

/--
TR18-006 Lemma 3.17 for recursive zoom levels: if `F` is basis-invariant and `r > 0`, the Fourier
coefficient of `zoomLevel r n F` vanishes at every linearly dependent `T : Fin r → V`.
-/
theorem fourierCoeff_zoomLevel_eq_zero_of_not_linearIndependent {r n : ℕ}
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {T : Fin r → V} (hr : 0 < r) (hT : ¬ LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel r n F) T = 0 := by
  cases r with
  | zero =>
      omega
  | succ r =>
      exact fourierCoeff_zoomLevel_succ_eq_zero_of_not_linearIndependent B hF hT

/--
Rank-defect support form: a Fourier coefficient of a positive zoom level can be
nonzero only at full-rank frequency tuples.
-/
theorem fourierCoeff_zoomLevel_eq_zero_of_frequencyRank_lt {r n : ℕ}
    {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {T : Fin r → V} (hT : frequencyRank T < r) :
    fourierCoeff B (zoomLevel r n F) T = 0 := by
  have hr : 0 < r := by
    omega
  have hdep : ¬ LinearIndependent F2 T := by
    intro hli
    have hrank := frequencyRank_eq_card_of_linearIndependent hli
    simp at hrank
    omega
  exact fourierCoeff_zoomLevel_eq_zero_of_not_linearIndependent B hF hr hdep

end Grassmann.Pseudorandom
