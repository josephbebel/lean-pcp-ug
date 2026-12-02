import PCP.RazSafra.Theorem10Strong
import PCP.RazSafra.PlaneSetPlanePoint
import Codes.ListDecoding.Plotkin

/-!
# Raz–Safra Theorem 7 for `d = 3`

This file proves Theorem 7 of Raz–Safra (RS97), the plane-point low-degree test, in dimension
`d = 3`: if the plane-point test accepts a plane table and a point table with probability
`gamma` well above the field error, some degree-`≤ r` polynomial agrees with the point table on
an `Omega(gamma)` fraction of points (`rs97_theorem7_dim3`, with explicit constants in
`rs97_theorem7_dim3_explicit`). It combines the strong-threshold Theorem 9 of
`PCP.RazSafra.Theorem10Strong` with the `S₂` sampler of plane-point pairs through a common
point.

The linear proof uses a centered point-plane incidence estimate (a second-moment bound for the
density of a plane set through a random point), the Plotkin bound for the list of
`delta`-permissible encodings, and the choice `delta = 2 * sqrt (alphaPlus r)`. The file also
contains weaker reductions parameterized by `delta`: a squared form
(`rs97_theorem7_dim3_strong_parameterizedAgreement`) and a square-root form giving the cubic
reconstruction scale of Claim 4.12 of [DFKRS]
(`rs97_theorem7_dim3_strong_reconstructionFromDelta`). A proof outline is in a comment
at the end of `PCP.RazSafra.LowDegreeTest`.

## References

* R. Raz and S. Safra, *A sub-constant error-probability low-degree test, and a sub-constant
  error-probability PCP characterization of NP* (RS97).
* [DFKRS] I. Dinur, E. Fischer, G. Kindler, R. Raz and S. Safra, *PCP characterizations of NP:
  towards a polynomially-small error-probability* (formalized in `PCP.DFKRS`). Lemma 4.6 and
  Claims 4.7, 4.8 and 4.12 are numbered as in its Section 4.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open Probability (eventProb)

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Cauchy-Schwarz for the uniform average. -/
theorem uniformAvg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (f g : Ω → ℝ) :
    Probability.avg (fun x : Ω => f x * g x) ≤
      Real.sqrt (Probability.avg (fun x : Ω => f x ^ (2 : ℕ))) *
        Real.sqrt (Probability.avg (fun x : Ω => g x ^ (2 : ℕ))) := by
  classical
  unfold Probability.avg
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset Ω) f g
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Ω)
  have habs :
      |∑ x : Ω, f x * g x| ≤
        Real.sqrt (∑ x : Ω, f x ^ (2 : ℕ)) *
          Real.sqrt (∑ x : Ω, g x ^ (2 : ℕ)) := by
    rw [← Real.sqrt_sq (abs_nonneg _), sq_abs]
    rw [← Real.sqrt_mul (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
    exact Real.sqrt_le_sqrt hcs
  calc
    (∑ x : Ω, f x * g x) / (Fintype.card Ω : ℝ)
        ≤ |∑ x : Ω, f x * g x| / (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right (le_abs_self _) (le_of_lt hcard_pos)
    _ ≤ (Real.sqrt (∑ x : Ω, f x ^ (2 : ℕ)) *
          Real.sqrt (∑ x : Ω, g x ^ (2 : ℕ))) /
          (Fintype.card Ω : ℝ) := by
          exact div_le_div_of_nonneg_right habs (le_of_lt hcard_pos)
    _ = Real.sqrt ((∑ x : Ω, f x ^ (2 : ℕ)) / (Fintype.card Ω : ℝ)) *
          Real.sqrt ((∑ x : Ω, g x ^ (2 : ℕ)) / (Fintype.card Ω : ℝ)) := by
          have hf_nonneg :
              0 ≤ ∑ x : Ω, f x ^ (2 : ℕ) :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          have hg_nonneg :
              0 ≤ ∑ x : Ω, g x ^ (2 : ℕ) :=
            Finset.sum_nonneg (fun _ _ => sq_nonneg _)
          rw [Real.sqrt_div hf_nonneg, Real.sqrt_div hg_nonneg]
          rw [div_mul_div_comm]
          congr 1
          rw [mul_comm, ← Real.sqrt_mul (Nat.cast_nonneg _)]
          rw [← sq, Real.sqrt_sq (le_of_lt hcard_pos)]

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Monotonicity of the uniform average. -/
theorem uniformAvg_le_of_pointwise
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] {f g : Ω → ℝ}
    (hfg : ∀ x, f x ≤ g x) :
    Probability.avg f ≤ Probability.avg g := by
  classical
  unfold Probability.avg
  have hcard_nonneg : 0 ≤ (Fintype.card Ω : ℝ) := Nat.cast_nonneg _
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun x _hx => hfg x) hcard_nonneg

omit [Field F] [Fintype F] [DecidableEq F] in
/--
Centered indicator second moment, bounded by twice the event mass.
-/
theorem uniformAvg_indicator_sub_eventProb_sq_le_two_eventProb
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) :
    Probability.avg (fun x : Ω =>
      (Probability.propIndicator (A x) - eventProb A) ^ (2 : ℕ)) ≤
      2 * eventProb A := by
  classical
  let ind : Ω → ℝ := fun x => Probability.propIndicator (A x)
  let a : ℝ := eventProb A
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact Probability.eventProb_nonneg A
  have ha_le_one : a ≤ 1 := by
    dsimp [a]
    exact Probability.eventProb_le_one A
  have hpoint : ∀ x : Ω, (ind x - a) ^ (2 : ℕ) ≤ ind x + a := by
    intro x
    by_cases hx : A x
    · dsimp [ind]
      simp [Probability.propIndicator, hx]
      nlinarith
    · dsimp [ind]
      simp [Probability.propIndicator, hx]
      nlinarith
  have havg_le :
      Probability.avg (fun x : Ω => (ind x - a) ^ (2 : ℕ)) ≤
        Probability.avg (fun x : Ω => ind x + a) :=
    uniformAvg_le_of_pointwise hpoint
  have hsum_add :
      Probability.avg (fun x : Ω => ind x + a) = a + a := by
    unfold Probability.avg
    have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt
      (by exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card Ω) : (0 : ℝ) < (Fintype.card Ω : ℝ))
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hind : (∑ x : Ω, ind x) / (Fintype.card Ω : ℝ) = a := by
      dsimp [a, ind]
      rfl
    calc
      ((∑ x : Ω, ind x) + (Fintype.card Ω : ℝ) * a) /
          (Fintype.card Ω : ℝ)
          = (∑ x : Ω, ind x) / (Fintype.card Ω : ℝ) + a := by
            field_simp [hcard_ne]
      _ = a + a := by rw [hind]
  calc
    Probability.avg (fun x : Ω =>
        (Probability.propIndicator (A x) - eventProb A) ^ (2 : ℕ))
        = Probability.avg (fun x : Ω => (ind x - a) ^ (2 : ℕ)) := by rfl
    _ ≤ Probability.avg (fun x : Ω => ind x + a) := havg_le
    _ = 2 * eventProb A := by
          rw [hsum_add]
          ring

omit [Field F] [Fintype F] [DecidableEq F] in
/--
Centered finite Cauchy bound for correlating an event with a real-valued
observable.  This is the probability-only form needed for the RS plane-point
incidence estimate.
-/
theorem uniformAvg_indicator_mul_le_eventProb_mul_avg_add_centeredError
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] (A : Ω → Prop) (Z : Ω → ℝ) :
    Probability.avg (fun x : Ω => Probability.propIndicator (A x) * Z x) ≤
      eventProb A * Probability.avg Z +
        Real.sqrt (2 * eventProb A) *
          Real.sqrt (Probability.avg (fun x : Ω => (Z x - Probability.avg Z) ^ (2 : ℕ))) := by
  classical
  let ind : Ω → ℝ := fun x => Probability.propIndicator (A x)
  let a : ℝ := eventProb A
  let μ : ℝ := Probability.avg Z
  have hcenter :
      Probability.avg (fun x : Ω => (ind x - a) * (Z x - μ)) =
        Probability.avg (fun x : Ω => ind x * Z x) - a * μ := by
    unfold Probability.avg
    have hcard_ne : (Fintype.card Ω : ℝ) ≠ 0 := ne_of_gt
      (by exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card Ω) : (0 : ℝ) < (Fintype.card Ω : ℝ))
    have hind : (∑ x : Ω, ind x) / (Fintype.card Ω : ℝ) = a := by
      dsimp [a, ind]
      rfl
    have hZ : (∑ x : Ω, Z x) / (Fintype.card Ω : ℝ) = μ := by
      dsimp [μ]
      rfl
    have hsum_expand :
        (∑ x : Ω, (ind x - a) * (Z x - μ)) =
        (∑ x : Ω, ind x * Z x) - μ * (∑ x : Ω, ind x) -
          a * (∑ x : Ω, Z x) +
            (Fintype.card Ω : ℝ) * (a * μ) := by
      calc
        (∑ x : Ω, (ind x - a) * (Z x - μ))
            = ∑ x : Ω, ((ind x * Z x - ind x * μ) - a * Z x + a * μ) := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              ring
        _ = (∑ x : Ω, ind x * Z x) - (∑ x : Ω, ind x) * μ -
              a * (∑ x : Ω, Z x) +
                (Fintype.card Ω : ℝ) * (a * μ) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                Finset.sum_sub_distrib, Finset.sum_mul, Finset.mul_sum,
                Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        _ = (∑ x : Ω, ind x * Z x) - μ * (∑ x : Ω, ind x) -
              a * (∑ x : Ω, Z x) +
                (Fintype.card Ω : ℝ) * (a * μ) := by ring
    rw [hsum_expand]
    field_simp [hcard_ne] at hind hZ ⊢
    rw [hind, hZ]
    ring
  have hcs :=
    uniformAvg_mul_le_sqrt_avg_sq_mul_sqrt_avg_sq
      (fun x : Ω => ind x - a) (fun x : Ω => Z x - μ)
  have hind_sq :
      Probability.avg (fun x : Ω => (ind x - a) ^ (2 : ℕ)) ≤ 2 * a := by
    simpa [ind, a] using
      uniformAvg_indicator_sub_eventProb_sq_le_two_eventProb A
  have hcenterZ_nonneg :
      0 ≤ Probability.avg (fun x : Ω => (Z x - μ) ^ (2 : ℕ)) :=
    Probability.avg_nonneg fun x => sq_nonneg (Z x - μ)
  have hsqrt_ind :
      Real.sqrt (Probability.avg (fun x : Ω => (ind x - a) ^ (2 : ℕ))) ≤
        Real.sqrt (2 * a) :=
    Real.sqrt_le_sqrt hind_sq
  have hcorr :
      Probability.avg (fun x : Ω => (ind x - a) * (Z x - μ)) ≤
        Real.sqrt (2 * a) *
          Real.sqrt (Probability.avg (fun x : Ω => (Z x - μ) ^ (2 : ℕ))) := by
    exact hcs.trans
      (mul_le_mul_of_nonneg_right hsqrt_ind (Real.sqrt_nonneg _))
  calc
    Probability.avg (fun x : Ω => Probability.propIndicator (A x) * Z x)
        = Probability.avg (fun x : Ω => ind x * Z x) := by rfl
    _ = a * μ + Probability.avg (fun x : Ω => (ind x - a) * (Z x - μ)) := by
          linarith
    _ ≤ a * μ +
          Real.sqrt (2 * a) *
            Real.sqrt (Probability.avg (fun x : Ω => (Z x - μ) ^ (2 : ℕ))) := by
          nlinarith
    _ = eventProb A * Probability.avg Z +
          Real.sqrt (2 * eventProb A) *
            Real.sqrt (Probability.avg (fun x : Ω => (Z x - Probability.avg Z) ^ (2 : ℕ))) := by
          simp [a, μ]

omit [Field F] [Fintype F] [DecidableEq F] in
/--
A restricted product diagonal has the base event density divided by the base
cardinality.
-/
theorem eventProb_prod_diagonal_left_eq_eventProb_div_card
    {Ω : Type*} [Fintype Ω] [Nonempty Ω] [DecidableEq Ω] (A : Ω → Prop) :
    eventProb (fun pair : Ω × Ω => A pair.1 ∧ pair.1 = pair.2) =
      eventProb A / (Fintype.card Ω : ℝ) := by
  classical
  have hcard_pos : (0 : ℝ) < (Fintype.card Ω : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card Ω)
  let diagonalEvent : (Ω × Ω → Prop) :=
    fun pair => A pair.1 ∧ pair.1 = pair.2
  let e : {pair : Ω × Ω // diagonalEvent pair} ≃ {x : Ω // A x} :=
  {
    toFun pair := ⟨pair.1.1, pair.2.1⟩
    invFun x := ⟨(x.1, x.1), x.2, rfl⟩
    left_inv := by
      intro pair
      rcases pair with ⟨⟨x, y⟩, hA, hxy⟩
      change x = y at hxy
      subst y
      rfl
    right_inv := by
      intro x
      rfl }
  have hcardEvent :
      Fintype.card {pair : Ω × Ω // diagonalEvent pair} =
        Fintype.card {x : Ω // A x} :=
    Fintype.card_congr e
  rw [show eventProb (fun pair : Ω × Ω => A pair.1 ∧ pair.1 = pair.2) =
      eventProb diagonalEvent by rfl]
  rw [eventProb_eq_card_subtype_div, eventProb_eq_card_subtype_div]
  rw [hcardEvent, Fintype.card_prod, Nat.cast_mul]
  field_simp [ne_of_gt hcard_pos]

/-- Averaging a plane-set density over point fibers recovers its global density. -/
theorem rs97PlaneSet_avg_through_mem_eq_eventProb_dim3
    (S : Finset (RS97PlaneSet F 3)) :
    Probability.avg (fun x : Fin 3 → F =>
      eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)) =
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) := by
  classical
  let : ∀ x : Fin 3 → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  have hprod :
      eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) => sample.1 ∈ S) =
        eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) := by
    let : Nonempty (Fin 2 → F) := ⟨fun _ => 0⟩
    exact eventProb_prod_fst
      (α := RS97PlaneSet F 3) (β := Fin 2 → F)
      (fun P : RS97PlaneSet F 3 => P ∈ S)
  have hreindex :
      eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) => sample.1 ∈ S) =
        eventProb (fun sample : Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x => sample.2.1 ∈ S) := by
    refine Probability.eventProb_equiv
      (RS97PlaneSet.planePointIncidenceEquiv (F := F))
      (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) => sample.1 ∈ S)
      (fun sample : Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x => sample.2.1 ∈ S) ?_
    intro sample
    rfl
  have hsigma :
      eventProb (fun sample : Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x => sample.2.1 ∈ S) =
        Probability.avg (fun x : Fin 3 → F =>
          eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)) :=
    eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
      (a₀ := (0 : Fin 3 → F))
      (β := fun x : Fin 3 → F => RS97PlaneSet.Through (F := F) x)
      (fun x => RS97PlaneSet.through_card_eq (F := F) x (0 : Fin 3 → F))
      (fun sample : Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x => sample.2.1 ∈ S)
  calc
    Probability.avg (fun x : Fin 3 → F =>
        eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S))
        = eventProb (fun sample : Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x => sample.2.1 ∈ S) := hsigma.symm
    _ = eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) => sample.1 ∈ S) :=
          hreindex.symm
    _ = eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) := hprod

/--
Diagonal contribution in the same-point plane sampler, restricted to a plane
set `S`.  The dependence on `eventProb S` is needed for the
finite-list summation over permissible encodings.
-/
theorem rs97PlaneSetSamePointPair_mem_diag_le_mem_div_directionCard_dim3
    (S : Finset (RS97PlaneSet F 3)) :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      sample.2.1.1 ∈ S ∧ sample.2.1.1 = sample.2.2.1) ≤
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
        (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
  classical
  let : ∀ x : Fin 3 → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  let D : ℝ := Fintype.card (RS97PlaneDirection F 3)
  let fiberMass : (Fin 3 → F) → ℝ :=
    fun x => eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)
  have hsigma :
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        sample.2.1.1 ∈ S ∧ sample.2.1.1 = sample.2.2.1) =
        Probability.avg (fun x : Fin 3 → F =>
          eventProb (fun pair :
              RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
            pair.1.1 ∈ S ∧ pair.1.1 = pair.2.1)) :=
    eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
      (a₀ := (0 : Fin 3 → F))
      (β := fun x : Fin 3 → F =>
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x)
      (fun x => by
        rw [Fintype.card_prod, Fintype.card_prod,
          RS97PlaneSet.through_card_eq (F := F) x (0 : Fin 3 → F)])
      (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        sample.2.1.1 ∈ S ∧ sample.2.1.1 = sample.2.2.1)
  have hfiber :
      ∀ x : Fin 3 → F,
        eventProb (fun pair :
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          pair.1.1 ∈ S ∧ pair.1.1 = pair.2.1) ≤ fiberMass x / D := by
    intro x
    have hdiag :=
      eventProb_prod_diagonal_left_eq_eventProb_div_card
        (Ω := RS97PlaneSet.Through (F := F) x)
        (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)
    have hdiag' :
        eventProb (fun pair :
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          pair.1.1 ∈ S ∧ pair.1.1 = pair.2.1) =
          fiberMass x /
            (Fintype.card (RS97PlaneSet.Through (F := F) x) : ℝ) := by
      simpa [fiberMass, Subtype.ext_iff] using hdiag
    rw [hdiag']
    rw [RS97PlaneSet.through_card_eq_direction_card_dim3]
  have havg_div :
      Probability.avg (fun x : Fin 3 → F => fiberMass x / D) =
        Probability.avg fiberMass / D := by
    unfold Probability.avg
    rw [Finset.sum_div]
    ring_nf
    conv_rhs => rw [mul_comm]
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _hx
    ring
  calc
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      sample.2.1.1 ∈ S ∧ sample.2.1.1 = sample.2.2.1)
        = Probability.avg (fun x : Fin 3 → F =>
            eventProb (fun pair :
                RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
              pair.1.1 ∈ S ∧ pair.1.1 = pair.2.1)) := hsigma
    _ ≤ Probability.avg (fun x : Fin 3 → F => fiberMass x / D) :=
          Probability.avg_le_avg' hfiber
    _ = Probability.avg fiberMass / D := havg_div
    _ = eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
          (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
        rw [rs97PlaneSet_avg_through_mem_eq_eventProb_dim3 (F := F) S]

/--
The off-diagonal contribution of a plane set under the same-point sampler is
bounded by the independent plane-pair mass of the same set.
-/
theorem rs97PlaneSetSamePointPair_mem_ne_le_prod_mem_dim3
    (S : Finset (RS97PlaneSet F 3)) :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S ∧ sample.2.1.1 ≠ sample.2.2.1) ≤
      eventProb (fun pair : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        pair.1 ∈ S ∧ pair.2 ∈ S ∧ pair.1 ≠ pair.2) := by
  classical
  let FiberSample :=
    Σ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
      {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1}
  let baseEvent : RS97PlaneSet F 3 × RS97PlaneSet F 3 → Prop :=
    fun pq => pq.1 ∈ S ∧ pq.2 ∈ S ∧ pq.1 ≠ pq.2
  let fiberEvent : FiberSample → Prop :=
    fun sample => baseEvent sample.1
  have hreindex :
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S ∧ sample.2.1.1 ≠ sample.2.2.1) =
        eventProb fiberEvent := by
    refine Probability.eventProb_equiv
      (rs97PlaneSetSamePointPairFiberEquiv (F := F))
      (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S ∧ sample.2.1.1 ≠ sample.2.2.1)
      fiberEvent ?_
    intro sample
    rfl
  have hfiberCard :
      Fintype.card FiberSample =
        Fintype.card F * Fintype.card (RS97PlaneSet F 3 × RS97PlaneSet F 3) := by
    have hsame := samePointSample_card_eq_cardF_mul_pair_card (F := F)
    have hcongr :=
      Fintype.card_congr (rs97PlaneSetSamePointPairFiberEquiv (F := F))
    rw [← hcongr]
    exact hsame
  have hfiberEvent :
      ∀ pq : RS97PlaneSet F 3 × RS97PlaneSet F 3,
        Fintype.card
          {x : {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} //
            fiberEvent ⟨pq, x⟩} ≤
          if baseEvent pq then Fintype.card F else 0 := by
    intro pq
    by_cases hpq : baseEvent pq
    · simp [hpq]
      rcases hpq with ⟨_hP, _hQ, hne⟩
      by_cases hnonempty :
          Nonempty {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1}
      · rcases hnonempty with ⟨x⟩
        have hinter :
            (pq.1.chart : AffPlane F 3).intersectByLine
              (pq.2.chart : AffPlane F 3) := by
          by_contra hnot
          have heq :=
            rs97PlaneSetSamePoint_not_intersect_imp_pair_eq
              (F := F)
              (sample := ⟨x.1, (⟨pq.1, x.2.1⟩, ⟨pq.2, x.2.2⟩)⟩)
              hnot
          exact hne heq
        rcases hinter with ⟨ℓ, hline⟩
        have hcard_common :
            Fintype.card {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} =
              Fintype.card F := by
          convert commonPointFiber_card_eq_cardF_of_lineIntersection
            (F := F) (P := pq.1) (Q := pq.2) hline
        calc
          Fintype.card
              {x : {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} //
                fiberEvent ⟨pq, x⟩}
              ≤ Fintype.card {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} :=
                Fintype.card_subtype_le _
          _ = Fintype.card F := hcard_common
      · have : IsEmpty {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} :=
          not_nonempty_iff.mp hnonempty
        simp
    · simp [hpq]
      have :
          IsEmpty
            {x : {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1} //
              fiberEvent ⟨pq, x⟩} :=
        ⟨fun x => hpq x.2⟩
      simp
  have huncond :
      eventProb fiberEvent ≤ eventProb baseEvent := by
    refine eventProb_sigma_event_le_base_event_of_fiber_card_le
      (ι := RS97PlaneSet F 3 × RS97PlaneSet F 3)
      (β := fun pq : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
        {x : Fin 3 → F // x ∈ pq.1.1 ∧ x ∈ pq.2.1})
      (A := baseEvent)
      (E := fiberEvent)
      (N := Fintype.card F)
      (Fintype.card_pos_iff.mpr inferInstance)
      hfiberCard ?_
    intro pq
    exact hfiberEvent pq
  rw [hreindex]
  exact huncond

/--
Second-moment bound for a plane set `S` under the same-point sampler: the probability that both
sampled planes lie in `S` is at most the independent plane-pair probability plus the diagonal
overweight `eventProb S / #directions`.
-/
theorem rs97PlaneSetSamePointPair_mem_le_sq_add_mem_div_directionCard_dim3
    (S : Finset (RS97PlaneSet F 3)) :
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S) ≤
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) ^ (2 : ℕ) +
        eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
          (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
  classical
  let diag :
      (Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) → Prop :=
    fun sample => sample.2.1.1 ∈ S ∧ sample.2.1.1 = sample.2.2.1
  let offDiag :
      (Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x) → Prop :=
    fun sample => sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S ∧ sample.2.1.1 ≠ sample.2.2.1
  let μ := eventProb (fun P : RS97PlaneSet F 3 => P ∈ S)
  let D : ℝ := Fintype.card (RS97PlaneDirection F 3)
  have hcover :
      eventProb (fun sample :
          Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
        sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S) ≤
        eventProb (fun sample => diag sample ∨ offDiag sample) := by
    refine Probability.eventProb_mono ?_
    intro sample hsample
    by_cases heq : sample.2.1.1 = sample.2.2.1
    · exact Or.inl ⟨hsample.1, heq⟩
    · exact Or.inr ⟨hsample.1, hsample.2, heq⟩
  have hor :
      eventProb (fun sample => diag sample ∨ offDiag sample) ≤
        eventProb diag + eventProb offDiag :=
    Probability.eventProb_or_le diag offDiag
  have hdiag :
      eventProb diag ≤ μ / D := by
    simpa [diag, μ, D] using
      rs97PlaneSetSamePointPair_mem_diag_le_mem_div_directionCard_dim3
        (F := F) S
  have hoff :
      eventProb offDiag ≤ μ ^ (2 : ℕ) := by
    have hne :=
      rs97PlaneSetSamePointPair_mem_ne_le_prod_mem_dim3 (F := F) S
    have hne_to_prod :
        eventProb (fun pair : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          pair.1 ∈ S ∧ pair.2 ∈ S ∧ pair.1 ≠ pair.2) ≤
          eventProb (fun pair : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
            pair.1 ∈ S ∧ pair.2 ∈ S) := by
      exact Probability.eventProb_mono fun pair hpair => ⟨hpair.1, hpair.2.1⟩
    have hprod :
        eventProb (fun pair : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
          pair.1 ∈ S ∧ pair.2 ∈ S) = μ ^ (2 : ℕ) := by
      simpa [μ] using
        eventProb_two_independent_success_eq_sq
          (Ω := RS97PlaneSet F 3)
          (fun P : RS97PlaneSet F 3 => P ∈ S)
    calc
      eventProb offDiag
          ≤ eventProb (fun pair : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pair.1 ∈ S ∧ pair.2 ∈ S ∧ pair.1 ≠ pair.2) := by
            simpa [offDiag] using hne
      _ ≤ eventProb (fun pair : RS97PlaneSet F 3 × RS97PlaneSet F 3 =>
              pair.1 ∈ S ∧ pair.2 ∈ S) := hne_to_prod
      _ = μ ^ (2 : ℕ) := hprod
  calc
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S)
        ≤ eventProb (fun sample => diag sample ∨ offDiag sample) := hcover
    _ ≤ eventProb diag + eventProb offDiag := hor
    _ ≤ μ / D + μ ^ (2 : ℕ) := add_le_add hdiag hoff
    _ = μ ^ (2 : ℕ) + μ / D := by ring

/--
Second moment of the through-a-point plane-set density.  The same-point sampler
bound says exactly that this second moment is the square of the global plane
density, up to the diagonal overweight `μ / #directions`.
-/
theorem rs97PlaneSet_through_mem_secondMoment_le_sq_add_mem_div_directionCard_dim3
    (S : Finset (RS97PlaneSet F 3)) :
    Probability.avg (fun x : Fin 3 → F =>
      eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S) ^ (2 : ℕ)) ≤
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) ^ (2 : ℕ) +
        eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
          (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
  classical
  let : ∀ x : Fin 3 → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  let PairSample :=
    Σ x : Fin 3 → F,
      RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x
  let pairEvent : PairSample → Prop :=
    fun sample => sample.2.1.1 ∈ S ∧ sample.2.2.1 ∈ S
  have hsigma :
      eventProb pairEvent =
        Probability.avg (fun x : Fin 3 → F =>
          eventProb (fun pair :
              RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
            pair.1.1 ∈ S ∧ pair.2.1 ∈ S)) :=
    eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
      (a₀ := (0 : Fin 3 → F))
      (β := fun x : Fin 3 → F =>
        RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x)
      (fun x => by
        rw [Fintype.card_prod, Fintype.card_prod,
          RS97PlaneSet.through_card_eq (F := F) x (0 : Fin 3 → F)])
      pairEvent
  have hfiber :
      ∀ x : Fin 3 → F,
        eventProb (fun pair :
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          pair.1.1 ∈ S ∧ pair.2.1 ∈ S) =
        eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S) ^
          (2 : ℕ) := by
    intro x
    simpa using
      eventProb_two_independent_success_eq_sq
        (Ω := RS97PlaneSet.Through (F := F) x)
        (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)
  have havg :
      Probability.avg (fun x : Fin 3 → F =>
        eventProb (fun pair :
            RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          pair.1.1 ∈ S ∧ pair.2.1 ∈ S)) =
        Probability.avg (fun x : Fin 3 → F =>
          eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S) ^
            (2 : ℕ)) := by
    exact Probability.avg_eq_of_const hfiber
  have hsame :=
    rs97PlaneSetSamePointPair_mem_le_sq_add_mem_div_directionCard_dim3
      (F := F) S
  calc
    Probability.avg (fun x : Fin 3 → F =>
      eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S) ^ (2 : ℕ))
        = eventProb pairEvent := by rw [← havg, ← hsigma]
    _ ≤ eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) ^ (2 : ℕ) +
        eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
          (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
          simpa [pairEvent, PairSample] using hsame

/--
Variance of the through-a-point plane-set density.  This is the sampler-mixing
form used by the centered Cauchy incidence estimate.
-/
theorem rs97PlaneSet_through_mem_centeredSecond_le_mem_div_directionCard_dim3
    (S : Finset (RS97PlaneSet F 3)) :
    Probability.avg (fun x : Fin 3 → F =>
      (eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S) -
        eventProb (fun P : RS97PlaneSet F 3 => P ∈ S)) ^ (2 : ℕ)) ≤
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
        (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
  classical
  let Z : (Fin 3 → F) → ℝ :=
    fun x => eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)
  let μ : ℝ := eventProb (fun P : RS97PlaneSet F 3 => P ∈ S)
  have hmean : Probability.avg Z = μ := by
    simpa [Z, μ] using rs97PlaneSet_avg_through_mem_eq_eventProb_dim3
      (F := F) S
  have hsecond :
      Probability.avg (fun x : Fin 3 → F => Z x ^ (2 : ℕ)) ≤
        μ ^ (2 : ℕ) + μ /
          (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
    simpa [Z, μ] using
      rs97PlaneSet_through_mem_secondMoment_le_sq_add_mem_div_directionCard_dim3
        (F := F) S
  have hcenter_eq :
      Probability.avg (fun x : Fin 3 → F => (Z x - μ) ^ (2 : ℕ)) =
        Probability.avg (fun x : Fin 3 → F => Z x ^ (2 : ℕ)) - μ ^ (2 : ℕ) := by
    unfold Probability.avg
    have hcard_ne : (Fintype.card (Fin 3 → F) : ℝ) ≠ 0 := ne_of_gt
      (by exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card (Fin 3 → F)) :
        (0 : ℝ) < (Fintype.card (Fin 3 → F) : ℝ))
    have hsum_mean : (∑ x : Fin 3 → F, Z x) / (Fintype.card (Fin 3 → F) : ℝ) = μ := by
      exact hmean
    have hsum_expand :
        (∑ x : Fin 3 → F, (Z x - μ) ^ (2 : ℕ)) =
          (∑ x : Fin 3 → F, Z x ^ (2 : ℕ)) -
            2 * μ * (∑ x : Fin 3 → F, Z x) +
              (Fintype.card (Fin 3 → F) : ℝ) * μ ^ (2 : ℕ) := by
      calc
        (∑ x : Fin 3 → F, (Z x - μ) ^ (2 : ℕ))
            = ∑ x : Fin 3 → F,
                (Z x ^ (2 : ℕ) - 2 * μ * Z x + μ ^ (2 : ℕ)) := by
              refine Finset.sum_congr rfl ?_
              intro x _hx
              ring
        _ = (∑ x : Fin 3 → F, Z x ^ (2 : ℕ)) -
              2 * μ * (∑ x : Fin 3 → F, Z x) +
                (Fintype.card (Fin 3 → F) : ℝ) * μ ^ (2 : ℕ) := by
              rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
                nsmul_eq_mul]
    rw [hsum_expand]
    field_simp [hcard_ne] at hsum_mean ⊢
    rw [hsum_mean]
    ring
  calc
    Probability.avg (fun x : Fin 3 → F =>
      (eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S) -
        eventProb (fun P : RS97PlaneSet F 3 => P ∈ S)) ^ (2 : ℕ))
        = Probability.avg (fun x : Fin 3 → F => (Z x - μ) ^ (2 : ℕ)) := by rfl
    _ = Probability.avg (fun x : Fin 3 → F => Z x ^ (2 : ℕ)) - μ ^ (2 : ℕ) := hcenter_eq
    _ ≤ μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
          nlinarith

/--
Point-plane incidence mixing for the `S₂` plane sampler in dimension three. For a plane set `S`
and point set `A`, the incidence probability is at most the product of the two densities plus
the square-root variance error coming from the same-point second moment.
-/
theorem rs97PlaneSet_planePoint_incidence_le_mul_add_centeredError_dim3
    (S : Finset (RS97PlaneSet F 3)) (A : Finset (Fin 3 → F)) :
    eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
      sample.1 ∈ S ∧ ((sample.1.chart : AffPlane F 3).pointAt sample.2) ∈ A) ≤
      eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) *
        eventProb (fun x : Fin 3 → F => x ∈ A) +
          Real.sqrt (2 * eventProb (fun x : Fin 3 → F => x ∈ A)) *
            Real.sqrt
              (eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
                (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
  classical
  let : ∀ x : Fin 3 → F, Nonempty (RS97PlaneSet.Through (F := F) x) :=
    fun x => RS97PlaneSet.through_nonempty (F := F) x
  let Z : (Fin 3 → F) → ℝ :=
    fun x => eventProb (fun P : RS97PlaneSet.Through (F := F) x => P.1 ∈ S)
  let μ : ℝ := eventProb (fun P : RS97PlaneSet F 3 => P ∈ S)
  let ν : ℝ := eventProb (fun x : Fin 3 → F => x ∈ A)
  have hreindex :
      eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
        sample.1 ∈ S ∧ ((sample.1.chart : AffPlane F 3).pointAt sample.2) ∈ A) =
        eventProb (fun sample : Σ x : Fin 3 → F,
            RS97PlaneSet.Through (F := F) x =>
          sample.1 ∈ A ∧ sample.2.1 ∈ S) := by
    refine Probability.eventProb_equiv
      (RS97PlaneSet.planePointIncidenceEquiv (F := F))
      (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
        sample.1 ∈ S ∧ ((sample.1.chart : AffPlane F 3).pointAt sample.2) ∈ A)
      (fun sample : Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x =>
        sample.1 ∈ A ∧ sample.2.1 ∈ S) ?_
    intro sample
    constructor
    · intro h
      exact ⟨h.2, h.1⟩
    · intro h
      exact ⟨h.2, h.1⟩
  have hsigma :
      eventProb (fun sample : Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x =>
        sample.1 ∈ A ∧ sample.2.1 ∈ S) =
        Probability.avg (fun x : Fin 3 → F =>
          eventProb (fun P : RS97PlaneSet.Through (F := F) x =>
            x ∈ A ∧ P.1 ∈ S)) :=
    eventProb_sigma_eq_avg_eventProb_of_fiber_card_const
      (a₀ := (0 : Fin 3 → F))
      (β := fun x : Fin 3 → F => RS97PlaneSet.Through (F := F) x)
      (fun x => RS97PlaneSet.through_card_eq (F := F) x (0 : Fin 3 → F))
      (fun sample : Σ x : Fin 3 → F,
        RS97PlaneSet.Through (F := F) x =>
        sample.1 ∈ A ∧ sample.2.1 ∈ S)
  have hfiber :
      ∀ x : Fin 3 → F,
        eventProb (fun P : RS97PlaneSet.Through (F := F) x =>
          x ∈ A ∧ P.1 ∈ S) =
        Probability.propIndicator (x ∈ A) * Z x := by
    intro x
    by_cases hx : x ∈ A
    · simp [Z, Probability.propIndicator, hx]
    · have hfalse :
          (fun P : RS97PlaneSet.Through (F := F) x => x ∈ A ∧ P.1 ∈ S) =
            fun _P => False := by
        funext P
        apply propext
        constructor
        · intro h
          exact hx h.1
        · intro h
          exact False.elim h
      rw [hfalse, Probability.eventProb_false]
      simp [Probability.propIndicator, hx, Z]
  have havg :
      Probability.avg (fun x : Fin 3 → F =>
        eventProb (fun P : RS97PlaneSet.Through (F := F) x =>
          x ∈ A ∧ P.1 ∈ S)) =
        Probability.avg (fun x : Fin 3 → F => Probability.propIndicator (x ∈ A) * Z x) :=
    Probability.avg_eq_of_const hfiber
  have hmean : Probability.avg Z = μ := by
    simpa [Z, μ] using rs97PlaneSet_avg_through_mem_eq_eventProb_dim3
      (F := F) S
  have hvar :
      Probability.avg (fun x : Fin 3 → F => (Z x - μ) ^ (2 : ℕ)) ≤
        μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
    simpa [Z, μ] using
      rs97PlaneSet_through_mem_centeredSecond_le_mem_div_directionCard_dim3
        (F := F) S
  have hvar_target_nonneg :
      0 ≤ μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ) := by
    have hμ_nonneg : 0 ≤ μ := by
      dsimp [μ]
      exact Probability.eventProb_nonneg _
    have hD_nonneg : 0 ≤ (Fintype.card (RS97PlaneDirection F 3) : ℝ) :=
      Nat.cast_nonneg _
    exact div_nonneg hμ_nonneg hD_nonneg
  have hfinite :=
    uniformAvg_indicator_mul_le_eventProb_mul_avg_add_centeredError
      (fun x : Fin 3 → F => x ∈ A) Z
  have hsqrt_var :
      Real.sqrt (Probability.avg (fun x : Fin 3 → F => (Z x - Probability.avg Z) ^ (2 : ℕ))) ≤
        Real.sqrt (μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
    rw [hmean]
    exact Real.sqrt_le_sqrt hvar
  calc
    eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
      sample.1 ∈ S ∧ ((sample.1.chart : AffPlane F 3).pointAt sample.2) ∈ A)
        = Probability.avg (fun x : Fin 3 → F => Probability.propIndicator (x ∈ A) * Z x) := by
          rw [hreindex, hsigma, havg]
    _ ≤ ν * Probability.avg Z +
          Real.sqrt (2 * ν) *
            Real.sqrt (Probability.avg (fun x : Fin 3 → F =>
              (Z x - Probability.avg Z) ^ (2 : ℕ))) := by
          simpa [ν] using hfinite
    _ ≤ ν * μ +
          Real.sqrt (2 * ν) *
            Real.sqrt (μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
          rw [hmean]
          have hsqrt_var_mu :
              Real.sqrt (Probability.avg (fun x : Fin 3 → F => (Z x - μ) ^ (2 : ℕ))) ≤
                Real.sqrt (μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
            simpa [hmean] using hsqrt_var
          have hmul :
              Real.sqrt (2 * ν) *
                  Real.sqrt (Probability.avg (fun x : Fin 3 → F => (Z x - μ) ^ (2 : ℕ))) ≤
                Real.sqrt (2 * ν) *
                  Real.sqrt (μ / (Fintype.card (RS97PlaneDirection F 3) : ℝ)) :=
            mul_le_mul_of_nonneg_left hsqrt_var_mu (Real.sqrt_nonneg _)
          nlinarith
    _ = eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) *
          eventProb (fun x : Fin 3 → F => x ∈ A) +
            Real.sqrt (2 * eventProb (fun x : Fin 3 → F => x ∈ A)) *
              Real.sqrt
                (eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
                  (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
          ring

/-- The finite list of `delta`-permissible global encodings for a plane table. -/
def rs97PlaneSetPermissibleEncodingFinset {d r : ℕ}
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    Finset (RS97Encoding F d r) := by
  classical
  exact Finset.univ.filter (fun g : RS97Encoding F d r =>
    rs97PlaneSetTPermissible Tplane delta g)

/--
The probability that a random plane restricts to both encodings `g` and `h` is at most the
probability that `g` and `h` agree at a random point: a random point of such a plane is a point
of agreement.
-/
theorem eventProb_rs97PlaneSet_restrictsTo_both_le_mvAgreementProb {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    (g h : RS97Encoding F d r) :
    eventProb (fun P : RS97PlaneSet F d =>
      P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h) ≤
      mvAgreementProb (g : MvPolynomial (Fin d) F)
        (h : MvPolynomial (Fin d) F) := by
  classical
  let Q : RS97PlaneSet F d → Prop :=
    fun P => P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h
  calc
    eventProb (fun P : RS97PlaneSet F d =>
        P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h)
        = eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
            Q sample.1) := by
          rw [eventProb_prod_fst (β := Fin 2 → F) Q]
    _ ≤ eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
          MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
              (g : MvPolynomial (Fin d) F) =
            MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
              (h : MvPolynomial (Fin d) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          rcases hsample with ⟨hg, hh⟩
          have hgeval := hg sample.2
          have hheval := hh sample.2
          exact hgeval.trans hheval.symm
    _ = mvAgreementProb (g : MvPolynomial (Fin d) F)
          (h : MvPolynomial (Fin d) F) := by
          simpa [mvAgreementProb] using
            RS97PlaneSet.planePointSample_pointAt_eventProb_eq
              (F := F)
              (fun x : Fin d → F =>
                MvPolynomial.eval x (g : MvPolynomial (Fin d) F) =
                  MvPolynomial.eval x (h : MvPolynomial (Fin d) F))

/-- The `d = 3` case of `eventProb_rs97PlaneSet_restrictsTo_both_le_mvAgreementProb`. -/
theorem eventProb_rs97PlaneSet_restrictsTo_both_le_mvAgreementProb_dim3 {r : ℕ}
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (g h : RS97Encoding F 3 r) :
    eventProb (fun P : RS97PlaneSet F 3 =>
      P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h) ≤
      mvAgreementProb (g : MvPolynomial (Fin 3) F)
        (h : MvPolynomial (Fin 3) F) := by
  classical
  let Q : RS97PlaneSet F 3 → Prop :=
    fun P => P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h
  calc
    eventProb (fun P : RS97PlaneSet F 3 =>
        P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h)
        = eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
            Q sample.1) := by
          rw [eventProb_prod_fst (β := Fin 2 → F) Q]
    _ ≤ eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
          MvPolynomial.eval ((sample.1.chart : AffPlane F 3).pointAt sample.2)
              (g : MvPolynomial (Fin 3) F) =
            MvPolynomial.eval ((sample.1.chart : AffPlane F 3).pointAt sample.2)
              (h : MvPolynomial (Fin 3) F)) := by
          refine Probability.eventProb_mono ?_
          intro sample hsample
          rcases hsample with ⟨hg, hh⟩
          have hgeval := hg sample.2
          have hheval := hh sample.2
          exact hgeval.trans hheval.symm
    _ = mvAgreementProb (g : MvPolynomial (Fin 3) F)
          (h : MvPolynomial (Fin 3) F) := by
          simpa [mvAgreementProb] using
            RS97PlaneSet.planePointSample_pointAt_eventProb_eq_dim3
              (F := F)
              (fun x : Fin 3 → F =>
                MvPolynomial.eval x (g : MvPolynomial (Fin 3) F) =
                  MvPolynomial.eval x (h : MvPolynomial (Fin 3) F))

/-- The `d = 3` case of `eventProb_rs97PlaneSet_restrictsTo_both_le_degree_div_card`. -/
theorem eventProb_rs97PlaneSet_restrictsTo_both_le_degree_div_card_dim3 {r : ℕ}
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    {g h : RS97Encoding F 3 r} (hne : g ≠ h) :
    eventProb (fun P : RS97PlaneSet F 3 =>
      P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  have hpoly_ne :
      (g : MvPolynomial (Fin 3) F) ≠ (h : MvPolynomial (Fin 3) F) := by
    intro hpoly
    exact hne (Subtype.ext hpoly)
  exact
    (eventProb_rs97PlaneSet_restrictsTo_both_le_mvAgreementProb_dim3
      Tplane g h).trans
      (mv_distinct_agree_prob_le
        (g : MvPolynomial (Fin 3) F) (h : MvPolynomial (Fin 3) F)
        r g.property h.property hpoly_ne)

/--
Distinct degree-`≤ r` encodings `g ≠ h` cannot both explain many planes: the probability that a
random plane restricts to both is at most the Reed–Muller collision bound `r / |F|`.
-/
theorem eventProb_rs97PlaneSet_restrictsTo_both_le_degree_div_card {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {g h : RS97Encoding F d r} (hne : g ≠ h) :
    eventProb (fun P : RS97PlaneSet F d =>
      P.restrictsTo Tplane g ∧ P.restrictsTo Tplane h) ≤
      (r : ℝ) / (Fintype.card F : ℝ) := by
  have hpoly_ne :
      (g : MvPolynomial (Fin d) F) ≠ (h : MvPolynomial (Fin d) F) := by
    intro hpoly
    exact hne (Subtype.ext hpoly)
  exact
    (eventProb_rs97PlaneSet_restrictsTo_both_le_mvAgreementProb
      Tplane g h).trans
      (mv_distinct_agree_prob_le
        (g : MvPolynomial (Fin d) F) (h : MvPolynomial (Fin d) F)
        r g.property h.property hpoly_ne)

/--
Plotkin bound for the list of `delta`-permissible encodings of a plane table: when
`r / |F| ≤ delta² / 4`, there are at most `2 / delta` of them.
-/
theorem rs97PlaneSetPermissibleEncodingFinset_card_le_two_div_delta {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4) :
    ((rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta).card : ℝ) ≤
      2 / delta := by
  classical
  exact
    Codes.HadLintest.heavy_event_list_card_le_two_div_tau_of_pairwise
      (s := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta)
      (P := fun g : RS97Encoding F d r =>
        fun P : RS97PlaneSet F d => P.restrictsTo Tplane g)
      hdelta_pos hfield
      (by
        intro g hg
        exact (Finset.mem_filter.mp hg).2)
      (by
        intro g h hg hh hne
        exact eventProb_rs97PlaneSet_restrictsTo_both_le_degree_div_card
          Tplane hne)

/--
Support packing for `delta`-permissible encodings. Under the hypothesis `r / |F| ≤ delta² / 4`
of the Plotkin bound, the plane-support probabilities of all permissible encodings sum to at
most `2`.

This is the second-moment ingredient of the linear Theorem 7 argument. A single permissible
encoding need not carry linear accepted plane-point mass, so the argument sums over all of
them.
-/
theorem rs97PlaneSetPermissibleEncodingFinset_support_sum_le_two {d r : ℕ}
    [Nonempty (RS97PlaneSet F d)]
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4) :
    (∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
        rs97PlaneSetEncodingSupportFraction Tplane g) ≤ 2 := by
  classical
  let L := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta
  let P : RS97Encoding F d r → RS97PlaneSet F d → Prop :=
    fun g P => P.restrictsTo Tplane g
  let S : ℝ := ∑ g ∈ L, eventProb (P g)
  let μ : ℝ := (r : ℝ) / (Fintype.card F : ℝ)
  let Pair : ℝ :=
    ∑ p ∈ L.offDiag, eventProb (fun P0 : RS97PlaneSet F d => P p.1 P0 ∧ P p.2 P0)
  have hcard :=
    rs97PlaneSetPermissibleEncodingFinset_card_le_two_div_delta
      (r := r) Tplane hdelta_pos hfield
  have hcard_delta : (L.card : ℝ) * delta ≤ 2 := by
    have hcard' : (L.card : ℝ) ≤ 2 / delta := by
      simpa [L] using hcard
    exact (le_div_iff₀ hdelta_pos).mp hcard'
  have hpair_sum : Pair ≤ (L.offDiag.card : ℝ) * μ := by
    dsimp [Pair, μ, P]
    calc
      (∑ p ∈ L.offDiag,
          eventProb (fun P0 : RS97PlaneSet F d =>
            P0.restrictsTo Tplane p.1 ∧ P0.restrictsTo Tplane p.2))
          ≤ ∑ _p ∈ L.offDiag, ((r : ℝ) / (Fintype.card F : ℝ)) := by
            apply Finset.sum_le_sum
            intro p hp
            have hp' := Finset.mem_offDiag.1 hp
            exact eventProb_rs97PlaneSet_restrictsTo_both_le_degree_div_card
              Tplane hp'.2.2
      _ = (L.offDiag.card : ℝ) * ((r : ℝ) / (Fintype.card F : ℝ)) := by
            simp [nsmul_eq_mul]
  have hoff :
      (L.offDiag.card : ℝ) = (L.card : ℝ) * ((L.card : ℝ) - 1) := by
    rw [Finset.offDiag_card]
    rw [Nat.cast_sub]
    · rw [Nat.cast_mul]
      ring
    · exact Nat.le_mul_self L.card
  have hpair_le_one : Pair ≤ 1 := by
    have hL_nonneg : 0 ≤ (L.card : ℝ) := by positivity
    have hδ_nonneg : 0 ≤ delta := le_of_lt hdelta_pos
    have hLδ_nonneg : 0 ≤ (L.card : ℝ) * delta := mul_nonneg hL_nonneg hδ_nonneg
    have hLδ_sq : ((L.card : ℝ) * delta) ^ (2 : ℕ) ≤ 4 := by
      nlinarith [hLδ_nonneg, sq_nonneg (2 - (L.card : ℝ) * delta), hcard_delta]
    have hdiag_le_sq :
        (L.card : ℝ) * ((L.card : ℝ) - 1) ≤ (L.card : ℝ) ^ (2 : ℕ) := by
      nlinarith [hL_nonneg]
    have hdiag_nonneg : 0 ≤ (L.card : ℝ) * ((L.card : ℝ) - 1) := by
      rw [← hoff]
      positivity
    have hμ_le : μ ≤ delta ^ (2 : ℕ) / 4 := by
      simpa [μ] using hfield
    have hdiag_mul :
        (L.card : ℝ) * ((L.card : ℝ) - 1) * μ ≤
          (L.card : ℝ) * ((L.card : ℝ) - 1) * (delta ^ (2 : ℕ) / 4) :=
      mul_le_mul_of_nonneg_left hμ_le hdiag_nonneg
    have hdiag_delta :
        (L.card : ℝ) * ((L.card : ℝ) - 1) * (delta ^ (2 : ℕ) / 4) ≤ 1 := by
      nlinarith [hdiag_le_sq, hLδ_sq, sq_nonneg delta]
    calc
      Pair ≤ (L.offDiag.card : ℝ) * μ := hpair_sum
      _ = (L.card : ℝ) * ((L.card : ℝ) - 1) * μ := by rw [hoff]
      _ ≤ (L.card : ℝ) * ((L.card : ℝ) - 1) * (delta ^ (2 : ℕ) / 4) :=
        hdiag_mul
      _ ≤ 1 := hdiag_delta
  have hsecond :=
    Codes.HadLintest.sum_eventProb_sq_le_single_add_pair_sum
      (s := L) (P := P)
  have hS_sq : S ^ (2 : ℕ) ≤ S + 1 := by
    dsimp [S, Pair] at hsecond hpair_le_one
    nlinarith
  have hS_le_two : S ≤ 2 := by
    by_contra hnot
    have hgt : 2 < S := not_le.mp hnot
    nlinarith
  simpa [S, P, L, rs97PlaneSetEncodingSupportFraction] using hS_le_two

/--
The square-root support envelope for the permissible encodings.  This is the
Cauchy-Schwarz summation form needed after applying a variance/mixing estimate
to each fixed permissible encoding.
-/
theorem rs97PlaneSetPermissibleEncodingFinset_sqrt_support_sum_le_two_div_sqrt_delta
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4) :
    (∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
        Real.sqrt (rs97PlaneSetEncodingSupportFraction Tplane g)) ≤
      2 / Real.sqrt delta := by
  classical
  let L := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta
  let support : RS97Encoding F d r → ℝ :=
    fun g => rs97PlaneSetEncodingSupportFraction Tplane g
  have hcard :=
    rs97PlaneSetPermissibleEncodingFinset_card_le_two_div_delta
      (r := r) Tplane hdelta_pos hfield
  have hcard' : (L.card : ℝ) ≤ 2 / delta := by
    simpa [L] using hcard
  have hsupport_sum :
      (∑ g ∈ L, support g) ≤ 2 := by
    simpa [L, support] using
      rs97PlaneSetPermissibleEncodingFinset_support_sum_le_two
        (r := r) Tplane hdelta_pos hfield
  have hsupport_nonneg : ∀ g, 0 ≤ support g := by
    intro g
    exact Probability.eventProb_nonneg _
  have hsum_support_nonneg : 0 ≤ ∑ g ∈ L, support g :=
    Finset.sum_nonneg fun g _hg => hsupport_nonneg g
  have hcs :=
    sq_sum_le_card_mul_sum_sq
      (s := L) (f := fun g : RS97Encoding F d r => Real.sqrt (support g))
  have hsquares :
      (∑ g ∈ L, (Real.sqrt (support g)) ^ (2 : ℕ)) =
        ∑ g ∈ L, support g := by
    apply Finset.sum_congr rfl
    intro g _hg
    exact Real.sq_sqrt (hsupport_nonneg g)
  have htwo_div_nonneg : 0 ≤ 2 / delta := by positivity
  have hmul :
      (L.card : ℝ) * (∑ g ∈ L, support g) ≤ (2 / delta) * 2 :=
    mul_le_mul hcard' hsupport_sum hsum_support_nonneg htwo_div_nonneg
  have hsq :
      (∑ g ∈ L, Real.sqrt (support g)) ^ (2 : ℕ) ≤
        (2 / Real.sqrt delta) ^ (2 : ℕ) := by
    have hsqrt_pos : 0 < Real.sqrt delta := Real.sqrt_pos.mpr hdelta_pos
    have htarget :
        (2 / Real.sqrt delta) ^ (2 : ℕ) = 4 / delta := by
      field_simp [ne_of_gt hsqrt_pos]
      rw [Real.sq_sqrt (le_of_lt hdelta_pos)]
      ring
    calc
      (∑ g ∈ L, Real.sqrt (support g)) ^ (2 : ℕ)
          ≤ (L.card : ℝ) * ∑ g ∈ L, (Real.sqrt (support g)) ^ (2 : ℕ) := hcs
      _ = (L.card : ℝ) * (∑ g ∈ L, support g) := by rw [hsquares]
      _ ≤ (2 / delta) * 2 := hmul
      _ = 4 / delta := by ring
      _ = (2 / Real.sqrt delta) ^ (2 : ℕ) := htarget.symm
  have hleft_nonneg :
      0 ≤ ∑ g ∈ L, Real.sqrt (support g) :=
    Finset.sum_nonneg fun g _hg => Real.sqrt_nonneg _
  have hright_nonneg : 0 ≤ 2 / Real.sqrt delta := by positivity
  have hmain := (sq_le_sq₀ hleft_nonneg hright_nonneg).mp hsq
  simpa [L, support] using hmain

/--
Fixed-label accepted mass is exactly a plane/point incidence event: the sampled
plane lies in the support of `g` and the sampled point lies in the point-table
agreement set of `g`.  The `S₂` plane-point mixing estimate
`rs97PlaneSet_planePoint_incidence_le_mul_add_centeredError_dim3` is applied to this event.
-/
theorem rs97PlaneSetPlanePointAcceptedByEncodingProb_eq_support_pointAgreement_incidence
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) :
    PCP.RazSafra.rs97PlaneSetPlanePointAcceptedByEncodingProb
        (r := r) Tpoint Tplane delta g =
      eventProb (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
        rs97PlaneSetTPermissible Tplane delta g ∧
          sample.1.restrictsTo Tplane g ∧
            Tpoint ((sample.1.chart : AffPlane F d).pointAt sample.2) =
              MvPolynomial.eval ((sample.1.chart : AffPlane F d).pointAt sample.2)
                (g : MvPolynomial (Fin d) F)) := by
  classical
  unfold PCP.RazSafra.rs97PlaneSetPlanePointAcceptedByEncodingProb
  congr 1
  funext sample
  apply propext
  constructor
  · intro hsample
    exact ⟨hsample.2.1, hsample.2.2,
      rs97PlaneSetPlanePointAcceptedByEncoding_imp_pointAgreement hsample⟩
  · intro hsample
    rcases hsample with ⟨hperm, hrestrict, hagree⟩
    exact ⟨(rs97PlaneSetPlanePointAccepts_iff_pointAgreement_of_restrictsTo
      hrestrict).mpr hagree, hperm, hrestrict⟩

/--
Fixed-label incidence bound. The accepted mass carried by one encoding is at most the product of
its plane support and its point agreement, plus the same-point variance error of the `S₂`
sampler.
-/
theorem rs97PlaneSetPlanePointAcceptedByEncodingProb_le_support_mul_pointAgreement_add_error_dim3
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F 3 r) :
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g ≤
      rs97PlaneSetEncodingSupportFraction Tplane g * pointAgreementFraction Tpoint g +
        Real.sqrt (2 * pointAgreementFraction Tpoint g) *
          Real.sqrt
            (rs97PlaneSetEncodingSupportFraction Tplane g /
              (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
  classical
  let S : Finset (RS97PlaneSet F 3) :=
    Finset.univ.filter (fun P : RS97PlaneSet F 3 => P.restrictsTo Tplane g)
  let A : Finset (Fin 3 → F) :=
    Finset.univ.filter (fun x : Fin 3 → F =>
      Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin 3) F))
  have hdrop :
      rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g ≤
        eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
          sample.1 ∈ S ∧
            ((sample.1.chart : AffPlane F 3).pointAt sample.2) ∈ A) := by
    rw [rs97PlaneSetPlanePointAcceptedByEncodingProb_eq_support_pointAgreement_incidence
      (r := r) Tpoint Tplane delta g]
    refine Probability.eventProb_mono ?_
    intro sample hsample
    exact ⟨by simpa [S] using hsample.2.1,
      by simpa [A] using hsample.2.2⟩
  have hinc :=
    rs97PlaneSet_planePoint_incidence_le_mul_add_centeredError_dim3
      (F := F) S A
  calc
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g
        ≤ eventProb (fun sample : RS97PlaneSet F 3 × (Fin 2 → F) =>
          sample.1 ∈ S ∧
            ((sample.1.chart : AffPlane F 3).pointAt sample.2) ∈ A) := hdrop
    _ ≤ eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) *
          eventProb (fun x : Fin 3 → F => x ∈ A) +
            Real.sqrt (2 * eventProb (fun x : Fin 3 → F => x ∈ A)) *
              Real.sqrt
                (eventProb (fun P : RS97PlaneSet F 3 => P ∈ S) /
                  (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := hinc
    _ = rs97PlaneSetEncodingSupportFraction Tplane g *
          pointAgreementFraction Tpoint g +
            Real.sqrt (2 * pointAgreementFraction Tpoint g) *
              Real.sqrt
                (rs97PlaneSetEncodingSupportFraction Tplane g /
                  (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
          simp [S, A, rs97PlaneSetEncodingSupportFraction, pointAgreementFraction]

/-- Non-permissible encodings carry no accepted mass. -/
theorem rs97PlaneSetPlanePointAcceptedByEncodingProb_eq_zero_of_not_permissible
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ)
    (g : RS97Encoding F d r) (hnot : ¬ rs97PlaneSetTPermissible Tplane delta g) :
    rs97PlaneSetPlanePointAcceptedByEncodingProb (r := r) Tpoint Tplane delta g = 0 := by
  classical
  unfold rs97PlaneSetPlanePointAcceptedByEncodingProb
    rs97PlaneSetPlanePointAcceptedByEncoding
  have hfalse :
      (fun sample : RS97PlaneSet F d × (Fin 2 → F) =>
        rs97PlaneSetPlanePointAccepts Tpoint Tplane sample ∧
          rs97PlaneSetTPermissible Tplane delta g ∧
            sample.1.restrictsTo Tplane g) =
        fun _sample => False := by
    funext sample
    apply propext
    constructor
    · intro hsample
      exact hnot hsample.2.1
    · intro hsample
      exact False.elim hsample
  rw [hfalse, Probability.eventProb_false]

/--
The supported accepted mass is bounded by summing only over the finite
permissible list; labels outside the list carry zero accepted mass.
-/
theorem rs97PlaneSetPlanePointSupportedAcceptProb_le_sum_permissible_acceptedByEncodingProb
    {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta ≤
      ∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
        rs97PlaneSetPlanePointAcceptedByEncodingProb
          (r := r) Tpoint Tplane delta g := by
  classical
  let L := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta
  let mass : RS97Encoding F d r → ℝ :=
    fun g => rs97PlaneSetPlanePointAcceptedByEncodingProb
      (r := r) Tpoint Tplane delta g
  have hbase :=
    rs97PlaneSetPlanePointSupportedAcceptProb_le_sum_acceptedByEncodingProb
      (r := r) Tpoint Tplane delta
  have hfull_to_filter :
      (∑ g : RS97Encoding F d r, mass g) = ∑ g ∈ L, mass g := by
    calc
      (∑ g : RS97Encoding F d r, mass g)
          = ∑ g : RS97Encoding F d r,
              if rs97PlaneSetTPermissible Tplane delta g then mass g else 0 := by
            apply Finset.sum_congr rfl
            intro g _hg
            by_cases hperm : rs97PlaneSetTPermissible Tplane delta g
            · simp [hperm]
            · have hzero :
                  mass g = 0 := by
                simpa [mass] using
                  rs97PlaneSetPlanePointAcceptedByEncodingProb_eq_zero_of_not_permissible
                    (r := r) Tpoint Tplane delta g hperm
              simp [hperm, hzero]
      _ = ∑ g ∈ L, mass g := by
            dsimp [L, rs97PlaneSetPermissibleEncodingFinset]
            rw [Finset.sum_filter]
  calc
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta
        ≤ ∑ g : RS97Encoding F d r,
            rs97PlaneSetPlanePointAcceptedByEncodingProb
              (r := r) Tpoint Tplane delta g := hbase
    _ = ∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
          rs97PlaneSetPlanePointAcceptedByEncodingProb
            (r := r) Tpoint Tplane delta g := by
          simpa [L, mass] using hfull_to_filter

/--
Summed fixed-label incidence bound over the permissible list, before substituting
the support-packing and square-root-support estimates.
-/
theorem rs97PlaneSetPlanePointSupportedAcceptProb_le_sum_incidenceBounds_dim3
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta ≤
      (∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
        rs97PlaneSetEncodingSupportFraction Tplane g *
          pointAgreementFraction Tpoint g) +
        ∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
          Real.sqrt (2 * pointAgreementFraction Tpoint g) *
            Real.sqrt
              (rs97PlaneSetEncodingSupportFraction Tplane g /
                (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
  classical
  let L := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta
  let mass : RS97Encoding F 3 r → ℝ :=
    fun g => rs97PlaneSetPlanePointAcceptedByEncodingProb
      (r := r) Tpoint Tplane delta g
  let main : RS97Encoding F 3 r → ℝ :=
    fun g => rs97PlaneSetEncodingSupportFraction Tplane g *
      pointAgreementFraction Tpoint g
  let err : RS97Encoding F 3 r → ℝ :=
    fun g =>
      Real.sqrt (2 * pointAgreementFraction Tpoint g) *
        Real.sqrt
          (rs97PlaneSetEncodingSupportFraction Tplane g /
            (Fintype.card (RS97PlaneDirection F 3) : ℝ))
  have hsum :=
    rs97PlaneSetPlanePointSupportedAcceptProb_le_sum_permissible_acceptedByEncodingProb
      (r := r) Tpoint Tplane delta
  have hpoint :
      ∀ g ∈ L, mass g ≤ main g + err g := by
    intro g _hg
    exact
      rs97PlaneSetPlanePointAcceptedByEncodingProb_le_support_mul_pointAgreement_add_error_dim3
        (r := r) Tpoint Tplane delta g
  have hsum_bound :
      (∑ g ∈ L, mass g) ≤ ∑ g ∈ L, (main g + err g) :=
    Finset.sum_le_sum hpoint
  calc
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta
        ≤ ∑ g ∈ L, mass g := by simpa [L, mass] using hsum
    _ ≤ ∑ g ∈ L, (main g + err g) := hsum_bound
    _ = (∑ g ∈ L, main g) + ∑ g ∈ L, err g := by
          rw [Finset.sum_add_distrib]
    _ = (∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
          rs97PlaneSetEncodingSupportFraction Tplane g *
            pointAgreementFraction Tpoint g) +
          ∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
            Real.sqrt (2 * pointAgreementFraction Tpoint g) *
              Real.sqrt
                (rs97PlaneSetEncodingSupportFraction Tplane g /
                  (Fintype.card (RS97PlaneDirection F 3) : ℝ)) := by
          rfl

/--
The existential point-explanation event is bounded by the sum of point
agreements over the finite permissible list.
-/
theorem rs97PlaneSetPointExplainedByPermissibleProb_le_sum_pointAgreement {d r : ℕ}
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) (delta : ℝ) :
    rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta ≤
      ∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
        pointAgreementFraction Tpoint g := by
  classical
  have hunion :=
    Probability.eventProb_exists_le_sum
      (Ω := Fin d → F) (ι := RS97Encoding F d r)
      (fun g x =>
        rs97PlaneSetTPermissible Tplane delta g ∧
          Tpoint x = MvPolynomial.eval x (g : MvPolynomial (Fin d) F))
  have hexplain :
      (fun x : Fin d → F =>
        ∃ g : RS97Encoding F d r,
          rs97PlaneSetTPermissible Tplane delta g ∧
            Tpoint x = MvPolynomial.eval x
              (g : MvPolynomial (Fin d) F)) =
        rs97PlaneSetPointExplainedByPermissible
          (r := r) Tpoint Tplane delta := by
    funext x
    apply propext
    constructor
    · intro hx
      simpa [rs97PlaneSetPointExplainedByPermissible] using hx
    · intro hx
      simpa [rs97PlaneSetPointExplainedByPermissible] using hx
  calc
    rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta
        ≤ ∑ g : RS97Encoding F d r,
            eventProb (fun x : Fin d → F =>
              rs97PlaneSetTPermissible Tplane delta g ∧
                Tpoint x = MvPolynomial.eval x
                  (g : MvPolynomial (Fin d) F)) := by
          rw [rs97PlaneSetPointExplainedByPermissibleProb, ← hexplain]
          exact hunion
    _ = ∑ g : RS97Encoding F d r,
          if rs97PlaneSetTPermissible Tplane delta g then
            pointAgreementFraction Tpoint g
          else
            0 := by
          apply Finset.sum_congr rfl
          intro g _hg
          by_cases hperm : rs97PlaneSetTPermissible Tplane delta g
          · simp [hperm, pointAgreementFraction]
          · have hfalse :
                (fun x : Fin d → F =>
                  rs97PlaneSetTPermissible Tplane delta g ∧
                    Tpoint x = MvPolynomial.eval x
                      (g : MvPolynomial (Fin d) F)) = fun _x => False := by
              funext x
              apply propext
              constructor
              · intro hx
                exact hperm hx.1
              · intro hx
                exact False.elim hx
            rw [hfalse, Probability.eventProb_false]
            simp [hperm]
    _ = ∑ g ∈ rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta,
          pointAgreementFraction Tpoint g := by
          rw [rs97PlaneSetPermissibleEncodingFinset]
          rw [Finset.sum_filter]

/--
Limited-pluralism conversion: when
`delta` is above the Reed-Muller collision scale, point mass explained by
`delta`-permissible encodings yields one encoding with agreement at least
`delta * mass / 2`.
-/
theorem exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F) {delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4) :
    ∃ g : RS97Encoding F d r,
      delta * rs97PlaneSetPointExplainedByPermissibleProb
        (r := r) Tpoint Tplane delta / 2 ≤ pointAgreementFraction Tpoint g := by
  classical
  let L := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta
  let mass := rs97PlaneSetPointExplainedByPermissibleProb
    (r := r) Tpoint Tplane delta
  let score : RS97Encoding F d r → ℝ := fun g => pointAgreementFraction Tpoint g
  have hmass_le :
      mass ≤ ∑ g ∈ L, score g := by
    simpa [mass, L, score] using
      rs97PlaneSetPointExplainedByPermissibleProb_le_sum_pointAgreement
        (r := r) Tpoint Tplane delta
  have hcard :
      (L.card : ℝ) ≤ 2 / delta := by
    simpa [L] using
      rs97PlaneSetPermissibleEncodingFinset_card_le_two_div_delta
        (r := r) Tplane hdelta_pos hfield
  have hmass_nonneg : 0 ≤ mass := by
    dsimp [mass, rs97PlaneSetPointExplainedByPermissibleProb]
    exact Probability.eventProb_nonneg _
  by_cases hmass_pos : 0 < mass
  · by_contra hno
    have hL_nonempty : L.Nonempty := by
      by_contra hnot
      have hL_empty : L = ∅ := Finset.not_nonempty_iff_eq_empty.mp hnot
      have hsum_zero : (∑ g ∈ L, score g) = 0 := by
        simp [hL_empty]
      linarith
    have htarget_pos : 0 < delta * mass / 2 := by
      nlinarith [hdelta_pos, hmass_pos]
    have hall_lt : ∀ g : RS97Encoding F d r, g ∈ L →
        score g < delta * mass / 2 := by
      intro g hg
      exact not_le.mp (fun hle => hno ⟨g, hle⟩)
    have hall_le : ∀ g : RS97Encoding F d r, g ∈ L →
        score g ≤ delta * mass / 2 := by
      intro g hg
      exact le_of_lt (hall_lt g hg)
    rcases hL_nonempty with ⟨g0, hg0⟩
    have hsum_lt :
        (∑ g ∈ L, score g) < ∑ g ∈ L, delta * mass / 2 := by
      exact Finset.sum_lt_sum hall_le ⟨g0, hg0, hall_lt g0 hg0⟩
    have hconst :
        (∑ g ∈ L, delta * mass / 2) =
          (L.card : ℝ) * (delta * mass / 2) := by
      simp [nsmul_eq_mul]
    have hcard_target :
        (L.card : ℝ) * (delta * mass / 2) ≤ mass := by
      calc
        (L.card : ℝ) * (delta * mass / 2)
            ≤ (2 / delta) * (delta * mass / 2) := by
              exact mul_le_mul_of_nonneg_right hcard (le_of_lt htarget_pos)
        _ = mass := by
              field_simp [ne_of_gt hdelta_pos]
    rw [hconst] at hsum_lt
    nlinarith
  · let g0 : RS97Encoding F d r :=
      ⟨0, by simp⟩
    refine ⟨g0, ?_⟩
    have hmass_zero : mass = 0 := le_antisymm (not_lt.mp hmass_pos) hmass_nonneg
    change delta * mass / 2 ≤ pointAgreementFraction Tpoint g0
    rw [hmass_zero]
    have hpa :
        0 ≤ pointAgreementFraction Tpoint g0 := by
      dsimp [pointAgreementFraction]
      exact Probability.eventProb_nonneg _
    simpa using hpa

/--
Contrapositive of the finite list/point-explanation step in the
Claim 4.12 argument.  If no degree-`≤ r` encoding has point agreement at least
`rho`, then the mass of points explained by `delta`-permissible encodings is
at most `2 * rho / delta`.
-/
theorem rs97PlaneSetPointExplainedByPermissibleProb_le_two_rho_div_delta
    {d r : ℕ} [Nonempty (RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hno : ∀ g : RS97Encoding F d r, pointAgreementFraction Tpoint g < rho) :
    rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta ≤
      2 * rho / delta := by
  let mass := rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta
  obtain ⟨g, hg⟩ :=
    exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two
      (r := r) Tpoint Tplane hdelta_pos hfield
  have hpoint_lt : pointAgreementFraction Tpoint g < rho := hno g
  have hmass_lt : delta * mass / 2 < rho :=
    lt_of_le_of_lt hg hpoint_lt
  rw [le_div_iff₀ hdelta_pos]
  nlinarith

omit [DecidableEq F] in
/-- The degree-`≤ r` encoding list is nonempty, witnessed by the zero polynomial. -/
theorem rs97Encoding_univ_nonempty (r : ℕ) :
    (Finset.univ : Finset (RS97Encoding F 3 r)).Nonempty := by
  classical
  exact ⟨⟨0, by simp⟩, Finset.mem_univ _⟩

/--
Best point-agreement fraction of the point table against degree-`≤ r` global
encodings.
-/
noncomputable def rs97BestPointAgreement (r : ℕ)
    (Tpoint : (Fin 3 → F) → F) : ℝ :=
  (Finset.univ : Finset (RS97Encoding F 3 r)).sup'
    (rs97Encoding_univ_nonempty (F := F) r)
    (fun g : RS97Encoding F 3 r => pointAgreementFraction Tpoint g)

omit [DecidableEq F] in
/-- Every point-agreement fraction is bounded by `rs97BestPointAgreement`. -/
theorem pointAgreementFraction_le_rs97BestPointAgreement {r : ℕ}
    (Tpoint : (Fin 3 → F) → F) (g : RS97Encoding F 3 r) :
    pointAgreementFraction Tpoint g ≤ rs97BestPointAgreement (F := F) r Tpoint := by
  classical
  unfold rs97BestPointAgreement
  exact Finset.le_sup' _ (Finset.mem_univ g)

omit [DecidableEq F] in
/-- The best point-agreement fraction is nonnegative. -/
theorem rs97BestPointAgreement_nonneg {r : ℕ}
    (Tpoint : (Fin 3 → F) → F) :
    0 ≤ rs97BestPointAgreement (F := F) r Tpoint := by
  classical
  let g0 : RS97Encoding F 3 r := ⟨0, by simp⟩
  have hg0_nonneg : 0 ≤ pointAgreementFraction Tpoint g0 := by
    dsimp [pointAgreementFraction]
    exact Probability.eventProb_nonneg _
  exact hg0_nonneg.trans
    (pointAgreementFraction_le_rs97BestPointAgreement (F := F) Tpoint g0)

/--
Supported accepting mass is controlled by the best point agreement plus the
incidence variance error.  This is the summed form of the linear Theorem 7
argument.
-/
theorem rs97PlaneSetPlanePointSupportedAcceptProb_le_two_best_add_incidenceError_dim3
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4) :
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta ≤
      2 * rs97BestPointAgreement (F := F) r Tpoint +
        (Real.sqrt (2 * rs97BestPointAgreement (F := F) r Tpoint) /
            Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
          (2 / Real.sqrt delta) := by
  classical
  let L := rs97PlaneSetPermissibleEncodingFinset (r := r) Tplane delta
  let support : RS97Encoding F 3 r → ℝ :=
    fun g => rs97PlaneSetEncodingSupportFraction Tplane g
  let point : RS97Encoding F 3 r → ℝ :=
    fun g => pointAgreementFraction Tpoint g
  let best : ℝ := rs97BestPointAgreement (F := F) r Tpoint
  let D : ℝ := Fintype.card (RS97PlaneDirection F 3)
  have hbest_nonneg : 0 ≤ best := by
    dsimp [best]
    exact rs97BestPointAgreement_nonneg (F := F) Tpoint
  have hD_pos : 0 < D := by
    dsimp [D]
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card (RS97PlaneDirection F 3))
  have hsupport_nonneg : ∀ g, 0 ≤ support g := by
    intro g
    dsimp [support, rs97PlaneSetEncodingSupportFraction]
    exact Probability.eventProb_nonneg _
  have hpoint_le_best : ∀ g, point g ≤ best := by
    intro g
    dsimp [point, best]
    exact pointAgreementFraction_le_rs97BestPointAgreement (F := F) Tpoint g
  have hsupport_sum :
      (∑ g ∈ L, support g) ≤ 2 := by
    simpa [L, support] using
      rs97PlaneSetPermissibleEncodingFinset_support_sum_le_two
        (r := r) Tplane hdelta_pos hfield
  have hsqrt_support_sum :
      (∑ g ∈ L, Real.sqrt (support g)) ≤ 2 / Real.sqrt delta := by
    simpa [L, support] using
      rs97PlaneSetPermissibleEncodingFinset_sqrt_support_sum_le_two_div_sqrt_delta
        (r := r) Tplane hdelta_pos hfield
  have hsum :=
    rs97PlaneSetPlanePointSupportedAcceptProb_le_sum_incidenceBounds_dim3
      (r := r) Tpoint Tplane delta
  have hmain :
      (∑ g ∈ L, support g * point g) ≤ 2 * best := by
    calc
      (∑ g ∈ L, support g * point g)
          ≤ ∑ g ∈ L, support g * best := by
            apply Finset.sum_le_sum
            intro g _hg
            exact mul_le_mul_of_nonneg_left (hpoint_le_best g) (hsupport_nonneg g)
      _ = (∑ g ∈ L, support g) * best := by
            rw [Finset.sum_mul]
      _ ≤ 2 * best := by
            exact mul_le_mul_of_nonneg_right hsupport_sum hbest_nonneg
  let errCoeff : ℝ := Real.sqrt (2 * best) / Real.sqrt D
  have herrCoeff_nonneg : 0 ≤ errCoeff := by
    dsimp [errCoeff]
    positivity
  have herr_point :
      ∀ g ∈ L,
        Real.sqrt (2 * point g) * Real.sqrt (support g / D) ≤
          errCoeff * Real.sqrt (support g) := by
    intro g _hg
    have hpoint_nonneg : 0 ≤ point g := by
      dsimp [point, pointAgreementFraction]
      exact Probability.eventProb_nonneg _
    have htwopoint :
        2 * point g ≤ 2 * best :=
      mul_le_mul_of_nonneg_left (hpoint_le_best g) (by norm_num)
    have hsqrt_point :
        Real.sqrt (2 * point g) ≤ Real.sqrt (2 * best) :=
      Real.sqrt_le_sqrt htwopoint
    have hsqrt_div :
        Real.sqrt (support g / D) = Real.sqrt (support g) / Real.sqrt D := by
      dsimp [D]
      rw [Real.sqrt_div (hsupport_nonneg g)]
    calc
      Real.sqrt (2 * point g) * Real.sqrt (support g / D)
          ≤ Real.sqrt (2 * best) * Real.sqrt (support g / D) := by
            exact mul_le_mul_of_nonneg_right hsqrt_point (Real.sqrt_nonneg _)
      _ = errCoeff * Real.sqrt (support g) := by
            rw [hsqrt_div]
            dsimp [errCoeff]
            ring
  have herr_sum :
      (∑ g ∈ L, Real.sqrt (2 * point g) * Real.sqrt (support g / D)) ≤
        errCoeff * (2 / Real.sqrt delta) := by
    calc
      (∑ g ∈ L, Real.sqrt (2 * point g) * Real.sqrt (support g / D))
          ≤ ∑ g ∈ L, errCoeff * Real.sqrt (support g) := by
            exact Finset.sum_le_sum herr_point
      _ = errCoeff * (∑ g ∈ L, Real.sqrt (support g)) := by
            rw [Finset.mul_sum]
      _ ≤ errCoeff * (2 / Real.sqrt delta) := by
            exact mul_le_mul_of_nonneg_left hsqrt_support_sum herrCoeff_nonneg
  calc
    rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta
        ≤ (∑ g ∈ L, support g * point g) +
            ∑ g ∈ L, Real.sqrt (2 * point g) * Real.sqrt (support g / D) := by
          simpa [L, support, point, D] using hsum
    _ ≤ 2 * best + errCoeff * (2 / Real.sqrt delta) :=
          add_le_add hmain herr_sum
    _ = 2 * rs97BestPointAgreement (F := F) r Tpoint +
        (Real.sqrt (2 * rs97BestPointAgreement (F := F) r Tpoint) /
            Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
          (2 / Real.sqrt delta) := by
          rfl

/--
Acceptance bound from the centered incidence summation: for `delta > 0` with
`r / |F| ≤ delta² / 4`, the plane-point acceptance probability is at most twice the best point
agreement, plus the finite-incidence variance error and the square-root error coming from the
Theorem 9 bound on impermissible planes. Theorem 7 follows from this by arithmetic.
-/
theorem rs97PlaneSetPlanePointAcceptProb_le_two_best_add_incidenceError_add_sqrtError_dim3
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) {delta : ℝ}
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      2 * rs97BestPointAgreement (F := F) r Tpoint +
        (Real.sqrt (2 * rs97BestPointAgreement (F := F) r Tpoint) /
            Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
          (2 / Real.sqrt delta) +
        Real.sqrt
          (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
            alphaPlus (F := F) r) := by
  classical
  let best : ℝ := rs97BestPointAgreement (F := F) r Tpoint
  let incErr : ℝ :=
    (Real.sqrt (2 * best) /
        Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
      (2 / Real.sqrt delta)
  let badErr : ℝ :=
    Real.sqrt
      (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
        alphaPlus (F := F) r)
  have hsplit :=
    rs97PlaneSetPlanePointAcceptProb_le_supportedAcceptProb_add_badAcceptProb
      (r := r) Tpoint Tplane delta
  have hsupported :
      rs97PlaneSetPlanePointSupportedAcceptProb (r := r) Tpoint Tplane delta ≤
        2 * best + incErr := by
    simpa [best, incErr] using
      rs97PlaneSetPlanePointSupportedAcceptProb_le_two_best_add_incidenceError_dim3
        (r := r) Tpoint Tplane hdelta_pos hfield
  have hbad_raw :=
    rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_impermissible_add_alphaPlus
      (r := r) Tpoint Tplane delta hTdeg
  have himp :
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta ≤
        10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) :=
    rs97_theorem9_dim3_strong_explicit Tplane r hTdeg (le_of_lt hdelta_pos)
  have hbad :
      rs97PlaneSetPlanePointBadAcceptProb (r := r) Tpoint Tplane delta ≤ badErr := by
    refine hbad_raw.trans ?_
    dsimp [badErr]
    exact Real.sqrt_le_sqrt (add_le_add himp le_rfl)
  nlinarith

/--
Explicit reconstruction criterion from the centered incidence estimate.  Once a
chosen `delta` makes the displayed error expression smaller than `gamma`, some
degree-`≤ r` encoding has point agreement at least `rho`.
-/
theorem rs97_theorem7_dim3_reconstructionFromIncidenceDelta_explicit
    {r : ℕ}
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (rho delta gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hdelta_pos : 0 < delta)
    (hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4)
    (hthreshold :
      2 * rho +
          (Real.sqrt (2 * rho) /
              Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
            (2 / Real.sqrt delta) +
          Real.sqrt
            (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
              alphaPlus (F := F) r) <
        gamma)
    (haccept : gamma < rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    ∃ g : RS97Encoding F 3 r, rho ≤ pointAgreementFraction Tpoint g := by
  classical
  let best : ℝ := rs97BestPointAgreement (F := F) r Tpoint
  let D : ℝ := Fintype.card (RS97PlaneDirection F 3)
  let badErr : ℝ :=
    Real.sqrt
      (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
        alphaPlus (F := F) r)
  by_contra hno
  have hall_lt : ∀ g : RS97Encoding F 3 r, pointAgreementFraction Tpoint g < rho := by
    intro g
    exact not_le.mp (fun hg => hno ⟨g, hg⟩)
  have hbest_lt : best < rho := by
    dsimp [best, rs97BestPointAgreement]
    exact (Finset.sup'_lt_iff
      (s := (Finset.univ : Finset (RS97Encoding F 3 r)))
      (H := rs97Encoding_univ_nonempty (F := F) r)
      (f := fun g : RS97Encoding F 3 r => pointAgreementFraction Tpoint g)
      (a := rho)).2 (by
        intro g _hg
        exact hall_lt g)
  have hbest_nonneg : 0 ≤ best := by
    dsimp [best]
    exact rs97BestPointAgreement_nonneg (F := F) Tpoint
  have hD_pos : 0 < D := by
    dsimp [D]
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card (RS97PlaneDirection F 3))
  have hsqrt_best_le :
      Real.sqrt (2 * best) ≤ Real.sqrt (2 * rho) := by
    exact Real.sqrt_le_sqrt (by nlinarith)
  have hinc_le :
      (Real.sqrt (2 * best) / Real.sqrt D) * (2 / Real.sqrt delta) ≤
        (Real.sqrt (2 * rho) / Real.sqrt D) * (2 / Real.sqrt delta) := by
    have hdiv :
        Real.sqrt (2 * best) / Real.sqrt D ≤ Real.sqrt (2 * rho) / Real.sqrt D := by
      exact div_le_div_of_nonneg_right hsqrt_best_le (Real.sqrt_nonneg _)
    exact mul_le_mul_of_nonneg_right hdiv (by positivity)
  have haccept_bound :=
    rs97PlaneSetPlanePointAcceptProb_le_two_best_add_incidenceError_add_sqrtError_dim3
      (r := r) Tpoint Tplane hTdeg hdelta_pos hfield
  have hbound_lt :
      2 * best +
          (Real.sqrt (2 * best) / Real.sqrt D) * (2 / Real.sqrt delta) +
          badErr < gamma := by
    have hle :
        2 * best +
            (Real.sqrt (2 * best) / Real.sqrt D) * (2 / Real.sqrt delta) +
            badErr ≤
          2 * rho +
            (Real.sqrt (2 * rho) / Real.sqrt D) * (2 / Real.sqrt delta) +
            badErr := by
      nlinarith
    exact lt_of_le_of_lt hle (by simpa [D, badErr] using hthreshold)
  have haccept_le :
      rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
        2 * best +
          (Real.sqrt (2 * best) / Real.sqrt D) * (2 / Real.sqrt delta) +
          badErr := by
    simpa [best, D, badErr] using haccept_bound
  nlinarith

omit [Field F] [Fintype F] [DecidableEq F] in
/-- Two nested square roots are the `1/4` real power. -/
theorem sqrt_iterate_two_eq_rpow_quarter (x : ℝ) (hx : 0 ≤ x) :
    Real.sqrt (Real.sqrt x) = Real.rpow x (1 / 4) := by
  rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hx]
  norm_num

omit [DecidableEq F] in
/--
The direction sampler denominator is at least as strong as the `alphaPlus`
field-error term.
-/
theorem one_div_sqrt_directionCard_le_sqrt_alphaPlus_dim3 (r : ℕ) :
    1 / Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ) ≤
      Real.sqrt (alphaPlus (F := F) r) := by
  let D : ℝ := Fintype.card (RS97PlaneDirection F 3)
  let q : ℝ := Fintype.card F
  have hD_pos : 0 < D := by
    dsimp [D]
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card (RS97PlaneDirection F 3))
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast (Fintype.card_pos_iff.mpr inferInstance : 0 < Fintype.card F)
  have hq_le_D : q ≤ D := by
    dsimp [q, D]
    exact_mod_cast RS97PlaneDirection.card_le_card_dim3 (F := F)
  have hinvD_le_invq : 1 / D ≤ 1 / q := by
    rw [div_le_div_iff₀ hD_pos hq_pos]
    nlinarith
  have hinvq_le_alpha : 1 / q ≤ alphaPlus (F := F) r := by
    unfold alphaPlus
    dsimp [q]
    have hr : 0 ≤ (r : ℝ) / (Fintype.card F : ℝ) := by positivity
    nlinarith
  have hinvD_le_alpha : 1 / D ≤ alphaPlus (F := F) r :=
    hinvD_le_invq.trans hinvq_le_alpha
  have hsq :
      (1 / Real.sqrt D) ^ (2 : ℕ) = 1 / D := by
    have hsqrtD_ne : Real.sqrt D ≠ 0 := ne_of_gt (Real.sqrt_pos.mpr hD_pos)
    field_simp [hsqrtD_ne, ne_of_gt hD_pos, Real.sq_sqrt (le_of_lt hD_pos)]
    rw [Real.sq_sqrt (le_of_lt hD_pos)]
  exact Real.le_sqrt_of_sq_le (by simpa [hsq] using hinvD_le_alpha)

omit [Field F] [DecidableEq F] in
/--
The `delta = 2 * sqrt(alphaPlus)` choice is already above the Reed-Muller
collision scale required by the permissible-list estimates.
-/
theorem alpha_le_two_sqrt_alphaPlus_sq_div_four (r : ℕ) :
    (r : ℝ) / (Fintype.card F : ℝ) ≤
      (2 * Real.sqrt (alphaPlus (F := F) r)) ^ (2 : ℕ) / 4 := by
  have hα_nonneg : 0 ≤ alphaPlus (F := F) r := alphaPlus_nonneg (F := F) r
  have hfield : (r : ℝ) / (Fintype.card F : ℝ) ≤ alphaPlus (F := F) r := by
    simpa [alpha] using alpha_le_alphaPlus (F := F) r
  have hdelta :
      (2 * Real.sqrt (alphaPlus (F := F) r)) ^ (2 : ℕ) / 4 =
        alphaPlus (F := F) r := by
    rw [mul_pow, Real.sq_sqrt hα_nonneg]
    ring
  rwa [hdelta]

omit [Field F] [DecidableEq F] in
/--
With `delta = 2 * sqrt(alphaPlus)`, the Theorem 9 bad-plane square-root error
is bounded by eight fourth roots of `alphaPlus` in the nontrivial regime.
-/
theorem rs97_theorem7_dim3_badError_le_eight_fourthRoot
    {r : ℕ} (hα_le_one : alphaPlus (F := F) r ≤ 1) :
    Real.sqrt
        (10 *
            (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) +
              2 * Real.sqrt (alphaPlus (F := F) r)) +
          alphaPlus (F := F) r) ≤
      8 * Real.sqrt (Real.sqrt (alphaPlus (F := F) r)) := by
  let a : ℝ := alphaPlus (F := F) r
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact alphaPlus_nonneg (F := F) r
  have hsqrt_eq : Real.rpow a (1 / (2 : ℝ)) = Real.sqrt a := by
    rw [Real.sqrt_eq_rpow, ← Real.rpow_eq_pow]
  have ha_le_sqrt : a ≤ Real.sqrt a := by
    rw [Real.le_sqrt ha_nonneg ha_nonneg]
    change a ≤ 1 at hα_le_one
    nlinarith
  have hinside :
      10 * (3 * Real.rpow a (1 / (2 : ℝ)) + 2 * Real.sqrt a) + a ≤
        51 * Real.sqrt a := by
    rw [hsqrt_eq]
    nlinarith [ha_le_sqrt]
  have hroot :
      Real.sqrt (10 * (3 * Real.rpow a (1 / (2 : ℝ)) + 2 * Real.sqrt a) + a) ≤
        Real.sqrt (51 * Real.sqrt a) :=
    Real.sqrt_le_sqrt hinside
  have hsplit :
      Real.sqrt (51 * Real.sqrt a) = Real.sqrt 51 * Real.sqrt (Real.sqrt a) := by
    rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 51)]
  have h51 : Real.sqrt 51 ≤ 8 := by
    rw [show (8 : ℝ) = Real.sqrt 64 by
      rw [show (64 : ℝ) = 8 ^ (2 : ℕ) by norm_num, Real.sqrt_sq (by norm_num)]]
    exact Real.sqrt_le_sqrt (by norm_num)
  calc
    Real.sqrt (10 * (3 * Real.rpow a (1 / (2 : ℝ)) + 2 * Real.sqrt a) + a)
        ≤ Real.sqrt (51 * Real.sqrt a) := hroot
    _ = Real.sqrt 51 * Real.sqrt (Real.sqrt a) := hsplit
    _ ≤ 8 * Real.sqrt (Real.sqrt a) := by
          exact mul_le_mul_of_nonneg_right h51 (Real.sqrt_nonneg _)

omit [DecidableEq F] in
/--
With `delta = 2 * sqrt(alphaPlus)`, the finite-incidence variance term is at
most two fourth roots of `alphaPlus`, provided the target agreement level is at
most the constant `C` used in `rho = gamma / C`.
-/
theorem rs97_theorem7_dim3_incidenceError_le_two_fourthRoot
    {r : ℕ} {gamma C : ℝ}
    (hgamma_le_one : gamma ≤ 1) (hC : 2 ≤ C) :
    (Real.sqrt (2 * (gamma / C)) /
        Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
      (2 / Real.sqrt (2 * Real.sqrt (alphaPlus (F := F) r))) ≤
        2 * Real.sqrt (Real.sqrt (alphaPlus (F := F) r)) := by
  let a : ℝ := alphaPlus (F := F) r
  let q : ℝ := Real.sqrt (Real.sqrt a)
  let D : ℝ := Fintype.card (RS97PlaneDirection F 3)
  have ha_pos : 0 < a := by
    dsimp [a]
    exact alphaPlus_pos (F := F) r
  have ha_nonneg : 0 ≤ a := le_of_lt ha_pos
  have hq_pos : 0 < q := by
    dsimp [q]
    exact Real.sqrt_pos.mpr (Real.sqrt_pos.mpr ha_pos)
  have hD_pos : 0 < D := by
    dsimp [D]
    exact_mod_cast
      (Fintype.card_pos_iff.mpr inferInstance :
        0 < Fintype.card (RS97PlaneDirection F 3))
  have hC_pos : 0 < C := by nlinarith
  have hsqrt_rho_le_one :
      Real.sqrt (2 * (gamma / C)) ≤ 1 := by
    have harg : 2 * (gamma / C) ≤ 1 := by
      rw [show 2 * (gamma / C) = (2 * gamma) / C by ring]
      rw [div_le_iff₀ hC_pos]
      nlinarith
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_le_sqrt harg
  have hone_div_D :
      1 / Real.sqrt D ≤ Real.sqrt a := by
    dsimp [a, D]
    exact one_div_sqrt_directionCard_le_sqrt_alphaPlus_dim3 (F := F) r
  have hsqrt_delta_pos : 0 < Real.sqrt (2 * Real.sqrt a) := by
    exact Real.sqrt_pos.mpr (by positivity)
  have hq_le_sqrt_delta :
      q ≤ Real.sqrt (2 * Real.sqrt a) := by
    dsimp [q]
    exact Real.sqrt_le_sqrt (by nlinarith [Real.sqrt_nonneg a])
  have hsqrt_div_le_q :
      Real.sqrt a / Real.sqrt (2 * Real.sqrt a) ≤ q := by
    rw [div_le_iff₀ hsqrt_delta_pos]
    have hq_sq : q ^ (2 : ℕ) = Real.sqrt a := by
      dsimp [q]
      exact Real.sq_sqrt (Real.sqrt_nonneg a)
    calc
      Real.sqrt a = q ^ (2 : ℕ) := hq_sq.symm
      _ ≤ q * Real.sqrt (2 * Real.sqrt a) := by
            simpa [pow_two] using
              mul_le_mul_of_nonneg_left hq_le_sqrt_delta (le_of_lt hq_pos)
  have hmain :
      (Real.sqrt (2 * (gamma / C)) / Real.sqrt D) *
          (2 / Real.sqrt (2 * Real.sqrt a)) ≤
        2 * q := by
    calc
      (Real.sqrt (2 * (gamma / C)) / Real.sqrt D) *
          (2 / Real.sqrt (2 * Real.sqrt a))
          = 2 * Real.sqrt (2 * (gamma / C)) *
              ((1 / Real.sqrt D) / Real.sqrt (2 * Real.sqrt a)) := by
            ring
      _ ≤ 2 * 1 *
              (Real.sqrt a / Real.sqrt (2 * Real.sqrt a)) := by
            have hright_nonneg :
                0 ≤ (1 / Real.sqrt D) / Real.sqrt (2 * Real.sqrt a) := by
              positivity
            have hdiv :
                (1 / Real.sqrt D) / Real.sqrt (2 * Real.sqrt a) ≤
                  Real.sqrt a / Real.sqrt (2 * Real.sqrt a) := by
              exact div_le_div_of_nonneg_right hone_div_D (le_of_lt hsqrt_delta_pos)
            exact mul_le_mul
              (mul_le_mul_of_nonneg_left hsqrt_rho_le_one (by norm_num))
              hdiv hright_nonneg (by norm_num)
      _ ≤ 2 * q := by nlinarith [hsqrt_div_le_q]
  simpa [a, q, D] using hmain

/--
**RS97 Theorem 7, `d = 3`, explicit constants.** If `30000 * alphaPlus r ^ (1/4) < gamma` and
the plane-point test accepts with probability greater than `gamma`, some degree-`≤ r` encoding
agrees with the point table on at least `gamma / 10000` of the points. The constants are not
optimized.
-/
theorem rs97_theorem7_dim3_explicit
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) (gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hthreshold :
      10000 * 3 * Real.rpow (alphaPlus (F := F) r) (1 / (4 : ℝ)) < gamma)
    (haccept : gamma < rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    ∃ g : RS97Encoding F 3 r,
      gamma / 10000 ≤ pointAgreementFraction Tpoint g := by
  classical
  let a : ℝ := alphaPlus (F := F) r
  let root4 : ℝ := Real.sqrt (Real.sqrt a)
  let delta : ℝ := 2 * Real.sqrt a
  let rho : ℝ := gamma / 10000
  have ha_nonneg : 0 ≤ a := by
    dsimp [a]
    exact alphaPlus_nonneg (F := F) r
  have ha_pos : 0 < a := by
    dsimp [a]
    exact alphaPlus_pos (F := F) r
  have hroot4_eq : root4 = Real.rpow a (1 / (4 : ℝ)) := by
    dsimp [root4]
    exact sqrt_iterate_two_eq_rpow_quarter a ha_nonneg
  have hroot4_nonneg : 0 ≤ root4 := by
    dsimp [root4]
    exact Real.sqrt_nonneg _
  have hroot4_lt_gamma :
      root4 < gamma / (10000 * 3) := by
    rw [hroot4_eq]
    rw [lt_div_iff₀ (by norm_num : (0 : ℝ) < 10000 * 3)]
    nlinarith [hthreshold]
  have hgamma_pos : 0 < gamma := by
    nlinarith [hroot4_nonneg, hroot4_lt_gamma]
  have hgamma_nonneg : 0 ≤ gamma := le_of_lt hgamma_pos
  have haccept_le_one :
      rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤ 1 := by
    unfold rs97PlaneSetPlanePointAcceptProb
    exact Probability.eventProb_le_one _
  have hgamma_le_one : gamma ≤ 1 := (le_of_lt haccept).trans haccept_le_one
  have hsmall32 :
      32 * rs97ErrorScalePlus (F := F) 3 r 4 < gamma := by
    have h96 : 32 * (3 * root4) < gamma := by
      have hmul :
          96 * root4 < 96 * (gamma / (10000 * 3)) :=
        mul_lt_mul_of_pos_left hroot4_lt_gamma (by norm_num : (0 : ℝ) < 96)
      nlinarith [hmul, hgamma_pos]
    unfold rs97ErrorScalePlus
    rw [← hroot4_eq]
    simpa [mul_assoc] using h96
  have ha_lt_one :
      a < 1 := by
    dsimp [a]
    exact alphaPlus_lt_one_of_lt_rs97ErrorScalePlus_four
      (F := F) (d := 3) (r := r) (by norm_num) hgamma_le_one hsmall32
  have hdelta_pos : 0 < delta := by
    dsimp [delta]
    positivity
  have hfield :
      (r : ℝ) / (Fintype.card F : ℝ) ≤ delta ^ (2 : ℕ) / 4 := by
    simpa [a, delta] using alpha_le_two_sqrt_alphaPlus_sq_div_four (F := F) r
  have htwo_rho :
      2 * rho ≤ gamma / 4 := by
    dsimp [rho]
    nlinarith [hgamma_nonneg]
  have hinc :
      (Real.sqrt (2 * rho) /
          Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
        (2 / Real.sqrt delta) ≤
          2 * root4 := by
    simpa [rho, delta, a, root4] using
      rs97_theorem7_dim3_incidenceError_le_two_fourthRoot
        (F := F) (r := r) (gamma := gamma) (C := 10000)
        hgamma_le_one (by norm_num)
  have hbad :
      Real.sqrt
          (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
            alphaPlus (F := F) r) ≤
        8 * root4 := by
    simpa [delta, a, root4] using
      rs97_theorem7_dim3_badError_le_eight_fourthRoot
        (F := F) (r := r) (le_of_lt ha_lt_one)
  have hroot4_small :
      10 * root4 < gamma / 4 := by
    nlinarith [hroot4_lt_gamma]
  have hthreshold_explicit :
      2 * rho +
          (Real.sqrt (2 * rho) /
              Real.sqrt (Fintype.card (RS97PlaneDirection F 3) : ℝ)) *
            (2 / Real.sqrt delta) +
          Real.sqrt
            (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
              alphaPlus (F := F) r) <
        gamma := by
    nlinarith [htwo_rho, hinc, hbad, hroot4_small, hgamma_pos]
  exact rs97_theorem7_dim3_reconstructionFromIncidenceDelta_explicit
    (r := r) Tpoint Tplane rho delta gamma hTdeg hdelta_pos hfield
    hthreshold_explicit haccept

/-- **RS97 Theorem 7, `d = 3`.** There are constants `C > 0` and `c ≥ 2` such that whenever
`C * 3 * alphaPlus r ^ (1/c) < gamma` and the plane-point test accepts with probability greater
than `gamma`, some degree-`≤ r` encoding agrees with the point table on a `gamma / C` fraction
of points. -/
theorem rs97_theorem7_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F) (r : ℕ) (gamma : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        C * 3 * Real.rpow (alphaPlus (F := F) r) (1 / c) < gamma →
        gamma < rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        ∃ g : RS97Encoding F 3 r, gamma / C ≤ pointAgreementFraction Tpoint g := by
  refine ⟨10000, 4, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r gamma hTdeg hthreshold haccept
  exact rs97_theorem7_dim3_explicit
    Tpoint Tplane r gamma hTdeg (by simpa using hthreshold) haccept

/--
Strong-threshold Theorem 7 reduction to permissible supported same-point mass: there are
constants `C > 0` and `c ≥ 2` such that, for a plane table of degree `≤ r`, `delta ≥ 0`, and
acceptance probability at least `gamma ≥ 0`, `gamma²` is at most the probability that both
planes of a same-point sample are supported by `delta`-permissible encodings, plus
`C * (3 * alphaPlus r ^ (1/c) + delta) + alphaPlus r`.

The proof combines same-point resampling, the low-degree line-collision bound, and
`rs97_theorem9_dim3_strong_explicit`.
-/
theorem rs97_theorem7_dim3_strong_permissibleSupportReduction :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (delta gamma : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 ≤ delta →
        0 ≤ gamma →
        gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        gamma ^ (2 : ℕ) ≤
          rs97PlaneSetSamePointSupportedByPermissibleProb (r := r) Tplane delta +
            C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
              alphaPlus (F := F) r := by
  classical
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r delta gamma hTdeg hdelta hgamma_nonneg haccept
  have hcover :=
    sq_le_rs97PlaneSetSamePointSupportedByPermissible_add_impermissible_add_alphaPlus
      Tpoint Tplane delta hTdeg hgamma_nonneg haccept
  have himp :
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta ≤
        10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) :=
    rs97_theorem9_dim3_strong_explicit Tplane r hTdeg hdelta
  have hmain :
      gamma ^ (2 : ℕ) ≤
        eventProb (fun sample :
            Σ x : Fin 3 → F,
              RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
          rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
            (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2) +
          10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
            alphaPlus (F := F) r := by
    nlinarith
  change gamma ^ (2 : ℕ) ≤
    eventProb (fun sample :
        Σ x : Fin 3 → F,
          RS97PlaneSet.Through (F := F) x × RS97PlaneSet.Through (F := F) x =>
      rs97PlaneSetSupportedByPermissible (r := r) Tplane delta
        (rs97PlaneSetSamePointPair sample).1 (rs97PlaneSetSamePointPair sample).2) +
      10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
        alphaPlus (F := F) r
  exact hmain

/--
Strong-threshold Theorem 7 reduction to point mass explained by permissible encodings: as
`rs97_theorem7_dim3_strong_permissibleSupportReduction`, but with the probability that the
sampled point is explained by some `delta`-permissible encoding in place of the supported
same-point mass. The list conversion
`exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two` then gives
one encoding with large point agreement.
-/
theorem rs97_theorem7_dim3_strong_pointExplanationReduction :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (delta gamma : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 ≤ delta →
        0 ≤ gamma →
        gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        gamma ^ (2 : ℕ) ≤
          rs97PlaneSetPointExplainedByPermissibleProb (r := r) Tpoint Tplane delta +
            C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
              alphaPlus (F := F) r := by
  classical
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r delta gamma hTdeg hdelta hgamma_nonneg haccept
  have hcover :=
    sq_le_rs97PlaneSetPointExplainedByPermissible_add_impermissible_add_alphaPlus
      Tpoint Tplane delta hTdeg hgamma_nonneg haccept
  have himp :
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta ≤
        10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) :=
    rs97_theorem9_dim3_strong_explicit Tplane r hTdeg hdelta
  nlinarith

/--
Parameterized consequence of the squared same-point reduction for `d = 3`.

Combining the point-explanation reduction with the Plotkin/list conversion gives
a single global encoding whose point agreement is at least

`delta * (gamma^2 - error(delta)) / 2`.

This is weaker than the linear `Omega(gamma)` statement `rs97_theorem7_dim3`, which
uses the centered incidence estimate instead.
-/
theorem rs97_theorem7_dim3_strong_parameterizedAgreement :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (delta gamma : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        0 ≤ gamma →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        ∃ g : RS97Encoding F 3 r,
          delta *
              (gamma ^ (2 : ℕ) -
                (C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
                  alphaPlus (F := F) r)) / 2 ≤
            pointAgreementFraction Tpoint g := by
  classical
  rcases rs97_theorem7_dim3_strong_pointExplanationReduction (F := F) with
    ⟨C, c, hC, hc, hred⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r delta gamma hTdeg hdelta_pos hgamma hfield haccept
  let mass := rs97PlaneSetPointExplainedByPermissibleProb
    (r := r) Tpoint Tplane delta
  let err :=
    C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
      alphaPlus (F := F) r
  have hmass_lower : gamma ^ (2 : ℕ) - err ≤ mass := by
    have hmain :=
      hred Tpoint Tplane r delta gamma hTdeg (le_of_lt hdelta_pos) hgamma haccept
    dsimp [mass, err] at *
    linarith
  obtain ⟨g, hg⟩ :=
    exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two
      (r := r) Tpoint Tplane hdelta_pos hfield
  refine ⟨g, ?_⟩
  have hmul :
      delta * (gamma ^ (2 : ℕ) - err) / 2 ≤ delta * mass / 2 := by
    nlinarith [hdelta_pos, hmass_lower]
  exact hmul.trans hg

/--
Square-root form of the same-point `d = 3` reconstruction.

`rs97_theorem7_dim3_strong_parameterizedAgreement` keeps the same-point reduction in its
squared form.  This version uses the bad-plane-point square-root decomposition: if the
plane-point test accepts with probability at least `gamma`, then, for any
permissibility threshold `delta` above the Reed-Muller collision scale, there is
one global encoding agreeing with the point table on at least

`delta * (gamma - sqrt(error(delta))) / 2`

of points.  This is a cubic-strength reconstruction statement: choosing
`delta = rho^(2/3)` turns the first term into `rho^(1/3)`.
-/
theorem rs97_theorem7_dim3_strong_sqrt_parameterizedAgreement_explicit
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) (delta gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    ∃ g : RS97Encoding F 3 r,
      delta *
          (gamma -
            Real.sqrt
              (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
                alphaPlus (F := F) r)) / 2 ≤
        pointAgreementFraction Tpoint g := by
  classical
  let mass := rs97PlaneSetPointExplainedByPermissibleProb
    (r := r) Tpoint Tplane delta
  let err :=
    10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
      alphaPlus (F := F) r
  have hdecomp :=
    rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_sqrt
      (r := r) Tpoint Tplane delta hTdeg
  have himp :
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta ≤
        10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) :=
    rs97_theorem9_dim3_strong_explicit Tplane r hTdeg (le_of_lt hdelta_pos)
  have hsqrt_le :
      Real.sqrt
          (rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
            alphaPlus (F := F) r) ≤
        Real.sqrt err := by
    apply Real.sqrt_le_sqrt
    calc
      rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
          alphaPlus (F := F) r
          ≤ 10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
              alphaPlus (F := F) r := add_le_add himp le_rfl
      _ = err := rfl
  have hmass_lower : gamma - Real.sqrt err ≤ mass := by
    have haccept_mass :
        gamma ≤ mass +
          Real.sqrt
            (rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
              alphaPlus (F := F) r) := by
      exact haccept.trans hdecomp
    nlinarith
  obtain ⟨g, hg⟩ :=
    exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two
      (r := r) Tpoint Tplane hdelta_pos hfield
  refine ⟨g, ?_⟩
  have hmul :
      delta * (gamma - Real.sqrt err) / 2 ≤ delta * mass / 2 := by
    nlinarith [hdelta_pos, hmass_lower]
  exact hmul.trans hg

/--
Square-root form of the same-point `d = 3` reconstruction, with existential constants.
-/
theorem rs97_theorem7_dim3_strong_sqrt_parameterizedAgreement :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (delta gamma : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        ∃ g : RS97Encoding F 3 r,
          delta *
              (gamma -
                Real.sqrt
                  (C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
                    alphaPlus (F := F) r)) / 2 ≤
            pointAgreementFraction Tpoint g := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r delta gamma hTdeg hdelta_pos hfield haccept
  exact rs97_theorem7_dim3_strong_sqrt_parameterizedAgreement_explicit
    Tpoint Tplane r delta gamma hTdeg hdelta_pos hfield haccept

/--
Plane-point acceptance is controlled by the square-root RS error term plus the
best global point agreement.

This is the finite-list form behind the cubic Claim-4.12 statement: for every
`delta` above the Reed-Muller collision scale,

`accept <= sqrt(error(delta)) + (2 / delta) * bestPointAgreement`.

The coefficient of `bestPointAgreement` is `2 / delta`, coming from the Plotkin
bound `|L| <= 2/delta` for `delta`-permissible encodings.
-/
theorem rs97PlaneSetPlanePointAcceptProb_le_sqrtError_add_bestPointAgreement_dim3_explicit
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) (delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      Real.sqrt
          (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
            alphaPlus (F := F) r) +
        (2 / delta) * rs97BestPointAgreement (F := F) r Tpoint := by
  classical
  let accept := rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
  let err :=
    10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
      alphaPlus (F := F) r
  let best := rs97BestPointAgreement (F := F) r Tpoint
  obtain ⟨g, hg⟩ :=
    rs97_theorem7_dim3_strong_sqrt_parameterizedAgreement_explicit
      Tpoint Tplane r delta accept hTdeg hdelta_pos hfield le_rfl
  have hbest :
      pointAgreementFraction Tpoint g ≤ best := by
    exact pointAgreementFraction_le_rs97BestPointAgreement (F := F) Tpoint g
  have hprod : delta * (accept - Real.sqrt err) ≤ 2 * best := by
    nlinarith [hg, hbest]
  have hdiv : accept - Real.sqrt err ≤ 2 * best / delta := by
    rw [le_div_iff₀ hdelta_pos]
    nlinarith
  change accept ≤ Real.sqrt err + (2 / delta) * best
  have hcoeff : (2 / delta) * best = 2 * best / delta := by
    ring
  rw [hcoeff]
  linarith

/--
Plane-point acceptance is controlled by the square-root RS error term plus the
best global point agreement, with existential constants.
-/
theorem rs97PlaneSetPlanePointAcceptProb_le_sqrtError_add_bestPointAgreement_dim3 :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (delta : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          Real.sqrt
              (C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
                alphaPlus (F := F) r) +
            (2 / delta) * rs97BestPointAgreement (F := F) r Tpoint := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r delta hTdeg hdelta_pos hfield
  exact rs97PlaneSetPlanePointAcceptProb_le_sqrtError_add_bestPointAgreement_dim3_explicit
    Tpoint Tplane r delta hTdeg hdelta_pos hfield

/--
Cubic reconstruction in the style of Claim 4.12 of [DFKRS], stated with an explicit
intermediate permissibility threshold `delta`.

If the plane-point acceptance level is above

`2 * rho / delta + sqrt(error(delta))`,

then some degree-`≤ r` encoding agrees with the point table on at least `rho` of the domain.
Taking `delta = rho^(2/3)` gives the cubic-root reconstruction scale of [DFKRS]: the
`2 * rho / delta` term becomes `2 * rho^(1/3)`, and the square-root error term is of the same
order when the field error `alphaPlus r` is below `rho^(2/3)`.
-/
theorem rs97_theorem7_dim3_strong_reconstructionFromDelta_explicit
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) (rho delta gamma : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hthreshold :
      2 * rho / delta +
          Real.sqrt
            (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
              alphaPlus (F := F) r) <
        gamma)
    (haccept : gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane) :
    ∃ g : RS97Encoding F 3 r,
      rho ≤ pointAgreementFraction Tpoint g := by
  classical
  let err :=
    10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
      alphaPlus (F := F) r
  obtain ⟨g, hg⟩ :=
    rs97_theorem7_dim3_strong_sqrt_parameterizedAgreement_explicit
      Tpoint Tplane r delta gamma hTdeg hdelta_pos hfield haccept
  refine ⟨g, ?_⟩
  have hrho_le :
      rho ≤ delta * (gamma - Real.sqrt err) / 2 := by
    change 2 * rho / delta + Real.sqrt err < gamma at hthreshold
    have hlt : 2 * rho / delta < gamma - Real.sqrt err := by
      linarith
    have hmul := mul_lt_mul_of_pos_left hlt hdelta_pos
    have hleft : delta * (2 * rho / delta) = 2 * rho := by
      field_simp [ne_of_gt hdelta_pos]
    rw [hleft] at hmul
    nlinarith
  exact hrho_le.trans hg

/--
Cubic reconstruction in the style of Claim 4.12 of [DFKRS], with existential constants.
-/
theorem rs97_theorem7_dim3_strong_reconstructionFromDelta :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta gamma : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        2 * rho / delta +
            Real.sqrt
              (C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
                alphaPlus (F := F) r) <
          gamma →
        gamma ≤ rs97PlaneSetPlanePointAcceptProb Tpoint Tplane →
        ∃ g : RS97Encoding F 3 r,
          rho ≤ pointAgreementFraction Tpoint g := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r rho delta gamma hTdeg hdelta_pos hfield hthreshold haccept
  exact rs97_theorem7_dim3_strong_reconstructionFromDelta_explicit
    Tpoint Tplane r rho delta gamma hTdeg hdelta_pos hfield hthreshold haccept

/--
Contrapositive cubic acceptance bound, in the form used in Claim 4.12 of [DFKRS].

If no degree-`≤ r` encoding agrees with the point table on a `rho` fraction of points, then the
`RS97PlaneSet` plane-point acceptance probability is at most

`2 * rho / delta + sqrt(error(delta))`.

With `delta = rho^(2/3)` this is the cubic-root scale, up to the field-error term. Over the
`d = 3` plane-set sampler this bound can replace the linear Theorem 7 in cubic Claim 4.12
arguments.
-/
theorem rs97_theorem7_dim3_strong_cubicAcceptanceBoundFromDelta_explicit
    (Tpoint : (Fin 3 → F) → F)
    (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
    (r : ℕ) (rho delta : ℝ)
    (hTdeg : RS97PlaneSetTableDegreeLE Tplane r)
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hno : ∀ g : RS97Encoding F 3 r, pointAgreementFraction Tpoint g < rho) :
    rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      2 * rho / delta +
        Real.sqrt
          (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
            alphaPlus (F := F) r) := by
  classical
  by_contra hle
  have hgt :
      2 * rho / delta +
          Real.sqrt
            (10 * (3 * Real.rpow (alphaPlus (F := F) r) (1 / (2 : ℝ)) + delta) +
              alphaPlus (F := F) r) <
        rs97PlaneSetPlanePointAcceptProb Tpoint Tplane :=
    not_le.mp hle
  obtain ⟨g, hg⟩ :=
    rs97_theorem7_dim3_strong_reconstructionFromDelta_explicit
      Tpoint Tplane r rho delta
      (rs97PlaneSetPlanePointAcceptProb Tpoint Tplane)
      hTdeg hdelta_pos hfield hgt le_rfl
  exact not_le_of_gt (hno g) hg

/--
Contrapositive cubic acceptance bound, with existential constants.
-/
theorem rs97_theorem7_dim3_strong_cubicAcceptanceBoundFromDelta :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : RS97Encoding F 3 r, pointAgreementFraction Tpoint g < rho) →
        rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta +
            Real.sqrt
              (C * (3 * Real.rpow (alphaPlus (F := F) r) (1 / c) + delta) +
                alphaPlus (F := F) r) := by
  refine ⟨10, 2, by norm_num, by norm_num, ?_⟩
  intro Tpoint Tplane r rho delta hTdeg hdelta_pos hfield hno
  exact rs97_theorem7_dim3_strong_cubicAcceptanceBoundFromDelta_explicit
    Tpoint Tplane r rho delta hTdeg hdelta_pos hfield hno

end

end
end PCP.RazSafra
