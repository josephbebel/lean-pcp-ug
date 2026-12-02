import PCP.DHK.SubspaceAgreement.AffineFunctional
import PCP.DHK.HadLintest.Statement
import PCP.DHK.SubspaceAgreement.LinearFunctional

/-!
# Finite global extraction from stitched subspace agreement

This file proves the finite-probability step of the Moshkovitz–Raz subspace-agreement argument
that follows the geometric stitching theorem.  Suppose every accepting local view comes with a
stitched global linear functional (`StitchedGlobalExtractionData`), and the mass of accepted
outside-list samples stitched to each global functional is at most that functional's uniform
point agreement with the prover.  Then, if the test accepts outside a candidate list with
probability more than `ε > 0`, some global linear function outside the list agrees with the
prover on at least an `ε / |V →ₗ[K] K|` fraction of points
(`StitchedGlobalExtractionData.extracts`).

The threshold `ε / |V →ₗ[K] K|` comes from pigeonhole over all linear maps.  In Moshkovitz–Raz
the geometric expansion theorem gives a polynomial threshold independent of the number of
global linear maps.  The file ends with the resulting `HadLintestCertificate`.
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest
open Probability

variable {Ω α K V Rand : Type*}

/-! ## Finite probability partition lemmas -/

/-- Partition an event according to the value of a finite-valued map. -/
theorem eventProb_eq_sum_fiber_eventProb
    [Fintype Ω] [Fintype α] [DecidableEq α]
    (E : Ω → Prop) (f : Ω → α) :
    eventProb E = ∑ a : α, eventProb (fun ω : Ω => E ω ∧ f ω = a) := by
  classical
  unfold eventProb Probability.avg
  rw [← Finset.sum_div]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro ω _hω
  by_cases hE : E ω
  · rw [Finset.sum_eq_single (f ω)]
    · simp [hE]
    · intro a _ha hane
      have hne : f ω ≠ a := hane.symm
      simp [hE, hne]
    · intro hmem
      simp at hmem
  · simp [hE]

/--
If an event has mass greater than `ε`, one fiber of any finite-valued map has
mass greater than `ε / |α|`.
-/
theorem exists_fiber_eventProb_gt_div_card_of_lt_eventProb
    [Fintype Ω] [Fintype α] [DecidableEq α] [Nonempty α]
    (E : Ω → Prop) (f : Ω → α) {ε : ℝ}
    (hε : ε < eventProb E) :
    ∃ a : α, ε / (Fintype.card α : ℝ) <
      eventProb (fun ω : Ω => E ω ∧ f ω = a) := by
  classical
  by_contra hnone
  have hall : ∀ a : α,
      eventProb (fun ω : Ω => E ω ∧ f ω = a) ≤
        ε / (Fintype.card α : ℝ) := by
    intro a
    exact le_of_not_gt (by
      intro ha
      exact hnone ⟨a, ha⟩)
  have hsum_le :
      (∑ a : α, eventProb (fun ω : Ω => E ω ∧ f ω = a)) ≤
        ∑ _a : α, ε / (Fintype.card α : ℝ) := by
    exact Finset.sum_le_sum fun a _ha => hall a
  have hcard_ne : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast Fintype.card_ne_zero
  have hsum_const :
      (∑ _a : α, ε / (Fintype.card α : ℝ)) = ε := by
    simp [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hpart := eventProb_eq_sum_fiber_eventProb E f
  nlinarith

/-- An event of positive probability on a finite space has a witness. -/
theorem exists_of_eventProb_pos [Fintype Ω] (E : Ω → Prop)
    (hpos : 0 < eventProb E) :
    ∃ ω : Ω, E ω := by
  classical
  by_contra hnone
  have heq : E = fun _ω : Ω => False := by
    funext ω
    apply propext
    constructor
    · intro hω
      exact False.elim (hnone ⟨ω, hω⟩)
    · intro hfalse
      exact False.elim hfalse
  rw [heq, eventProb_false] at hpos
  linarith

/-! ## Stitched global extraction -/

section LinearMaps

variable [Semiring K] [AddCommMonoid V] [Module K V]

/--
The pigeonhole threshold `ε / |V →ₗ[K] K|` for extracting a heavy global linear function.
-/
def finiteGlobalExtractionThreshold [Fintype (V →ₗ[K] K)] (ε : ℝ) : ℝ :=
  ε / (Fintype.card (V →ₗ[K] K) : ℝ)

theorem finiteGlobalExtractionThreshold_pos [Fintype (V →ₗ[K] K)]
    {ε : ℝ} (hε : 0 < ε) :
    0 < finiteGlobalExtractionThreshold (K := K) (V := V) ε := by
  unfold finiteGlobalExtractionThreshold
  have hcard_pos : 0 < (Fintype.card (V →ₗ[K] K) : ℝ) := by
    exact_mod_cast (Fintype.card_pos_iff.mpr ⟨0⟩ : 0 < Fintype.card (V →ₗ[K] K))
  exact div_pos hε hcard_pos

/--
The output of a stitched subspace-agreement theorem for a fixed point prover `B` and candidate
list.

`globalOf R` is the global linear functional stitched from the local view sampled by `R`.  The
two proof fields say:

* on accepted samples, `B` agrees with `globalOf R` at the sampled point;
* the mass of accepted samples outside the list stitched to any fixed `g` is at most the uniform
  agreement of `g` with `B`.
-/
structure StitchedGlobalExtractionData
    [Fintype Rand] [Fintype V]
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    (candidates : Finset (V →ₗ[K] K)) where
  globalOf : Rand → V →ₗ[K] K
  accepts_agrees :
    ∀ R : Rand, accepts R → B (point R) = globalOf R (point R)
  stitchedMass_le_linearAgreement :
    ∀ g : V →ₗ[K] K,
      eventProb (fun R : Rand =>
        accepts R ∧ outsideLinearList point B candidates R ∧ globalOf R = g) ≤
        linearAgreementProb B g

namespace StitchedGlobalExtractionData

variable [Fintype Rand] [Fintype V] [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]
variable {B : V → K} {point : Rand → V} {accepts : Rand → Prop}
variable {candidates : Finset (V →ₗ[K] K)}

/--
Finite global extraction from stitched local views.  If the accepting
outside-list event has mass greater than `ε`, one stitched global function is
heavy at threshold `ε / |V →ₗ[K] K|` and is not already in the candidate list.
-/
theorem extracts
    (D : StitchedGlobalExtractionData (K := K) (V := V)
      B point accepts candidates)
    {ε : ℝ} (hε_pos : 0 < ε)
    (hε :
      ε < eventProb (fun R : Rand =>
        accepts R ∧ outsideLinearList point B candidates R)) :
    ∃ g : V →ₗ[K] K,
      finiteGlobalExtractionThreshold (K := K) (V := V) ε ≤ linearAgreementProb B g ∧
        g ∉ candidates := by
  classical
  let E : Rand → Prop := fun R => accepts R ∧ outsideLinearList point B candidates R
  have hnonempty : Nonempty (V →ₗ[K] K) := ⟨0⟩
  rcases exists_fiber_eventProb_gt_div_card_of_lt_eventProb
      (E := E) (f := D.globalOf) hε with ⟨g, hg_fiber⟩
  have hthreshold :
      finiteGlobalExtractionThreshold (K := K) (V := V) ε <
        eventProb (fun R : Rand => E R ∧ D.globalOf R = g) := by
    simpa [finiteGlobalExtractionThreshold, E] using hg_fiber
  have hmass :
      eventProb (fun R : Rand => E R ∧ D.globalOf R = g) ≤
        linearAgreementProb B g := by
    simpa [E, and_assoc] using D.stitchedMass_le_linearAgreement g
  have hheavy :
      finiteGlobalExtractionThreshold (K := K) (V := V) ε ≤ linearAgreementProb B g :=
    le_of_lt (hthreshold.trans_le hmass)
  have hfiber_pos :
      0 < eventProb (fun R : Rand => E R ∧ D.globalOf R = g) := by
    have hτ_pos := finiteGlobalExtractionThreshold_pos (K := K) (V := V) hε_pos
    exact hτ_pos.trans hthreshold
  have hg_not : g ∉ candidates := by
    rcases exists_of_eventProb_pos
        (fun R : Rand => E R ∧ D.globalOf R = g) hfiber_pos with ⟨R, hR, hRg⟩
    intro hg_mem
    have hagree : B (point R) = g (point R) := by
      have hlocal := D.accepts_agrees R hR.1
      rw [hRg] at hlocal
      exact hlocal
    exact hR.2 g hg_mem hagree
  exact ⟨g, hheavy, hg_not⟩

end StitchedGlobalExtractionData

end LinearMaps

section FiniteFieldCertificate

variable [Field K] [Fintype K] [DecidableEq K]
variable [AddCommGroup V] [Module K V] [Fintype V] [Nonempty V]
variable [Fintype (V →ₗ[K] K)] [DecidableEq (V →ₗ[K] K)]
variable [Fintype Rand]

/--
The certificate for the Hadamard linearity test (`HadLintestCertificate`) obtained from stitched
subspace-agreement data for the heavy list at threshold `ε / |V →ₗ[K] K|`, the distance of the
linear code over a finite field, and the stated bounds relating `ε`, `δ` and `C`.
-/
def hadLintestCertificateOfStitchedGlobalExtraction
    (B : V → K) (point : Rand → V) (accepts : Rand → Prop)
    {δ C ε : ℝ}
    (D : StitchedGlobalExtractionData (K := K) (V := V)
      B point accepts
      (heavyLinearCandidates B (finiteGlobalExtractionThreshold (K := K) (V := V) ε)))
    (hδ_pos : 0 < δ)
    (hC_nonneg : 0 ≤ C)
    (hε_pos : 0 < ε)
    (hε_budget : ε ≤ C * δ)
    (hfield_tau :
      1 / (Fintype.card K : ℝ) ≤
        finiteGlobalExtractionThreshold (K := K) (V := V) ε ^ (2 : ℕ) / 2)
    (hcard_budget :
      2 / finiteGlobalExtractionThreshold (K := K) (V := V) ε ^ (2 : ℕ) ≤ C / δ ^ 3) :
    HadLintestCertificate (K := K) (V := V) (Rand := Rand) where
  delta := δ
  constant := C
  point := point
  accepts := accepts
  B := B
  candidates := heavyLinearCandidates B
    (finiteGlobalExtractionThreshold (K := K) (V := V) ε)
  delta_pos := hδ_pos
  constant_nonneg := hC_nonneg
  outsideListBound := by
    by_contra hnot
    have hgtC :
        C * δ < eventProb (fun R : Rand =>
          accepts R ∧
            outsideLinearList point B
              (heavyLinearCandidates B
                (finiteGlobalExtractionThreshold (K := K) (V := V) ε)) R) :=
      not_le.mp hnot
    have hgt :
        ε < eventProb (fun R : Rand =>
          accepts R ∧
            outsideLinearList point B
              (heavyLinearCandidates B
                (finiteGlobalExtractionThreshold (K := K) (V := V) ε)) R) :=
      lt_of_le_of_lt hε_budget hgtC
    rcases D.extracts hε_pos hgt with ⟨g, hgheavy, hgnot⟩
    exact hgnot ((mem_heavyLinearCandidates B
      (finiteGlobalExtractionThreshold (K := K) (V := V) ε) g).2 hgheavy)
  card_bound := by
    exact (heavyLinearCandidates_card_le_two_div_tau_sq_finiteField
      (K := K) (V := V) (B := B)
      (finiteGlobalExtractionThreshold_pos (K := K) (V := V) hε_pos)
      hfield_tau).trans hcard_budget

end FiniteFieldCertificate

end HadLintest

end

end PCP.DHK
