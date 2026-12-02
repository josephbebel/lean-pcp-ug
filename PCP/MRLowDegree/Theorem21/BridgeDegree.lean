import PCP.MRLowDegree.Theorem21.BridgeRestriction
import PCP.MRLowDegree.ManifoldLDT.RadialSpecialization
import PCP.DHK.Filler.Basic

/-!
# Degree reduction for an explaining global polynomial

Part of the proof of Theorem 21 of Moshkovitz–Raz, "Sub-Constant Error Low Degree Test of
Almost Linear Size".  `PCP.MRLowDegree.Theorem21.BridgeRestriction` proves that a global
polynomial explaining a hyper-view (`manifoldNonzeroBridgeGlobalExplains`) agrees with the
ordinary trivariate manifold restriction on every parameter with `t₀ ≠ 0`.  This file turns
that pointwise nonzero-slice agreement into the Section 10 degree-reduction conclusion.

The finite-field degree gap is explicit: if the global top degree is smaller
than the number of nonzero field elements, then agreement on all nonzero
`t₀` values determines the radial univariate restriction.  Since the local
oracle has trivariate degree at most `d₀`, all radial restrictions have degree
at most `d₀`; the top-homogeneous argument then forces the global polynomial
to have total degree at most `d₀`.
-/

namespace PCP.MRLowDegree
section
open DHK

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller Probability

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d₀ : ℕ}

/-- The nonzero elements of `F`, the values of `t₀` on the nonzero slice. -/
def nonzeroScalarFinset (F : Type*) [Fintype F] [Zero F] [DecidableEq F] : Finset F :=
  Finset.univ.filter fun t : F => t ≠ 0

@[simp]
theorem mem_nonzeroScalarFinset
    {F : Type*} [Fintype F] [Zero F] [DecidableEq F] {t : F} :
    t ∈ nonzeroScalarFinset F ↔ t ≠ 0 := by
  simp [nonzeroScalarFinset]

/-- The nonzero-scalar finset has cardinality `|F| - 1`. -/
theorem card_nonzeroScalarFinset
    (F : Type*) [Fintype F] [Zero F] [DecidableEq F] :
    (nonzeroScalarFinset F).card = Fintype.card F - 1 := by
  rw [nonzeroScalarFinset]
  have hfilter :
      (Finset.univ.filter fun t : F => t ≠ 0) = Finset.univ.erase 0 := by
    ext t
    simp
  rw [hfilter, Finset.card_erase_of_mem (Finset.mem_univ 0)]
  simp

/--
Evaluating the radial specialization at `a` is the same as evaluating the
original trivariate polynomial at `(a,0,0)`.
-/
theorem eval_radialSpecializationPolynomial
    (Q : MvPolynomial (Fin 3) F) (a : F) :
    Polynomial.eval a (radialSpecializationPolynomial (F := F) Q) =
      MvPolynomial.eval (fun i : Fin 3 => if i = 0 then a else 0) Q := by
  change (Polynomial.aeval a)
      (MvPolynomial.aeval (radialCoordinatePolynomial (F := F)) Q) =
    MvPolynomial.aeval (fun i : Fin 3 => if i = 0 then a else 0) Q
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun f : Fin 3 → F => MvPolynomial.aeval f Q)
  funext i
  by_cases hi : i = 0 <;> simp [radialCoordinatePolynomial, hi]

/-- Restricting a global polynomial to a radial line does not increase degree. -/
theorem lineRestrictionPolynomial_natDegree_le_totalDegree
    (z : ManifoldAmbient F m) (P : MvPolynomial (Fin m) F) :
    (lineRestrictionPolynomial z P).natDegree ≤ P.totalDegree := by
  let zeroDir : ManifoldDirection F m := 0
  calc
    (lineRestrictionPolynomial z P).natDegree =
        (radialSpecializationPolynomial (F := F)
          (manifoldRestrictionPolynomial (K := F) (F := F)
            z zeroDir zeroDir P)).natDegree := by
          rw [radialSpecialization_manifoldRestrictionPolynomial]
    _ ≤
        (manifoldRestrictionPolynomial (K := F) (F := F)
          z zeroDir zeroDir P).totalDegree :=
          radialSpecializationPolynomial_natDegree_le_totalDegree
            (F := F)
            (manifoldRestrictionPolynomial (K := F) (F := F)
              z zeroDir zeroDir P)
    _ ≤ P.totalDegree :=
          manifoldRestrictionPolynomial_totalDegree_le
            (K := F) (F := F) z zeroDir zeroDir P

/--
If `P` explains the hyper-view `(y₁, y₂)` and its radial line restriction at `z` has degree at
most `D`, where `d₀ ≤ D` and `D` is smaller than the number of nonzero scalars, then that line
restriction has degree at most `d₀`: it agrees with the local oracle's radial specialization
at every nonzero `t₀`.
-/
theorem lineRestrictionPolynomial_natDegree_le_of_bridgeGlobalExplains
    [Fintype F] [DecidableEq F]
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (z : ManifoldAmbient F m) (y₁ y₂ : ManifoldDirection K m)
    {D : ℕ}
    (hline_degree : (lineRestrictionPolynomial z P).natDegree ≤ D)
    (hd₀D : d₀ ≤ D)
    (hD_card : D < (nonzeroScalarFinset F).card)
    (hexplains :
      manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m)
        A P (y₁, y₂)) :
    (lineRestrictionPolynomial z P).natDegree ≤ d₀ := by
  let localRadial : Polynomial F :=
    radialSpecializationPolynomial (F := F) (A (z, y₁, y₂))
  have hlocal_degree : localRadial.natDegree ≤ d₀ :=
    (radialSpecializationPolynomial_natDegree_le_totalDegree
      (F := F) (A (z, y₁, y₂))).trans (A.degree_le (z, y₁, y₂))
  have hlocal_degree_D : localRadial.natDegree ≤ D :=
    hlocal_degree.trans hd₀D
  have heq_on_nonzero :
      ∀ a : F, a ∈ nonzeroScalarFinset F →
        Polynomial.eval a (lineRestrictionPolynomial z P) =
          Polynomial.eval a localRadial := by
    intro a ha
    let t : ManifoldParam F := fun i : Fin 3 => if i = 0 then a else 0
    have ht₀ : t 0 ≠ 0 := by
      simpa [t] using ha
    have hbridge :
        MvPolynomial.eval t
            (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) =
          MvPolynomial.eval t (A (z, y₁, y₂)) :=
      eval_manifoldRestrictionPolynomial_eq_local_of_bridgeGlobalExplains
        (K := K) (F := F) (m := m) (d₀ := d₀)
        A P z y₁ y₂ t ht₀ hexplains
    have hleft :
        Polynomial.eval a (lineRestrictionPolynomial z P) =
          MvPolynomial.eval t
            (manifoldRestrictionPolynomial (F := F) z y₁ y₂ P) := by
      rw [← radialSpecialization_manifoldRestrictionPolynomial
        (K := K) (F := F) z y₁ y₂ P]
      rw [eval_radialSpecializationPolynomial]
    have hright :
        Polynomial.eval a localRadial =
          MvPolynomial.eval t (A (z, y₁, y₂)) := by
      dsimp [localRadial]
      rw [eval_radialSpecializationPolynomial]
    exact hleft.trans (hbridge.trans hright.symm)
  have hpoly :
      lineRestrictionPolynomial z P = localRadial :=
    PCP.polynomial_eq_of_natDegree_le_of_eq_on_finset
      (p := lineRestrictionPolynomial z P) (q := localRadial)
      (S := nonzeroScalarFinset F) (d := D)
      hline_degree hlocal_degree_D hD_card heq_on_nonzero
  rw [hpoly]
  exact hlocal_degree

/--
Degree-reduction consequence (Lemma 10.2 of Moshkovitz–Raz) for a single explaining
polynomial: if the top degree is below the number of nonzero scalars, a global polynomial that
explains a hyper-view has total degree `≤ d₀`.
-/
theorem totalDegree_le_of_bridgeGlobalExplains_of_topDegree_lt_nonzeroScalarCard
    [Fintype F] [DecidableEq F]
    (A : LowDegreeManifoldLDTOracle K F m d₀)
    (P : MvPolynomial (Fin m) F)
    (h : ManifoldNonzeroHyper K m)
    (hcard : P.totalDegree < (nonzeroScalarFinset F).card)
    (hexplains :
      manifoldNonzeroBridgeGlobalExplains (K := K) (F := F) (m := m) A P h) :
    P.totalDegree ≤ d₀ := by
  by_contra hnot
  have htop_gt : d₀ < P.totalDegree := Nat.lt_of_not_ge hnot
  have hline_degree :
      ∀ z : ManifoldAmbient F m,
        (lineRestrictionPolynomial z P).natDegree ≤ d₀ := by
    intro z
    exact lineRestrictionPolynomial_natDegree_le_of_bridgeGlobalExplains
      (K := K) (F := F) (m := m) (d₀ := d₀)
      A P z h.1 h.2
      (D := P.totalDegree)
      (lineRestrictionPolynomial_natDegree_le_totalDegree (F := F) z P)
      (Nat.le_of_lt htop_gt)
      hcard
      hexplains
  let top : MvPolynomial (Fin m) F := homogeneousDegreePart P.totalDegree P
  have htop_zero : ∀ z : ManifoldAmbient F m, MvPolynomial.eval z top = 0 := by
    intro z
    exact topHomogeneous_eval_eq_zero_of_lineRestriction_natDegree_le
      (F := F) z P (hline_degree z) htop_gt
  have hP_ne : P ≠ 0 := by
    intro hP
    rw [hP] at htop_gt
    simp at htop_gt
  have htop_ne : top ≠ 0 := by
    simpa [top] using topHomogeneousPart_ne_zero (P := P) hP_ne
  have htop_deg : top.totalDegree ≤ P.totalDegree := by
    simpa [top] using topHomogeneousPart_totalDegree_le (P := P)
  have hzero_prob_one :
      1 ≤ eventProb (fun z : ManifoldAmbient F m => MvPolynomial.eval z top = 0) := by
    rw [← HadLintest.eventProb_true
      (Sample := ManifoldAmbient F m)]
    exact eventProb_mono fun z _hz => htop_zero z
  have hsz :
      eventProb (fun z : ManifoldAmbient F m => MvPolynomial.eval z top = 0) ≤
        (P.totalDegree : ℝ) / (Fintype.card F : ℝ) :=
    mvPolynomial_zero_eventProb_le_degree_div_card
      (K := F) (n := m) (d := P.totalDegree) top htop_ne htop_deg
  have hdegree_lt_card : P.totalDegree < Fintype.card F :=
    hcard.trans_le (Finset.card_le_univ (s := nonzeroScalarFinset F))
  have hratio_lt_one :
      (P.totalDegree : ℝ) / (Fintype.card F : ℝ) < 1 := by
    have hcard_pos : (0 : ℝ) < Fintype.card F := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card F)
    rw [div_lt_iff₀ hcard_pos]
    have hdegree_real : (P.totalDegree : ℝ) < Fintype.card F := by
      exact_mod_cast hdegree_lt_card
    nlinarith
  linarith

end

end
end PCP.MRLowDegree
