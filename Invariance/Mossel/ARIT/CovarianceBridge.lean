import Invariance.Mossel.ARIT.RelationLaw
import Invariance.Mossel.CJ.MomentMatching
import Invariance.Mossel.Ensemble.Orthonormal

/-!
# Pairwise-independent role covariance

This file formalizes the covariance step in the proof of Theorem 6.6 of Mossel, "Gaussian bounds
for noise correlation of functions" (products of low-influence functions over pairwise-independent
spaces): nonconstant orthonormal basis functions belonging to distinct roles have zero joint
moment under a pairwise-independent law. Hence the pairwise-independent law and the product of
its marginals match all moments of degree at most two in the combined role ensemble
(`degreeTwoMomentMatch_pairwiseIndependent_to_piProduct`).
-/

namespace Invariance.Mossel


open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace FiniteProbabilityMass

variable {I Omega : Type*}

/--
Distinct nonconstant role-basis coordinates have zero cross moment under a
pairwise-independent function-valued law.
-/
theorem avg_roleBasis_mul_roleBasis_eq_zero_of_pairwiseIndependent
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m : Nat} (P : FiniteProbabilityMass (I -> Omega))
    (E : forall i : I, FiniteOrthonormalEnsemble (coordinateMarginal P i) m)
    (hpair : forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass P i j))
    {i j : I} (hij : i ≠ j) {a b : Fin (m + 1)}
    (ha : a ≠ 0) (hb : b ≠ 0) :
    P.avg (fun x : I -> Omega => (E i).basis a (x i) * (E j).basis b (x j)) = 0 := by
  have hfactor := pairAvg_eq_mul_marginal_avgs_of_pairwiseIndependent
    (hpair i j hij) ((E i).basis a) ((E j).basis b)
  rw [coordinatePairMass_pairAvg,
    coordinatePairMass_marginalLeft_avg,
    coordinatePairMass_marginalRight_avg,
    ← coordinateMarginal_avg P i,
    ← coordinateMarginal_avg P j] at hfactor
  rw [hfactor, (E i).avg_basis a, (E j).avg_basis b]
  simp [ha, hb]

/-- Functional factorization of every product observable determines independence. -/
theorem pairwiseIndependent_of_pairAvg_eq_mul_marginal_avgs
    {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (P : FiniteProbabilityMass (X × Y))
    (hfactor : forall (f : X -> Real) (g : Y -> Real),
      pairAvg P f g = (marginalLeft P).avg f * (marginalRight P).avg g) :
    pairwiseIndependent P := by
  intro x y
  have h := hfactor (fun x' => if x' = x then 1 else 0)
    (fun y' => if y' = y then 1 else 0)
  unfold pairAvg Probability.FiniteProbabilityMass.avg marginalLeft marginalRight at h
  rw [Fintype.sum_prod_type] at h
  change P.weight (x, y) =
    (∑ y' : Y, P.weight (x, y')) * ∑ x' : X, P.weight (x', y)
  simpa using h

/-- Every two distinct coordinates of a finite product mass are independent. -/
theorem coordinatePairMass_piProductMass_pairwiseIndependent
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    (P : I -> FiniteProbabilityMass Omega) {i j : I} (hij : i ≠ j) :
    pairwiseIndependent (coordinatePairMass (piProductMass P) i j) := by
  apply pairwiseIndependent_of_pairAvg_eq_mul_marginal_avgs
  intro f g
  rw [coordinatePairMass_pairAvg,
    coordinatePairMass_marginalLeft_avg,
    coordinatePairMass_marginalRight_avg]
  let F : I -> Omega -> Real := fun l =>
    if l = i then f else if l = j then g else fun _ => 1
  have hcard : ({i, j} : Finset I).card ≤ 2 := by
    calc
      ({i, j} : Finset I).card ≤ ({j} : Finset I).card + 1 :=
        Finset.card_insert_le i {j}
      _ ≤ 2 := by simp
  have hfactor := rWiseIndependentUpTo_piProductMass (J := I) (A := Omega) P 2
    ({i, j} : Finset I) hcard F
  simpa [F, hij, Ne.symm hij] using hfactor

/--
The basis family consisting of the constant together with every role's
nonconstant marginal basis block.
-/
def roleBasisFamily
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat} {P : FiniteProbabilityMass (I -> Omega)}
    (E : forall i : I, FiniteOrthonormalEnsemble (coordinateMarginal P i) m)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (a : Fin (M + 1)) (x : I -> Omega) : Real :=
  match decode a with
  | none => 1
  | some ib => (E ib.1).basis ib.2.succ (x ib.1)

/--
The combined constant-plus-role-block family `roleBasisFamily` as an orthonormal ensemble on a
joint law whose role coordinates are pairwise independent; pairwise independence gives
orthonormality across roles.
-/
def pairwiseIndependentRoleEnsemble
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat} (P : FiniteProbabilityMass (I -> Omega))
    (E : forall i : I, FiniteOrthonormalEnsemble (coordinateMarginal P i) m)
    (hpair : forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass P i j))
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    FiniteOrthonormalEnsemble P M where
  basis := roleBasisFamily E decode
  basis_zero := by
    funext x
    simp [roleBasisFamily, hzero]
  orthonormal := by
    intro a b
    cases ha : decode a with
    | none =>
        cases hb : decode b with
        | none =>
            have hab : a = b := decode.injective (ha.trans hb.symm)
            simp [roleBasisFamily, hb, hab, FiniteProbabilityMass.avg_const]
        | some jb =>
            have hab : a ≠ b := by
              intro hab
              subst b
              rw [ha] at hb
              simp at hb
            have hmean :
                P.avg (fun x : I -> Omega =>
                  (E jb.1).basis jb.2.succ (x jb.1)) = 0 := by
              change coordinateAvg P jb.1 ((E jb.1).basis jb.2.succ) = 0
              rw [← coordinateMarginal_avg P jb.1, (E jb.1).avg_basis]
              simp
            simpa [roleBasisFamily, ha, hb, hab] using hmean
    | some ia =>
        cases hb : decode b with
        | none =>
            have hab : a ≠ b := by
              intro hab
              subst b
              rw [ha] at hb
              simp at hb
            have hmean :
                P.avg (fun x : I -> Omega =>
                  (E ia.1).basis ia.2.succ (x ia.1)) = 0 := by
              change coordinateAvg P ia.1 ((E ia.1).basis ia.2.succ) = 0
              rw [← coordinateMarginal_avg P ia.1, (E ia.1).avg_basis]
              simp
            simpa [roleBasisFamily, ha, hb, hab] using hmean
        | some jb =>
            rcases ia with ⟨i, u⟩
            rcases jb with ⟨j, v⟩
            by_cases hij : i = j
            · subst j
              have hmoment :
                  P.avg (fun x : I -> Omega =>
                    (E i).basis u.succ (x i) * (E i).basis v.succ (x i)) =
                    if u = v then 1 else 0 := by
                change coordinateAvg P i
                    (fun omega => (E i).basis u.succ omega *
                      (E i).basis v.succ omega) = _
                rw [← coordinateMarginal_avg P i, (E i).orthonormal]
                simp
              have hab_iff : a = b ↔ u = v := by
                constructor
                · intro hab
                  have hdecode := congrArg decode hab
                  rw [ha, hb] at hdecode
                  exact congrArg Prod.snd (Option.some.inj hdecode)
                · intro huv
                  subst v
                  exact decode.injective (ha.trans hb.symm)
              simpa [roleBasisFamily, ha, hb, hab_iff] using hmoment
            · have hcross :=
                avg_roleBasis_mul_roleBasis_eq_zero_of_pairwiseIndependent
                  P E hpair hij (Fin.succ_ne_zero u) (Fin.succ_ne_zero v)
              have hab : a ≠ b := by
                intro hab
                have hdecode := congrArg decode hab
                rw [ha, hb] at hdecode
                exact hij (congrArg Prod.fst (Option.some.inj hdecode))
              simpa [roleBasisFamily, ha, hb, hab] using hcross

/--
The ensemble `E i` of the `i`-th factor, viewed as an orthonormal ensemble for the `i`-th
coordinate marginal of the product law `piProductMass P`, which equals `P i`.
-/
def piProductCoordinateEnsemble
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m : Nat} (P : I -> FiniteProbabilityMass Omega)
    (E : forall i : I, FiniteOrthonormalEnsemble (P i) m) (i : I) :
    FiniteOrthonormalEnsemble (coordinateMarginal (piProductMass P) i) m where
  basis := (E i).basis
  basis_zero := (E i).basis_zero
  orthonormal := by
    intro a b
    calc
      (coordinateMarginal (piProductMass P) i).avg
          (fun omega => (E i).basis a omega * (E i).basis b omega) =
        coordinateAvg (piProductMass P) i
          (fun omega => (E i).basis a omega * (E i).basis b omega) :=
            coordinateMarginal_avg (piProductMass P) i _
      _ = (P i).avg (fun omega => (E i).basis a omega * (E i).basis b omega) :=
            coordinateAvg_piProductMass P i _
      _ = if a = b then 1 else 0 := (E i).orthonormal a b

/-- The constant-plus-role-block ensemble on the independent product law. -/
def piProductRoleEnsemble
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat} (P : I -> FiniteProbabilityMass Omega)
    (E : forall i : I, FiniteOrthonormalEnsemble (P i) m)
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    FiniteOrthonormalEnsemble (piProductMass P) M :=
  pairwiseIndependentRoleEnsemble (piProductMass P)
    (piProductCoordinateEnsemble P E)
    (fun _i _j hij => coordinatePairMass_piProductMass_pairwiseIndependent P hij)
    decode hzero

/--
The covariance step of Mossel's Theorem 6.6, in the form used by the ordered-hybrid invariance
theorem: a pairwise-independent law and the product of its marginals match all moments of
degree at most two in the combined role ensemble.
-/
theorem degreeTwoMomentMatch_pairwiseIndependent_to_piProduct
    [Fintype I] [DecidableEq I] [Fintype Omega] [DecidableEq Omega]
    {m M : Nat} (P : FiniteProbabilityMass (I -> Omega))
    (E : forall i : I, FiniteOrthonormalEnsemble (coordinateMarginal P i) m)
    (hpair : forall i j : I, i ≠ j ->
      pairwiseIndependent (coordinatePairMass P i j))
    (decode : Fin (M + 1) ≃ Option (I × Fin m))
    (hzero : decode 0 = none) :
    DegreeTwoMomentMatch P
      (piProductMass (fun i : I => coordinateMarginal P i))
      (roleBasisFamily E decode)
      (roleBasisFamily
        (piProductCoordinateEnsemble (fun i : I => coordinateMarginal P i) E)
        decode) := by
  exact FiniteOrthonormalEnsemble.degreeTwoMomentMatch_of_orthonormal
    (pairwiseIndependentRoleEnsemble P E hpair decode hzero)
    (piProductRoleEnsemble (fun i : I => coordinateMarginal P i) E decode hzero)

end FiniteProbabilityMass

end

end Invariance.Mossel
