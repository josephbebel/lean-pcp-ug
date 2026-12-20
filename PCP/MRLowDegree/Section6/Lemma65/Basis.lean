import PCP.MRLowDegree.Section6.Lemma65.TopCoeff

/-!
# Basis-invariant degree collapse (Lemma 6.5 of Moshkovitz–Raz)

This file proves the degree collapse of Lemma 6.5 of Moshkovitz–Raz (MR), *Sub-constant error
low degree test of almost-linear size*: if a polynomial `P` over `F` of total degree at most
`2(m-1)d` agrees with the plane restrictions of a plane-point oracle with probability above the
Lemma 9.1 threshold `mrLemma9RestrictionThreshold K F m d`, then `P` has total degree at most
`m d`.

The proof chooses a `K`-basis `β` of `K^m` whose vectors are all directions along which most
line restrictions of `P` have degree at most `d`, rewrites `P` in the coordinates of that basis
(`basisPullbackPolynomial`), bounds each coordinate degree by Schwartz–Zippel, and sums the
coordinate degrees.

## Main results

* `basisChangePolynomialEquivalence`: the change of coordinates to a `K`-basis preserves total
  degree and the distribution of line restrictions.
* `totalDegree_le_mul_of_basisLineMass`: low-degree line restrictions along every vector of a
  `K`-basis bound the total degree by `m d`.
* `totalDegree_le_mul_of_planeExplained_gt_basis`: Lemma 6.5 for an arbitrary plane-point oracle.
* `claim1ToClaim2DegreeCollapse_of_planeExplained`: the resulting `DegreeCollapse` for any
  `Surface` whose plane-explanation mass comes from a plane-point oracle, and its instance for the
  fixed-core patched surface.
-/

namespace PCP.MRLowDegree
section
open DHK PCP.MRLowDegree.Section9

noncomputable section

open scoped BigOperators
open Probability PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable {m d : ℕ}

/-! ## Pulling ambient polynomials back to arbitrary basis coordinates -/

/-- The ambient point represented by `F`-coordinates in a `K`-basis of `K^m`. -/
def embeddedBasisParam
    (β : Module.Basis (Fin m) K (Fin m → K)) (x : Fin m → F) : Fin m → F :=
  fun j => ∑ a : Fin m, x a * algebraMap K F (β a j)

/-- The `j`th ambient coordinate as a linear polynomial in basis coordinates. -/
def embeddedBasisCoordinatePolynomial
    (β : Module.Basis (Fin m) K (Fin m → K)) (j : Fin m) :
    MvPolynomial (Fin m) F :=
  ∑ a : Fin m, MvPolynomial.C (algebraMap K F (β a j)) * MvPolynomial.X a

/-- Pull an ambient polynomial back to coordinates in the chosen `K`-basis. -/
def basisPullbackPolynomial
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (embeddedBasisCoordinatePolynomial (K := K) (F := F) β) P

theorem embeddedBasisCoordinatePolynomial_totalDegree_le_one
    (β : Module.Basis (Fin m) K (Fin m → K)) (j : Fin m) :
    (embeddedBasisCoordinatePolynomial (K := K) (F := F) β j).totalDegree ≤ 1 := by
  classical
  unfold embeddedBasisCoordinatePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro a _ha
  calc
    (MvPolynomial.C (algebraMap K F (β a j)) * MvPolynomial.X a :
        MvPolynomial (Fin m) F).totalDegree
        ≤ (MvPolynomial.C (algebraMap K F (β a j)) :
            MvPolynomial (Fin m) F).totalDegree +
            (MvPolynomial.X a : MvPolynomial (Fin m) F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 := by simp

/-- A linear basis-coordinate pullback does not increase total degree. -/
theorem basisPullbackPolynomial_totalDegree_le
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) :
    (basisPullbackPolynomial (K := K) (F := F) β P).totalDegree ≤ P.totalDegree := by
  classical
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (embeddedBasisCoordinatePolynomial (K := K) (F := F) β)
    (embeddedBasisCoordinatePolynomial_totalDegree_le_one (K := K) (F := F) β)
    P

/-- Evaluating the pullback is the same as evaluating the ambient polynomial at
the represented basis-coordinate point. -/
theorem eval_basisPullbackPolynomial
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (basisPullbackPolynomial (K := K) (F := F) β P) =
      MvPolynomial.eval (embeddedBasisParam (K := K) (F := F) β x) P := by
  classical
  change MvPolynomial.aeval x
      (MvPolynomial.aeval (embeddedBasisCoordinatePolynomial (K := K) (F := F) β) P) =
    MvPolynomial.aeval (embeddedBasisParam (K := K) (F := F) β x) P
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun point : Fin m → F => MvPolynomial.aeval point P)
  funext j
  simp [embeddedBasisCoordinatePolynomial, embeddedBasisParam, mul_comm]

/-- The inverse `F`-coordinate map induced by a `K`-basis of `K^m`. -/
def basisInverseParam
    (β : Module.Basis (Fin m) K (Fin m → K)) (z : Fin m → F) : Fin m → F :=
  fun a => ∑ j : Fin m, z j * algebraMap K F ((β.repr (Pi.single j (1 : K))) a)

theorem basis_sum_repr_single_apply
    (β : Module.Basis (Fin m) K (Fin m → K)) (j l : Fin m) :
    (∑ a : Fin m, (β.repr (Pi.single j (1 : K))) a * β a l) =
      (Pi.single j (1 : K) : Fin m → K) l := by
  have hvec := congrArg (fun v : Fin m → K => v l) (β.sum_repr (Pi.single j (1 : K)))
  simpa using hvec

theorem basis_sum_coordinate_repr_single_apply
    (β : Module.Basis (Fin m) K (Fin m → K)) (b a : Fin m) :
    (∑ j : Fin m, β b j * (β.repr (Pi.single j (1 : K))) a) =
      (if b = a then 1 else 0) := by
  classical
  have hrepr : (β.repr (β b)) a = if b = a then 1 else 0 := by
    simpa using β.repr_self_apply b a
  have hstd : (∑ j : Fin m, β b j • (Pi.single j (1 : K) : Fin m → K)) = β b := by
    funext l
    rw [Finset.sum_apply]
    rw [Finset.sum_eq_single l]
    · simp
    · intro j _hj hjl
      change β b j * (Pi.single j (1 : K) : Fin m → K) l = 0
      have hsingle : (Pi.single j (1 : K) : Fin m → K) l = 0 := by
        exact
          Pi.single_eq_of_ne (M := fun _ : Fin m => K) (Ne.symm hjl) (1 : K)
      rw [hsingle, mul_zero]
    · intro hl
      simp at hl
  have hreprsum := congrArg (fun v : Fin m →₀ K => v a)
    (congrArg (fun v : Fin m → K => β.repr v) hstd)
  have hsumrepr :
      (∑ j : Fin m, β b j * (β.repr (Pi.single j (1 : K))) a) =
        (β.repr (β b)) a := by
    simpa [map_sum] using hreprsum
  rw [hsumrepr, hrepr]

theorem embeddedBasisParam_basisInverseParam
    (β : Module.Basis (Fin m) K (Fin m → K)) (z : Fin m → F) :
    embeddedBasisParam (K := K) (F := F) β
        (basisInverseParam (K := K) (F := F) β z) = z := by
  classical
  funext l
  unfold embeddedBasisParam basisInverseParam
  calc
    (∑ a : Fin m,
        (∑ j : Fin m, z j * algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
          algebraMap K F (β a l))
        = ∑ a : Fin m, ∑ j : Fin m,
            z j * (algebraMap K F ((β.repr (Pi.single j (1 : K))) a) *
              algebraMap K F (β a l)) := by
          apply Finset.sum_congr rfl
          intro a _ha
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro j _hj
          ring
    _ = ∑ j : Fin m, ∑ a : Fin m,
            z j * (algebraMap K F ((β.repr (Pi.single j (1 : K))) a) *
              algebraMap K F (β a l)) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin m,
            z j * algebraMap K F ((Pi.single j (1 : K) : Fin m → K) l) := by
          apply Finset.sum_congr rfl
          intro j _hj
          calc
            (∑ a : Fin m,
              z j * (algebraMap K F ((β.repr (Pi.single j (1 : K))) a) *
                algebraMap K F (β a l)))
                = z j * ∑ a : Fin m,
                    algebraMap K F (((β.repr (Pi.single j (1 : K))) a) * β a l) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro a _ha
                  rw [map_mul]
            _ = z j * algebraMap K F ((Pi.single j (1 : K) : Fin m → K) l) := by
                  rw [← map_sum, basis_sum_repr_single_apply (K := K) β j l]
    _ = z l := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro j _hj hjl
            have hsingle : (Pi.single j (1 : K) : Fin m → K) l = 0 := by
              exact
                Pi.single_eq_of_ne (M := fun _ : Fin m => K) (Ne.symm hjl) (1 : K)
            rw [hsingle, map_zero, mul_zero]
          · intro hl
            simp at hl

theorem basisInverseParam_embeddedBasisParam
    (β : Module.Basis (Fin m) K (Fin m → K)) (x : Fin m → F) :
    basisInverseParam (K := K) (F := F) β
        (embeddedBasisParam (K := K) (F := F) β x) = x := by
  classical
  funext a
  unfold basisInverseParam embeddedBasisParam
  calc
    (∑ j : Fin m,
        (∑ b : Fin m, x b * algebraMap K F (β b j)) *
          algebraMap K F ((β.repr (Pi.single j (1 : K))) a))
        = ∑ j : Fin m, ∑ b : Fin m,
            x b * (algebraMap K F (β b j) *
              algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) := by
          apply Finset.sum_congr rfl
          intro j _hj
          rw [Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro b _hb
          ring
    _ = ∑ b : Fin m, ∑ j : Fin m,
            x b * (algebraMap K F (β b j) *
              algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) := by
          rw [Finset.sum_comm]
    _ = ∑ b : Fin m,
            x b * algebraMap K F (if b = a then (1 : K) else 0) := by
          apply Finset.sum_congr rfl
          intro b _hb
          calc
            (∑ j : Fin m,
              x b * (algebraMap K F (β b j) *
                algebraMap K F ((β.repr (Pi.single j (1 : K))) a)))
                = x b * ∑ j : Fin m,
                    algebraMap K F (β b j * (β.repr (Pi.single j (1 : K))) a) := by
                  rw [Finset.mul_sum]
                  apply Finset.sum_congr rfl
                  intro j _hj
                  rw [map_mul]
            _ = x b * algebraMap K F (if b = a then (1 : K) else 0) := by
                  rw [← map_sum, basis_sum_coordinate_repr_single_apply (K := K) β b a]
    _ = x a := by
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _hb hba
            simp [hba]
          · intro ha
            simp at ha

/-- The finite coordinate equivalence induced by extending a `K`-basis to `F`. -/
def embeddedBasisParamEquiv
    (β : Module.Basis (Fin m) K (Fin m → K)) : (Fin m → F) ≃ (Fin m → F) where
  toFun := embeddedBasisParam (K := K) (F := F) β
  invFun := basisInverseParam (K := K) (F := F) β
  left_inv := basisInverseParam_embeddedBasisParam (K := K) (F := F) β
  right_inv := embeddedBasisParam_basisInverseParam (K := K) (F := F) β

/-- The inverse basis-coordinate map as a linear polynomial substitution. -/
def basisInverseCoordinatePolynomial
    (β : Module.Basis (Fin m) K (Fin m → K)) (a : Fin m) :
    MvPolynomial (Fin m) F :=
  ∑ j : Fin m,
    MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
      MvPolynomial.X j

/-- Pull a polynomial back by the inverse basis-coordinate map. -/
def basisInversePullbackPolynomial
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) : MvPolynomial (Fin m) F :=
  MvPolynomial.aeval (basisInverseCoordinatePolynomial (K := K) (F := F) β) P

theorem basisInverseCoordinatePolynomial_totalDegree_le_one
    (β : Module.Basis (Fin m) K (Fin m → K)) (a : Fin m) :
    (basisInverseCoordinatePolynomial (K := K) (F := F) β a).totalDegree ≤ 1 := by
  classical
  unfold basisInverseCoordinatePolynomial
  apply MvPolynomial.totalDegree_finsetSum_le
  intro j _hj
  calc
    (MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
        MvPolynomial.X j : MvPolynomial (Fin m) F).totalDegree
        ≤ (MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) :
            MvPolynomial (Fin m) F).totalDegree +
            (MvPolynomial.X j : MvPolynomial (Fin m) F).totalDegree :=
          MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 := by simp

theorem basisInversePullbackPolynomial_totalDegree_le
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) :
    (basisInversePullbackPolynomial (K := K) (F := F) β P).totalDegree ≤ P.totalDegree := by
  classical
  exact totalDegree_aeval_le_of_totalDegree_le_one
    (basisInverseCoordinatePolynomial (K := K) (F := F) β)
    (basisInverseCoordinatePolynomial_totalDegree_le_one (K := K) (F := F) β)
    P

theorem eval_basisInverseCoordinatePolynomial
    (β : Module.Basis (Fin m) K (Fin m → K)) (z : Fin m → F) (a : Fin m) :
    MvPolynomial.eval z (basisInverseCoordinatePolynomial (K := K) (F := F) β a) =
      basisInverseParam (K := K) (F := F) β z a := by
  classical
  simp [basisInverseCoordinatePolynomial, basisInverseParam, mul_comm]

theorem aeval_basisInverseCoordinate_embeddedBasisCoordinatePolynomial
    (β : Module.Basis (Fin m) K (Fin m → K)) (l : Fin m) :
    MvPolynomial.aeval (basisInverseCoordinatePolynomial (K := K) (F := F) β)
      (embeddedBasisCoordinatePolynomial (K := K) (F := F) β l) = MvPolynomial.X l := by
  classical
  unfold embeddedBasisCoordinatePolynomial basisInverseCoordinatePolynomial
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  calc
    (∑ a : Fin m,
      MvPolynomial.C (algebraMap K F (β a l)) *
        ∑ j : Fin m,
          MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
            MvPolynomial.X j)
        = ∑ a : Fin m, ∑ j : Fin m,
            MvPolynomial.C (algebraMap K F (β a l)) *
              (MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
                MvPolynomial.X j) := by
          apply Finset.sum_congr rfl
          intro a _ha
          rw [Finset.mul_sum]
    _ = ∑ j : Fin m, ∑ a : Fin m,
            MvPolynomial.C (algebraMap K F (β a l)) *
              (MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
                MvPolynomial.X j) := by
          rw [Finset.sum_comm]
    _ = ∑ j : Fin m,
            MvPolynomial.C (algebraMap K F ((Pi.single j (1 : K) : Fin m → K) l)) *
              MvPolynomial.X j := by
          apply Finset.sum_congr rfl
          intro j _hj
          have hsum :
              (∑ a : Fin m,
                algebraMap K F (((β.repr (Pi.single j (1 : K))) a) * β a l)) =
                algebraMap K F ((Pi.single j (1 : K) : Fin m → K) l) := by
            rw [← map_sum, basis_sum_repr_single_apply (K := K) β j l]
          have hC :
              (∑ a : Fin m,
                MvPolynomial.C (algebraMap K F
                  (((β.repr (Pi.single j (1 : K))) a) * β a l)) :
                  MvPolynomial (Fin m) F) =
                MvPolynomial.C (∑ a : Fin m,
                  algebraMap K F (((β.repr (Pi.single j (1 : K))) a) * β a l)) := by
            simp [map_sum]
          calc
            (∑ a : Fin m,
              MvPolynomial.C (algebraMap K F (β a l)) *
                (MvPolynomial.C (algebraMap K F ((β.repr (Pi.single j (1 : K))) a)) *
                  MvPolynomial.X j))
                = (∑ a : Fin m,
                    MvPolynomial.C (algebraMap K F
                      (((β.repr (Pi.single j (1 : K))) a) * β a l))) *
                    MvPolynomial.X j := by
                  rw [Finset.sum_mul]
                  apply Finset.sum_congr rfl
                  intro a _ha
                  rw [map_mul]
                  simp only [MvPolynomial.C_mul]
                  ring
            _ = MvPolynomial.C
                    (algebraMap K F ((Pi.single j (1 : K) : Fin m → K) l)) *
                  MvPolynomial.X j := by
                  rw [hC, hsum]
    _ = MvPolynomial.X l := by
          rw [Finset.sum_eq_single l]
          · simp
          · intro j _hj hjl
            have hsingle : (Pi.single j (1 : K) : Fin m → K) l = 0 := by
              exact
                Pi.single_eq_of_ne (M := fun _ : Fin m => K) (Ne.symm hjl) (1 : K)
            rw [hsingle, map_zero]
            simp
          · intro hl
            simp at hl

theorem basisInversePullback_basisPullbackPolynomial
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) :
    basisInversePullbackPolynomial (K := K) (F := F) β
      (basisPullbackPolynomial (K := K) (F := F) β P) = P := by
  classical
  unfold basisInversePullbackPolynomial basisPullbackPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  have hcoord :
      (fun i : Fin m =>
        MvPolynomial.aeval (basisInverseCoordinatePolynomial (K := K) (F := F) β)
          (embeddedBasisCoordinatePolynomial (K := K) (F := F) β i)) =
        fun i => MvPolynomial.X i := by
    funext i
    exact aeval_basisInverseCoordinate_embeddedBasisCoordinatePolynomial
      (K := K) (F := F) β i
  rw [hcoord]
  exact MvPolynomial.aeval_X_left_apply P

theorem aeval_ambientLineCoordinate_embeddedBasisCoordinatePolynomial
    (β : Module.Basis (Fin m) K (Fin m → K)) (a : Fin m)
    (x : Fin m → F) (j : Fin m) :
    MvPolynomial.aeval (ambientLineCoordinatePolynomial (F := F) x (Pi.single a (1 : F)))
      (embeddedBasisCoordinatePolynomial (K := K) (F := F) β j) =
    ambientLineCoordinatePolynomial (F := F)
      (embeddedBasisParam (K := K) (F := F) β x)
      (embeddedSubfieldVector (K := K) (F := F) (β a)) j := by
  classical
  unfold embeddedBasisCoordinatePolynomial embeddedBasisParam embeddedSubfieldVector
    ambientLineCoordinatePolynomial
  simp only [map_sum, map_mul, MvPolynomial.aeval_C, MvPolynomial.aeval_X]
  calc
    (∑ b : Fin m,
        (algebraMap F (MvPolynomial (Fin 1) F)) (algebraMap K F (β b j)) *
          (MvPolynomial.C (x b) +
            MvPolynomial.C ((Pi.single a (1 : F) : Fin m → F) b) * MvPolynomial.X 0))
        = ∑ b : Fin m, (
            (algebraMap F (MvPolynomial (Fin 1) F)) (algebraMap K F (β b j)) *
                MvPolynomial.C (x b) +
              (algebraMap F (MvPolynomial (Fin 1) F)) (algebraMap K F (β b j)) *
                (MvPolynomial.C ((Pi.single a (1 : F) : Fin m → F) b) *
                  MvPolynomial.X 0)) := by
          apply Finset.sum_congr rfl
          intro b _hb
          ring
    _ = (∑ b : Fin m,
            MvPolynomial.C (x b) * MvPolynomial.C (algebraMap K F (β b j))) +
          (∑ b : Fin m,
            MvPolynomial.C ((Pi.single a (1 : F) : Fin m → F) b *
              algebraMap K F (β b j))) *
              MvPolynomial.X 0 := by
          rw [Finset.sum_add_distrib]
          rw [Finset.sum_mul]
          apply congrArg₂ HAdd.hAdd
          · apply Finset.sum_congr rfl
            intro b _hb
            change
              MvPolynomial.C (algebraMap K F (β b j)) * MvPolynomial.C (x b) =
                MvPolynomial.C (x b) * MvPolynomial.C (algebraMap K F (β b j))
            ring
          · apply Finset.sum_congr rfl
            intro b _hb
            change
              MvPolynomial.C (algebraMap K F (β b j)) *
                  (MvPolynomial.C ((Pi.single a (1 : F) : Fin m → F) b) *
                    MvPolynomial.X 0) =
                MvPolynomial.C ((Pi.single a (1 : F) : Fin m → F) b *
                  algebraMap K F (β b j)) * MvPolynomial.X 0
            rw [MvPolynomial.C_mul]
            ring
    _ = (∑ b : Fin m,
            MvPolynomial.C (x b) * MvPolynomial.C (algebraMap K F (β b j))) +
          MvPolynomial.C (∑ b : Fin m,
            (Pi.single a (1 : F) : Fin m → F) b * algebraMap K F (β b j)) *
            MvPolynomial.X 0 := by
          simp [map_sum]
    _ = (∑ b : Fin m,
            MvPolynomial.C (x b) * MvPolynomial.C (algebraMap K F (β b j))) +
          MvPolynomial.C (algebraMap K F (β a j)) * MvPolynomial.X 0 := by
          congr 1
          congr 1
          rw [Finset.sum_eq_single a]
          · simp
          · intro b _hb hba
            rw [Pi.single_eq_of_ne hba]
            simp
          · intro ha
            simp at ha

/-- Restricting the basis pullback of `P` to the coordinate line through `x` in direction `a`
gives the same univariate polynomial as restricting `P` to the line through
`embeddedBasisParam β x` in direction `β a`. -/
theorem basisPullback_standardLineRestriction_eq
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) (a : Fin m) (x : Fin m → F) :
    ambientLineRestrictionPolynomial
        (F := F) x (Pi.single a (1 : F))
        (basisPullbackPolynomial (K := K) (F := F) β P) =
      ambientLineRestrictionPolynomial
        (F := F) (embeddedBasisParam (K := K) (F := F) β x)
        (embeddedSubfieldVector (K := K) (F := F) (β a)) P := by
  classical
  unfold ambientLineRestrictionPolynomial basisPullbackPolynomial
  rw [MvPolynomial.comp_aeval_apply]
  apply congrArg (fun point : Fin m → MvPolynomial (Fin 1) F => MvPolynomial.aeval point P)
  funext j
  exact aeval_ambientLineCoordinate_embeddedBasisCoordinatePolynomial
    (K := K) (F := F) β a x j

/-- In basis coordinates, the standard coordinate line is the ambient line in
the corresponding embedded basis direction. -/
theorem basisPullback_standardLineRestriction_eval
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) (a : Fin m) (x : Fin m → F) (t : Fin 1 → F) :
    MvPolynomial.eval t
        (ambientLineRestrictionPolynomial
          (F := F) x (Pi.single a (1 : F))
          (basisPullbackPolynomial (K := K) (F := F) β P)) =
      MvPolynomial.eval t
        (ambientLineRestrictionPolynomial
          (F := F) (embeddedBasisParam (K := K) (F := F) β x)
          (embeddedSubfieldVector (K := K) (F := F) (β a)) P) := by
  classical
  rw [eval_ambientLineRestrictionPolynomial]
  rw [eval_ambientLineRestrictionPolynomial]
  rw [eval_basisPullbackPolynomial]
  apply congrArg (fun point : Fin m → F => MvPolynomial.eval point P)
  funext j
  change
    (∑ b : Fin m,
        (x b + t 0 * (Pi.single a (1 : F) : Fin m → F) b) * algebraMap K F (β b j)) =
      (∑ b : Fin m, x b * algebraMap K F (β b j)) +
        t 0 * algebraMap K F (β a j)
  calc
    (∑ b : Fin m,
        (x b + t 0 * (Pi.single a (1 : F) : Fin m → F) b) * algebraMap K F (β b j))
        =
      ∑ b : Fin m,
        (x b * algebraMap K F (β b j) +
          (t 0 * (Pi.single a (1 : F) : Fin m → F) b) * algebraMap K F (β b j)) := by
        apply Finset.sum_congr rfl
        intro b _hb
        ring
    _ =
      (∑ b : Fin m, x b * algebraMap K F (β b j)) +
        ∑ b : Fin m,
          (t 0 * (Pi.single a (1 : F) : Fin m → F) b) * algebraMap K F (β b j) := by
        rw [Finset.sum_add_distrib]
    _ =
      (∑ b : Fin m, x b * algebraMap K F (β b j)) +
        t 0 * algebraMap K F (β a j) := by
        congr 1
        calc
          (∑ b : Fin m,
              (t 0 * (Pi.single a (1 : F) : Fin m → F) b) *
                algebraMap K F (β b j))
              =
            t 0 * ∑ b : Fin m,
              (Pi.single a (1 : F) : Fin m → F) b * algebraMap K F (β b j) := by
              rw [Finset.mul_sum]
              apply Finset.sum_congr rfl
              intro b _hb
              ring
          _ = t 0 * algebraMap K F (β a j) := by
              have hsingle :
                  (∑ b : Fin m,
                    (Pi.single a (1 : F) : Fin m → F) b * algebraMap K F (β b j)) =
                    algebraMap K F (β a j) := by
                rw [Finset.sum_eq_single a]
                · simp
                · intro b _hb hba
                  simp [Pi.single_eq_of_ne hba]
                · intro ha
                  simp at ha
              rw [hsingle]

/-! ## Basis change and the degree bound from basis-direction lines -/

/--
Two properties of the change of coordinates given by a `K`-basis `β` of `K^m`, extended to `F^m`
(the basis matrix over `K` is invertible over `F`):

* `totalDegree_le_pullback`: the pullback loses no total degree, because the inverse linear
  substitution recovers the original polynomial;
* `lowDegreeLineMass_eq`: the probability that the coordinate-line restriction of the pullback in
  direction `a` has degree at most `d` equals the probability that the restriction of `P` to a
  line in direction `β a` has degree at most `d`, since the coordinate change is a bijection of
  base points.

`basisChangePolynomialEquivalence` proves both for every basis.
-/
structure BasisChangePolynomialEquivalence
    [Fintype F]
    (β : Module.Basis (Fin m) K (Fin m → K)) : Prop where
  totalDegree_le_pullback :
    ∀ P : MvPolynomial (Fin m) F,
      P.totalDegree ≤ (basisPullbackPolynomial (K := K) (F := F) β P).totalDegree
  lowDegreeLineMass_eq :
    ∀ (P : MvPolynomial (Fin m) F) (a : Fin m) (d : ℕ),
      eventProb (fun x : Fin m → F =>
          (ambientLineRestrictionPolynomial
            (F := F) x (Pi.single a (1 : F))
            (basisPullbackPolynomial (K := K) (F := F) β P)).totalDegree ≤ d) =
        eventProb (fun z : Fin m → F =>
          (ambientLineRestrictionPolynomial
            (F := F) z (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d)

/--
Every `K`-basis `β` of `K^m` satisfies `BasisChangePolynomialEquivalence`. The proof is a linear
change of variables: the inverse substitution bounds the total degree, and the bijection
`embeddedBasisParamEquiv` of `F^m` transports the uniform base-point measure.
-/
theorem basisChangePolynomialEquivalence
    [Fintype F]
    (β : Module.Basis (Fin m) K (Fin m → K)) :
    BasisChangePolynomialEquivalence (K := K) (F := F) (m := m) β := by
  classical
  refine
    { totalDegree_le_pullback := ?_
      lowDegreeLineMass_eq := ?_ }
  · intro P
    have hinv :
        basisInversePullbackPolynomial (K := K) (F := F) β
            (basisPullbackPolynomial (K := K) (F := F) β P) = P :=
      basisInversePullback_basisPullbackPolynomial (K := K) (F := F) β P
    calc
      P.totalDegree =
          (basisInversePullbackPolynomial (K := K) (F := F) β
            (basisPullbackPolynomial (K := K) (F := F) β P)).totalDegree := by
            rw [hinv]
      _ ≤ (basisPullbackPolynomial (K := K) (F := F) β P).totalDegree :=
            basisInversePullbackPolynomial_totalDegree_le (K := K) (F := F) β
              (basisPullbackPolynomial (K := K) (F := F) β P)
  · intro P a d
    refine eventProb_equiv
      (embeddedBasisParamEquiv (K := K) (F := F) β)
      (fun x : Fin m → F =>
        (ambientLineRestrictionPolynomial
          (F := F) x (Pi.single a (1 : F))
          (basisPullbackPolynomial (K := K) (F := F) β P)).totalDegree ≤ d)
      (fun z : Fin m → F =>
        (ambientLineRestrictionPolynomial
          (F := F) z (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d)
      ?_
    intro x
    change
      (ambientLineRestrictionPolynomial
          (F := F) x (Pi.single a (1 : F))
          (basisPullbackPolynomial (K := K) (F := F) β P)).totalDegree ≤ d ↔
        (ambientLineRestrictionPolynomial
          (F := F) (embeddedBasisParam (K := K) (F := F) β x)
          (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d
    rw [basisPullback_standardLineRestriction_eq (K := K) (F := F) β P a x]

theorem totalDegree_basisPullback_le_card_mul_of_basisLineMass
    [Fintype F] [DecidableEq F]
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) (d D : ℕ)
    (hdegree : P.totalDegree ≤ D)
    (hchange : BasisChangePolynomialEquivalence (K := K) (F := F) (m := m) β)
    (hmany :
      ∀ a : Fin m,
        (D : ℝ) / (Fintype.card F : ℝ) <
          eventProb (fun z : Fin m → F =>
            (ambientLineRestrictionPolynomial
              (F := F) z (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d)) :
    (basisPullbackPolynomial (K := K) (F := F) β P).totalDegree ≤ m * d := by
  classical
  have hcoords :
      (basisPullbackPolynomial (K := K) (F := F) β P).totalDegree ≤
        Fintype.card (Fin m) * d := by
    apply totalDegree_le_card_mul_of_degreeOf_le
    intro a
    refine coordinate_degree_le_of_many_standardLine_lowDegree_of_totalDegree_bound
      (F := F)
      (basisPullbackPolynomial (K := K) (F := F) β P)
      a d D
      (coordinateLineTopCoeffWitness
        (F := F) (basisPullbackPolynomial (K := K) (F := F) β P) a d)
      ?_ ?_
    · exact (basisPullbackPolynomial_totalDegree_le (K := K) (F := F) β P).trans hdegree
    · rw [hchange.lowDegreeLineMass_eq P a d]
      exact hmany a
  simpa using hcoords

/-- Let `P` have total degree at most `D`, and let `β` be a `K`-basis of `K^m` such that for every
`a`, the restriction of `P` to a uniformly random line in direction `β a` has degree at most `d`
with probability greater than `D / |F|`. Then `P` has total degree at most `m d`. -/
theorem totalDegree_le_mul_of_basisLineMass
    [Fintype F] [DecidableEq F]
    (β : Module.Basis (Fin m) K (Fin m → K))
    (P : MvPolynomial (Fin m) F) (d D : ℕ)
    (hdegree : P.totalDegree ≤ D)
    (hchange : BasisChangePolynomialEquivalence (K := K) (F := F) (m := m) β)
    (hmany :
      ∀ a : Fin m,
        (D : ℝ) / (Fintype.card F : ℝ) <
          eventProb (fun z : Fin m → F =>
            (ambientLineRestrictionPolynomial
              (F := F) z (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d)) :
    P.totalDegree ≤ m * d := by
  calc
    P.totalDegree ≤ (basisPullbackPolynomial (K := K) (F := F) β P).totalDegree :=
      hchange.totalDegree_le_pullback P
    _ ≤ m * d :=
      totalDegree_basisPullback_le_card_mul_of_basisLineMass
        (K := K) (F := F) β P d D hdegree hchange hmany

/-! ## Lemma 6.5 for plane-point oracles -/

variable [Fintype F] [Fintype K] [DecidableEq F] [Fintype Fˣ]

omit [Fintype K] in
theorem basis_card_eq_fin
    {ι : Type*} [Fintype ι] (β : Module.Basis ι K (Fin m → K)) :
    Fintype.card ι = m := by
  have hfinrank := Module.finrank_eq_card_basis β
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hfinrank
  exact hfinrank.symm

/--
If the plane-point oracle `A` agrees with the plane restrictions of `P` with probability above
`mrLemma9RestrictionThreshold K F m d`, there is a `K`-basis `β` of `K^m` such that, for every
`a`, the restriction of `P` to a uniformly random line in direction `β a` has degree at most `d`
with probability greater than `2(m-1)d / |F|`.

By `denseLowDegreeDirectionSet_prob_gt_inv_card_of_planeExplainedMass` the set of such directions
has density greater than `1/|K|` in `K^m`, so
`exists_linearIndependent_spanning_subset_of_eventProb_gt_inv_card` gives a basis inside it,
which is then reindexed by `Fin m`. The hypothesis is the `planeExplainedMass` of
`plowDimPlanePointOracleSurface`.
-/
theorem exists_fin_basis_lowDegreeLineMass_of_planeExplained
    (A : PlowDimPlanePointOracle K F m d)
    (P : MvPolynomial (Fin m) F)
    (hmass :
      mrLemma9RestrictionThreshold K F m d <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          A sample =
            plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)) :
      ∃ β : Module.Basis (Fin m) K (Fin m → K),
        ∀ a : Fin m,
          (((2 * (m - 1) * d : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
          eventProb (fun z : Fin m → F =>
            (ambientLineRestrictionPolynomial
              (F := F) z (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d) := by
  classical
  let Dense : Set (Fin m → K) :=
    denseLowDegreeDirectionSet (K := K) (F := F) P d
      (((2 * (m - 1) * d : ℕ) : ℝ) / (Fintype.card F : ℝ))
  have hDenseProb :
      1 / (Fintype.card K : ℝ) < eventProb (fun x : Fin m → K => x ∈ Dense) := by
    simpa [Dense] using
      denseLowDegreeDirectionSet_prob_gt_inv_card_of_planeExplainedMass
        (K := K) (F := F) (m := m) (d0 := d) A P hmass
  rcases exists_linearIndependent_spanning_subset_of_eventProb_gt_inv_card
      (K := K) (m := m) Dense hDenseProb with
    ⟨BasisDirs, hsubset, hspan, hindep⟩
  have hspan_range :
      Submodule.span K (Set.range ((↑) : BasisDirs → Fin m → K)) = ⊤ := by
    simpa using hspan
  let βSet : Module.Basis BasisDirs K (Fin m → K) :=
    Module.Basis.mk hindep hspan_range.ge
  have hcard : Fintype.card BasisDirs = m :=
    basis_card_eq_fin (K := K) (m := m) βSet
  let e : BasisDirs ≃ Fin m := (Fintype.equivFin BasisDirs).trans (finCongr hcard)
  let β : Module.Basis (Fin m) K (Fin m → K) := βSet.reindex e
  refine ⟨β, ?_⟩
  intro a
  have hb : β a = (e.symm a : Fin m → K) := by
    dsimp [β]
    rw [Module.Basis.reindex_apply]
    exact
      Module.Basis.mk_apply
        (v := ((↑) : BasisDirs → Fin m → K))
        (hli := hindep) (hsp := hspan_range.ge) (e.symm a)
  have hdense :
      β a ∈ Dense := by
    rw [hb]
    exact hsubset (e.symm a).property
  simpa [Dense, denseLowDegreeDirectionSet, subfieldDirectionLowDegreeLineMass] using hdense

/--
Lemma 6.5 of MR (degree collapse) for an arbitrary plane-point oracle `A`: if `P` has total degree
at most `2(m-1)d` and `A` agrees with the plane restrictions of `P` with probability greater than
`mrLemma9RestrictionThreshold K F m d`, then `P` has total degree at most `m d`.
-/
theorem totalDegree_le_mul_of_planeExplained_gt_basis
    (A : PlowDimPlanePointOracle K F m d)
    (P : MvPolynomial (Fin m) F)
    (hdeg : P.totalDegree ≤ 2 * (m - 1) * d)
    (hmass :
      mrLemma9RestrictionThreshold K F m d <
        eventProb (fun sample : PlowDimPlanePointSample K F m =>
          A sample =
            plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)) :
    P.totalDegree ≤ m * d := by
  classical
  let D : ℕ := 2 * (m - 1) * d
  rcases exists_fin_basis_lowDegreeLineMass_of_planeExplained
      (K := K) (F := F) (m := m) (d := d) A P hmass with
    ⟨β, hmanyDense⟩
  have hmany :
      ∀ a : Fin m,
        (D : ℝ) / (Fintype.card F : ℝ) <
          eventProb (fun z : Fin m → F =>
            (ambientLineRestrictionPolynomial
              (F := F) z (embeddedSubfieldVector (K := K) (F := F) (β a)) P).totalDegree ≤ d) := by
    intro a
    simpa [D] using hmanyDense a
  exact totalDegree_le_mul_of_basisLineMass
    (K := K) (F := F) (m := m) β P d D
    (by simpa [D] using hdeg)
    (basisChangePolynomialEquivalence β)
    hmany

/--
Any `Surface` whose `planeExplainedMass P` equals the probability that the plane-point oracle `A`
agrees with the plane restrictions of `P` satisfies `DegreeCollapse`, the degree collapse used in
the step Claim 1 `→` Claim 2 of Lemma 9.1. This is `totalDegree_le_mul_of_planeExplained_gt_basis`
applied to each candidate.

The identifying hypothesis holds by `rfl` for `plowDimPlanePointOracleSurface`, for
`plowDimPlaneOracleFlatSurface`, and for the fixed-core patched surface.
-/
theorem claim1ToClaim2DegreeCollapse_of_planeExplained
    (A : PlowDimPlanePointOracle K F m d)
    (surface : Surface F m)
    (hsurface :
      ∀ P : MvPolynomial (Fin m) F,
        surface.planeExplainedMass P =
          eventProb (fun sample : PlowDimPlanePointSample K F m =>
            A sample =
              plowDimPlanePointGlobalRestriction (K := K) (F := F) (m := m) P sample)) :
    DegreeCollapse K F surface d where
  collapse := by
    intro P hdeg hmass
    rw [hsurface P] at hmass
    exact totalDegree_le_mul_of_planeExplained_gt_basis
      (K := K) (F := F) (m := m) (d := d) A P hdeg hmass

/--
`DegreeCollapse` for the fixed-core patched surface `plowDimLemma9FixedCorePatchedSurface`: the
instance of `claim1ToClaim2DegreeCollapse_of_planeExplained` for the patched plane oracle
`deterministicPlanePointOracleOfSpacePointAtCorePatched`.
-/
theorem plowDimLemma9FixedCorePatched_claim1ToClaim2DegreeCollapse_of_basisChange
    (B : ManifoldAmbient F m → F)
    (A : DeterministicSpacePointOracle K F m d)
    (c : PlanePointFixedCore F) :
    DegreeCollapse K F
      (plowDimLemma9FixedCorePatchedSurface
        (K := K) (F := F) (m := m) (d0 := d) B A c) d :=
  claim1ToClaim2DegreeCollapse_of_planeExplained
    (K := K) (F := F) (m := m) (d := d)
    (deterministicPlanePointOracleOfSpacePointAtCorePatched
      (K := K) (F := F) (m := m) (d0 := d) B A c)
    (plowDimLemma9FixedCorePatchedSurface
      (K := K) (F := F) (m := m) (d0 := d) B A c)
    (fun _P => rfl)

end

end
end PCP.MRLowDegree
