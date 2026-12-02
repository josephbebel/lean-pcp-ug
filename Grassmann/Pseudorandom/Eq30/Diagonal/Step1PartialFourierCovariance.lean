import Grassmann.Pseudorandom.Basis26.Step1SemanticShear
import Grassmann.Pseudorandom.Lemma72.Kernel.FullAssignmentCovariance
import Grassmann.Pseudorandom.Eq30.Diagonal.CleanCoefficient
import Grassmann.HGraph.FourierCoeff

/-!
# Step 1 of §5.5 preserves static averages of partial Fourier products

Part of the proof of equation (30) (§7) in Khot–Minzer–Safra, *Pseudorandom sets in Grassmann
graph have near-perfect expansion* (ECCC TR18-006). Step 1 of §5.5 absorbs `(v,p,u)` into the
`y` pivots, `(v,q,w)` into the `z` pivots, `u` into the `p` pivots and `w` into the `q` pivots;
in Lean it is a shear of the form-(18) coordinates, written here in the basis-(26) coordinates.
These are split into *static* coordinates and *live* ones (the `K_s` variables that are
Fourier-expanded); assignments to this split are called *semantic*, as opposed to assignments to
the paper coordinates. On semantic assignments Step 1 acts triangularly: the static assignment is
permuted by an equivalence (`step1SemanticStaticAssignmentEquiv`) and the live assignment is
translated by a static-dependent shift (`step1SemanticLiveShift`); see
`step1SemanticAssignmentAction_eq`. Hence a fixed-live partial Fourier coefficient changes only
by a character sign. Its square is unchanged after averaging over all static assignments
(`avg_step1PartialFourierCoeff_sq`), and so is a product of four coefficients whose live
frequencies sum to zero (`avg_step1CleanFixedStaticCoefficientDiagonal_eq_clean`). The
invariance holds for the average over all static assignments, not at a fixed static assignment.
It is used before the step of (30) that removes the dependence of the `M₄` factor on the
`GammaBar` coordinates `u_{Γ̄}`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

/-- A right-only tuple assignment is fixed by a coefficient equivalence that
fixes every right coefficient. -/
theorem tupleLinearMapAction_rightOnly_of_right_fixed
    {Static Live V : Type*}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [AddCommMonoid V] [Module F2 V]
    (E : (Static ⊕ Live → F2) ≃ₗ[F2] (Static ⊕ Live → F2))
    (hE : ∀ coefficient live,
      E coefficient (Sum.inr live) = coefficient (Sum.inr live))
    (live : Live → V) :
    tupleLinearMapAction E.toLinearMap
        (Sum.elim (0 : Static → V) live) =
      Sum.elim (0 : Static → V) live := by
  funext coordinate
  rcases coordinate with static | liveCoordinate
  · unfold tupleLinearMapAction frequencyCombination
    rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
    simp [hE]
  · unfold tupleLinearMapAction frequencyCombination
    rw [Fintype.linearCombination_apply, Fintype.sum_sum_type]
    simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero,
      Finset.sum_const_zero, zero_add]
    have hfix (coordinate : Live) :
        E (Pi.single (Sum.inr liveCoordinate) (1 : F2))
            (Sum.inr coordinate) =
          (Pi.single liveCoordinate (1 : F2) : Live → F2) coordinate := by
      rw [hE]
      simp [Pi.single_apply]
    calc
      _ = ∑ coordinate,
          (Pi.single liveCoordinate (1 : F2) : Live → F2) coordinate •
            live coordinate := by
        apply Finset.sum_congr rfl
        intro coordinate _
        exact congrArg (fun scalar => scalar • live coordinate)
          (hfix coordinate)
      _ = live liveCoordinate := by
        change Fintype.linearCombination F2 live
            (Pi.single liveCoordinate 1) = live liveCoordinate
        rw [Fintype.linearCombination_apply_single, one_smul]

/-- The left component of the full tuple action is the tuple action of the
induced left coefficient equivalence. -/
theorem tupleLinearMapAction_leftOnly_apply
    {Static Live V : Type*}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [AddCommMonoid V] [Module F2 V]
    (E : (Static ⊕ Live → F2) ≃ₗ[F2] (Static ⊕ Live → F2))
    (hE : ∀ coefficient live,
      E coefficient (Sum.inr live) = coefficient (Sum.inr live))
    (hEsymm : ∀ coefficient live,
      E.symm coefficient (Sum.inr live) = coefficient (Sum.inr live))
    (staticAssignment : Static → V) (static : Static) :
    tupleLinearMapAction E.toLinearMap
        (Sum.elim staticAssignment (0 : Live → V))
        (Sum.inl static) =
      tupleLinearMapAction
        (leftBlockLinearEquivOfRightFixed E hE hEsymm).toLinearMap
        staticAssignment static := by
  have hsingle :
      Sum.elim (Pi.single static (1 : F2)) (0 : Live → F2) =
        Pi.single (Sum.inl static) (1 : F2) := by
    funext coordinate
    rcases coordinate with coordinate | coordinate <;>
      simp [Pi.single_apply]
  have hleftCoeff :
      leftBlockLinearEquivOfRightFixed E hE hEsymm
          (Pi.single static (1 : F2)) =
        fun coordinate =>
          E (Pi.single (Sum.inl static) (1 : F2)) (Sum.inl coordinate) := by
    funext coordinate
    rw [leftBlockLinearEquivOfRightFixed_apply, hsingle]
  unfold tupleLinearMapAction
  unfold frequencyCombination
  rw [Fintype.linearCombination_apply, Fintype.linearCombination_apply,
    Fintype.sum_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, smul_zero,
    Finset.sum_const_zero, add_zero]
  have hleft (coordinate : Static) :
      leftBlockLinearEquivOfRightFixed E hE hEsymm
          (Pi.single static (1 : F2)) coordinate =
        E (Pi.single (Sum.inl static) (1 : F2))
          (Sum.inl coordinate) :=
    congrFun hleftCoeff coordinate
  apply Finset.sum_congr rfl
  intro coordinate _
  exact congrArg (fun scalar => scalar • staticAssignment coordinate)
    (hleft coordinate).symm

/-- The live translation `step1SemanticLiveShift data s`: the live part of the Step-1 coefficient
action applied to the assignment that is `s` on the static coordinates and zero on the live
ones. -/
noncomputable def Basis26.NormalForm.step1SemanticLiveShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (staticAssignment :
      HVertex (data.source.simultaneousStaticIndex A) V) :
    HVertex data.source.simultaneousLiveIndex V :=
  fun live =>
    tupleLinearMapAction data.step1SemanticCoefficientEquivFun.toLinearMap
      (Sum.elim staticAssignment 0) (Sum.inr live)

/-- The permutation of semantic static assignments induced by the static block
`step1SemanticStaticCoefficientEquiv` of the Step-1 coefficient change. -/
noncomputable def Basis26.NormalForm.step1SemanticStaticAssignmentEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommMonoid V] [Module F2 V]
    (data : Basis26.NormalForm A) :
    HVertex (data.source.simultaneousStaticIndex A) V ≃
      HVertex (data.source.simultaneousStaticIndex A) V :=
  tupleLinEquivActionEquiv data.step1SemanticStaticCoefficientEquiv

/-- Step 1 acts triangularly on semantic assignments: an invertible static
reindex and a static-dependent translation of the unchanged live block. -/
theorem Basis26.NormalForm.step1SemanticAssignmentAction_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (staticAssignment :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (liveAssignment : HVertex data.source.simultaneousLiveIndex V) :
    tupleLinearMapAction data.step1SemanticCoefficientEquivFun.toLinearMap
        (Sum.elim staticAssignment liveAssignment) =
      Sum.elim
        (data.step1SemanticStaticAssignmentEquiv staticAssignment)
        (data.step1SemanticLiveShift staticAssignment + liveAssignment) := by
  have hsplit :
      Sum.elim staticAssignment liveAssignment =
        Sum.elim staticAssignment
            (0 : data.source.simultaneousLiveIndex → V) +
          Sum.elim
            (0 : data.source.simultaneousStaticIndex A → V)
            liveAssignment := by
    funext coordinate
    rcases coordinate with coordinate | coordinate <;> simp
  rw [hsplit, tupleLinearMapAction_add,
    tupleLinearMapAction_rightOnly_of_right_fixed
      data.step1SemanticCoefficientEquivFun
      data.step1SemanticCoefficientEquivFun_live]
  funext coordinate
  rcases coordinate with static | live
  · rw [Pi.add_apply, tupleLinearMapAction_leftOnly_apply]
    simp only [Sum.elim_inl, Pi.zero_apply, add_zero]
    change
      tupleLinearMapAction data.step1SemanticStaticCoefficientEquiv.toLinearMap
          staticAssignment static =
        (tupleLinEquivActionEquiv
          data.step1SemanticStaticCoefficientEquiv staticAssignment) static
    exact congrFun
      (tupleLinEquivActionEquiv_apply
        data.step1SemanticStaticCoefficientEquiv staticAssignment).symm static
  · rw [Pi.add_apply]
    simp only [Sum.elim_inr, Pi.add_apply]
    change data.step1SemanticLiveShift staticAssignment live +
        liveAssignment live =
      data.step1SemanticLiveShift staticAssignment live + liveAssignment live
    rfl

/-- A triangular coefficient action preserves the static average of every squared fixed-live
partial Fourier coefficient. -/
theorem avg_partialFourierCoeff_sq_of_triangular
    {Static Live V : Type*}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (E : (Static ⊕ Live → F2) →ₗ[F2] (Static ⊕ Live → F2))
    (staticEquiv : HVertex Static V ≃ HVertex Static V)
    (liveShift : HVertex Static V → HVertex Live V)
    (haction : ∀ staticAssignment liveAssignment,
      tupleLinearMapAction E (Sum.elim staticAssignment liveAssignment) =
        Sum.elim (staticEquiv staticAssignment)
          (liveShift staticAssignment + liveAssignment))
    (B : Pairing V) (G : HVertex (Static ⊕ Live) V → ℝ)
    (liveFrequency : Live → V) :
    Probability.avg (fun staticAssignment : HVertex Static V =>
      fourierCoeff B
          (fun liveAssignment =>
            G (tupleLinearMapAction E
              (Sum.elim staticAssignment liveAssignment)))
          liveFrequency ^ 2) =
      Probability.avg (fun staticAssignment : HVertex Static V =>
        fourierCoeff B
            (fun liveAssignment =>
              G (Sum.elim staticAssignment liveAssignment))
            liveFrequency ^ 2) := by
  let mass : HVertex Static V → ℝ := fun staticAssignment =>
    fourierCoeff B
        (fun liveAssignment =>
          G (Sum.elim staticAssignment liveAssignment))
        liveFrequency ^ 2
  have hpoint (staticAssignment : HVertex Static V) :
      fourierCoeff B
            (fun liveAssignment =>
              G (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment)))
            liveFrequency ^ 2 =
        mass (staticEquiv staticAssignment) := by
    have hpullback :
        (fun liveAssignment =>
            G (tupleLinearMapAction E
              (Sum.elim staticAssignment liveAssignment))) =
          fun liveAssignment =>
            G (Sum.elim (staticEquiv staticAssignment)
              (liveShift staticAssignment + liveAssignment)) := by
      funext liveAssignment
      rw [haction]
    rw [hpullback]
    exact fourierCoeff_tuple_add_left_sq B
      (fun liveAssignment =>
        G (Sum.elim (staticEquiv staticAssignment) liveAssignment))
      liveFrequency (liveShift staticAssignment)
  calc
    _ = Probability.avg (fun staticAssignment : HVertex Static V =>
        mass (staticEquiv staticAssignment)) := by
      exact Probability.avg_eq_of_const hpoint
    _ = Probability.avg mass := avg_comp_equiv staticEquiv mass
    _ = _ := rfl

/-- A triangular coefficient action preserves the static average of a product of four fixed-live
partial Fourier coefficients whose live frequencies sum to zero: the four translation characters
cancel, and the static assignment is then reindexed by `staticEquiv`. -/
theorem avg_partialFourierCoeff_product_four_of_triangular
    {Static Live V : Type*}
    [Fintype Static] [DecidableEq Static]
    [Fintype Live] [DecidableEq Live]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (E : (Static ⊕ Live → F2) →ₗ[F2] (Static ⊕ Live → F2))
    (staticEquiv : HVertex Static V ≃ HVertex Static V)
    (liveShift : HVertex Static V → HVertex Live V)
    (haction : ∀ staticAssignment liveAssignment,
      tupleLinearMapAction E (Sum.elim staticAssignment liveAssignment) =
        Sum.elim (staticEquiv staticAssignment)
          (liveShift staticAssignment + liveAssignment))
    (B : Pairing V)
    (G₁ G₂ G₃ G₄ : HVertex (Static ⊕ Live) V → ℝ)
    (live₁ live₂ live₃ live₄ : Live → V)
    (hzero : ∀ live,
      live₁ live + live₂ live + live₃ live + live₄ live = 0) :
    Probability.avg (fun staticAssignment : HVertex Static V =>
      fourierCoeff B
            (fun liveAssignment =>
              G₁ (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment))) live₁ *
        fourierCoeff B
            (fun liveAssignment =>
              G₂ (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment))) live₂ *
        fourierCoeff B
            (fun liveAssignment =>
              G₃ (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment))) live₃ *
        fourierCoeff B
          (fun liveAssignment =>
            G₄ (tupleLinearMapAction E
              (Sum.elim staticAssignment liveAssignment))) live₄) =
      Probability.avg (fun staticAssignment : HVertex Static V =>
        fourierCoeff B
              (fun liveAssignment =>
                G₁ (Sum.elim staticAssignment liveAssignment)) live₁ *
          fourierCoeff B
              (fun liveAssignment =>
                G₂ (Sum.elim staticAssignment liveAssignment)) live₂ *
          fourierCoeff B
              (fun liveAssignment =>
                G₃ (Sum.elim staticAssignment liveAssignment)) live₃ *
          fourierCoeff B
            (fun liveAssignment =>
              G₄ (Sum.elim staticAssignment liveAssignment)) live₄) := by
  let mass : HVertex Static V → ℝ := fun staticAssignment =>
    fourierCoeff B
          (fun liveAssignment =>
            G₁ (Sum.elim staticAssignment liveAssignment)) live₁ *
      fourierCoeff B
          (fun liveAssignment =>
            G₂ (Sum.elim staticAssignment liveAssignment)) live₂ *
      fourierCoeff B
          (fun liveAssignment =>
            G₃ (Sum.elim staticAssignment liveAssignment)) live₃ *
      fourierCoeff B
        (fun liveAssignment =>
          G₄ (Sum.elim staticAssignment liveAssignment)) live₄
  have hpullback (G : HVertex (Static ⊕ Live) V → ℝ)
      (staticAssignment : HVertex Static V) :
      (fun liveAssignment =>
          G (tupleLinearMapAction E
            (Sum.elim staticAssignment liveAssignment))) =
        fun liveAssignment =>
          G (Sum.elim (staticEquiv staticAssignment)
            (liveShift staticAssignment + liveAssignment)) := by
    funext liveAssignment
    rw [haction]
  have hpoint (staticAssignment : HVertex Static V) :
      fourierCoeff B
            (fun liveAssignment =>
              G₁ (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment))) live₁ *
        fourierCoeff B
            (fun liveAssignment =>
              G₂ (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment))) live₂ *
        fourierCoeff B
            (fun liveAssignment =>
              G₃ (tupleLinearMapAction E
                (Sum.elim staticAssignment liveAssignment))) live₃ *
        fourierCoeff B
          (fun liveAssignment =>
            G₄ (tupleLinearMapAction E
              (Sum.elim staticAssignment liveAssignment))) live₄ =
        mass (staticEquiv staticAssignment) := by
    rw [hpullback G₁ staticAssignment, hpullback G₂ staticAssignment,
      hpullback G₃ staticAssignment, hpullback G₄ staticAssignment]
    have htranslate (G : HVertex (Static ⊕ Live) V → ℝ)
        (liveFrequency : Live → V) :
        fourierCoeff B
            (fun liveAssignment =>
              G (Sum.elim (staticEquiv staticAssignment)
                (liveShift staticAssignment + liveAssignment)))
            liveFrequency =
          hCharacter B liveFrequency (liveShift staticAssignment) *
            fourierCoeff B
              (fun liveAssignment =>
                G (Sum.elim (staticEquiv staticAssignment) liveAssignment))
              liveFrequency := by
      change fourierCoeff B
          (fun liveAssignment =>
            (fun liveAssignment =>
              G (Sum.elim (staticEquiv staticAssignment) liveAssignment))
              (fun live =>
                liveShift staticAssignment live + liveAssignment live))
          liveFrequency = _
      exact fourierCoeff_tuple_add_left B
        (fun liveAssignment =>
          G (Sum.elim (staticEquiv staticAssignment) liveAssignment))
        liveFrequency (liveShift staticAssignment)
    rw [htranslate G₁ live₁, htranslate G₂ live₂,
      htranslate G₃ live₃, htranslate G₄ live₄]
    have hcharacters :
        hCharacter B live₁ (liveShift staticAssignment) *
              hCharacter B live₂ (liveShift staticAssignment) *
            hCharacter B live₃ (liveShift staticAssignment) *
          hCharacter B live₄ (liveShift staticAssignment) = 1 := by
      rw [hCharacter_mul_four_eq_hCharacter_sum]
      have hsum :
          (fun live => live₁ live + live₂ live + live₃ live + live₄ live) =
            0 := by
        funext live
        exact hzero live
      rw [hsum]
      change hCharacter B (fun _ : Live => (0 : V))
        (liveShift staticAssignment) = 1
      exact hCharacter_zero B (liveShift staticAssignment)
    unfold mass
    calc
      _ =
          (hCharacter B live₁ (liveShift staticAssignment) *
              hCharacter B live₂ (liveShift staticAssignment) *
            hCharacter B live₃ (liveShift staticAssignment) *
          hCharacter B live₄ (liveShift staticAssignment)) *
            (fourierCoeff B
                  (fun liveAssignment =>
                    G₁ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                  live₁ *
              fourierCoeff B
                  (fun liveAssignment =>
                    G₂ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                  live₂ *
              fourierCoeff B
                  (fun liveAssignment =>
                    G₃ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                  live₃ *
              fourierCoeff B
                (fun liveAssignment =>
                  G₄ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                live₄) := by ring
      _ = 1 *
            (fourierCoeff B
                  (fun liveAssignment =>
                    G₁ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                  live₁ *
              fourierCoeff B
                  (fun liveAssignment =>
                    G₂ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                  live₂ *
              fourierCoeff B
                  (fun liveAssignment =>
                    G₃ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                  live₃ *
              fourierCoeff B
                (fun liveAssignment =>
                  G₄ (Sum.elim (staticEquiv staticAssignment) liveAssignment))
                live₄) := by rw [hcharacters]
      _ = _ := one_mul _
  calc
    _ = Probability.avg (fun staticAssignment : HVertex Static V =>
        mass (staticEquiv staticAssignment)) := Probability.avg_eq_of_const hpoint
    _ = Probability.avg mass := avg_comp_equiv staticEquiv mass
    _ = _ := rfl

/-- The clean coefficient diagonal `cleanFixedStaticCoefficientDiagonal` with Step 1 applied to
all four row factors: the sum over the three clean frequencies of the product of the four
fixed-static Fourier coefficients of the Step-1-pulled-back row factors, at frequencies
`frequency1`, `frequency2`, `frequency3` and their sum. -/
noncomputable def MainTheorem.Eq30.step1CleanFixedStaticCoefficientDiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (static : HVertex (data.source.simultaneousStaticIndex A) V) : ℝ :=
  ∑ third : MainTheorem.Eq30.ThirdCleanFrequency data V,
    ∑ second : MainTheorem.Eq30.SecondCleanFrequency data V,
      ∑ first : MainTheorem.Eq30.FirstCleanFrequency data V,
        let frequency1 :=
          dualFrequencyAction (Basis26.FirstRow.k1Map data) first
        let frequency2 :=
          dualFrequencyAction (Basis26.SecondRow.k2Map data) second
        let frequency3 :=
          dualFrequencyAction (Basis26.ThirdRow.k3Map data) third
        let frequency4 := frequency1 + frequency2 + frequency3
        fourierCoeff B
              (fun live =>
                MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 0
                  (tupleLinearMapAction
                    data.step1SemanticCoefficientEquivFun.toLinearMap
                    (Sum.elim static live)))
              frequency1 *
            fourierCoeff B
              (fun live =>
                MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 1
                  (tupleLinearMapAction
                    data.step1SemanticCoefficientEquivFun.toLinearMap
                    (Sum.elim static live)))
              frequency2 *
          fourierCoeff B
            (fun live =>
              MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 2
                (tupleLinearMapAction
                  data.step1SemanticCoefficientEquivFun.toLinearMap
                  (Sum.elim static live)))
            frequency3 *
        fourierCoeff B
          (fun live =>
            MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 3
              (tupleLinearMapAction
                data.step1SemanticCoefficientEquivFun.toLinearMap
                (Sum.elim static live)))
          frequency4

/-- The static average of the clean diagonal is unchanged by Step 1, since the four live
translation characters cancel. -/
theorem MainTheorem.Eq30.avg_step1CleanFixedStaticCoefficientDiagonal_eq_clean
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal : ∀ s : Fin 4,
      (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ) :
    Probability.avg (fun static :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      MainTheorem.Eq30.step1CleanFixedStaticCoefficientDiagonal
        data hnormal B F static) =
      Probability.avg (fun static :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
          data hnormal B F static) := by
  classical
  unfold MainTheorem.Eq30.step1CleanFixedStaticCoefficientDiagonal
    MainTheorem.Eq30.cleanFixedStaticCoefficientDiagonal
  simp_rw [Probability.avg_sum_comm]
  apply Finset.sum_congr rfl
  intro third _
  apply Finset.sum_congr rfl
  intro second _
  apply Finset.sum_congr rfl
  intro first _
  apply avg_partialFourierCoeff_product_four_of_triangular
    data.step1SemanticCoefficientEquivFun.toLinearMap
    data.step1SemanticStaticAssignmentEquiv
    data.step1SemanticLiveShift
    data.step1SemanticAssignmentAction_eq B
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 0)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 1)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 2)
    (MainTheorem.Eq30.paperSemanticRowFactor data hnormal F 3)
    (dualFrequencyAction (Basis26.FirstRow.k1Map data) first)
    (dualFrequencyAction (Basis26.SecondRow.k2Map data) second)
    (dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)
    (dualFrequencyAction (Basis26.FirstRow.k1Map data) first +
      dualFrequencyAction (Basis26.SecondRow.k2Map data) second +
      dualFrequencyAction (Basis26.ThirdRow.k3Map data) third)
  intro live
  exact add_self_eq_zero_of_f2 _

/-- At a fixed static assignment, pulling `G` back through Step 1 replaces the static assignment
by its image under `step1SemanticStaticAssignmentEquiv` and translates the live variables; the
translation disappears after squaring the Fourier coefficient. -/
theorem Basis26.NormalForm.step1PartialFourierCoeff_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V)
    (G : HVertex (data.source.simultaneousSplitIndex A) V → ℝ)
    (staticAssignment :
      HVertex (data.source.simultaneousStaticIndex A) V)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    fourierCoeff B
          (fun liveAssignment =>
            G (tupleLinearMapAction
              data.step1SemanticCoefficientEquivFun.toLinearMap
              (Sum.elim staticAssignment liveAssignment)))
          liveFrequency ^ 2 =
      fourierCoeff B
          (fun liveAssignment =>
            G (Sum.elim
              (data.step1SemanticStaticAssignmentEquiv staticAssignment)
              liveAssignment))
          liveFrequency ^ 2 := by
  have hpullback :
      (fun liveAssignment =>
          G (tupleLinearMapAction
            data.step1SemanticCoefficientEquivFun.toLinearMap
            (Sum.elim staticAssignment liveAssignment))) =
        fun liveAssignment =>
          G (Sum.elim
            (data.step1SemanticStaticAssignmentEquiv staticAssignment)
            (data.step1SemanticLiveShift staticAssignment +
              liveAssignment)) := by
    funext liveAssignment
    rw [data.step1SemanticAssignmentAction_eq]
  rw [hpullback]
  exact fourierCoeff_tuple_add_left_sq B
    (fun liveAssignment =>
      G (Sum.elim
        (data.step1SemanticStaticAssignmentEquiv staticAssignment)
        liveAssignment))
    liveFrequency (data.step1SemanticLiveShift staticAssignment)

/-- The static average of a squared fixed-live Fourier coefficient is unchanged by the Step-1
change of coordinates. -/
theorem Basis26.NormalForm.avg_step1PartialFourierCoeff_sq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type*} [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V)
    (G : HVertex (data.source.simultaneousSplitIndex A) V → ℝ)
    (liveFrequency : data.source.simultaneousLiveIndex → V) :
    Probability.avg (fun staticAssignment :
        HVertex (data.source.simultaneousStaticIndex A) V =>
      fourierCoeff B
          (fun liveAssignment =>
            G (tupleLinearMapAction
              data.step1SemanticCoefficientEquivFun.toLinearMap
              (Sum.elim staticAssignment liveAssignment)))
          liveFrequency ^ 2) =
      Probability.avg (fun staticAssignment :
          HVertex (data.source.simultaneousStaticIndex A) V =>
        fourierCoeff B
            (fun liveAssignment =>
              G (Sum.elim staticAssignment liveAssignment))
            liveFrequency ^ 2) := by
  exact avg_partialFourierCoeff_sq_of_triangular
    data.step1SemanticCoefficientEquivFun.toLinearMap
    data.step1SemanticStaticAssignmentEquiv
    data.step1SemanticLiveShift
    data.step1SemanticAssignmentAction_eq B G liveFrequency

end Grassmann.Pseudorandom
