import Probability.FDist.Information.PiRelativeEntropySubset
import Probability.FDist.Information.FixedEventBridge
import Probability.FDist.TotalVariation.DataProcessingFiber
import Games.Rao.General.FullPublic.Product

/-!
# Question-vector fibers of the full public variable `R` are products

Given a value of the full public variable `R`, the question vector is distributed as the product
over coordinates of the one-coordinate question laws given the coordinate's part of `R`
(`generalRaoFull_questionFiber_eq_pi`). This file uses that to express the fiber masses of `W_S`
as probabilities under the product law, and proves the per-fiber estimate needed for Corollary 27
of Anup Rao, *Parallel Repetition in Projection Games and a Concentration Bound*
(`generalRaoFullPublicFiber_targetQuestion_product_tv_sum_le`).
`Games.Rao.General.FullPublic.Product` proves the corresponding product law for the pair of
Alice's and Bob's views.
-/

namespace Games.Rao

noncomputable section

section
open Games.Game Probability

universe uX uY uA uB

variable {X : Type uX} {Y : Type uY} {A : Type uA} {B : Type uB}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A]
variable [Nonempty X] [Nonempty Y] [Nonempty A] [Nonempty B]

local instance _root_.Games.Game.generalRaoFullQuestionFiberEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) (a : SelectedAnswers A S) :
    DecidablePred fun q : Fin n → X × Y =>
      selectedAliceAnswers σ S q = a ∧ G.rawWinsOn n σ S q := by
  classical
  exact Classical.decPred _

local instance _root_.Games.Game.generalRaoFullPiFiberSourceWinEventDecidable
    (G : Game X Y A B) (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n)) :
    DecidablePred (G.generalRaoSourceWinEvent (n := n) σ S) := by
  classical
  exact Classical.decPred _

omit [DecidableEq A] [Nonempty A] [Nonempty B] in
/-- Given `R = c` (of positive probability), the question vector is distributed as the product over
`j` of the laws of `(x_j, y_j)` given the coordinate-`j` part of `c`. -/
theorem _root_.Games.Game.generalRaoFull_questionFiber_eq_pi
    (G : Game X Y A B)
    (n : ℕ)
    (S : Finset (Fin n))
    (c : GeneralRaoFullR X Y n)
    (hc : ((G.generalRaoSource n).map (generalRaoFullPublicVar S)).p c ≠ 0) :
    (((G.generalRaoSource n).map fun rv =>
      (generalRaoFullPublicVar (X := X) (Y := Y) S rv, rv.1)).condFst c) =
      FDist.pi fun j =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S j qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic c j)) := by
  classical
  let μ : FDist (Fin n → (X × Y) × Bool) :=
    FDist.pi fun _ : Fin n => G.q.prod generalRaoFairBool
  let pack : (Fin n → (X × Y) × Bool) → (Fin n → X × Y) × (Fin n → Bool) :=
    fun z => (fun j => (z j).1, fun j => (z j).2)
  let Cglob : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoFullR X Y n :=
    generalRaoFullPublicVar S
  let Cvec : (Fin n → (X × Y) × Bool) → Fin n → GeneralRaoCoordPublic X Y :=
    fun z j => generalRaoFullCoordPublic S j (z j)
  let cvec : Fin n → GeneralRaoCoordPublic X Y :=
    generalRaoFullCoordPublicOfPublic c
  let Qvar : (Fin n → (X × Y) × Bool) → Fin n → X × Y :=
    fun z j => (z j).1
  have hsource : G.generalRaoSource n = μ.map pack := by
    simpa [μ, pack] using G.generalRaoSource_eq_pi_pair n
  have hiff : ∀ z, Cglob (pack z) = c ↔ Cvec z = cvec := by
    intro z
    exact (generalRaoFullCoordPublic_eq_public_iff S c (pack z)).symm
  have hcpack : ((μ.map fun z => Cglob (pack z)).p c ≠ 0) := by
    simpa [hsource, μ, pack, Cglob, FDist.map_map] using hc
  have hprob :
      (μ.map Cvec).p cvec = (μ.map fun z => Cglob (pack z)).p c := by
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro z
    exact (hiff z).symm
  have hcvec : (μ.map Cvec).p cvec ≠ 0 := by
    rw [hprob]
    exact hcpack
  have hvec :
      (((μ.map fun z => (Cvec z, Qvar z)).condFst cvec) =
        FDist.pi fun j =>
          (((G.q.prod generalRaoFairBool).map fun qv =>
            (generalRaoFullCoordPublic S j qv, qv.1)).condFst (cvec j))) := by
    apply FDist.ext
    intro q
    rw [FDist.pi_apply]
    exact
      FDist.pi_condFst_apply_forall
        (κ := fun _ : Fin n => G.q.prod generalRaoFairBool)
        (Cvar := fun j => generalRaoFullCoordPublic S j)
        (Zvar := fun _ qv => qv.1)
        cvec hcvec q
  have hquestion :=
    FDist.condFst_eq_of_public_event_iff
      (μ := μ) (Cvar := fun z => Cglob (pack z)) (Cvar' := Cvec)
      (Zvar := Qvar) c cvec hcpack hiff
  rw [hsource]
  repeat rw [FDist.map_map]
  change (((μ.map fun z => (Cglob (pack z), Qvar z)).condFst c) =
    FDist.pi fun j =>
      (((G.q.prod generalRaoFairBool).map fun qv =>
        (generalRaoFullCoordPublic S j qv, qv.1)).condFst
          (generalRaoFullCoordPublicOfPublic c j)))
  rw [hquestion]
  simpa [cvec] using hvec

omit [Nonempty B] in
/-- The fiber mass of `W_S` at `(R, A_S) = (r, a)` is the probability, under the product law of
the question vector given `R = r`, that Alice answers `a` on `S` and the players win on `S`. -/
theorem _root_.Games.Game.generalRaoFull_questionFiber_event_prob_eq_fiberMass
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (r : GeneralRaoFullR X Y n) (a : SelectedAnswers A S)
    (hr : ((G.generalRaoSource n).map
      (generalRaoFullPublicVar (X := X) (Y := Y) S)).p r ≠ 0) :
    (FDist.pi fun j =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S j qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic r j))).probNNReal
        (fun q => selectedAliceAnswers σ S q = a ∧ G.rawWinsOn n σ S q) =
      G.generalRaoFullPublicFiberMass n σ S r a := by
  classical
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := G.generalRaoSource n
  let Rvar : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoFullR X Y n :=
    generalRaoFullPublicVar S
  let Avar : ((Fin n → X × Y) × (Fin n → Bool)) → SelectedAnswers A S :=
    generalRaoSelectedAliceVar σ S
  let W : ((Fin n → X × Y) × (Fin n → Bool)) → Prop :=
    G.generalRaoSourceWinEvent σ S
  let E : (Fin n → X × Y) → Prop :=
    fun q => selectedAliceAnswers σ S q = a ∧ G.rawWinsOn n σ S q
  let Qfiber : FDist (Fin n → X × Y) :=
    ((μ.map fun rv => (Rvar rv, rv.1)).condFst r)
  let κ : Fin n → FDist (X × Y) := fun j =>
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S j qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic r j))
  have hQfiber : Qfiber = FDist.pi κ := by
    dsimp [Qfiber, μ, Rvar, κ]
    exact G.generalRaoFull_questionFiber_eq_pi n S r hr
  have hmap :
      Qfiber.map (fun q => (selectedAliceAnswers σ S q, decide (G.rawWinsOn n σ S q))) =
        ((μ.map fun rv => (Rvar rv, (Avar rv, decide (W rv)))).condFst r) := by
    dsimp [Qfiber, Avar, W, Rvar, μ, generalRaoSelectedAliceVar,
      generalRaoSourceWinEvent]
    exact
      FDist.condFst_map_right_of_marginal_ne_zero
        (μ := G.generalRaoSource n)
        (Cvar := generalRaoFullPublicVar (X := X) (Y := Y) S)
        (Zvar := fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1)
        (f := fun q => (selectedAliceAnswers σ S q, decide (G.rawWinsOn n σ S q)))
        r hr
  have hprob :
      Qfiber.probNNReal E =
        (((μ.map fun rv => (Rvar rv, (Avar rv, decide (W rv)))).condFst r).probNNReal
          (fun ab : SelectedAnswers A S × Bool => ab.1 = a ∧ ab.2 = true)) := by
    rw [← hmap]
    rw [FDist.probNNReal_map_preimage]
    apply FDist.probNNReal_congr
    intro q
    simp [E]
  calc
    (FDist.pi κ).probNNReal E =
        Qfiber.probNNReal E := by
          rw [hQfiber]
    _ =
        (((μ.map fun rv => (Rvar rv, (Avar rv, decide (W rv)))).condFst r).probNNReal
          (fun ab : SelectedAnswers A S × Bool => ab.1 = a ∧ ab.2 = true)) := hprob
    _ = G.generalRaoFullPublicFiberMass n σ S r a := by
          have hrprob :
              (G.generalRaoSource n).probNNReal
                (fun rv => generalRaoFullPublicVar (X := X) (Y := Y) S rv = r) ≠ 0 := by
            simpa [FDist.map_apply] using hr
          simp [generalRaoFullPublicFiberMass, FDist.publicEventFiberMass, μ, Rvar, Avar, W,
            hrprob]

omit [Nonempty B] in
/-- The per-fiber estimate behind Corollary 27 for `R`. For every value `x` of `(R, A_S)` with
positive fiber mass `m`, the sum over `i ∉ S` of the TV distance between the law of `(X_i, Y_i)`
given `W_S` and `(R, A_S) = x`, and its unconditioned law given the coordinate-`i` part of `R`, is
at most `√((n - |S|) · log₂(1/m))`. -/
theorem _root_.Games.Game.generalRaoFullPublicFiber_targetQuestion_product_tv_sum_le
    (G : Game X Y A B)
    (n : ℕ)
    (σ : Strategy (Fin n → X) (Fin n → Y) (Fin n → A) (Fin n → B))
    (S : Finset (Fin n))
    (hW :
      (G.generalRaoSource n).probNNReal
        (G.generalRaoSourceWinEvent σ S) ≠ 0)
    (x : {x : GeneralRaoFullR X Y n × SelectedAnswers A S //
      G.generalRaoFullPublicFiberMass n σ S x.1 x.2 ≠ 0}) :
    let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) :=
      (G.generalRaoSource n).cond (G.generalRaoSourceWinEvent σ S) hW
    let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
        GeneralRaoFullR X Y n × SelectedAnswers A S :=
      fun rv => (generalRaoFullPublicVar (X := X) (Y := Y) S rv,
        generalRaoSelectedAliceVar σ S rv)
    let K : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist (X × Y) :=
      fun i => FDist.condLawGiven μ Xvar (fun rv => rv.1 i.1) x.1
    let L : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} → FDist (X × Y) :=
      fun i =>
        (((G.q.prod generalRaoFairBool).map fun qv =>
          (generalRaoFullCoordPublic S i.1 qv, qv.1)).condFst
            (generalRaoFullCoordPublicOfPublic x.1.1 i.1))
    (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        FDist.tv (K i) (L i)) ≤
      Real.sqrt ((outsideCard S : ℝ) *
        log2 (((G.generalRaoFullPublicFiberMass n σ S x.1.1 x.1.2 : ℝ))⁻¹)) := by
  classical
  let μ0 : FDist ((Fin n → X × Y) × (Fin n → Bool)) := G.generalRaoSource n
  let W : ((Fin n → X × Y) × (Fin n → Bool)) → Prop :=
    G.generalRaoSourceWinEvent σ S
  let μ : FDist ((Fin n → X × Y) × (Fin n → Bool)) := μ0.cond W hW
  let Rvar : ((Fin n → X × Y) × (Fin n → Bool)) → GeneralRaoFullR X Y n :=
    generalRaoFullPublicVar S
  let Avar : ((Fin n → X × Y) × (Fin n → Bool)) → SelectedAnswers A S :=
    generalRaoSelectedAliceVar σ S
  let Xvar : ((Fin n → X × Y) × (Fin n → Bool)) →
      GeneralRaoFullR X Y n × SelectedAnswers A S :=
    fun rv => (Rvar rv, Avar rv)
  let r : GeneralRaoFullR X Y n := x.1.1
  let a : SelectedAnswers A S := x.1.2
  let E : (Fin n → X × Y) → Prop :=
    fun q => selectedAliceAnswers σ S q = a ∧ G.rawWinsOn n σ S q
  let κ : Fin n → FDist (X × Y) := fun j =>
    (((G.q.prod generalRaoFairBool).map fun qv =>
      (generalRaoFullCoordPublic S j qv, qv.1)).condFst
        (generalRaoFullCoordPublicOfPublic r j))
  have hmass : G.generalRaoFullPublicFiberMass n σ S r a ≠ 0 := by
    simpa [r, a] using x.2
  have hr : ((μ0.map Rvar).p r) ≠ 0 := by
    intro hr0
    apply hmass
    have hrprob0 :
        μ0.probNNReal (fun rv => Rvar rv = r) = 0 := by
      simpa [FDist.map_apply] using hr0
    simp [generalRaoFullPublicFiberMass, FDist.publicEventFiberMass, μ0, Rvar, hrprob0]
  have hEpi : (FDist.pi κ).probNNReal E ≠ 0 := by
    rw [G.generalRaoFull_questionFiber_event_prob_eq_fiberMass n σ S r a]
    · exact hmass
    · simpa [μ0, Rvar, r] using hr
  have hQfiber :
      ((μ0.map fun rv => (Rvar rv, rv.1)).condFst r) = FDist.pi κ := by
    dsimp [μ0, Rvar, κ, r]
    exact G.generalRaoFull_questionFiber_eq_pi n S x.1.1 (by
      simpa [μ0, Rvar, r] using hr)
  have hEcond :
      (((μ0.map fun rv => (Rvar rv, rv.1)).condFst r).probNNReal E) ≠ 0 := by
    rw [hQfiber]
    exact hEpi
  have hjoint :
      μ0.probNNReal (fun rv => Rvar rv = r ∧ Avar rv = a ∧ W rv) ≠ 0 := by
    have hweighted :=
      FDist.publicEventFiberMass_weighted_eq_probNNReal
        μ0 Rvar Avar W r a
    rw [← hweighted]
    exact mul_ne_zero hr hmass
  have hXpos : ((μ.map Xvar).p (r, a)) ≠ 0 := by
    dsimp [μ]
    rw [FDist.cond_map_apply_event μ0 W hW Xvar (r, a)]
    have hnum :
        μ0.probNNReal (fun rv => W rv ∧ Xvar rv = (r, a)) ≠ 0 := by
      have hsame :
          μ0.probNNReal (fun rv => W rv ∧ Xvar rv = (r, a)) =
            μ0.probNNReal (fun rv => Rvar rv = r ∧ Avar rv = a ∧ W rv) := by
        apply FDist.probNNReal_congr
        intro rv
        dsimp [Xvar]
        constructor
        · rintro ⟨hWrv, hxrv⟩
          exact ⟨(Prod.ext_iff.mp hxrv).1, (Prod.ext_iff.mp hxrv).2, hWrv⟩
        · rintro ⟨hrv, harv, hWrv⟩
          exact ⟨hWrv, Prod.ext hrv harv⟩
      rw [hsame]
      exact hjoint
    exact div_ne_zero hnum hW
  have hiff :
      ∀ rv, Rvar rv = r ∧ E rv.1 ↔ W rv ∧ Xvar rv = (r, a) := by
    intro rv
    dsimp [E, W, Xvar, Avar, generalRaoSourceWinEvent, generalRaoSelectedAliceVar]
    constructor
    · rintro ⟨hrv, harv, hWrv⟩
      exact ⟨hWrv, Prod.ext hrv harv⟩
    · rintro ⟨hWrv, hxrv⟩
      exact ⟨(Prod.ext_iff.mp hxrv).1, (Prod.ext_iff.mp hxrv).2, hWrv⟩
  have hbridge :=
    FDist.condFst_cond_event_eq_condLawGiven_cond_of_fixedEvent_iff
      (μ := μ0) (W := W) (Cvar := Rvar) (Fine := Xvar)
      (Zvar := fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1)
      (c := r) (d := (r, a)) (E := E)
      hW hr hEcond hXpos hiff
  have hleftEq :
      (((μ0.map fun rv => (Rvar rv, rv.1)).condFst r).cond E hEcond) =
        (FDist.pi κ).cond E hEpi := by
    apply FDist.ext
    intro q
    by_cases hq : E q
    · rw [FDist.cond_apply_of_mem _ E hEcond hq]
      rw [FDist.cond_apply_of_mem _ E hEpi hq]
      rw [hQfiber]
    · rw [FDist.cond_apply_of_not_mem _ E hEcond hq]
      rw [FDist.cond_apply_of_not_mem _ E hEpi hq]
  have hcondQ :
      FDist.condLawGiven μ Xvar (fun rv => rv.1) (r, a) =
        (FDist.pi κ).cond E hEpi := by
    have hbridge' :
        FDist.condLawGiven μ Xvar (fun rv => rv.1) (r, a) =
          (((μ0.map fun rv => (Rvar rv, rv.1)).condFst r).cond E hEcond) := by
      simpa [μ] using hbridge.symm
    exact hbridge'.trans hleftEq
  have hpoint :
      ∀ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        FDist.condLawGiven μ Xvar (fun rv => rv.1 i.1) (r, a) =
          ((FDist.pi κ).cond E hEpi).map fun q => q i.1 := by
    intro i
    rw [← FDist.condLawGiven_map_of_fine_pos
      (μ := μ) (Fine := Xvar)
      (Zvar := fun rv : (Fin n → X × Y) × (Fin n → Bool) => rv.1)
      (g := fun q : Fin n → X × Y => q i.1)
      (f := (r, a))
      hXpos]
    rw [hcondQ]
  have hlocal :=
    FDist.conditioned_piFin_product_tv_sum_bound_finset_subset
      (κ := κ) (E := E) hEpi ((Finset.univ : Finset (Fin n)) \ S)
  have hcard :
      (Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) =
        (outsideCard S : ℝ) := by
    have hnat :
        Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} =
          ((Finset.univ : Finset (Fin n)) \ S).card := by
      exact Fintype.card_coe ((Finset.univ : Finset (Fin n)) \ S)
    simpa [outsideCard] using congrArg (fun m : ℕ => (m : ℝ)) hnat
  have hprob :
      (FDist.pi κ).prob E =
        (G.generalRaoFullPublicFiberMass n σ S r a : ℝ) := by
    unfold FDist.prob
    rw [G.generalRaoFull_questionFiber_event_prob_eq_fiberMass n σ S r a]
    simpa [μ0, Rvar, r] using hr
  calc
    (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        FDist.tv
          (FDist.condLawGiven μ Xvar (fun rv => rv.1 i.1) (r, a))
          (κ i.1))
        =
      (∑ i : {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S},
        FDist.tv (((FDist.pi κ).cond E hEpi).map fun q => q i.1) (κ i.1)) := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hpoint i]
    _ ≤
      Real.sqrt
        ((Fintype.card {i : Fin n // i ∈ (Finset.univ : Finset (Fin n)) \ S} : ℝ) *
          log2 (((FDist.pi κ).prob E)⁻¹)) := hlocal
    _ =
      Real.sqrt ((outsideCard S : ℝ) *
        log2 (((G.generalRaoFullPublicFiberMass n σ S x.1.1 x.1.2 : ℝ))⁻¹)) := by
        rw [hcard, hprob]

end

end

end Games.Rao
