import Invariance.Mossel.Ensemble.Cast
import Invariance.Mossel.SmoothedTheorem.CJAssembly
import Invariance.Mossel.TensorPrefix.Congr

/-!
# Ordered hybrid chains for the invariance principle

The Lindeberg replacement argument in the proof of Theorem 4.1 of Mossel, *Gaussian bounds for
noise correlation of functions* (the invariance principle, called CJ in Lean names), passes
through a chain of hybrid product laws. The hybrid at time `t` uses the target one-coordinate law
`PS i` on the coordinates `i < t` and the source law `PR i` on the coordinates `i ≥ t`.

This file defines the hybrid laws `orderedHybridProb` and ensembles `orderedHybridEnsemble`, the
source and target states of the step that replaces one coordinate `active`, and their common
tail after a permutation moves `active` to the head of the tensor prefix
(`tensorPrefixPermuteProb_headCons_orderedHybrid_source` and its target analogue). It ends with
the hybrid expectations `orderedHybridZetaExpectation` and `orderedHybridProductExpectation` of
the two smooth truncation functionals.
-/

namespace Invariance.Mossel

open scoped BigOperators

open Invariance.Mossel.FiniteProbabilityMass Probability

noncomputable section

namespace VectorMultilinearCoefficientModel

variable {Ω : Type*} [Fintype Ω]
variable {m n k : ℕ}

/--
The ordered hybrid one-coordinate probability law.  At hybrid time `t`,
coordinates `< t` use the target law `PS`, and coordinates `≥ t` use the
source law `PR`.
-/
def orderedHybridProb
    (PR PS : ℕ → FiniteProbabilityMass Ω) :
    ℕ → ℕ → FiniteProbabilityMass Ω
  | 0, i => PR i
  | t + 1, i => if i < t + 1 then PS i else PR i

@[simp] theorem orderedHybridProb_zero
    (PR PS : ℕ → FiniteProbabilityMass Ω) (i : ℕ) :
    orderedHybridProb PR PS 0 i = PR i := by
  simp [orderedHybridProb]

theorem orderedHybridProb_eq_target_of_lt
    (PR PS : ℕ → FiniteProbabilityMass Ω) {t i : ℕ} (hi : i < t) :
    orderedHybridProb PR PS t i = PS i := by
  cases t with
  | zero => omega
  | succ t => simp [orderedHybridProb, hi]

theorem orderedHybridProb_eq_source_of_le
    (PR PS : ℕ → FiniteProbabilityMass Ω) {t i : ℕ} (hi : t ≤ i) :
    orderedHybridProb PR PS t i = PR i := by
  cases t with
  | zero => rfl
  | succ t => simp [orderedHybridProb, not_lt.mpr hi]

/--
The ordered hybrid one-coordinate orthonormal ensemble, with the same
coordinate choice as `orderedHybridProb`.
-/
def orderedHybridEnsemble
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (t i : ℕ) :
    FiniteOrthonormalEnsemble (orderedHybridProb PR PS t i) m :=
  match t with
  | 0 => ER i
  | t + 1 =>
      if hi : i < t + 1 then
        FiniteOrthonormalEnsemble.cast (by simp [orderedHybridProb, hi]) (ES i)
      else
        FiniteOrthonormalEnsemble.cast (by simp [orderedHybridProb, hi]) (ER i)

@[simp] theorem orderedHybridEnsemble_zero
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (i : ℕ) :
    orderedHybridEnsemble PR PS ER ES 0 i = ER i := by
  rfl

/--
Changing the coordinate index by an explicit natural-number equality does not
change the underlying basis function of an ordered-hybrid ensemble.
-/
theorem orderedHybridEnsemble_basis_congr_index
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (t : ℕ) {i j : ℕ} (hij : i = j)
    (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridEnsemble PR PS ER ES t i).basis a x =
      (orderedHybridEnsemble PR PS ER ES t j).basis a x := by
  cases hij
  rfl

/--
The source state of the step replacing coordinate `active`: coordinates
strictly before `active` are already targets, while `active` itself is still
the source law.
-/
abbrev orderedHybridStepSourceProb
    (PR PS : ℕ → FiniteProbabilityMass Ω) (active : ℕ) :
    ℕ → FiniteProbabilityMass Ω :=
  orderedHybridProb PR PS active

/--
The target state of the step replacing coordinate `active`: it is the source
state with coordinate `active` also replaced by the target law.
-/
abbrev orderedHybridStepTargetProb
    (PR PS : ℕ → FiniteProbabilityMass Ω) (active : ℕ) :
    ℕ → FiniteProbabilityMass Ω :=
  orderedHybridProb PR PS (active + 1)

@[simp] theorem orderedHybridStepSourceProb_active
    (PR PS : ℕ → FiniteProbabilityMass Ω) (active : ℕ) :
    orderedHybridStepSourceProb PR PS active active = PR active := by
  exact orderedHybridProb_eq_source_of_le PR PS le_rfl

@[simp] theorem orderedHybridStepTargetProb_active
    (PR PS : ℕ → FiniteProbabilityMass Ω) (active : ℕ) :
    orderedHybridStepTargetProb PR PS active active = PS active := by
  exact orderedHybridProb_eq_target_of_lt PR PS (Nat.lt_succ_self active)

theorem orderedHybridStep_source_target_agree_of_ne
    (PR PS : ℕ → FiniteProbabilityMass Ω) {active i : ℕ}
    (hne : i ≠ active) :
    orderedHybridStepSourceProb PR PS active i =
      orderedHybridStepTargetProb PR PS active i := by
  change orderedHybridProb PR PS active i =
    orderedHybridProb PR PS (active + 1) i
  by_cases hlt : i < active
  · have hlt' : i < active + 1 := Nat.lt_trans hlt (Nat.lt_succ_self active)
    rw [orderedHybridProb_eq_target_of_lt PR PS hlt]
    rw [orderedHybridProb_eq_target_of_lt PR PS hlt']
  · have hle : active ≤ i := Nat.le_of_not_lt hlt
    have hle' : active + 1 ≤ i := by omega
    rw [orderedHybridProb_eq_source_of_le PR PS hle]
    rw [orderedHybridProb_eq_source_of_le PR PS hle']

/-- The ordered-hybrid source ensemble for a single replacement step. -/
abbrev orderedHybridStepSourceEnsemble
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : ℕ) :
    ∀ i : ℕ, FiniteOrthonormalEnsemble
      (orderedHybridStepSourceProb PR PS active i) m :=
  orderedHybridEnsemble PR PS ER ES active

/-- The ordered-hybrid target ensemble for a single replacement step. -/
abbrev orderedHybridStepTargetEnsemble
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : ℕ) :
    ∀ i : ℕ, FiniteOrthonormalEnsemble
      (orderedHybridStepTargetProb PR PS active i) m :=
  orderedHybridEnsemble PR PS ER ES (active + 1)

theorem orderedHybridStep_source_target_ensemble_basis_agree_of_ne
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    {active i : ℕ} (hne : i ≠ active)
    (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepSourceEnsemble PR PS ER ES active i).basis a x =
      (orderedHybridStepTargetEnsemble PR PS ER ES active i).basis a x := by
  by_cases hlt : i < active
  · have hlt' : i < active + 1 := Nat.lt_trans hlt (Nat.lt_succ_self active)
    cases active with
    | zero => omega
    | succ active =>
        have hi : i ≤ active := by omega
        simp [orderedHybridStepSourceEnsemble, orderedHybridStepTargetEnsemble,
          orderedHybridEnsemble, orderedHybridProb, hi, hlt']
        exact
          (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).trans
            (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).symm
  · have hle : active ≤ i := Nat.le_of_not_lt hlt
    have hle' : active + 1 ≤ i := by omega
    cases active with
    | zero =>
        simp [orderedHybridStepSourceEnsemble, orderedHybridStepTargetEnsemble,
          orderedHybridEnsemble, orderedHybridProb, hne]
        exact (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).symm
    | succ active =>
        have hi : ¬ i ≤ active := by omega
        have hi' : ¬ i ≤ active + 1 := by omega
        simp [orderedHybridStepSourceEnsemble, orderedHybridStepTargetEnsemble,
          orderedHybridEnsemble, orderedHybridProb, hi, hi']
        exact
          (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).trans
            (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).symm

@[simp] theorem orderedHybridStepSourceEnsemble_active_basis
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : ℕ) (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepSourceEnsemble PR PS ER ES active active).basis a x =
      (ER active).basis a x := by
  cases active with
  | zero => rfl
  | succ active =>
      simp [orderedHybridStepSourceEnsemble, orderedHybridEnsemble,
        orderedHybridProb]
      exact FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x

@[simp] theorem orderedHybridStepTargetEnsemble_active_basis
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : ℕ) (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepTargetEnsemble PR PS ER ES active active).basis a x =
      (ES active).basis a x := by
  cases active with
  | zero => rfl
  | succ active =>
      simp [orderedHybridStepTargetEnsemble, orderedHybridEnsemble,
        orderedHybridProb]
      exact FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x

theorem orderedHybridStepSourceEnsemble_basis_congr_index
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : ℕ) {i j : ℕ} (hij : i = j)
    (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepSourceEnsemble PR PS ER ES active i).basis a x =
      (orderedHybridStepSourceEnsemble PR PS ER ES active j).basis a x := by
  exact orderedHybridEnsemble_basis_congr_index PR PS ER ES active hij a x

theorem orderedHybridStepTargetEnsemble_basis_congr_index
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : ℕ) {i j : ℕ} (hij : i = j)
    (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepTargetEnsemble PR PS ER ES active i).basis a x =
      (orderedHybridStepTargetEnsemble PR PS ER ES active j).basis a x := by
  exact orderedHybridEnsemble_basis_congr_index PR PS ER ES (active + 1) hij a x

/--
The `t`-th tail slot after moving a coordinate to the head.  For
`t < n + 1`, this is the finite coordinate `t + 1`; for larger `t` it is `0`, a value never used
by the tail laws of the tensor prefix.
-/
def orderedHybridTailIndex (n t : ℕ) : Fin ((n + 1) + 1) :=
  if h : t + 1 < (n + 1) + 1 then ⟨t + 1, h⟩ else 0

theorem orderedHybridTailIndex_of_lt {n t : ℕ} (ht : t < n + 1) :
    orderedHybridTailIndex n t =
      (⟨t + 1, by omega⟩ : Fin ((n + 1) + 1)) := by
  unfold orderedHybridTailIndex
  rw [dite_eq_left (by omega)]

/--
The common tail law for the step replacing `active`, after a permutation `π`
has moved `active` to the head.  The tail is read from the source step state;
source and target step states agree off the active coordinate.
-/
def orderedHybridStepTailProb
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) :
    ℕ → FiniteProbabilityMass Ω :=
  fun t : ℕ =>
    orderedHybridStepSourceProb PR PS (active : ℕ)
      (π (orderedHybridTailIndex n t) : ℕ)

/-- The corresponding common tail ensemble for the source step state. -/
def orderedHybridStepTailEnsemble
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) :
    ∀ t : ℕ,
      FiniteOrthonormalEnsemble
        (orderedHybridStepTailProb PR PS active π t) m :=
  fun t : ℕ =>
    orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ)
      (π (orderedHybridTailIndex n t) : ℕ)

/-- Canonical permutation moving the active coordinate to the head. -/
def orderedHybridActiveSwap {n : ℕ}
    (active : Fin ((n + 1) + 1)) :
    Equiv.Perm (Fin ((n + 1) + 1)) :=
  Equiv.swap 0 active

@[simp] theorem orderedHybridActiveSwap_zero {n : ℕ}
    (active : Fin ((n + 1) + 1)) :
    orderedHybridActiveSwap active 0 = active := by
  simp [orderedHybridActiveSwap]

theorem orderedHybridStepTailProb_nonzeroAtomMassAtLeast
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    {α : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) :
    ∀ t : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast
        (orderedHybridStepTailProb PR PS active π t) α := by
  intro t
  unfold orderedHybridStepTailProb orderedHybridStepSourceProb
  by_cases hlt : (π (orderedHybridTailIndex n t) : ℕ) < (active : ℕ)
  · rw [orderedHybridProb_eq_target_of_lt PR PS hlt]
    exact hatomS (π (orderedHybridTailIndex n t) : ℕ)
  · have hle : (active : ℕ) ≤ (π (orderedHybridTailIndex n t) : ℕ) :=
      Nat.le_of_not_lt hlt
    rw [orderedHybridProb_eq_source_of_le PR PS hle]
    exact hatomR (π (orderedHybridTailIndex n t) : ℕ)

theorem orderedHybridStepSourceHead_nonzeroAtomMassAtLeast
    (PR : ℕ → FiniteProbabilityMass Ω) {α : ℝ}
    (hatomR : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PR i) α)
    (active : ℕ) :
    Invariance.MOO.nonzeroAtomMassAtLeast
      (orderedHybridStepSourceProb PR PS active active) α := by
  rw [orderedHybridStepSourceProb_active]
  exact hatomR active

theorem orderedHybridStepTargetHead_nonzeroAtomMassAtLeast
    (PS : ℕ → FiniteProbabilityMass Ω) {α : ℝ}
    (hatomS : ∀ i : ℕ,
      Invariance.MOO.nonzeroAtomMassAtLeast (PS i) α)
    (active : ℕ) :
    Invariance.MOO.nonzeroAtomMassAtLeast
      (orderedHybridStepTargetProb PR PS active active) α := by
  rw [orderedHybridStepTargetProb_active]
  exact hatomS active

/-- Moving `active` to the head by a permutation `π` with `π 0 = active` and prepending the source
law `PR active` to the common tail recovers the source state of the step. -/
theorem tensorPrefixPermuteProb_headCons_orderedHybrid_source
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hπ : π 0 = active)
    (i : Fin ((n + 1) + 1)) :
    FiniteProbabilityMass.tensorPrefixPermuteProb π
        (headConsProb (PR active)
          (orderedHybridStepTailProb PR PS active π)) i =
      orderedHybridStepSourceProb PR PS (active : ℕ) i := by
  rw [FiniteProbabilityMass.tensorPrefixPermuteProb_apply_fin]
  by_cases hhead : π.symm i = 0
  · have hi : i = active := by
      rw [← hπ]
      calc
        i = π (π.symm i) := by simp
        _ = π 0 := by rw [hhead]
    rw [hhead, hi]
    simp [headConsProb]
  · let t : ℕ := (π.symm i).val - 1
    have htpos : 0 < (π.symm i).val := by
      by_contra hzero
      have hz : (π.symm i).val = 0 := Nat.eq_zero_of_not_pos hzero
      apply hhead
      exact Fin.ext hz
    have ht : t < n + 1 := by
      dsimp [t]
      omega
    have htail :
        orderedHybridTailIndex n t = π.symm i := by
      rw [orderedHybridTailIndex_of_lt ht]
      apply Fin.ext
      dsimp [t]
      omega
    have hsucc :
        π.symm i = ⟨t + 1, by omega⟩ := by
      rw [← htail]
      rw [orderedHybridTailIndex_of_lt ht]
    rw [hsucc]
    simp [headConsProb, orderedHybridStepTailProb, htail]

theorem tensorPrefixPermuteProb_headCons_orderedHybrid_target
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1)))
    (hπ : π 0 = active)
    (i : Fin ((n + 1) + 1)) :
    FiniteProbabilityMass.tensorPrefixPermuteProb π
        (headConsProb (PS active)
          (orderedHybridStepTailProb PR PS active π)) i =
      orderedHybridStepTargetProb PR PS (active : ℕ) i := by
  rw [FiniteProbabilityMass.tensorPrefixPermuteProb_apply_fin]
  by_cases hhead : π.symm i = 0
  · have hi : i = active := by
      rw [← hπ]
      calc
        i = π (π.symm i) := by simp
        _ = π 0 := by rw [hhead]
    rw [hhead, hi]
    simp [headConsProb]
  · let t : ℕ := (π.symm i).val - 1
    have htpos : 0 < (π.symm i).val := by
      by_contra hzero
      have hz : (π.symm i).val = 0 := Nat.eq_zero_of_not_pos hzero
      apply hhead
      exact Fin.ext hz
    have ht : t < n + 1 := by
      dsimp [t]
      omega
    have htail :
        orderedHybridTailIndex n t = π.symm i := by
      rw [orderedHybridTailIndex_of_lt ht]
      apply Fin.ext
      dsimp [t]
      omega
    have hsucc :
        π.symm i = ⟨t + 1, by omega⟩ := by
      rw [← htail]
      rw [orderedHybridTailIndex_of_lt ht]
    have hne : (i : ℕ) ≠ active := by
      intro hi
      apply hhead
      have hfin : i = active := Fin.ext hi
      rw [hfin, ← hπ]
      simp
    rw [hsucc]
    simp [headConsProb, orderedHybridStepTailProb, htail]
    exact orderedHybridStep_source_target_agree_of_ne PR PS hne

/--
The source ensemble family of an ordered-hybrid step, indexed over the permuted product law
`tensorPrefixPermuteProb π (headConsProb (PR active) tail)`.  On the prefix coordinates `t < n + 2`
it is `orderedHybridStepSourceEnsemble` at `t`, cast along
`tensorPrefixPermuteProb_headCons_orderedHybrid_source`; beyond the prefix it is the head-cons
ensemble, which is never evaluated.
-/
def orderedHybridStepPermutedSourceEnsemble
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active) :
    ∀ t : ℕ,
      FiniteOrthonormalEnsemble
        (FiniteProbabilityMass.tensorPrefixPermuteProb π
          (headConsProb (PR active)
            (orderedHybridStepTailProb PR PS active π)) t) m :=
  fun t : ℕ =>
    if ht : t < (n + 1) + 1 then
      FiniteOrthonormalEnsemble.cast
        ((tensorPrefixPermuteProb_headCons_orderedHybrid_source
          PR PS active π hπ ⟨t, ht⟩).symm)
        (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ) t)
    else by
      unfold FiniteProbabilityMass.tensorPrefixPermuteProb
      simp [ht]
      exact
        headConsEnsemble (ER active)
          (orderedHybridStepTailEnsemble PR PS ER ES active π) t

/--
The target ensemble family of an ordered-hybrid step over the permuted product law; the target
analogue of `orderedHybridStepPermutedSourceEnsemble`.
-/
def orderedHybridStepPermutedTargetEnsemble
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active) :
    ∀ t : ℕ,
      FiniteOrthonormalEnsemble
        (FiniteProbabilityMass.tensorPrefixPermuteProb π
          (headConsProb (PS active)
            (orderedHybridStepTailProb PR PS active π)) t) m :=
  fun t : ℕ =>
    if ht : t < (n + 1) + 1 then
      FiniteOrthonormalEnsemble.cast
        ((tensorPrefixPermuteProb_headCons_orderedHybrid_target
          PR PS active π hπ ⟨t, ht⟩).symm)
        (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ) t)
    else by
      unfold FiniteProbabilityMass.tensorPrefixPermuteProb
      simp [ht]
      exact
        headConsEnsemble (ES active)
          (orderedHybridStepTailEnsemble PR PS ER ES active π) t

theorem orderedHybridStepPermutedSourceEnsemble_basis
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active)
    (i : Fin ((n + 1) + 1)) (a : Fin (m + 1)) (x : Ω) :
    (headConsEnsemble (ER active)
        (orderedHybridStepTailEnsemble PR PS ER ES active π) i).basis a x =
      (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ
        (π i)).basis a x := by
  cases i using Fin.cases with
  | zero =>
      have hactive : (active : ℕ) ≤ n + 1 := by
        omega
      cases active using Fin.cases with
      | zero =>
          have hπval : (π 0 : ℕ) = 0 := congrArg Fin.val hπ
          simp [orderedHybridStepPermutedSourceEnsemble,
            orderedHybridStepSourceEnsemble, orderedHybridEnsemble, hπ,
            headConsEnsemble]
          exact
            (congrArg (fun i : ℕ => (ER i).basis a x) hπval.symm).trans
              (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).symm
      | succ active =>
          have hπval : (π 0 : ℕ) = (active : ℕ) + 1 := congrArg Fin.val hπ
          have hactive' : (active : ℕ) ≤ n := by
            exact Nat.le_of_lt_succ active.isLt
          simp [orderedHybridStepPermutedSourceEnsemble,
            orderedHybridStepSourceEnsemble, orderedHybridEnsemble, hπ,
            hactive', headConsEnsemble]
          exact congrArg (fun i : ℕ => (ER i).basis a x) hπval.symm
  | succ i =>
      have htail : orderedHybridTailIndex n (i : ℕ) = i.succ := by
        rw [orderedHybridTailIndex_of_lt (n := n) (t := i) i.isLt]
        rfl
      have hpi : (π i.succ : ℕ) ≤ n + 1 := by
        have := (π i.succ).isLt
        omega
      simp [headConsEnsemble, orderedHybridStepTailEnsemble,
        orderedHybridStepPermutedSourceEnsemble, hpi]
      exact orderedHybridStepSourceEnsemble_basis_congr_index PR PS ER ES
        (active : ℕ) (congrArg Fin.val (congrArg π htail)) a x

theorem orderedHybridStepPermutedTargetEnsemble_basis
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active)
    (i : Fin ((n + 1) + 1)) (a : Fin (m + 1)) (x : Ω) :
    (headConsEnsemble (ES active)
        (orderedHybridStepTailEnsemble PR PS ER ES active π) i).basis a x =
      (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ
        (π i)).basis a x := by
  cases i using Fin.cases with
  | zero =>
      have hactive : (active : ℕ) ≤ n + 1 := by
        omega
      cases active using Fin.cases with
      | zero =>
          have hπval : (π 0 : ℕ) = 0 := congrArg Fin.val hπ
          simp [orderedHybridStepPermutedTargetEnsemble,
            orderedHybridStepTargetEnsemble, orderedHybridEnsemble, hπ,
            headConsEnsemble]
          exact
            (congrArg (fun i : ℕ => (ES i).basis a x) hπval.symm).trans
              ((FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).symm.trans
                (FiniteOrthonormalEnsemble.cast_basis_apply _ _ a x).symm)
      | succ active =>
          have hπval : (π 0 : ℕ) = (active : ℕ) + 1 := congrArg Fin.val hπ
          have hactive' : (active : ℕ) ≤ n := by
            exact Nat.le_of_lt_succ active.isLt
          simp [orderedHybridStepPermutedTargetEnsemble,
            orderedHybridStepTargetEnsemble, orderedHybridEnsemble, hπ,
            hactive', headConsEnsemble]
          exact congrArg (fun i : ℕ => (ES i).basis a x) hπval.symm
  | succ i =>
      have htail : orderedHybridTailIndex n (i : ℕ) = i.succ := by
        rw [orderedHybridTailIndex_of_lt (n := n) (t := i) i.isLt]
        rfl
      have hpi : (π i.succ : ℕ) ≤ n + 1 := by
        have := (π i.succ).isLt
        omega
      have hne : (π i.succ : ℕ) ≠ active := by
        intro h
        have hfin : π i.succ = active := Fin.ext h
        rw [← hπ] at hfin
        have hzero : i.succ = (0 : Fin ((n + 1) + 1)) := π.injective hfin
        exact Fin.succ_ne_zero i hzero
      simp [headConsEnsemble, orderedHybridStepTailEnsemble,
        orderedHybridStepPermutedTargetEnsemble, hpi]
      calc
        (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ)
            (π (orderedHybridTailIndex n ↑i))).basis a x
            =
          (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ)
            (π i.succ)).basis a x :=
          orderedHybridStepSourceEnsemble_basis_congr_index PR PS ER ES
            (active : ℕ) (congrArg Fin.val (congrArg π htail)) a x
        _ =
          (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ)
            (π i.succ)).basis a x :=
          orderedHybridStep_source_target_ensemble_basis_agree_of_ne
            PR PS ER ES hne a x

theorem orderedHybridStepSourceEnsemble_basis_eq_permutedSourceEnsemble
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active)
    (j : Fin ((n + 1) + 1)) (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ) j).basis a x =
      (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ j).basis a x := by
  let i : Fin ((n + 1) + 1) := π.symm j
  have hπi : π i = j := by
    dsimp [i]
    simp
  have hhead :=
    orderedHybridStepPermutedSourceEnsemble_basis
      PR PS ER ES active π hπ i a x
  have hleft :
      (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ) j).basis a x =
        (headConsEnsemble (ER active)
          (orderedHybridStepTailEnsemble PR PS ER ES active π) i).basis a x := by
    cases hi : i using Fin.cases with
    | zero =>
        have hj : j = active := by
          rw [← hπi, hi, hπ]
        subst hj
        simp [headConsEnsemble]
    | succ t =>
        have htail : orderedHybridTailIndex n (t : ℕ) = t.succ := by
          rw [orderedHybridTailIndex_of_lt (n := n) (t := t) t.isLt]
          rfl
        have hidx : (π t.succ : ℕ) = (j : ℕ) := by
          rw [← hi]
          exact congrArg Fin.val hπi
        simp [headConsEnsemble, orderedHybridStepTailEnsemble]
        exact (orderedHybridStepSourceEnsemble_basis_congr_index PR PS ER ES
          (active : ℕ) (by
            calc
              (j : ℕ) = (π t.succ : ℕ) := hidx.symm
              _ = (π (orderedHybridTailIndex n ↑t) : ℕ) :=
                (congrArg Fin.val (congrArg π htail)).symm) a x)
  calc
    (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ) j).basis a x
        =
      (headConsEnsemble (ER active)
        (orderedHybridStepTailEnsemble PR PS ER ES active π) i).basis a x := hleft
    _ =
      (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ
        (π i)).basis a x := hhead
    _ =
      (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ j).basis a x :=
      FiniteOrthonormalEnsemble.family_basis_congr_index
        (orderedHybridStepPermutedSourceEnsemble PR PS ER ES active π hπ)
        (congrArg Fin.val hπi) a x

theorem orderedHybridStepTargetEnsemble_basis_eq_permutedTargetEnsemble
    {n : ℕ} (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (active : Fin ((n + 1) + 1))
    (π : Equiv.Perm (Fin ((n + 1) + 1))) (hπ : π 0 = active)
    (j : Fin ((n + 1) + 1)) (a : Fin (m + 1)) (x : Ω) :
    (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ) j).basis a x =
      (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ j).basis a x := by
  let i : Fin ((n + 1) + 1) := π.symm j
  have hπi : π i = j := by
    dsimp [i]
    simp
  have hhead :=
    orderedHybridStepPermutedTargetEnsemble_basis
      PR PS ER ES active π hπ i a x
  have hleft :
      (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ) j).basis a x =
        (headConsEnsemble (ES active)
          (orderedHybridStepTailEnsemble PR PS ER ES active π) i).basis a x := by
    cases hi : i using Fin.cases with
    | zero =>
        have hj : j = active := by
          rw [← hπi, hi, hπ]
        subst hj
        simp [headConsEnsemble]
    | succ t =>
        have htail : orderedHybridTailIndex n (t : ℕ) = t.succ := by
          rw [orderedHybridTailIndex_of_lt (n := n) (t := t) t.isLt]
          rfl
        have hidx : (π t.succ : ℕ) = (j : ℕ) := by
          rw [← hi]
          exact congrArg Fin.val hπi
        have hne : (j : ℕ) ≠ active := by
          intro hj
          have hfin : j = active := Fin.ext hj
          rw [← hπi, ← hπ] at hfin
          rw [hi] at hfin
          have hzero : t.succ = (0 : Fin ((n + 1) + 1)) := π.injective hfin
          exact Fin.succ_ne_zero t hzero
        simp [headConsEnsemble, orderedHybridStepTailEnsemble]
        calc
          (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ) j).basis a x
              =
            (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ)
              (π t.succ)).basis a x :=
            orderedHybridStepTargetEnsemble_basis_congr_index PR PS ER ES
              (active : ℕ) hidx.symm a x
          _ =
            (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ)
              (π t.succ)).basis a x :=
            (orderedHybridStep_source_target_ensemble_basis_agree_of_ne
              PR PS ER ES (by
                intro h
                exact hne (by simpa [hidx] using h)) a x).symm
          _ =
            (orderedHybridStepSourceEnsemble PR PS ER ES (active : ℕ)
              (π (orderedHybridTailIndex n ↑t))).basis a x :=
            (orderedHybridStepSourceEnsemble_basis_congr_index PR PS ER ES
              (active : ℕ) (congrArg Fin.val (congrArg π htail)) a x).symm
  calc
    (orderedHybridStepTargetEnsemble PR PS ER ES (active : ℕ) j).basis a x
        =
      (headConsEnsemble (ES active)
        (orderedHybridStepTailEnsemble PR PS ER ES active π) i).basis a x := hleft
    _ =
      (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ
        (π i)).basis a x := hhead
    _ =
      (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ j).basis a x :=
      FiniteOrthonormalEnsemble.family_basis_congr_index
        (orderedHybridStepPermutedTargetEnsemble PR PS ER ES active π hπ)
        (congrArg Fin.val hπi) a x

/--
The expectation, under the hybrid law at time `t`, of the smooth truncation
`truncSmoothApprox lam` applied to the degree-`≤ d` part of the coefficient model `Q`.
-/
def orderedHybridZetaExpectation
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass (orderedHybridProb PR PS t) n).avg
    (fun x : NonemptyTensorPowerType Ω n =>
      truncSmoothApprox lam
        ((Q.lowDegreePart d).tensorPrefixEval
          (orderedHybridProb PR PS t)
          (orderedHybridEnsemble PR PS ER ES t) x))

/--
The expectation, under the hybrid law at time `t`, of the coordinatewise product smoothing
`truncProdSmoothApprox transitionSmoothClamp lam` applied to the degree-`≤ d` part of `Q`.
-/
def orderedHybridProductExpectation
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ) (t : ℕ) : ℝ :=
  (FiniteProbabilityMass.tensorPrefixMass (orderedHybridProb PR PS t) n).avg
    (fun x : NonemptyTensorPowerType Ω n =>
      truncProdSmoothApprox transitionSmoothClamp lam
        ((Q.lowDegreePart d).tensorPrefixEval
          (orderedHybridProb PR PS t)
          (orderedHybridEnsemble PR PS ER ES t) x))

@[simp] theorem orderedHybridZetaExpectation_zero
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ) :
    orderedHybridZetaExpectation Q PR PS ER ES d lam 0 =
      (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          truncSmoothApprox lam
            ((Q.lowDegreePart d).tensorPrefixEval PR ER x)) := by
  have hprob : orderedHybridProb PR PS 0 = PR := by
    funext i
    simp [orderedHybridProb]
  unfold orderedHybridZetaExpectation
  rfl

@[simp] theorem orderedHybridProductExpectation_zero
    (Q : VectorMultilinearCoefficientModel (n + 1) m k)
    (PR PS : ℕ → FiniteProbabilityMass Ω)
    (ER : ∀ i : ℕ, FiniteOrthonormalEnsemble (PR i) m)
    (ES : ∀ i : ℕ, FiniteOrthonormalEnsemble (PS i) m)
    (d : ℕ) (lam : ℝ) :
    orderedHybridProductExpectation Q PR PS ER ES d lam 0 =
      (FiniteProbabilityMass.tensorPrefixMass PR n).avg
        (fun x : NonemptyTensorPowerType Ω n =>
          truncProdSmoothApprox transitionSmoothClamp lam
            ((Q.lowDegreePart d).tensorPrefixEval PR ER x)) := by
  have hprob : orderedHybridProb PR PS 0 = PR := by
    funext i
    simp [orderedHybridProb]
  unfold orderedHybridProductExpectation
  rfl

end VectorMultilinearCoefficientModel

end

end Invariance.Mossel
