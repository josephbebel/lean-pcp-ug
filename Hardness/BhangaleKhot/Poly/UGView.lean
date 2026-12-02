import Hardness.BhangaleKhot.Poly.MainPromise
import Hardness.BhangaleKhot.UGInstance
import Hardness.BhangaleKhot.Sampling
import Hardness.BhangaleKhot.Poly.AcceptedLabels

/-!
# The `UGInstance` view of an encoded unique game

The abstract applications (`IndependentSet.theorem_4_1`, `MaxAcyclic.theorem_1_4`,
`PairwiseIndependent.theorem_1_5`) are stated for a `Hardness.BhangaleKhot.UGInstance A B Ed L`.
The polynomial-time main theorem (`mainTheoremPolyK`) outputs a `MultWeightedGame` `Q` with
`Q.sA = Q.sB = L` and `Q.toWeighted.IsUniqueGame`.  This file builds the `UGInstance` view of `Q`:

* `Q.toUG hA hB hU : UGInstance (Fin Q.nA) (Fin Q.nB) (Fin Q.nE) L` — same edges, weights and
  endpoints as `Q.toWeighted.game`, constraint `Q.acc` read through `Fin.cast`, and permutation
  `ugPerm`;
* `ugPerm` is computed from the table, not chosen: `firstA Q e j` is the first `A`-label
  accepted against `B`-label `j` (`List.find?` over `List.range`), and `firstB` the converse.  An
  application's `FP` map can therefore compute `π_e` by the same formula (`toUG_perm_apply`);
* assignments of `Q.toWeighted.game` and labelings of the view correspond through the mutually
  inverse `toLab`/`ofLab`, which preserve value and strong value (`val_toLab`, `sval_toLab`,
  `val_eq_ofLab`, `sval_eq_ofLab`; left marginals agree by `leftMass_toUG`).

The vertex/edge types are `Fin _ : Type`, so the view instantiates the applications' soundness
hypotheses, which quantify over `A B Ed : Type`.
-/

noncomputable section

namespace Hardness.BhangaleKhot.Poly.Apps

open UniqueGames.DKKMS Hardness.BhangaleKhot.Poly UniqueGames.DKKMS

/-! ## Uniqueness facts -/

section Unique

variable {Q : MultWeightedGame} (hU : Q.toWeighted.IsUniqueGame)
include hU

theorem acc_iff_of_unique (e : Fin Q.nE) : ∃ f : Fin Q.sA → Fin Q.sB,
    (∀ σ j, Q.acc e σ j = true ↔ f σ = j) ∧ Function.Bijective f := by
  obtain ⟨f, hf, hcard⟩ := hU e (Finset.mem_univ e)
  refine ⟨f, hf, ?_, ?_⟩
  · intro σ σ' hσ
    have h1 := hcard (f σ)
    rw [Nat.card_eq_one_iff_unique] at h1
    have := h1.1.elim ⟨σ, rfl⟩ ⟨σ', hσ.symm⟩
    exact congrArg Subtype.val this
  · intro j
    have h1 := hcard j
    rw [Nat.card_eq_one_iff_unique] at h1
    obtain ⟨⟨σ, hσ⟩⟩ := h1.2
    exact ⟨σ, hσ⟩

theorem acc_unique_B (e : Fin Q.nE) {σ : Fin Q.sA} {j j' : Fin Q.sB}
    (h : Q.acc e σ j = true) (h' : Q.acc e σ j' = true) : j = j' := by
  obtain ⟨f, hf, -⟩ := acc_iff_of_unique hU e
  rw [hf] at h h'
  rw [← h, ← h']

theorem acc_unique_A (e : Fin Q.nE) {σ σ' : Fin Q.sA} {j : Fin Q.sB}
    (h : Q.acc e σ j = true) (h' : Q.acc e σ' j = true) : σ = σ' := by
  obtain ⟨f, hf, hbij, -⟩ := acc_iff_of_unique hU e
  rw [hf] at h h'
  exact hbij (h.trans h'.symm)

theorem acc_exists_A (e : Fin Q.nE) (j : Fin Q.sB) : ∃ σ, Q.acc e σ j = true := by
  obtain ⟨f, hf, -, hsurj⟩ := acc_iff_of_unique hU e
  obtain ⟨σ, hσ⟩ := hsurj j
  exact ⟨σ, (hf σ j).2 hσ⟩

theorem acc_exists_B (e : Fin Q.nE) (σ : Fin Q.sA) : ∃ j, Q.acc e σ j = true :=
  ⟨_, ((acc_iff_of_unique hU e).choose_spec.1 σ _).2 rfl⟩

theorem firstA_spec (e : Fin Q.nE) (j : Fin Q.sB) :
    firstA Q e j < Q.sA ∧ accNat Q e (firstA Q e j) j = true := by
  apply firstIn_spec
  obtain ⟨σ, hσ⟩ := acc_exists_A hU e j
  exact ⟨σ, σ.2, by rw [accNat_of_lt σ.2 j]; exact hσ⟩

theorem firstB_spec (e : Fin Q.nE) (σ : Fin Q.sA) :
    firstB Q e σ < Q.sB ∧ accNat Q e σ (firstB Q e σ) = true := by
  apply firstIn_spec
  obtain ⟨j, hj⟩ := acc_exists_B hU e σ
  refine ⟨j, j.2, ?_⟩
  unfold accNat
  rw [dite_eq_left σ.2, dite_eq_left j.2]
  exact hj

theorem acc_firstA (e : Fin Q.nE) (j : Fin Q.sB) :
    Q.acc e ⟨firstA Q e j, (firstA_spec hU e j).1⟩ j = true := by
  have h := (firstA_spec hU e j).2
  rwa [accNat_of_lt (firstA_spec hU e j).1 j] at h

theorem acc_firstB (e : Fin Q.nE) (σ : Fin Q.sA) :
    Q.acc e σ ⟨firstB Q e σ, (firstB_spec hU e σ).1⟩ = true := by
  have h := (firstB_spec hU e σ).2
  unfold accNat at h
  rwa [dite_eq_left σ.2, dite_eq_left (firstB_spec hU e σ).1] at h

/-- **The permutation of an edge of an encoded unique game**, `B`-label ↦ the unique accepted
`A`-label, computed by `firstA` (inverse `firstB`). -/
def ugPerm (e : Fin Q.nE) : Fin Q.sB ≃ Fin Q.sA where
  toFun j := ⟨firstA Q e j, (firstA_spec hU e j).1⟩
  invFun σ := ⟨firstB Q e σ, (firstB_spec hU e σ).1⟩
  left_inv j := (acc_unique_B hU e (acc_firstB hU e _) (acc_firstA hU e j))
  right_inv σ := (acc_unique_A hU e (acc_firstA hU e _) (acc_firstB hU e σ))

theorem ugPerm_apply_val (e : Fin Q.nE) (j : Fin Q.sB) : (ugPerm hU e j).val = firstA Q e j :=
  rfl

theorem ugPerm_eq_iff (e : Fin Q.nE) (j : Fin Q.sB) (σ : Fin Q.sA) :
    ugPerm hU e j = σ ↔ Q.acc e σ j = true := by
  constructor
  · rintro rfl
    exact acc_firstA hU e j
  · intro h
    exact acc_unique_A hU e (acc_firstA hU e j) h

end Unique

/-! ## The view -/

/-- **The `UGInstance` view of an encoded unique game over `Fin L`.**  Same edges (`univ`),
weights (`mult / Σ mult`) and endpoints as `Q.toWeighted.game`; labels read through `Fin.cast`;
permutation `ugPerm` (computed, see `toUG_perm_apply`). -/
def _root_.UniqueGames.DKKMS.MultWeightedGame.toUG (Q : MultWeightedGame) {L : ℕ} (hA : Q.sA = L) (hB : Q.sB = L)
    (hU : Q.toWeighted.IsUniqueGame) : UGInstance (Fin Q.nA) (Fin Q.nB) (Fin Q.nE) L where
  game :=
    { edges := Finset.univ
      weight := Q.toWeighted.game.weight
      left := Q.toWeighted.game.left
      right := Q.toWeighted.game.right
      accepts := fun e σ σ' => Q.acc e (Fin.cast hA.symm σ) (Fin.cast hB.symm σ') = true
      weight_nonneg := Q.toWeighted.game.weight_nonneg
      weight_total := Q.toWeighted.game.weight_total }
  perm e := (finCongr hB.symm).trans ((ugPerm hU e).trans (finCongr hA))
  accepts_iff e σ σ' := by
    show Q.acc e (Fin.cast hA.symm σ) (Fin.cast hB.symm σ') = true ↔
      Fin.cast hA (ugPerm hU e (Fin.cast hB.symm σ')) = σ
    rw [← ugPerm_eq_iff hU]
    constructor
    · intro h; rw [h]; simp
    · intro h; rw [← h]; simp

variable {Q : MultWeightedGame} {L : ℕ} (hA : Q.sA = L) (hB : Q.sB = L)
  (hU : Q.toWeighted.IsUniqueGame)

@[simp] theorem toUG_edges : (Q.toUG hA hB hU).game.edges = Finset.univ := rfl

theorem toUG_weight (e : Fin Q.nE) :
    (Q.toUG hA hB hU).game.weight e = (Q.mult e : ℝ) / ((∑ e', Q.mult e' : ℕ) : ℝ) := rfl

@[simp] theorem toUG_left (e : Fin Q.nE) :
    (Q.toUG hA hB hU).game.left e = ⟨Q.leftIdx e, Q.leftIdx_lt e⟩ := rfl

@[simp] theorem toUG_right (e : Fin Q.nE) :
    (Q.toUG hA hB hU).game.right e = ⟨Q.rightIdx e, Q.rightIdx_lt e⟩ := rfl

/-- The view's permutation is the computed `firstA`. -/
theorem toUG_perm_apply (e : Fin Q.nE) (j : Fin L) :
    ((Q.toUG hA hB hU).perm e j).val = firstA Q e j.val := rfl

theorem toUG_accepts_iff (e : Fin Q.nE) (σ σ' : Fin L) :
    (Q.toUG hA hB hU).game.accepts e σ σ' ↔
      Q.acc e (Fin.cast hA.symm σ) (Fin.cast hB.symm σ') = true := Iff.rfl

/-- The left marginal of the view is the left marginal of `Q.toWeighted.game`. -/
theorem leftMass_toUG (a : Fin Q.nA) :
    leftMass (Q.toUG hA hB hU).game a = leftMass Q.toWeighted.game a := rfl

/-! ## Assignment transport -/

/-- An assignment of `Q.toWeighted.game` as a labeling of the view. -/
def toLab (c : Q.toWeighted.game.Assignment) : (Q.toUG hA hB hU).Labeling :=
  ⟨fun a => Fin.cast hA (c.labelA a), fun b => Fin.cast hB (c.labelB b)⟩

/-- A labeling of the view as an assignment of `Q.toWeighted.game`. -/
def ofLab (c : (Q.toUG hA hB hU).Labeling) : Q.toWeighted.game.Assignment :=
  ⟨fun a => Fin.cast hA.symm (c.labelA a), fun b => Fin.cast hB.symm (c.labelB b)⟩

theorem toLab_ofLab (c : (Q.toUG hA hB hU).Labeling) : toLab hA hB hU (ofLab hA hB hU c) = c := by
  rfl

theorem ofLab_toLab (c : Q.toWeighted.game.Assignment) : ofLab hA hB hU (toLab hA hB hU c) = c := by
  rfl

theorem satisfies_toLab (c : Q.toWeighted.game.Assignment) (e : Fin Q.nE) :
    (Q.toUG hA hB hU).game.Satisfies (toLab hA hB hU c) e ↔ Q.toWeighted.game.Satisfies c e :=
  Iff.rfl

theorem fullySat_toLab (c : Q.toWeighted.game.Assignment) (a : Fin Q.nA) :
    WeightedGame.FullySat (Q.toUG hA hB hU).game (toLab hA hB hU c) a ↔
      WeightedGame.FullySat Q.toWeighted.game c a := by
  unfold WeightedGame.FullySat
  exact forall_congr' fun e => forall_congr' fun _ => forall_congr' fun _ =>
    forall_congr' fun _ => satisfies_toLab hA hB hU c e

/-- **`val` of the transported labeling is `value`**: `val (toLab c) = value c`. -/
theorem val_toLab (c : Q.toWeighted.game.Assignment) :
    (Q.toUG hA hB hU).val (toLab hA hB hU c) = Q.toWeighted.game.value c := by
  classical
  unfold UGInstance.val UniqueGames.DKKMS.WeightedGame.value wexp
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1

/-- **`sval` of the transported labeling is `strongValue`**: `sval (toLab c) = strongValue c`. -/
theorem sval_toLab (c : Q.toWeighted.game.Assignment) :
    (Q.toUG hA hB hU).sval (toLab hA hB hU c) = WeightedGame.strongValue Q.toWeighted.game c := by
  classical
  unfold UGInstance.sval WeightedGame.strongValue wexp
  refine Finset.sum_congr rfl fun e _ => ?_
  congr 1

/-- `val` of any labeling of the view is `value` of its transport. -/
theorem val_eq_ofLab (c : (Q.toUG hA hB hU).Labeling) :
    (Q.toUG hA hB hU).val c = Q.toWeighted.game.value (ofLab hA hB hU c) := by
  conv_lhs => rw [← toLab_ofLab hA hB hU c]
  exact val_toLab hA hB hU _

/-- `sval` of any labeling of the view is `strongValue` of its transport. -/
theorem sval_eq_ofLab (c : (Q.toUG hA hB hU).Labeling) :
    (Q.toUG hA hB hU).sval c = WeightedGame.strongValue Q.toWeighted.game (ofLab hA hB hU c) := by
  conv_lhs => rw [← toLab_ofLab hA hB hU c]
  exact sval_toLab hA hB hU _

/-! ## The promises, read on the view -/

/-- `MainYesK` gives the view a labeling with `sval ≥ ½ - δ`. -/
theorem MainYesK.toUG {δ : ℝ} (h : MainYesK L δ Q) :
    ∃ c, 1 / 2 - δ ≤ (Q.toUG h.1 h.2.1 h.2.2.1).sval c := by
  obtain ⟨c, hc⟩ := h.2.2.2
  exact ⟨toLab _ _ _ c, by rw [sval_toLab]; exact hc⟩

/-- `MainNoK` bounds every labeling of the view by `δ`. -/
theorem MainNoK.toUG {δ : ℝ} (h : MainNoK L δ Q) (c : (Q.toUG h.1 h.2.1 h.2.2.1).Labeling) :
    (Q.toUG h.1 h.2.1 h.2.2.1).val c ≤ δ := by
  rw [val_eq_ofLab]
  exact h.2.2.2 _

end Hardness.BhangaleKhot.Poly.Apps
