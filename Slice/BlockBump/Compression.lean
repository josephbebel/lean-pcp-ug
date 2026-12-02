import Mathlib.Tactic
import Mathlib.Logic.Equiv.Fintype
import Slice.Profile.Identity
import Slice.BlockBump.BlockAverage
import Slice.Probability
import Slice.Card
import Slice.BlockBump.Monotonicity
open Finset

/-!
# Block bump argument: compression

Compressing a family of slices to a left-compressed one preserves its cardinality and does not
decrease `∑_{F} f(F)` for any `f` that does not decrease under shifts. The proof uses a potential
function (`compressionPotential`, the sum of all indices) that strictly decreases under
nontrivial compression steps, and ends in `compress_to_leftCompressed`. The file also counts the
`k`-subsets containing a given element (`count_subsets_containing`, `sum_swap_powersetCard`).
Part of the block-bump argument (see `Slice.BlockBump`).
-/

namespace Slice
section
open Slice.UniqueTester
open Probability

open BigOperators Real

variable {n r : ℕ}

noncomputable section

/-! ### Compression rearrangement

The main tool is a potential function (sum of indices) that strictly decreases under
nontrivial compression steps, which forces termination at a left-compressed fixed point.
-/

/-- The weight of a slice: the sum of its indices `∑_{i ∈ S} i`. -/
def _root_.Slice.UniqueTester.sliceWeight {n r : ℕ} (S : Slice n r) : ℕ :=
  ∑ i ∈ S.val, (i : ℕ)

/-- The weight strictly decreases under an applicable shift: replacing `j` with `i < j`
reduces it by `j - i > 0`. -/
lemma _root_.Slice.UniqueTester.sliceWeight_decreases_under_shift
    {n r : ℕ} {i j : Fin n} (hij : i < j) (S : Slice n r)
    (hj : j ∈ S.val) (hi : i ∉ S.val) :
    sliceWeight (Slice.shift i j hij S) < sliceWeight S := by
  classical
  unfold sliceWeight
  rw [Slice.shift_applicable hj hi]

  have hi_not_in_erase : i ∉ S.val.erase j := by
    simp [Finset.mem_erase, hi, ne_of_lt hij]

  have h_sum_shift : ∑ k ∈ insert i (S.val.erase j), (k : ℕ) =
      ∑ k ∈ S.val.erase j, (k : ℕ) + (i : ℕ) := by
    rw [Finset.sum_insert hi_not_in_erase]
    ring

  have h_sum_erase : ∑ k ∈ S.val, (k : ℕ) = ∑ k ∈ S.val.erase j, (k : ℕ) + (j : ℕ) := by
    conv_lhs => rw [← Finset.insert_erase hj]
    rw [Finset.sum_insert (Finset.notMem_erase j S.val)]
    ring

  calc ∑ k ∈ insert i (S.val.erase j), (k : ℕ)
      = ∑ k ∈ S.val.erase j, (k : ℕ) + (i : ℕ) := h_sum_shift
    _ < ∑ k ∈ S.val.erase j, (k : ℕ) + (j : ℕ) := by
          have : (i : ℕ) < (j : ℕ) := Fin.val_fin_lt.mpr hij
          omega
    _ = ∑ k ∈ S.val, (k : ℕ) := h_sum_erase.symm

/--
**One-step compression inequality**.

If `f F ≤ f (shift i j F)` whenever the shift applies, then a single `(i,j)`-compression step
does not decrease the sum of `f`: `∑_{F ∈ E} f(F) ≤ ∑_{F ∈ compressStep i j E} f(F)`.

**Proof**: `compressStep` is the image of `E` under an injective map `compressFn` sending each
`F` to `F` or to its shift, and `f F ≤ f (compressFn F)` termwise.
-/
lemma _root_.Slice.UniqueTester.sum_antitone_le_sum_after_one_compress
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (hf_antitone : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
      j ∈ F.val → i ∉ F.val → f F ≤ f (Slice.shift i j hij F))
    {i j : Fin n} (hij : i < j)
    (E : Finset (Slice n r)) :
    (∑ F ∈ E, f F) ≤ (∑ F ∈ compressStep i j hij E, f F) := by
  classical
  have himg := compressStep_eq_image i j hij E
  rw [himg]

  -- termwise: `f F ≤ f (compressFn F)`
  have hkey : ∀ F ∈ E, f F ≤ f (compressFn i j hij E F) := by
    intro F hF
    unfold compressFn
    by_cases hshift : Slice.shift i j hij F ∈ E
    · simp [hshift]
    · simp [hshift]
      by_cases happl : j ∈ F.val ∧ i ∉ F.val
      · exact hf_antitone hij F happl.1 happl.2
      · have : Slice.shift i j hij F = F :=
          Slice.shift_of_not_applicable happl
        rw [this]

  have hinj := compressFn_inj i j hij E
  rw [Finset.sum_image hinj]
  exact Finset.sum_le_sum hkey

/-- The compression potential of a family: the sum of all indices in all its sets. -/
def _root_.Slice.UniqueTester.compressionPotential {n r : ℕ} (U : Finset (Slice n r)) : ℕ :=
  ∑ S ∈ U, ∑ x ∈ S.val, (x : ℕ)

/-- A single `(i,j)`-compression step does not increase the potential. -/
lemma _root_.Slice.UniqueTester.compressionPotential_decreases_on_compress
    {n r : ℕ} {i j : Fin n} (hij : i < j) (U : Finset (Slice n r)) :
    compressionPotential (compressStep i j hij U) ≤ compressionPotential U := by
  classical
  unfold compressionPotential
  have himg := compressStep_eq_image i j hij U
  rw [himg]

  have hinj := compressFn_inj i j hij U
  rw [Finset.sum_image hinj]

  apply Finset.sum_le_sum
  intro S hS
  unfold compressFn

  by_cases hshift : Slice.shift i j hij S ∈ U
  · simp [hshift]
  · simp [hshift]
    by_cases happl : j ∈ S.val ∧ i ∉ S.val
    · have hshift_repr := Slice.shift_applicable (hij:=hij) (S:=S) happl.1 happl.2

      have hval : (Slice.shift i j hij S).val =
          insert i (S.val.erase j) := by
        have := congrArg Subtype.val hshift_repr
        simp at this
        exact this

      rw [hval]

      have hi_not_in : i ∉ S.val.erase j := by
        simp [happl.2]
      rw [Finset.sum_insert hi_not_in]

      have hj_in : j ∈ S.val := happl.1
      conv_rhs => rw [← Finset.insert_erase hj_in]
      have hj_not_in_erase : j ∉ S.val.erase j := by simp
      rw [Finset.sum_insert hj_not_in_erase]

      simp
      exact Nat.le_of_lt hij
    · have : Slice.shift i j hij S = S :=
        Slice.shift_of_not_applicable (S:=S) happl
      simp [this]

/-- If the `(i,j)`-compression changes the family, the potential drops strictly. -/
lemma _root_.Slice.UniqueTester.compressionPotential_strict_decrease_on_compress
  {n r : ℕ} {i j : Fin n} (hij : i < j) (U : Finset (Slice n r))
  (hne : compressStep i j hij U ≠ U) :
  compressionPotential (compressStep i j hij U) < compressionPotential U := by
  classical
  have : ∃ S ∈ U, j ∈ S.1 ∧ i ∉ S.1 ∧ Slice.shift i j hij S ∉ U := by
    classical
    by_contra h
    have himg := compressStep_eq_image i j hij U
    have : U.image (fun S => if Slice.shift i j hij S ∈ U then S else Slice.shift i j hij S) = U := by
      ext T; constructor
      · intro hT
        rcases Finset.mem_image.mp hT with ⟨S, hS, rfl⟩
        by_cases hshift : Slice.shift i j hij S ∈ U
        · simp [hshift, hS]
        · have : ¬ (j ∈ S.1 ∧ i ∉ S.1) := by
            intro happ
            exact h ⟨S, hS, happ.1, happ.2, hshift⟩
          have hshiftS : Slice.shift i j hij S = S :=
            Slice.shift_of_not_applicable this
          simp [hshiftS, hS]
      · intro hT
        refine Finset.mem_image.mpr ?_
        refine ⟨T, hT, ?_⟩
        by_cases hshift : Slice.shift i j hij T ∈ U
        · simp [hshift]
        · have : ¬ (j ∈ T.1 ∧ i ∉ T.1) := by
            intro happ
            exact h ⟨T, hT, happ.1, happ.2, hshift⟩
          have hshiftT : Slice.shift i j hij T = T :=
            Slice.shift_of_not_applicable this
          simp [hshiftT]
    have himg' : compressStep i j hij U = Finset.image (fun S => if Slice.shift i j hij S ∈ U then S else Slice.shift i j hij S) U := by
      simpa [compressFn] using himg
    have heq : compressStep i j hij U = U := himg'.trans this
    exact hne heq

  rcases this with ⟨S, hS, hj, hi, hshift_notU⟩

  -- compare potentials termwise; the term at the witness `S` drops strictly because `i < j`
  unfold compressionPotential
  have himg := compressStep_eq_image i j hij U
  rw [himg]
  have hinj := compressFn_inj i j hij U
  rw [Finset.sum_image hinj]
  refine Finset.sum_lt_sum ?le_all ?exists_strict
  · intro T hT
    unfold compressFn
    by_cases hTshift : Slice.shift i j hij T ∈ U
    · simp [hTshift]
    · simp [hTshift]
      by_cases happ : j ∈ T.1 ∧ i ∉ T.1
      · have hval :
          (Slice.shift i j hij T).1 = insert i (T.1.erase j) := by
          simpa using congrArg Subtype.val (Slice.shift_applicable happ.1 happ.2)
        have hi_not_in : i ∉ T.1.erase j := by simp [Finset.mem_erase, happ.2]
        have hj_not_in_erase : j ∉ T.1.erase j := by simp
        have hij_le : (i : ℕ) ≤ j := Nat.le_of_lt hij
        calc ∑ x ∈ (Slice.shift i j hij T).1, (x : ℕ)
            = ∑ x ∈ insert i (T.1.erase j), (x : ℕ) := by rw [hval]
          _ = (i : ℕ) + ∑ x ∈ T.1.erase j, (x : ℕ) := by
              rw [Finset.sum_insert hi_not_in]
          _ ≤ (j : ℕ) + ∑ x ∈ T.1.erase j, (x : ℕ) := by
              exact Nat.add_le_add_right hij_le _
          _ = ∑ x ∈ insert j (T.1.erase j), (x : ℕ) := by
              rw [Finset.sum_insert hj_not_in_erase]
          _ = ∑ x ∈ T.1, (x : ℕ) := by
              rw [Finset.insert_erase happ.1]
      · have hshiftT :
          Slice.shift i j hij T = T :=
          Slice.shift_of_not_applicable happ
        simp [hshiftT]
  · refine ⟨S, hS, ?strict⟩
    unfold compressFn
    have hS_branch : Slice.shift i j hij S ∉ U := hshift_notU
    simp [hS_branch]
    have hval :
      (Slice.shift i j hij S).1 = insert i (S.1.erase j) := by
      simpa using congrArg Subtype.val (Slice.shift_applicable hj hi)
    have hi_not_in : i ∉ S.1.erase j := by simp [Finset.mem_erase, hi]
    have hj_not_in_erase : j ∉ S.1.erase j := by simp
    have hij_strict : (i : ℕ) < j := by exact_mod_cast hij
    have hsum_strict : (i : ℕ) + ∑ x ∈ S.1.erase j, (x : ℕ) < (j : ℕ) + ∑ x ∈ S.1.erase j, (x : ℕ) := by
      exact Nat.add_lt_add_right hij_strict (∑ x ∈ S.1.erase j, (x : ℕ))
    calc ∑ x ∈ (Slice.shift i j hij S).1, (x : ℕ)
        = ∑ x ∈ insert i (S.1.erase j), (x : ℕ) := by rw [hval]
      _ = (i : ℕ) + ∑ x ∈ S.1.erase j, (x : ℕ) := by
          rw [Finset.sum_insert hi_not_in]
      _ < (j : ℕ) + ∑ x ∈ S.1.erase j, (x : ℕ) := hsum_strict
      _ = ∑ x ∈ insert j (S.1.erase j), (x : ℕ) := by
          rw [Finset.sum_insert hj_not_in_erase]
      _ = ∑ x ∈ S.1, (x : ℕ) := by
          rw [Finset.insert_erase hj]

/-- One round of compression: `compressStep i j` applied for every pair `i < j`, in the order of
the list `Finset.toList` of such pairs. -/
def _root_.Slice.UniqueTester.compressRound {n r : ℕ} (U : Finset (Slice n r)) : Finset (Slice n r) :=
  let pairs := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun (i, j) => i < j)).toList
  pairs.foldl (fun acc (i, j) =>
    if h : i < j then
      compressStep i j h acc
    else
      acc) U

/-- `compressRound` preserves cardinality. -/
lemma _root_.Slice.UniqueTester.card_compressRound {n r : ℕ} (U : Finset (Slice n r)) :
    (compressRound U).card = U.card := by
  unfold compressRound
  let f := fun (acc : Finset (Slice n r)) (pair : Fin n × Fin n) =>
    if h : pair.1 < pair.2 then compressStep pair.1 pair.2 h acc else acc
  have h_step : ∀ (acc : Finset (Slice n r)) (pair : Fin n × Fin n),
      (f acc pair).card = acc.card := by
    intro acc pair
    simp only [f]
    by_cases h : pair.1 < pair.2
    · simp [h]; exact card_compressStep pair.1 pair.2 h acc
    · simp [h]
  let pairs := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).toList
  suffices ∀ (acc : Finset (Slice n r)) (l : List (Fin n × Fin n)),
      (l.foldl f acc).card = acc.card by exact this U pairs
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons hd tl ih => simp only [List.foldl]; rw [ih]; exact h_step acc hd

/-- `compressRound` does not decrease `∑ f` when `f F ≤ f (shift i j F)` for every applicable
shift. -/
lemma _root_.Slice.UniqueTester.sum_le_sum_compressRound {n r : ℕ}
    (f : Slice n r → ℝ)
    (hf_antitone : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
      j ∈ F.val → i ∉ F.val → f F ≤ f (Slice.shift i j hij F))
    (U : Finset (Slice n r)) :
    (∑ F ∈ U, f F) ≤ (∑ F ∈ compressRound U, f F) := by
  unfold compressRound
  let f_step := fun (acc : Finset (Slice n r)) (pair : Fin n × Fin n) =>
    if h : pair.1 < pair.2 then compressStep pair.1 pair.2 h acc else acc
  have h_step : ∀ (acc : Finset (Slice n r)) (pair : Fin n × Fin n),
      (∑ F ∈ acc, f F) ≤ (∑ F ∈ f_step acc pair, f F) := by
    intro acc pair
    simp only [f_step]
    by_cases h : pair.1 < pair.2
    · simp [h]
      exact sum_antitone_le_sum_after_one_compress f hf_antitone h acc
    · simp [h]
  let pairs := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).toList
  suffices ∀ (acc : Finset (Slice n r)) (l : List (Fin n × Fin n)),
      (∑ F ∈ acc, f F) ≤ (∑ F ∈ l.foldl f_step acc, f F) by
    exact this U pairs
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl]
    have h1 := h_step acc hd
    have h2 := ih (f_step acc hd)
    exact le_trans h1 h2

/-- `compressRound` does not increase the potential. -/
lemma _root_.Slice.UniqueTester.compressionPotential_compressRound {n r : ℕ} (U : Finset (Slice n r)) :
    compressionPotential (compressRound U) ≤ compressionPotential U := by
  unfold compressRound
  let f_step := fun (acc : Finset (Slice n r)) (pair : Fin n × Fin n) =>
    if h : pair.1 < pair.2 then compressStep pair.1 pair.2 h acc else acc
  have h_step : ∀ (acc : Finset (Slice n r)) (pair : Fin n × Fin n),
      compressionPotential (f_step acc pair) ≤ compressionPotential acc := by
    intro acc pair
    simp only [f_step]
    by_cases h : pair.1 < pair.2
    · simp [h]
      exact compressionPotential_decreases_on_compress h acc
    · simp [h]
  let pairs := ((Finset.univ : Finset (Fin n × Fin n)).filter (fun p => p.1 < p.2)).toList
  suffices ∀ (acc : Finset (Slice n r)) (l : List (Fin n × Fin n)),
      compressionPotential (l.foldl f_step acc) ≤ compressionPotential acc by
    exact this U pairs
  intro acc l
  induction l generalizing acc with
  | nil => rfl
  | cons hd tl ih =>
    simp only [List.foldl]
    have h1 := h_step acc hd
    have h2 := ih (f_step acc hd)
    exact le_trans h2 h1

/-- If a compression round does not change the potential, it fixes the family. -/
lemma _root_.Slice.UniqueTester.compressionPotential_eq_of_compressRound_eq_self
  {n r : ℕ} (U : Finset (Slice n r))
  (h : compressionPotential (compressRound U) = compressionPotential U) :
  compressRound U = U := by
  classical
  by_contra hne
  unfold compressRound at *
  set pairs : List (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun (ij : Fin n × Fin n) => ij.1 < ij.2)).toList
  set fstep := (fun acc (ij : Fin n × Fin n) =>
    if h : ij.1 < ij.2 then compressStep ij.1 ij.2 h acc else acc)
  have h_le : ∀ acc (ij : Fin n × Fin n),
      compressionPotential (fstep acc ij) ≤ compressionPotential acc := by
    intro acc ij; by_cases hlt : ij.1 < ij.2
    · simpa [fstep, hlt] using
        compressionPotential_decreases_on_compress hlt acc
    · simp [fstep, hlt]
  have h_lt_if_change : ∀ acc (ij : Fin n × Fin n),
      fstep acc ij ≠ acc →
      compressionPotential (fstep acc ij) < compressionPotential acc := by
    intro acc ij hneq; by_cases hlt : ij.1 < ij.2
    · have hfstep_eq : fstep acc ij = compressStep ij.1 ij.2 hlt acc := by
        simp [fstep, hlt]
      have hne_step : compressStep ij.1 ij.2 hlt acc ≠ acc := by
        rw [← hfstep_eq]; exact hneq
      rw [hfstep_eq]
      exact compressionPotential_strict_decrease_on_compress hlt acc hne_step
    · have hfstep_eq : fstep acc ij = acc := by
        simp [fstep, hlt]
      exact absurd hfstep_eq hneq

  have : compressionPotential (pairs.foldl fstep U) < compressionPotential U := by
    suffices ∀ (acc : Finset (Slice n r)),
        pairs.foldl fstep acc ≠ acc →
        compressionPotential (pairs.foldl fstep acc) < compressionPotential acc by
      exact this U hne
    intro acc
    induction pairs generalizing acc with
    | nil =>
      intro h_false
      simp [List.foldl] at h_false
    | cons ij rest ih =>
      intro h_diff
      simp only [List.foldl] at h_diff ⊢
      by_cases h_first : fstep acc ij = acc
      · rw [h_first] at h_diff ⊢
        exact ih acc h_diff
      · have h_first_strict : compressionPotential (fstep acc ij) < compressionPotential acc :=
          h_lt_if_change acc ij h_first
        have h_rest_le : compressionPotential (rest.foldl fstep (fstep acc ij))
                          ≤ compressionPotential (fstep acc ij) := by
          clear h_diff h_first h_first_strict hne h ih
          induction rest generalizing acc ij with
          | nil => simp [List.foldl]
          | cons ij' rest' ih' =>
            simp only [List.foldl]
            have step1 : compressionPotential (rest'.foldl fstep (fstep (fstep acc ij) ij'))
                         ≤ compressionPotential (fstep (fstep acc ij) ij') := by
              exact ih' ij' (fstep acc ij)
            have step2 : compressionPotential (fstep (fstep acc ij) ij')
                         ≤ compressionPotential (fstep acc ij) := by
              exact h_le (fstep acc ij) ij'
            exact le_trans step1 step2
        calc compressionPotential (rest.foldl fstep (fstep acc ij))
          ≤ compressionPotential (fstep acc ij) := h_rest_le
          _ < compressionPotential acc := h_first_strict

  simp [fstep, pairs, h] at this

/-- If `compressStep i j V = V`, then `V` is closed under the shift `(i,j)`. -/
lemma _root_.Slice.UniqueTester.compressStep_fixed_point_closed {n r : ℕ} {i j : Fin n} (hij : i < j)
    (V : Finset (Slice n r)) (h : compressStep i j hij V = V) :
    ∀ F ∈ V, j ∈ F.val → i ∉ F.val → Slice.shift i j hij F ∈ V := by
  intro F hF hj_in hi_not_in
  have himg := compressStep_eq_image i j hij V
  have hcomp : compressFn i j hij V F ∈ V := by
    have : compressFn i j hij V F ∈ V.image (compressFn i j hij V) := by
      apply Finset.mem_image_of_mem
      exact hF
    rw [← himg, h] at this
    exact this
  unfold compressFn at hcomp
  by_cases hshift : Slice.shift i j hij F ∈ V
  · exact hshift
  · simp [hshift] at hcomp

/-- A fixed point of `compressRound` is left-compressed. -/
lemma _root_.Slice.UniqueTester.compressRound_fixed_point_is_leftCompressed {n r : ℕ} (U : Finset (Slice n r))
    (hfixed : compressRound U = U) :
    ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
      j ∈ F.val → i ∉ F.val → F ∈ U → Slice.shift i j hij F ∈ U := by
  classical
  let pairs : List (Fin n × Fin n) :=
    ((Finset.univ : Finset (Fin n × Fin n)).filter (fun (ij : Fin n × Fin n) => ij.1 < ij.2)).toList
  let fstep : Finset (Slice n r) → (Fin n × Fin n) → Finset (Slice n r) :=
    fun acc ij => if h : ij.1 < ij.2 then compressStep ij.1 ij.2 h acc else acc
  have hround_def : compressRound U = pairs.foldl fstep U := rfl

  have step_noninc :
      ∀ acc (ij : Fin n × Fin n),
        compressionPotential (fstep acc ij) ≤ compressionPotential acc := by
    intro acc ij
    by_cases hlt : ij.1 < ij.2
    · simp [fstep, hlt]
      exact compressionPotential_decreases_on_compress hlt acc
    · simp [fstep, hlt]

  have step_strict_if_change :
      ∀ acc (ij : Fin n × Fin n),
        fstep acc ij ≠ acc →
        compressionPotential (fstep acc ij) < compressionPotential acc := by
    intro acc ij hneq
    by_cases hlt : ij.1 < ij.2
    · have hne_step : compressStep ij.1 ij.2 hlt acc ≠ acc := by
        simp [fstep, hlt] at hneq
        exact hneq
      simp [fstep, hlt]
      exact compressionPotential_strict_decrease_on_compress hlt acc hne_step
    · simp [fstep, hlt] at hneq

  have fold_noninc :
      ∀ (xs : List (Fin n × Fin n)) (acc : Finset (Slice n r)),
        compressionPotential (xs.foldl fstep acc) ≤ compressionPotential acc := by
    intro xs acc
    induction xs generalizing acc with
    | nil => simp [List.foldl]
    | cons hd tl ih =>
        simp [List.foldl]
        exact le_trans (ih (fstep acc hd)) (step_noninc acc hd)

  have all_steps_id :
      ∀ (xs : List (Fin n × Fin n)) (acc : Finset (Slice n r)),
        compressionPotential (xs.foldl fstep acc) = compressionPotential acc →
        ∀ p ∈ xs, fstep acc p = acc := by
    intro xs acc hpot_final p hp
    induction xs generalizing acc with
    | nil =>
      cases hp
    | cons hd tl ih =>
      simp only [List.foldl_cons] at hpot_final

      have h1 : compressionPotential (fstep acc hd) ≤ compressionPotential acc :=
        step_noninc acc hd
      have h2 : compressionPotential acc ≤ compressionPotential (fstep acc hd) := by
        have := fold_noninc tl (fstep acc hd)
        calc compressionPotential acc
          = compressionPotential (tl.foldl fstep (fstep acc hd)) := hpot_final.symm
          _ ≤ compressionPotential (fstep acc hd) := this
      have h_eq_pot : compressionPotential (fstep acc hd) = compressionPotential acc :=
        le_antisymm h1 h2

      have h_head_id : fstep acc hd = acc := by
        by_contra hneq
        have hlt := step_strict_if_change acc hd hneq
        exact absurd h_eq_pot (ne_of_lt hlt)

      cases hp with
      | head =>
        exact h_head_id
      | tail _ hp_in_tl =>
        have hpot_tail : compressionPotential (tl.foldl fstep acc) = compressionPotential acc := by
          rw [h_head_id] at hpot_final
          exact hpot_final
        exact ih acc hpot_tail hp_in_tl

  have hstep_id : ∀ (ij : Fin n × Fin n),
      (if h : ij.1 < ij.2 then compressStep ij.1 ij.2 h U else U) = U := by
    have hpot_final :
        compressionPotential (pairs.foldl fstep U) = compressionPotential U := by
      simpa [hround_def] using congrArg compressionPotential hfixed
    intro ij
    by_cases hlt : ij.1 < ij.2
    · have hij_mem : ij ∈ pairs := by
        simp [pairs, Finset.mem_toList, Finset.mem_filter, hlt]
      have := all_steps_id pairs U hpot_final ij hij_mem
      simpa [fstep, hlt] using this
    · simp [hlt]

  intro i j hij F hj hi hF
  have h_eq : compressStep i j hij U = U := by
    have := hstep_id (i, j)
    simpa [hij] using this
  exact compressStep_fixed_point_closed hij U h_eq F hF hj hi

/--
**Compression to a left-compressed fixed point**.

Any family `R` can be iteratively compressed to a family `R*` satisfying:
1. `R*` is left-compressed (closed under all `(i,j)`-shifts);
2. `|R*| = |R|`;
3. `∑_{F ∈ R} f(F) ≤ ∑_{F ∈ R*} f(F)`, for any `f` with `f F ≤ f (shift i j F)` whenever the
   shift applies.

**Proof**: The potential `Φ(R) = ∑_{S ∈ R} ∑_{x ∈ S} x` does not increase under a compression
round and is a natural number, so it stabilizes within `Φ(R) + 1` rounds; a round that leaves
`Φ` unchanged fixes the family, and a fixed point is left-compressed.
-/
lemma _root_.Slice.UniqueTester.compress_to_leftCompressed
    {n r : ℕ}
    (f : Slice n r → ℝ)
    (hf_antitone : ∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
      j ∈ F.val → i ∉ F.val → f F ≤ f (Slice.shift i j hij F))
    (R : Finset (Slice n r)) :
    ∃ Rstar : Finset (Slice n r),
      (∀ {i j : Fin n} (hij : i < j) (F : Slice n r),
         j ∈ F.val → i ∉ F.val → F ∈ Rstar → Slice.shift i j hij F ∈ Rstar)    -- left-compressed
    ∧ Rstar.card = R.card
    ∧ (∑ F ∈ R, f F) ≤ (∑ F ∈ Rstar, f F) := by
  classical
  -- the potentials of `compressRound^[t] R` form a non-increasing sequence in `ℕ`, so they
  -- stabilize, and equal potentials force a fixed point


  have ⟨m, hfixed⟩ : ∃ m : ℕ, compressRound (compressRound^[m] R) = compressRound^[m] R := by

    let Φ : ℕ → ℕ := fun t => compressionPotential (compressRound^[t] R)

    have Φ_mono : ∀ t, Φ (t + 1) ≤ Φ t := by
      intro t
      simp only [Φ, Function.iterate_succ_apply']
      exact compressionPotential_compressRound _

    -- a non-increasing sequence in `ℕ` stabilizes within `Φ(0) + 1` steps

    let K := Φ 0 + 1

    have : ∃ m < K, Φ m = Φ (m + 1) := by
      by_contra h
      push Not at h

      have Φ_strict : ∀ m < K, Φ (m + 1) < Φ m := by
        intro m hm
        have mono := Φ_mono m
        have neq := h m hm
        omega

      have Φ_bound : ∀ t ≤ K, Φ t + t ≤ Φ 0 + t := by
        intro t ht
        induction t with
        | zero => simp
        | succ t ih =>
          have ht' : t < K := by omega
          have := Φ_strict t ht'
          have ih' := ih (by omega)
          omega

      have Φ_K_bound : Φ K + K ≤ Φ 0 := by
        have : ∀ t ≤ K, Φ 0 ≥ Φ t + t := by
          intro t ht
          induction t with
          | zero => simp
          | succ t ih =>
            by_cases ht' : t < K
            · have dec := Φ_strict t ht'
              have ih' := ih (by omega)
              omega
            · omega
        exact this K (by rfl)

      simp only [K] at Φ_K_bound
      omega

    obtain ⟨m, _, hΦ_eq⟩ := this

    use m

    -- equal potentials force a fixed point (`compressionPotential_eq_of_compressRound_eq_self`)

    simp only [Φ, Function.iterate_succ_apply'] at hΦ_eq

    have : compressRound (compressRound^[m] R) = compressRound^[m] R := by
      exact compressionPotential_eq_of_compressRound_eq_self (compressRound^[m] R) hΦ_eq.symm

    exact this

  use compressRound^[m] R
  refine ⟨?_, ?_, ?_⟩
  · exact compressRound_fixed_point_is_leftCompressed _ hfixed
  · clear hfixed
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      rw [card_compressRound]
      exact ih
  · clear hfixed
    induction m with
    | zero => simp
    | succ m ih =>
      simp only [Function.iterate_succ_apply']
      calc (∑ F ∈ R, f F)
          ≤ (∑ F ∈ compressRound^[m] R, f F) := ih
        _ ≤ (∑ F ∈ compressRound (compressRound^[m] R), f F) :=
            sum_le_sum_compressRound f hf_antitone _

/--
The number of `k`-subsets of a finite set `X` containing a given `x ∈ X` is `C(|X|-1, k-1)`,
for `k > 0`.  This follows from `card_filter_mem_powersetCard`.
-/
lemma _root_.Slice.UniqueTester.count_subsets_containing {α : Type*} [DecidableEq α]
    (X : Finset α) (x : α) (hx : x ∈ X) (k : ℕ) (hk : 0 < k) :
    ((X.powersetCard k).filter (fun S => x ∈ S)).card = Nat.choose (X.card - 1) (k - 1) := by
  rw [card_filter_mem_powersetCard x hx hk]
  rw [Finset.card_powersetCard, Finset.card_erase_of_mem hx]

/--
**Sum swap for `k`-subsets.**  For `k > 0`,
`∑_{R ∈ powersetCard k X} ∑_{F ∈ R} g(F) = C(|X|-1, k-1) · ∑_{F ∈ X} g(F)`.
-/
lemma _root_.Slice.UniqueTester.sum_swap_powersetCard {α : Type*} [DecidableEq α]
    (X : Finset α) (k : ℕ) (hk : 0 < k) (g : α → ℝ) :
    ∑ R ∈ X.powersetCard k, ∑ F ∈ R, g F =
    (Nat.choose (X.card - 1) (k - 1) : ℝ) * ∑ F ∈ X, g F := by
  -- exchange the order of summation
  have h1 := Finset.sum_comm (s := X) (t := X.powersetCard k) (f := fun F R => if F ∈ R then g F else 0)
  simp only [Finset.sum_ite_mem] at h1
  have h2 : ∑ R ∈ X.powersetCard k, ∑ F ∈ R, g F =
            ∑ R ∈ X.powersetCard k, ∑ F ∈ X ∩ R, g F := by
    refine Finset.sum_congr rfl (fun R hR => ?_)
    congr 1
    ext F
    simp only [Finset.mem_inter]
    have hRsub : R ⊆ X := (Finset.mem_powersetCard.mp hR).1
    constructor
    · intro hF; exact ⟨hRsub hF, hF⟩
    · intro ⟨_, hF⟩; exact hF
  rw [h2, ← h1]; clear h1 h2
  simp_rw [← Finset.sum_filter]
  trans (∑ F ∈ X, (((X.powersetCard k).filter (fun S => F ∈ S)).card : ℝ) * g F)
  · refine Finset.sum_congr rfl (fun F _ => ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
  trans (∑ F ∈ X, (Nat.choose (X.card - 1) (k - 1) : ℝ) * g F)
  · refine Finset.sum_congr rfl (fun F hF => ?_)
    congr 1
    exact_mod_cast count_subsets_containing X F hF k hk
  · rw [← Finset.mul_sum]


end -- noncomputable section

end
end Slice
