import Grassmann.Pseudorandom.RowSpace.Pairwise
import Grassmann.HGraph.CharacterOrthogonality
import Grassmann.Pseudorandom.Fourier.Support

/-!
# Pairwise Fourier orthogonality over distinct row spaces

This file combines the row-space algebra of `RowSpace.Pairwise` with tuple-character
orthogonality, for Section 4 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). It proves:

* Fourier-coefficient formulas for the averaged lift `averageLift` of a character or a finite
  character combination (the character form of Lemma 3.13), including the facts that it stays on
  the source Fourier level and that, for independent tuples with the same span, each transport is
  counted exactly once (the counting step of Lemma 3.18);
* the character-level core of Lemma 4.1: for linearly independent source frequency tuples,
  transports by two full-row-rank maps with distinct row spaces have zero correlation;
* Lemmas 4.2 and 4.3 for finite character combinations with linearly independent Fourier
  support.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u v w

section
open Grassmann.FullRowRankMap

/--
Pointwise character expansion of the averaged lift.  Lifting one tuple character
averages the transported large-coordinate characters over all full-row-rank maps.
-/
theorem _root_.Grassmann.FullRowRankMap.averageLift_hCharacter
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (T : κ → V) (x : HVertex ι V) :
    averageLift (κ := κ) (ι := ι) (V := V) (hCharacter P T) x =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) *
        hCharacterCombination P (fun _A : FullRowRankMap κ ι => (1 : ℝ))
          (fun A : FullRowRankMap κ ι =>
            dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) x := by
  classical
  dsimp [averageLift, hCharacterCombination]
  congr 1
  apply Finset.sum_congr rfl
  intro A _
  rw [hCharacter_tupleLinearMapAction]
  ring

/--
Pointwise finite-support expansion of the averaged lift.  This is the
character-combination form of TR18-006 Lemma 3.13: every source frequency is
transported by every full-row-rank coefficient map.
-/
theorem _root_.Grassmann.FullRowRankMap.averageLift_hCharacterCombination
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (coeff : σ → ℝ) (T : σ → κ → V) (x : HVertex ι V) :
    averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) x =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) *
        hCharacterCombination P (fun p : FullRowRankMap κ ι × σ => coeff p.2)
          (fun p : FullRowRankMap κ ι × σ =>
            dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2)) x := by
  classical
  dsimp [averageLift, hCharacterCombination]
  congr 1
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro A _
  apply Finset.sum_congr rfl
  intro s _
  rw [hCharacter_tupleLinearMapAction]

/--
Exact Fourier coefficient formula for an averaged lifted character combination:
only transported source frequencies contribute to the coefficient at `S`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (S : ι → V) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T)) S =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) *
        ∑ p : FullRowRankMap κ ι × σ,
          coeff p.2 *
            (if dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2) = S
              then 1 else 0) := by
  classical
  let c : ℝ := ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹)
  let coeffLift : FullRowRankMap κ ι × σ → ℝ := fun p => coeff p.2
  let freqLift : FullRowRankMap κ ι × σ → ι → V := fun p =>
    dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2)
  have hpoint :
      averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) =
        fun x : HVertex ι V => c * hCharacterCombination P coeffLift freqLift x := by
    funext x
    dsimp [c, coeffLift, freqLift]
    exact averageLift_hCharacterCombination P coeff T x
  calc
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T)) S
        = fourierCoeff P (fun x : HVertex ι V =>
            c * hCharacterCombination P coeffLift freqLift x) S := by
          rw [hpoint]
    _ = c * fourierCoeff P (hCharacterCombination P coeffLift freqLift) S := by
          unfold fourierCoeff
          calc
            Probability.avg (fun x : HVertex ι V =>
                (c * hCharacterCombination P coeffLift freqLift x) * hCharacter P S x)
                = Probability.avg (fun x : HVertex ι V =>
                    c * (hCharacterCombination P coeffLift freqLift x * hCharacter P S x)) := by
                  apply Probability.avg_eq_of_const
                  intro x
                  ring
            _ = c * Probability.avg (fun x : HVertex ι V =>
                hCharacterCombination P coeffLift freqLift x * hCharacter P S x) := by
                  rw [Probability.avg_mul_left]
    _ = c * ∑ p : FullRowRankMap κ ι × σ,
          coeff p.2 *
            (if dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2) = S
              then 1 else 0) := by
          rw [fourierCoeff_hCharacterCombination P hP coeffLift freqLift S]

/--
Fiber-sum form of the averaged-lift coefficient formula: the coefficient at `S`
is the normalization times the sum of the source coefficients over all
full-row-rank transports landing at `S`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination_eq_inv_card_mul_transportFiberSum
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (S : ι → V) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T)) S =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) *
        ∑ p : {p : FullRowRankMap κ ι × σ //
          dualFrequencyAction (p.fst : (κ → F2) →ₗ[F2] (ι → F2)) (T p.snd) = S},
          coeff p.1.snd := by
  classical
  rw [fourierCoeff_averageLift_hCharacterCombination P hP coeff T S]
  congr 1
  let pred : FullRowRankMap κ ι × σ → Prop := fun p =>
    dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2) = S
  change (∑ p, coeff p.2 * if pred p then 1 else 0) =
    ∑ p : {p : FullRowRankMap κ ι × σ // pred p}, coeff p.1.2
  simp only [mul_ite, mul_one, mul_zero]
  rw [← Finset.sum_filter]
  rw [← Finset.sum_subtype_eq_sum_filter]
  have hfinset : Finset.subtype pred (Finset.univ : Finset (FullRowRankMap κ ι × σ)) =
      (Finset.univ : Finset {p : FullRowRankMap κ ι × σ // pred p}) := by
    ext p
    simp [pred]
  rw [hfinset]

/--
Averaged lifts of finite character combinations have no Fourier coefficient
outside the source level, provided every nonzero source coefficient is supported
on that level.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination_eq_zero_of_rank_ne
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (i : ℕ)
    (hRank : ∀ s, coeff s ≠ 0 → frequencyRank (T s) = i)
    (S : ι → V) (hS : frequencyRank S ≠ i) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V)
          (hCharacterCombination P coeff T)) S = 0 := by
  classical
  rw [fourierCoeff_averageLift_hCharacterCombination P hP coeff T S]
  rw [mul_eq_zero]
  right
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : coeff p.2 = 0
  · rw [hp]
    ring
  · have hrank_transported :
        frequencyRank
          (dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2)) = i := by
      rw [frequencyRank_dualFrequencyAction_fullRowRank p.1 (T p.2), hRank p.2 hp]
    have hne :
        dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2) ≠ S := by
      intro hfreq
      apply hS
      rw [← hfreq]
      exact hrank_transported
    rw [ite_eq_right hne]
    ring

/--
For an independent source frequency tuple, each full-row-rank transported copy
appears with coefficient exactly `1 / #M[κ,κ]` in the averaged lift.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacter_eq_inv_card_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (A : FullRowRankMap κ ι)
    {T : κ → V} (hT : LinearIndependent F2 T) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacter P T))
        (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) := by
  classical
  let coeff : Unit → ℝ := fun _ => 1
  let freq : Unit → κ → V := fun _ => T
  have hchar : hCharacter P T = hCharacterCombination P coeff freq := by
    funext x
    simp [hCharacterCombination, coeff, freq]
  rw [hchar]
  rw [fourierCoeff_averageLift_hCharacterCombination P hP coeff freq
    (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T)]
  have hsum :
      (∑ p : FullRowRankMap κ ι × Unit,
        coeff p.2 *
          (if dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (freq p.2) =
            dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T
          then 1 else 0)) = 1 := by
    dsimp [coeff, freq]
    rw [Fintype.sum_prod_type]
    simp
    apply Finset.card_eq_one.mpr
    refine ⟨A, ?_⟩
    ext B
    simp
    constructor
    · intro hfreq
      apply Subtype.ext
      exact map_eq_of_dualFrequencyAction_eq_of_linearIndependent B A hT hfreq
    · intro hBA
      subst B
      rfl
  rw [hsum]
  ring

/--
Exact coefficient formula for the averaged lift of one character: the coefficient
at `S` is the normalization times the number of full-row-rank maps transporting
the source frequency to `S`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacter_eq_inv_card_mul_transportFiberCard
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (T : κ → V) (S : ι → V) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacter P T)) S =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) *
        (Fintype.card {A : FullRowRankMap κ ι //
          dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T = S} : ℝ) := by
  classical
  let coeff : Unit → ℝ := fun _ => 1
  let freq : Unit → κ → V := fun _ => T
  have hchar : hCharacter P T = hCharacterCombination P coeff freq := by
    funext x
    simp [hCharacterCombination, coeff, freq]
  rw [hchar]
  rw [fourierCoeff_averageLift_hCharacterCombination P hP coeff freq S]
  congr 1
  dsimp [coeff, freq]
  rw [Fintype.sum_prod_type]
  simp
  rw [Fintype.card_subtype]

/--
The averaged lift of one character has no Fourier coefficient at a target
frequency outside the full-row-rank transport image of the source frequency.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacter_eq_zero_of_forall_transport_ne
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (T : κ → V) (S : ι → V)
    (hS : ∀ A : FullRowRankMap κ ι,
      dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T ≠ S) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacter P T)) S = 0 := by
  classical
  rw [fourierCoeff_averageLift_hCharacter_eq_inv_card_mul_transportFiberCard P hP T S]
  have hcard :
      Fintype.card {A : FullRowRankMap κ ι //
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T = S} = 0 := by
    rw [Fintype.card_eq_zero_iff]
    exact ⟨fun A => hS A.1 A.2⟩
  rw [hcard]
  ring

/--
Averaged lifts of finite character combinations stay on the same Fourier level.
This is the eigenfunction consequence used when the paper treats the normalized
`M[i,l]` sum as a level-`i` object.
-/
theorem _root_.Grassmann.FullRowRankMap.HOperator_averageLift_hCharacterCombination_sameLevel
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (i : ℕ) (hRank : ∀ s, frequencyRank (T s) = i) :
    HOperator (averageLift (κ := κ) (ι := ι) (V := V)
        (hCharacterCombination P coeff T)) =
      fun x : HVertex ι V =>
        ((2 : ℝ) ^ i)⁻¹ *
          averageLift (κ := κ) (ι := ι) (V := V)
            (hCharacterCombination P coeff T) x := by
  classical
  let c : ℝ := ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹)
  let coeffLift : FullRowRankMap κ ι × σ → ℝ := fun p => coeff p.2
  let freqLift : FullRowRankMap κ ι × σ → ι → V := fun p =>
    dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2)
  have hpoint :
      averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) =
        fun x : HVertex ι V => c * hCharacterCombination P coeffLift freqLift x := by
    funext x
    dsimp [c, coeffLift, freqLift]
    exact averageLift_hCharacterCombination P coeff T x
  have hRankLift : ∀ p : FullRowRankMap κ ι × σ, frequencyRank (freqLift p) = i := by
    intro p
    dsimp [freqLift]
    rw [frequencyRank_dualFrequencyAction_fullRowRank p.1 (T p.2), hRank p.2]
  funext x
  rw [hpoint]
  rw [HOperator_const_mul]
  have hlevel :=
    congr_fun
      (HOperator_hCharacterCombination_sameLevel P hP coeffLift freqLift i hRankLift) x
  rw [hlevel]
  ring

/--
Averaged lifts of finite character combinations are eigenfunctions when every
nonzero source coefficient is supported on one Fourier level.
-/
theorem _root_.Grassmann.FullRowRankMap.HOperator_averageLift_hCharacterCombination_level_of_coeff_ne_zero
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (i : ℕ)
    (hRank : ∀ s, coeff s ≠ 0 → frequencyRank (T s) = i) :
    HOperator (averageLift (κ := κ) (ι := ι) (V := V)
        (hCharacterCombination P coeff T)) =
      fun x : HVertex ι V =>
        ((2 : ℝ) ^ i)⁻¹ *
          averageLift (κ := κ) (ι := ι) (V := V)
            (hCharacterCombination P coeff T) x := by
  classical
  let c : ℝ := ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹)
  let coeffLift : FullRowRankMap κ ι × σ → ℝ := fun p => coeff p.2
  let freqLift : FullRowRankMap κ ι × σ → ι → V := fun p =>
    dualFrequencyAction (p.1 : (κ → F2) →ₗ[F2] (ι → F2)) (T p.2)
  have hpoint :
      averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) =
        fun x : HVertex ι V => c * hCharacterCombination P coeffLift freqLift x := by
    funext x
    dsimp [c, coeffLift, freqLift]
    exact averageLift_hCharacterCombination P coeff T x
  have hRankLift : ∀ p : FullRowRankMap κ ι × σ,
      coeffLift p ≠ 0 → frequencyRank (freqLift p) = i := by
    intro p hp
    dsimp [coeffLift, freqLift] at hp ⊢
    rw [frequencyRank_dualFrequencyAction_fullRowRank p.1 (T p.2), hRank p.2 hp]
  funext x
  rw [hpoint]
  rw [HOperator_const_mul]
  have hlevel :=
    congr_fun
      (HOperator_hCharacterCombination_level_of_coeff_ne_zero P hP coeffLift freqLift i
        hRankLift) x
  rw [hlevel]
  ring

/--
Character-level pairwise orthogonality for distinct row spaces.

If the source frequency tuple is linearly independent, any equality between the
two transported frequency tuples would force the row spaces to be equal.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_hCharacter_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (A B : FullRowRankMap κ ι)
    {T : κ → V} (hT : LinearIndependent F2 T) (hrow : A.rowSpace ≠ B.rowSpace) :
    Probability.avg (fun x : HVertex ι V =>
      hCharacter P T (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
        hCharacter P T (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      0 := by
  classical
  have hfreq_ne :
      dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T ≠
        dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T := by
    intro hfreq
    exact hrow (rowSpace_eq_of_dualFrequencyAction_eq_of_linearIndependent A B hT hfreq)
  calc
    Probability.avg (fun x : HVertex ι V =>
      hCharacter P T (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
        hCharacter P T (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x))
        = Probability.avg (fun x : HVertex ι V =>
            hCharacter P (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) x *
              hCharacter P (dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T) x) := by
          apply Probability.avg_eq_of_const
          intro x
          rw [hCharacter_tupleLinearMapAction]
          rw [hCharacter_tupleLinearMapAction]
    _ = 0 := by
          rw [avg_hCharacter_mul_eq_if_eq P hP]
          rw [ite_eq_right hfreq_ne]

/--
If two independent source frequency tuples have equal transported frequencies,
then the transporting full-row-rank maps have equal row spaces.
-/
theorem _root_.Grassmann.FullRowRankMap.rowSpace_eq_of_dualFrequencyAction_eq_of_two_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V] (A B : FullRowRankMap κ ι) {S T : κ → V}
    (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hfreq :
      dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) S =
        dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T) :
    A.rowSpace = B.rowSpace := by
  classical
  have hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T) := by
    calc
      Submodule.span F2 (Set.range S)
          = Submodule.span F2
              (Set.range (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) S)) := by
            exact (span_dualFrequencyAction_fullRowRank A S).symm
      _ = Submodule.span F2
              (Set.range (dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T)) := by
            rw [hfreq]
      _ = Submodule.span F2 (Set.range T) := by
            exact span_dualFrequencyAction_fullRowRank B T
  rcases exists_dualFrequencyAction_eq_of_span_eq_of_linearIndependent hS hT hspan with
    ⟨C, hC⟩
  let Cfr : FullRowRankMap κ κ := ⟨C.toLinearMap, C.injective⟩
  have hBC :
      dualFrequencyAction ((B.comp Cfr) : (κ → F2) →ₗ[F2] (ι → F2)) S =
        dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) T := by
    rw [coe_comp]
    rw [← dualFrequencyAction_comp (B : (κ → F2) →ₗ[F2] (ι → F2)) C.toLinearMap S]
    rw [hC]
  have hAcomp : A.rowSpace = (B.comp Cfr).rowSpace :=
    rowSpace_eq_of_dualFrequencyAction_eq_of_linearIndependent A (B.comp Cfr) hS
      (by rw [hBC]; exact hfreq)
  calc
    A.rowSpace = (B.comp Cfr).rowSpace := hAcomp
    _ = B.rowSpace := rowSpace_comp_square B Cfr

/--
If two independent source frequency tuples have the same span, then every
full-row-rank transport of one tuple has a unique full-row-rank transport of the
other tuple landing at the same target frequency.

This is the ordered-frequency version of the "counted exactly once" step in
TR18-006 Lemma 3.18.
-/
theorem _root_.Grassmann.FullRowRankMap.existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [AddCommGroup V] [Module F2 V] (A : FullRowRankMap κ ι) {S T : κ → V}
    (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    ∃! B : FullRowRankMap κ ι,
      dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) S =
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T := by
  classical
  rcases exists_dualFrequencyAction_eq_of_span_eq_of_linearIndependent hS hT hspan with
    ⟨C, hC⟩
  let Cfr : FullRowRankMap κ κ := ⟨C.toLinearMap, C.injective⟩
  have hAC :
      dualFrequencyAction ((A.comp Cfr) : (κ → F2) →ₗ[F2] (ι → F2)) S =
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T := by
    rw [coe_comp]
    rw [← dualFrequencyAction_comp (A : (κ → F2) →ₗ[F2] (ι → F2)) C.toLinearMap S]
    rw [hC]
  refine ⟨A.comp Cfr, hAC, ?_⟩
  intro B hB
  apply Subtype.ext
  exact map_eq_of_dualFrequencyAction_eq_of_linearIndependent B (A.comp Cfr) hS
    (by rw [hB, hAC])

/--
Cardinality form of
`existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent`.
-/
theorem _root_.Grassmann.FullRowRankMap.card_fullRowRankMap_dualFrequencyAction_fiber_eq_one_of_span_eq_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [DecidableEq V] [AddCommGroup V] [Module F2 V] (A : FullRowRankMap κ ι)
    {S T : κ → V} (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    Fintype.card {B : FullRowRankMap κ ι //
      dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) S =
        dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T} = 1 := by
  rcases existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
    A hS hT hspan with ⟨B, hB, huniq⟩
  apply Fintype.card_eq_one_of_forall_eq
    (i := ⟨B, hB⟩)
  intro C
  apply Subtype.ext
  exact huniq C.1 C.2

/--
If two independent source frequency tuples span the same subspace, then the
averaged lift of one tuple has coefficient `1 / #M[κ,κ]` at any full-row-rank
transport of the other tuple.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacter_eq_inv_card_of_span_eq_of_linearIndependent
    {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (A : FullRowRankMap κ ι)
    {S T : κ → V} (hS : LinearIndependent F2 S) (hT : LinearIndependent F2 T)
    (hspan : Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacter P S))
        (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T) =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) := by
  rw [fourierCoeff_averageLift_hCharacter_eq_inv_card_mul_transportFiberCard P hP S
    (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T)]
  rw [card_fullRowRankMap_dualFrequencyAction_fiber_eq_one_of_span_eq_of_linearIndependent
    A hS hT hspan]
  ring

/--
Finite-combination coefficient form of the same-span counting lemma.
If every nonzero source coefficient is supported on the span of the target
independent frequency tuple, each source ordered basis contributes exactly once.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination_eq_inv_card_mul_sum_of_supportedOnSpan
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ)
    (T : σ → κ → V) (A : FullRowRankMap κ ι) {T₀ : κ → V}
    (hT : ∀ s, LinearIndependent F2 (T s)) (hT₀ : LinearIndependent F2 T₀)
    (hsupport : ∀ s,
      Submodule.span F2 (Set.range (T s)) ≠ Submodule.span F2 (Set.range T₀) →
        coeff s = 0) :
    fourierCoeff P
        (averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T))
        (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T₀) =
      ((Fintype.card (FullRowRankMap κ κ) : ℝ)⁻¹) * ∑ s, coeff s := by
  classical
  rw [fourierCoeff_averageLift_hCharacterCombination P hP coeff T
    (dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T₀)]
  congr 1
  rw [Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro s _
  let target : ι → V :=
    dualFrequencyAction (A : (κ → F2) →ₗ[F2] (ι → F2)) T₀
  let pred : FullRowRankMap κ ι → Prop := fun B =>
    dualFrequencyAction (B : (κ → F2) →ₗ[F2] (ι → F2)) (T s) = target
  change (∑ B : FullRowRankMap κ ι, coeff s * (if pred B then 1 else 0)) = coeff s
  by_cases hspan : Submodule.span F2 (Set.range (T s)) =
      Submodule.span F2 (Set.range T₀)
  · have hfiber :
        Fintype.card {B : FullRowRankMap κ ι // pred B} = 1 := by
      exact card_fullRowRankMap_dualFrequencyAction_fiber_eq_one_of_span_eq_of_linearIndependent
        A (hT s) hT₀ hspan
    have hsum_indicator :
        (∑ B : FullRowRankMap κ ι, (if pred B then (1 : ℝ) else 0)) = 1 := by
      have hcard_real : (Fintype.card {B : FullRowRankMap κ ι // pred B} : ℝ) = 1 := by
        exact_mod_cast hfiber
      calc
        (∑ B : FullRowRankMap κ ι, (if pred B then (1 : ℝ) else 0))
            = (Fintype.card {B : FullRowRankMap κ ι // pred B} : ℝ) := by
              rw [Fintype.card_subtype]
              simp [pred]
        _ = 1 := hcard_real
    calc
      (∑ B : FullRowRankMap κ ι, coeff s * (if pred B then 1 else 0))
          = coeff s * ∑ B : FullRowRankMap κ ι, (if pred B then (1 : ℝ) else 0) := by
            rw [Finset.mul_sum]
      _ = coeff s := by
            rw [hsum_indicator]
            ring
  · rw [hsupport s hspan]
    simp

/--
Finite-combination pairwise orthogonality for distinct row spaces, assuming every
retained source frequency tuple is linearly independent.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
    {σ τ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype τ] [Fintype κ] [DecidableEq κ]
    [Fintype ι] [DecidableEq ι] [Fintype V] [DecidableEq V]
    [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (A B : FullRowRankMap κ ι)
    (coeffS : σ → ℝ) (coeffT : τ → ℝ) (S : σ → κ → V) (T : τ → κ → V)
    (hS : ∀ s, LinearIndependent F2 (S s)) (hT : ∀ t, LinearIndependent F2 (T t))
    (hrow : A.rowSpace ≠ B.rowSpace) :
    Probability.avg (fun x : HVertex ι V =>
      hCharacterCombination P coeffS S
          (tupleLinearMapAction (A : (κ → F2) →ₗ[F2] (ι → F2)) x) *
        hCharacterCombination P coeffT T
          (tupleLinearMapAction (B : (κ → F2) →ₗ[F2] (ι → F2)) x)) =
      0 := by
  exact avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_ne
    P hP (A : (κ → F2) →ₗ[F2] (ι → F2)) (B : (κ → F2) →ₗ[F2] (ι → F2))
    coeffS coeffT S T
    (fun s t hfreq =>
      hrow (rowSpace_eq_of_dualFrequencyAction_eq_of_two_linearIndependent A B
        (hS s) (hT t) hfreq))

/--
Lemma 4.2, pair-sum form, for finite character combinations with linearly independent Fourier
support: if the combination `f` is basis-invariant, then
`E[(averageLift f)²] = (#M[κ,ι] / #M[κ,κ]) · E[f²]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_hCharacterCombination_mul_self_eq
    {σ : Type*} {κ : Type w} {ι : Type u} {V : Type v}
    [Fintype σ] [Fintype κ] [DecidableEq κ] [Fintype ι] [DecidableEq ι]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ) (T : σ → κ → V)
    (hf : BasisInvariant (hCharacterCombination P coeff T))
    (hT : ∀ s, LinearIndependent F2 (T s)) :
    Probability.avg (fun x : HVertex ι V =>
      averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) x *
        averageLift (κ := κ) (ι := ι) (V := V) (hCharacterCombination P coeff T) x) =
      ((Fintype.card (FullRowRankMap κ ι) : ℝ) /
          (Fintype.card (FullRowRankMap κ κ) : ℝ)) *
        Probability.avg (fun y : HVertex κ V =>
          hCharacterCombination P coeff T y * hCharacterCombination P coeff T y) := by
  exact avg_averageLift_mul_self_eq (κ := κ) (ι := ι) (V := V) hf
    (fun A B hrow =>
      avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
        P hP A B coeff coeff T T hT hT hrow)

/--
Lemma 4.2, `β`-ratio form, for finite character combinations with linearly independent Fourier
support: `E[(averageLift f)²] = (β(i,l) / β(i,i)) · E[f²]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_averageLift_hCharacterCombination_mul_self_eq_beta_ratio
    {σ : Type*} {i l : ℕ} {V : Type v}
    [Fintype σ] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P) (coeff : σ → ℝ) (T : σ → Fin i → V)
    (hf : BasisInvariant (hCharacterCombination P coeff T))
    (hT : ∀ s, LinearIndependent F2 (T s)) :
    Probability.avg (fun x : HVertex (Fin l) V =>
      averageLift (κ := Fin i) (ι := Fin l) (V := V) (hCharacterCombination P coeff T) x *
        averageLift (κ := Fin i) (ι := Fin l) (V := V)
          (hCharacterCombination P coeff T) x) =
      ((beta i l : ℝ) / (beta i i : ℝ)) *
        Probability.avg (fun y : HVertex (Fin i) V =>
          hCharacterCombination P coeff T y * hCharacterCombination P coeff T y) := by
  exact avg_averageLift_mul_self_eq_beta_ratio
    (V := V) hf
    (fun A B hrow =>
      avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
        P hP A B coeff coeff T T hT hT hrow)

/--
Lemma 4.2 in the paper's displayed direction, for finite character combinations with linearly
independent Fourier support and `i ≤ l`: `E[f²] = (β(i,i) / β(i,l)) · E[(averageLift f)²]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_hCharacterCombination_mul_self_eq_beta_self_div_beta_mul_avg_averageLift
    {σ : Type*} {i l : ℕ} {V : Type v}
    [Fintype σ] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hil : i ≤ l) (P : Pairing V) (hP : PairingOrthogonal P)
    (coeff : σ → ℝ) (T : σ → Fin i → V)
    (hf : BasisInvariant (hCharacterCombination P coeff T))
    (hT : ∀ s, LinearIndependent F2 (T s)) :
    Probability.avg (fun y : HVertex (Fin i) V =>
      hCharacterCombination P coeff T y * hCharacterCombination P coeff T y) =
      ((beta i i : ℝ) / (beta i l : ℝ)) *
        Probability.avg (fun x : HVertex (Fin l) V =>
          averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (hCharacterCombination P coeff T) x *
            averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (hCharacterCombination P coeff T) x) := by
  exact avg_mul_self_eq_beta_self_div_beta_mul_avg_averageLift
    (V := V) hil hf
    (fun A B hrow =>
      avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
        P hP A B coeff coeff T T hT hT hrow)

/--
Lemma 4.3 for finite character combinations with linearly independent Fourier support and
`i < l`: `E[f²] ≤ (2^(i·i) / 2^(i·l)) · E[(averageLift f)²]`.
-/
theorem _root_.Grassmann.FullRowRankMap.avg_hCharacterCombination_mul_self_le_pow_ratio_mul_avg_averageLift
    {σ : Type*} {i l : ℕ} {V : Type v}
    [Fintype σ] [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (hil : i < l) (P : Pairing V) (hP : PairingOrthogonal P)
    (coeff : σ → ℝ) (T : σ → Fin i → V)
    (hf : BasisInvariant (hCharacterCombination P coeff T))
    (hT : ∀ s, LinearIndependent F2 (T s)) :
    Probability.avg (fun y : HVertex (Fin i) V =>
      hCharacterCombination P coeff T y * hCharacterCombination P coeff T y) ≤
      ((2 : ℝ) ^ (i * i) / (2 : ℝ) ^ (i * l)) *
        Probability.avg (fun x : HVertex (Fin l) V =>
          averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (hCharacterCombination P coeff T) x *
            averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (hCharacterCombination P coeff T) x) := by
  exact avg_mul_self_le_pow_ratio_mul_avg_averageLift
    (V := V) hil hf
    (fun A B hrow =>
      avg_hCharacterCombination_tupleLinearMapAction_mul_eq_zero_of_rowSpace_ne
        P hP A B coeff coeff T T hT hT hrow)

end

end Grassmann.Pseudorandom
