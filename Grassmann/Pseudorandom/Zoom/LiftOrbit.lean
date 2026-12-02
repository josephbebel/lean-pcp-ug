import Grassmann.Pseudorandom.Zoom.LiftLevel
import Grassmann.Pseudorandom.Fourier.FrequencyRepresentation
import Grassmann.Pseudorandom.Fourier.Inversion

/-!
# Orbit coefficients for averaged lifts

The ordered-basis orbit count in Lemma 3.18 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). For an independent source
frequency tuple `T₀`, averaging a character combination over every square full-row-rank change
of source coordinates and then lifting to the ambient tuple space gives, at every full-row-rank
transport of `T₀`, exactly the original orbit coefficient.

The file then derives coefficient formulas for the averaged lift (`averageLift`) of a
basis-invariant function and of its rank-`i` Fourier level, and expresses the averaged lift of
the rank-`i` level as a character expansion over rank-`i` target frequencies.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe v

section
open Grassmann.FullRowRankMap

/--
A chosen ordered rank-`i` frequency basis for the span of a target rank-`i` frequency tuple `S`
(a tuple whose image under a full-row-rank map is `S`). It is the representative used in
`averageLift_fourierLevel_eq_rankFrequencyBasisExpansion`.
-/
def _root_.Grassmann.FullRowRankMap.rankFrequencyBasis
    {i l : ℕ} {V : Type v} [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (S : {S : Fin l → V // frequencyRank S = i}) : Fin i → V :=
  Classical.choose (exists_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq S.2)

/--
The ordered rank-`i` tuples with the same span as an independent tuple `T₀ : Fin i → V` number
`beta i i`, the number of square full-row-rank maps. This is the cardinality form of the
ordered-basis reindexing in Lemma 3.18 of TR18-006.
-/
theorem _root_.Grassmann.FullRowRankMap.card_rankFrequencyTuplesWithSpan_eq_beta_self
    {i : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {T₀ : Fin i → V} (hT₀ : frequencyRank T₀ = i) :
    Fintype.card
        {T : {T : Fin i → V // frequencyRank T = i} //
          Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀)} =
      beta i i := by
  classical
  have hT₀li : LinearIndependent F2 T₀ := by
    apply linearIndependent_of_frequencyRank_eq_card
    rw [hT₀]
    simp
  let target :=
    {T : {T : Fin i → V // frequencyRank T = i} //
      Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀)}
  let e : FullRowRankMap (Fin i) (Fin i) ≃ target :=
    { toFun := fun C =>
        ⟨⟨dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀, by
            rw [frequencyRank_dualFrequencyAction_fullRowRank C T₀, hT₀]⟩,
          by
            exact span_dualFrequencyAction_fullRowRank C T₀⟩
      invFun := fun T =>
        Classical.choose
          (existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
            (FullRowRankMap.id (Fin i)) hT₀li
            (by
              apply linearIndependent_of_frequencyRank_eq_card
              rw [T.1.2]
              simp)
            T.2.symm)
      left_inv := by
        intro C
        let U : target :=
          ⟨⟨dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀, by
              rw [frequencyRank_dualFrequencyAction_fullRowRank C T₀, hT₀]⟩,
            by
              exact span_dualFrequencyAction_fullRowRank C T₀⟩
        let hex :=
          existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
            (FullRowRankMap.id (Fin i)) hT₀li
            (by
              apply linearIndependent_of_frequencyRank_eq_card
              rw [U.1.2]
              simp)
            U.2.symm
        have huniq := (Classical.choose_spec hex).2
        have hC :
            dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀ =
              dualFrequencyAction
                ((FullRowRankMap.id (Fin i)) : (Fin i → F2) →ₗ[F2] (Fin i → F2))
                U.1.1 := by
          dsimp [U]
          change dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀ =
            dualFrequencyAction (LinearMap.id : (Fin i → F2) →ₗ[F2] (Fin i → F2))
              (dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀)
          rw [dualFrequencyAction_id]
        exact (huniq C hC).symm
      right_inv := by
        intro T
        let hex :=
          existsUnique_fullRowRankMap_dualFrequencyAction_eq_of_span_eq_of_linearIndependent
            (FullRowRankMap.id (Fin i)) hT₀li
            (by
              apply linearIndependent_of_frequencyRank_eq_card
              rw [T.1.2]
              simp)
            T.2.symm
        have hchosen := (Classical.choose_spec hex).1
        apply Subtype.ext
        apply Subtype.ext
        simpa [FullRowRankMap.id, dualFrequencyAction_id] using hchosen }
  rw [beta]
  exact Fintype.card_congr e.symm

/--
Lemma 3.18 of TR18-006, ordered-basis orbit count with invariant coefficients.

Let `coeff` be a coefficient function on square full-row-rank maps `C` that is constant
(`coeff C = coeff id` for all `C`), and consider the character combination with coefficient
`coeff C` at the frequency `C · T₀`, where `T₀` has rank `i`. Its averaged lift has Fourier
coefficient `coeff id` at every full-row-rank transport `A · T₀` of `T₀`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination_squareOrbit_eq_of_coeff_eq
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    (coeff : FullRowRankMap (Fin i) (Fin i) → ℝ)
    (hcoeff : ∀ C, coeff C = coeff (FullRowRankMap.id (Fin i)))
    (A : FullRowRankMap (Fin i) (Fin l)) {T₀ : Fin i → V}
    (hT₀ : frequencyRank T₀ = i) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V)
          (hCharacterCombination P
            coeff
            (fun C : FullRowRankMap (Fin i) (Fin i) =>
              dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀)))
        (dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀) =
      coeff (FullRowRankMap.id (Fin i)) := by
  classical
  let freq : FullRowRankMap (Fin i) (Fin i) → Fin i → V := fun C =>
    dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀
  have hT : ∀ C, LinearIndependent F2 (freq C) := by
    intro C
    apply linearIndependent_of_frequencyRank_eq_card
    rw [frequencyRank_dualFrequencyAction_fullRowRank C T₀, hT₀]
    simp
  have hT₀li : LinearIndependent F2 T₀ := by
    apply linearIndependent_of_frequencyRank_eq_card
    rw [hT₀]
    simp
  have hsupport : ∀ C,
      Submodule.span F2 (Set.range (freq C)) ≠ Submodule.span F2 (Set.range T₀) →
        coeff C = 0 := by
    intro C hne
    exact False.elim (hne (span_dualFrequencyAction_fullRowRank C T₀))
  rw [fourierCoeff_averageLift_hCharacterCombination_eq_inv_card_mul_sum_of_supportedOnSpan
    P hP coeff freq A hT hT₀li hsupport]
  conv_rhs => rw [← hcoeff (FullRowRankMap.id (Fin i))]
  rw [show (∑ C : FullRowRankMap (Fin i) (Fin i), coeff C) =
      ∑ _C : FullRowRankMap (Fin i) (Fin i), coeff (FullRowRankMap.id (Fin i)) by
    apply Finset.sum_congr rfl
    intro C _
    rw [hcoeff C]]
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  have hcard : (Fintype.card (FullRowRankMap (Fin i) (Fin i)) : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero i
  field_simp [hcard]

/--
Lemma 3.18 of TR18-006 with a constant orbit coefficient `c`: the averaged lift of the character
combination with coefficient `c` at every square transport `C · T₀` has Fourier coefficient `c`
at every full-row-rank transport `A · T₀`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination_squareOrbit_eq
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    (A : FullRowRankMap (Fin i) (Fin l)) {T₀ : Fin i → V}
    (hT₀ : frequencyRank T₀ = i) (c : ℝ) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V)
          (hCharacterCombination P
            (fun _C : FullRowRankMap (Fin i) (Fin i) => c)
            (fun C : FullRowRankMap (Fin i) (Fin i) =>
              dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀)))
        (dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀) = c := by
  simpa using
    fourierCoeff_averageLift_hCharacterCombination_squareOrbit_eq_of_coeff_eq
      P hP (fun _C : FullRowRankMap (Fin i) (Fin i) => c) (by simp) A hT₀

/--
The orbit count with the coefficients `fourierCoeff P G (C · T₀)` of a basis-invariant source
function `G`: the averaged lift has coefficient `fourierCoeff P G T₀` at every full-row-rank
transport `A · T₀`. Basis invariance (Lemma 3.16 of TR18-006) makes these coefficients constant
on the orbit.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_hCharacterCombination_squareOrbit_fourierCoeff_eq
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G)
    (A : FullRowRankMap (Fin i) (Fin l)) {T₀ : Fin i → V}
    (hT₀ : frequencyRank T₀ = i) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V)
          (hCharacterCombination P
            (fun C : FullRowRankMap (Fin i) (Fin i) =>
              fourierCoeff P G
                (dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀))
            (fun C : FullRowRankMap (Fin i) (Fin i) =>
              dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀)))
        (dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀) =
      fourierCoeff P G T₀ := by
  let coeff : FullRowRankMap (Fin i) (Fin i) → ℝ := fun C =>
    fourierCoeff P G
      (dualFrequencyAction (C : (Fin i → F2) →ₗ[F2] (Fin i → F2)) T₀)
  have hcoeff : ∀ C, coeff C = coeff (FullRowRankMap.id (Fin i)) := by
    intro C
    dsimp [coeff]
    rw [← dualFrequencyAction_toLinearEquiv C T₀]
    rw [fourierCoeff_dualFrequencyAction P hG C.toLinearEquiv T₀]
    rw [← dualFrequencyAction_toLinearEquiv (FullRowRankMap.id (Fin i)) T₀]
    rw [fourierCoeff_dualFrequencyAction P hG (FullRowRankMap.id (Fin i)).toLinearEquiv T₀]
  have hid :
      coeff (FullRowRankMap.id (Fin i)) = fourierCoeff P G T₀ := by
    dsimp [coeff]
    rw [← dualFrequencyAction_toLinearEquiv (FullRowRankMap.id (Fin i)) T₀]
    rw [fourierCoeff_dualFrequencyAction P hG (FullRowRankMap.id (Fin i)).toLinearEquiv T₀]
  rw [fourierCoeff_averageLift_hCharacterCombination_squareOrbit_eq_of_coeff_eq
    P hP coeff hcoeff A hT₀]
  exact hid

/--
Coefficient form of the counting step of Lemma 3.18 of TR18-006 for Fourier levels: for a
basis-invariant `G` and an independent rank-`i` tuple `T₀`, the averaged lift of the rank-`i`
Fourier level of `G` has the coefficient `fourierCoeff P G T₀` at every full-row-rank transport
`A · T₀`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_rank
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G)
    (A : FullRowRankMap (Fin i) (Fin l)) {T₀ : Fin i → V}
    (hT₀ : frequencyRank T₀ = i) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i))
        (dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀) =
      fourierCoeff P G T₀ := by
  classical
  rw [fourierCoeff_averageLift_fourierLevel_eq_inv_card_mul_sameSpanSum P hP G A hT₀]
  let pred : {T : Fin i → V // frequencyRank T = i} → Prop := fun T =>
    Submodule.span F2 (Set.range T.1) = Submodule.span F2 (Set.range T₀)
  have hsum :
      (∑ T : {T : Fin i → V // frequencyRank T = i},
          fourierCoeff P G T.1 * (if pred T then 1 else 0)) =
        (Fintype.card {T : {T : Fin i → V // frequencyRank T = i} // pred T} : ℝ) *
          fourierCoeff P G T₀ := by
    calc
      (∑ T : {T : Fin i → V // frequencyRank T = i},
          fourierCoeff P G T.1 * (if pred T then 1 else 0))
          = ∑ T : {T : Fin i → V // frequencyRank T = i},
              if pred T then fourierCoeff P G T₀ else 0 := by
            apply Finset.sum_congr rfl
            intro T _
            by_cases hspan : pred T
            · have hcoeff : fourierCoeff P G T.1 = fourierCoeff P G T₀ :=
                fourierCoeff_eq_of_span_eq P hG hspan
              simp [hspan, hcoeff]
            · simp [hspan]
      _ = ∑ T : {T : {T : Fin i → V // frequencyRank T = i} // pred T},
            fourierCoeff P G T₀ := by
            rw [← Finset.sum_filter]
            rw [← Finset.sum_subtype_eq_sum_filter]
            have hfinset :
                Finset.subtype pred
                    (Finset.univ : Finset {T : Fin i → V // frequencyRank T = i}) =
                  (Finset.univ : Finset
                    {T : {T : Fin i → V // frequencyRank T = i} // pred T}) := by
              ext T
              simp [pred]
            rw [hfinset]
      _ = (Fintype.card {T : {T : Fin i → V // frequencyRank T = i} // pred T} : ℝ) *
            fourierCoeff P G T₀ := by
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ]
  rw [hsum]
  have hcard :
      Fintype.card {T : {T : Fin i → V // frequencyRank T = i} // pred T} =
        beta i i := by
    exact card_rankFrequencyTuplesWithSpan_eq_beta_self hT₀
  rw [hcard]
  have hbeta : (beta i i : ℝ) ≠ 0 := by
    exact_mod_cast beta_self_ne_zero i
  change ((beta i i : ℝ)⁻¹) * ((beta i i : ℝ) * fourierCoeff P G T₀) =
    fourierCoeff P G T₀
  field_simp [hbeta]

/--
Full-rank coefficient recovery for averaged lifts of basis-invariant source functions, the
coefficient form behind Lemma 3.18 of TR18-006: for a basis-invariant `G` and an independent
rank-`i` tuple `T₀`, the averaged lift of `G` has coefficient `fourierCoeff P G T₀` at every
full-row-rank transport `A · T₀`.

The proof decomposes `G` into its Fourier rank levels, shows that every level of rank other than
`i` contributes zero at the rank-`i` target frequency, and applies the orbit count to the rank-`i`
level.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_eq_fourierCoeff_of_rank
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G)
    (A : FullRowRankMap (Fin i) (Fin l)) {T₀ : Fin i → V}
    (hT₀ : frequencyRank T₀ = i) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) G)
        (dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀) =
      fourierCoeff P G T₀ := by
  classical
  let S : Fin l → V :=
    dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2)) T₀
  let top : Fin (Fintype.card (Fin i) + 1) := ⟨i, by simp⟩
  have hSrank : frequencyRank S = i := by
    dsimp [S]
    rw [frequencyRank_dualFrequencyAction_fullRowRank A T₀, hT₀]
  calc
    fourierCoeff P (averageLift (κ := Fin i) (ι := Fin l) (V := V) G) S
        = fourierCoeff P
            (averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (fun y : HVertex (Fin i) V =>
                ∑ j : Fin (Fintype.card (Fin i) + 1), fourierLevel P G j.1 y)) S := by
          exact congrArg
            (fun H : HVertex (Fin i) V → ℝ =>
              fourierCoeff P (averageLift (κ := Fin i) (ι := Fin l) (V := V) H) S)
            (sum_fourierLevel_eq P hP G).symm
    _ = fourierCoeff P
            (fun x : HVertex (Fin l) V =>
              ∑ j : Fin (Fintype.card (Fin i) + 1),
                averageLift (κ := Fin i) (ι := Fin l) (V := V)
                  (fourierLevel P G j.1) x) S := by
          congr 1
          funext x
          exact averageLift_sum
            (κ := Fin i) (ι := Fin l) (V := V)
            (fun j : Fin (Fintype.card (Fin i) + 1) => fourierLevel P G j.1) x
    _ = ∑ j : Fin (Fintype.card (Fin i) + 1),
          fourierCoeff P
            (averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (fourierLevel P G j.1)) S := by
          rw [fourierCoeff_sum]
    _ = fourierCoeff P
            (averageLift (κ := Fin i) (ι := Fin l) (V := V)
              (fourierLevel P G i)) S := by
          rw [Finset.sum_eq_single top]
          · intro j _ hj
            have hS_ne : frequencyRank S ≠ j.1 := by
              intro hSj
              apply hj
              ext
              change j.1 = i
              exact hSj.symm.trans hSrank
            exact fourierCoeff_averageLift_fourierLevel_eq_zero_of_targetRank_ne
              (κ := Fin i) (ι := Fin l) (V := V) P hP G j.1 S hS_ne
          · intro htop
            exact False.elim (htop (Finset.mem_univ top))
    _ = fourierCoeff P G T₀ := by
          dsimp [S]
          exact fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_rank
            P hP hG A hT₀

/--
The averaged lift of the rank-`i` Fourier level has zero Fourier coefficient at every target
frequency of rank different from `i`, since the averaged lift is fixed by the rank-`i`
projection.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_zero_of_rank_ne
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    (G : HVertex (Fin i) V → ℝ) (S : Fin l → V) (hS : frequencyRank S ≠ i) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)) S =
      0 := by
  have hlevel :=
    fourierLevel_averageLift_fourierLevel
      (κ := Fin i) (ι := Fin l) (V := V) P hP G i
  rw [← hlevel]
  exact fourierCoeff_fourierLevel_eq_zero_of_rank_ne P hP
    (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)) i S hS

/--
For every target tuple `S` of frequency rank `i` there is an ordered rank-`i` basis `T₀` of the
span of `S` such that the averaged lift of the rank-`i` Fourier level of a basis-invariant `G`
has coefficient `fourierCoeff P G T₀` at `S`.
-/
theorem _root_.Grassmann.FullRowRankMap.exists_fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_frequencyRank_eq
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G)
    {S : Fin l → V} (hS : frequencyRank S = i) :
    ∃ T₀ : Fin i → V,
      frequencyRank T₀ = i ∧
        Submodule.span F2 (Set.range T₀) = Submodule.span F2 (Set.range S) ∧
          fourierCoeff P
              (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)) S =
            fourierCoeff P G T₀ := by
  rcases exists_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq hS with
    ⟨T₀, A, hT₀, hspan, hAS⟩
  refine ⟨T₀, hT₀, hspan, ?_⟩
  rw [← hAS]
  exact fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_rank P hP hG A hT₀

/--
Same-span form of the rank-`i` coefficient formula: if `T₀` is any rank-`i` tuple with the same
span as a target rank-`i` tuple `S`, the averaged lift of the rank-`i` Fourier level of a
basis-invariant `G` has coefficient `fourierCoeff P G T₀` at `S`.
-/
theorem _root_.Grassmann.FullRowRankMap.fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_frequencyRank_eq_span
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G)
    {S : Fin l → V} (hS : frequencyRank S = i) {T₀ : Fin i → V}
    (hspan : Submodule.span F2 (Set.range T₀) = Submodule.span F2 (Set.range S)) :
    fourierCoeff P
        (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)) S =
      fourierCoeff P G T₀ := by
  rcases exists_fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_frequencyRank_eq
      P hP hG hS with
    ⟨T₁, _, hspan₁, hcoeff⟩
  have hspan₁₀ :
      Submodule.span F2 (Set.range T₁) = Submodule.span F2 (Set.range T₀) := by
    rw [hspan₁, ← hspan]
  have hcoeff_basis : fourierCoeff P G T₁ = fourierCoeff P G T₀ :=
    fourierCoeff_eq_of_span_eq P hG hspan₁₀
  rw [hcoeff, hcoeff_basis]

/--
Function-level expansion of the averaged lift of a Fourier level: for basis-invariant `G`, the
averaged lift of the rank-`i` level of `G` is the character combination over rank-`i` target
frequencies `S`, with coefficient `fourierCoeff P G (rankFrequencyBasis S)` at `S`. It inverts the
coefficient formulas above.
-/
theorem _root_.Grassmann.FullRowRankMap.averageLift_fourierLevel_eq_rankFrequencyBasisExpansion
    {i l : ℕ} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (P : Pairing V) (hP : PairingOrthogonal P)
    {G : HVertex (Fin i) V → ℝ} (hG : BasisInvariant G) :
    averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i) =
      hCharacterCombination P
        (fun S : {S : Fin l → V // frequencyRank S = i} =>
          fourierCoeff P G (rankFrequencyBasis S))
        (fun S : {S : Fin l → V // frequencyRank S = i} => S.1) := by
  classical
  apply eq_of_fourierCoeff_eq P hP
  intro S
  let coeff : {S : Fin l → V // frequencyRank S = i} → ℝ := fun S =>
    fourierCoeff P G (rankFrequencyBasis S)
  by_cases hS : frequencyRank S = i
  · let idx : {S : Fin l → V // frequencyRank S = i} := ⟨S, hS⟩
    have hbasis :
        ∃ A : FullRowRankMap (Fin i) (Fin l),
          frequencyRank (rankFrequencyBasis idx) = i ∧
            Submodule.span F2 (Set.range (rankFrequencyBasis idx)) =
              Submodule.span F2 (Set.range S) ∧
              dualFrequencyAction (A : (Fin i → F2) →ₗ[F2] (Fin l → F2))
                (rankFrequencyBasis idx) = S := by
      dsimp [rankFrequencyBasis, idx]
      exact Classical.choose_spec
        (exists_fullRowRankMap_dualFrequencyAction_eq_of_frequencyRank_eq hS)
    rcases hbasis with ⟨_, _, hbasis_span, _⟩
    have hleft :
        fourierCoeff P
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)) S =
          fourierCoeff P G (rankFrequencyBasis idx) :=
      fourierCoeff_averageLift_fourierLevel_eq_fourierCoeff_of_frequencyRank_eq_span
        P hP hG hS hbasis_span
    have hright :
        fourierCoeff P
            (hCharacterCombination P coeff
              (fun S : {S : Fin l → V // frequencyRank S = i} => S.1)) S =
          fourierCoeff P G (rankFrequencyBasis idx) := by
      have hinj :
          Function.Injective (fun S : {S : Fin l → V // frequencyRank S = i} => S.1) :=
        fun S T hST => Subtype.ext hST
      have hcoeff :=
        fourierCoeff_hCharacterCombination_of_injective P hP coeff
          (fun S : {S : Fin l → V // frequencyRank S = i} => S.1) hinj idx
      simpa [coeff, idx] using hcoeff
    rw [hleft, hright]
  · have hleft :
        fourierCoeff P
            (averageLift (κ := Fin i) (ι := Fin l) (V := V) (fourierLevel P G i)) S =
          0 :=
      fourierCoeff_averageLift_fourierLevel_eq_zero_of_rank_ne P hP G S hS
    have hright :
        fourierCoeff P
            (hCharacterCombination P coeff
              (fun S : {S : Fin l → V // frequencyRank S = i} => S.1)) S =
          0 := by
      apply fourierCoeff_hCharacterCombination_eq_zero_of_ne P hP coeff
      intro T hTS
      apply hS
      rw [← hTS]
      exact T.2
    rw [hleft, hright]

end

end Grassmann.Pseudorandom
