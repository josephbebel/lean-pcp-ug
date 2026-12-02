import Grassmann.Pseudorandom.Fourier.FrequencyRepresentation
import Grassmann.Pseudorandom.Zoom.Lemma313
import Grassmann.Pseudorandom.Zoom.Lemma314
import Grassmann.Pseudorandom.Zoom.LevelFourierSupport
import Grassmann.Pseudorandom.Zoom.Lemma318
import Grassmann.Pseudorandom.Zoom.Lemma319
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# Section 3 of Khot–Minzer–Safra: Fourier analysis of zoom levels

Numbered statements for Section 3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph
have near-perfect expansion* (ECCC TR18-006, cited below as TR18-006): Fourier coefficients of
basis-invariant functions (Lemmas 3.1, 3.16–3.18), the zoom-out restriction identity (Lemma 3.4),
the recursive zoom levels and their averages (Lemmas 3.6 and 3.8–3.15), and the Fourier square-mass
estimates with a fixed prefix (Lemmas 3.19 and 3.20). Each statement here restates a theorem
proved in the imported modules under the paper's numbering.
-/

noncomputable section

namespace Grassmann.Pseudorandom

open Boolean

universe u

/--
TR18-006 Lemma 3.1: for a basis-invariant function, the Fourier coefficient of
a frequency tuple depends only on the span of that tuple.
-/
theorem Paper.Section3.fourierCoeff_eq_of_span_eq
    {l : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin l) V → ℝ} (hF : BasisInvariant F)
    {S T : Fin l → V}
    (hspan :
      Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    fourierCoeff B F S = fourierCoeff B F T := by
  exact Grassmann.Pseudorandom.fourierCoeff_eq_of_span_eq B hF hspan

/--
TR18-006 Lemma 3.4, solved zoom-out restriction identity: the coefficient with
one canonical `A` tail is the normalized difference between the restricted
hyperplane coefficient and the sum over the `r`-subspaces of `Span(A,T)` that
avoid `A`.
-/
theorem Paper.Section3.fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_avoidingSubspace_sum
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    fourierCoeff B F (Fin.append T (Pi.single target A)) =
      ((zoomOutTailCount r n : ℝ)⁻¹) *
        (submoduleFourierCoeff B (orthogonalSubmodule B A)
            (submoduleTupleRestriction F (orthogonalSubmodule B A))
            (Fin.append T (fun _ : Fin n => 0)) -
          ∑ D : prefixAvoidingSubspace A T,
            prefixAvoidingSubspaceFourierCoeff B F A T hAT D) := by
  exact Grassmann.Pseudorandom.fourierCoeff_single_tail_eq_inv_tailCount_mul_restricted_sub_avoidingSubspace_sum
    hB hAT hF target hn

/--
TR18-006 Lemma 3.4, crude square-bound form used by the fixed-prefix induction
in Lemma 3.19.
-/
theorem Paper.Section3.fourierCoeff_single_tail_sq_le_crude
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B)
    {A : V} {T : Fin r → V} (hAT : LinearIndependent F2 (Fin.cons A T))
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    (target : Fin n) (hn : 0 < n) :
    (fourierCoeff B F (Fin.append T (Pi.single target A))) ^ 2 ≤
      (((2 : ℝ) / (2 : ℝ) ^ (r + n)) ^ 2 * (2 : ℝ) ^ (r + 1)) *
        ((submoduleFourierCoeff B (orthogonalSubmodule B A)
              (submoduleTupleRestriction F (orthogonalSubmodule B A))
              (Fin.append T (fun _ : Fin n => 0))) ^ 2 +
          ∑ D : prefixAvoidingSubspace A T,
            (prefixAvoidingSubspaceFourierCoeff B F A T hAT D) ^ 2) := by
  exact Grassmann.Pseudorandom.fourierCoeff_single_tail_sq_le_crude hB hAT hF target hn

/--
TR18-006 Lemma 3.6: every recursive zoom level is basis-invariant.
-/
theorem Paper.Section3.zoomLevel_basisInvariant {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    BasisInvariant (zoomLevel r n F) := by
  exact Grassmann.Pseudorandom.zoomLevel_basisInvariant hF

/--
TR18-006 Lemma 3.8: fixing the first coordinate lowers the recursive zoom
level by one, leaving the final avoid-first lower summand as the correction.
-/
theorem Paper.Section3.zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((r + 1) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : V) (x : HVertex (Fin r) V) :
    zoomLevel (r + 1) n F (Fin.cons a x) =
      zoomLevel r n (consZoomRestriction F a) x -
        ((beta (Fin.last r) (Fin.last r) : ℝ)⁻¹) *
          zoomLevelLowerRawAvoidingFirstBasis F (Fin.last r) (Fin.cons a x) := by
  exact
    Grassmann.Pseudorandom.zoomLevel_succ_cons_eq_zoomLevel_consZoomRestriction_sub_finalAvoiding
      hF a x

/--
TR18-006 Lemma 3.9 in finite-sum form: augmenting a tail full-row-rank map by
`e₁` and then premultiplying by a square full-row-rank map counts each target
map whose row space contains `e₁` exactly `β d d` times.
-/
theorem Paper.Section3.sum_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst
    {d r : ℕ} (f : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) → ℝ) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : FullRowRankMap (Fin (d + 1)) (Fin (d + 1)),
        f ((firstBasisAugmentFullRowRankMap A).comp Q)) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin (d + 1)) (Fin (r + 1)) //
          firstBasisVector r ∈ B.rowSpace}, f B.1 := by
  exact
    Grassmann.Pseudorandom.sum_firstBasisAugment_comp_square_eq_beta_mul_sum_containsFirst f

/--
TR18-006 Lemma 3.10 in finite-sum form: first-basis augmenting a tail map and
then composing with an `e₁`-avoiding map counts each target map avoiding `e₁`
exactly `β d d` times.
-/
theorem Paper.Section3.sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst
    {d r : ℕ} (f : FullRowRankMap (Fin d) (Fin (r + 1)) → ℝ) :
    (∑ A : FullRowRankMap (Fin d) (Fin r),
      ∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
        firstBasisVector d ∉ Q.rowSpace},
        f ((firstBasisAugmentFullRowRankMap A).comp Q.1)) =
      (beta d d : ℝ) *
        ∑ B : {B : FullRowRankMap (Fin d) (Fin (r + 1)) //
          firstBasisVector r ∉ B.rowSpace}, f B.1 := by
  exact
    Grassmann.Pseudorandom.sum_firstBasisAugment_comp_avoidFirst_eq_beta_mul_sum_avoidsFirst f

/--
TR18-006 Lemma 3.11 in finite-sum form: composing with the `e₁`-avoiding
premultipliers is equivalent to summing over ordered bases of sub-row-spaces
avoiding the first image.
-/
theorem Paper.Section3.sum_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage
    {d r : ℕ} (A : FullRowRankMap (Fin (d + 1)) (Fin r))
    (f : FullRowRankMap (Fin d) (Fin r) → ℝ) :
    (∑ Q : {Q : FullRowRankMap (Fin d) (Fin (d + 1)) //
      firstBasisVector d ∉ Q.rowSpace}, f (A.comp Q.1)) =
      ∑ B : {B : FullRowRankMap (Fin d) (Fin r) //
        B.rowSpace ≤ A.rowSpace ∧ fullRowRankFirstImage A ∉ B.rowSpace}, f B.1 := by
  exact Grassmann.Pseudorandom.sum_comp_avoidFirst_eq_sum_rowSpaceLeAndAvoidsFirstImage A f

/--
TR18-006 Lemma 3.12: averaging a zoom-in density over all full-rank
`k`-row views decomposes as the paper's beta-weighted sum of ambient Fourier
levels.
-/
theorem Paper.Section3.averageLift_zoomInDensity_eq_sum_beta_mul_fourierLevel
    {k n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (k + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin k) (ι := Fin (k + n)) (V := V)
        (fun x : HVertex (Fin k) V => zoomInDensity F x) =
      fun x : HVertex (Fin (k + n)) V =>
        ∑ j : Fin (Fintype.card (Fin k) + 1),
          ((beta j.1 k : ℝ) / (beta k k : ℝ)) *
            ((beta k (k + n) : ℝ) / (beta j.1 (k + n) : ℝ)) *
              fourierLevel B F j.1 x := by
  exact Grassmann.Pseudorandom.averageLift_zoomInDensity_eq_sum_beta_mul_fourierLevel B hB hF

/--
TR18-006 Lemma 3.13: recursive zoom levels average to Fourier rank levels.
-/
theorem Paper.Section3.averageLift_zoomLevel_eq_fourierLevel {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F) :
    FullRowRankMap.averageLift (κ := Fin r) (ι := Fin (r + n)) (V := V)
        (zoomLevel r n F) =
      fourierLevel B F r := by
  exact Grassmann.Pseudorandom.averageLift_zoomLevel_eq_fourierLevel B hB hF

/--
TR18-006 Lemma 3.14: fixing any proper coordinate prefix of a positive zoom
level leaves zero average over the remaining coordinates.
-/
theorem Paper.Section3.avg_zoomLevel_append_eq_zero_of_pos
    {s t n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ((s + t) + n)) V → ℝ} (hF : BasisInvariant F)
    (a : HVertex (Fin s) V) (ht : 0 < t) :
    Probability.avg (fun y : HVertex (Fin t) V =>
      zoomLevel (s + t) n F (Fin.append a y)) = 0 := by
  exact Grassmann.Pseudorandom.avg_zoomLevel_append_eq_zero_of_pos hF a ht

/--
TR18-006 Lemma 3.15: if a full-row-rank `r × (r+1)` row space avoids `e₁`,
then it has a same-row-space semi-diagonal representative whose tail block is
the identity matrix.
-/
theorem Paper.Section3.exists_sameRowSpace_tailIdentity
    {r : ℕ} (A : FullRowRankMap (Fin r) (Fin (r + 1)))
    (hA : firstBasisVector r ∉ A.rowSpace) :
    ∃ S : FullRowRankMap (Fin r) (Fin (r + 1)),
      S.rowSpace = A.rowSpace ∧
        ∀ i j : Fin r,
          ((S : (Fin r → F2) →ₗ[F2] (Fin (r + 1) → F2))
              (Pi.single i (1 : F2))) j.succ =
            (Pi.single i (1 : F2) : Fin r → F2) j := by
  let hdim : Module.finrank F2 A.rowSpace = r := by
    simpa using FullRowRankMap.finrank_rowSpace A
  refine ⟨semiDiagonalFullRowRankMap A.rowSpace hdim hA, ?_, ?_⟩
  · exact rowSpace_semiDiagonalFullRowRankMap A.rowSpace hdim hA
  · intro i j
    change semiDiagonalRow A.rowSpace hdim hA i j.succ =
      (Pi.single i (1 : F2) : Fin r → F2) j
    exact semiDiagonalRow_succ_apply A.rowSpace hdim hA i j

/--
TR18-006 Lemma 3.16: Fourier coefficients of `f_=r` depend only on the span
of the rank-`r` frequency tuple.
-/
theorem Paper.Section3.fourierCoeff_zoomLevel_eq_of_span_eq
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {S T : Fin r → V}
    (hspan :
      Submodule.span F2 (Set.range S) = Submodule.span F2 (Set.range T)) :
    fourierCoeff B (zoomLevel r n F) S = fourierCoeff B (zoomLevel r n F) T := by
  exact Grassmann.Pseudorandom.fourierCoeff_eq_of_span_eq B
    (Grassmann.Pseudorandom.zoomLevel_basisInvariant hF) hspan

/--
TR18-006 Lemma 3.17: a positive zoom-level Fourier coefficient vanishes on
linearly dependent frequency tuples.
-/
theorem Paper.Section3.fourierCoeff_zoomLevel_eq_zero_of_not_linearIndependent
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {T : Fin r → V} (hr : 0 < r) (hT : ¬ LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel r n F) T = 0 := by
  exact Grassmann.Pseudorandom.fourierCoeff_zoomLevel_eq_zero_of_not_linearIndependent
    B hF hr hT

/--
TR18-006 Lemma 3.18: for an independent rank-`r` prefix frequency tuple, the
`r`th zoom-level coefficient agrees with the ambient coefficient at the
zero-tail extension.
-/
theorem Paper.Section3.fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero
    {r n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {T : Fin r → V} (hT : LinearIndependent F2 T) :
    fourierCoeff B (zoomLevel r n F) T =
      fourierCoeff B F (Fin.append T (fun _ : Fin n => 0)) := by
  exact fourierCoeff_zoomLevel_eq_fourierCoeff_append_zero_of_linearIndependent
    B hB hF hT

/--
TR18-006 Lemma 3.19: for a basis-invariant `0/1`-valued `F` that is `(r, ε)`-pseudorandom, with
`j ≤ r ≤ n`, the Fourier square mass of the `r`th zoom level with a fixed prefix `P` of length
`j` is at most `2^(4r²) ε / 2^((r + j)(r + n))` (`lemma319PaperBound`).
-/
theorem Paper.Section3.fixedPrefixMass_le_paper {j r n : ℕ}
    (hjr : j ≤ r) (hhalf : r ≤ n) {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin (r + n)) V → ℝ} (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F r eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (P : Fin j → V) :
    lemma319FixedPrefixMass hjr B F P ≤ lemma319PaperBound r j n eps := by
  exact lemma319_fixedPrefixMass_le_paper hjr hhalf B hB hF hpr h01 P

/--
TR18-006 Lemma 3.20 restricted-mass Parseval expansion: the averaged
fixed-prefix coefficient mass is the full square-sum over the free prefix and
tail Fourier variables.
-/
theorem Paper.Section3.restrictedFourierMass_eq_sum_fourierCoeff
    {t p q : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (H : HVertex (Fin (t + (p + q))) V → ℝ) (A : Fin p → V) :
    lemma320RestrictedFourierMass B H A =
      ∑ Q : Fin t → V, ∑ T : Fin q → V,
        (fourierCoeff B H (Fin.append Q (Fin.append A T))) ^ 2 := by
  dsimp [lemma320RestrictedFourierMass]
  exact avg_sum_prefixFourierCoefficientFunction_sq_eq_sum_fourierCoeff_append_append_sq
    B hB H A

/--
TR18-006 Lemma 3.20: for a basis-invariant `0/1`-valued `F` that is `(r, ε)`-pseudorandom, with
`r = s + t + p + q` and `0 < n`, the restricted Fourier square mass of the prefix function
`lemma320PrefixFunction F a` at `A` is at most `2^(2sr² + 4r²) ε / 2^((t + 2p + q)(r + n))`
(`lemma320PaperBound` with `lemma320PrefixDenom`).
-/
theorem Paper.Section3.prefixFunction_le_paper
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (t + (p + q))) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (t + (p + q))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (A : Fin p → V) :
    lemma320RestrictedFourierMass B (lemma320PrefixFunction F a) A ≤
      lemma320PaperBound s (s + (t + (p + q)))
        (lemma320PrefixDenom s t p q n) eps := by
  exact lemma320PrefixFunction_le_paper hrn B hB hF hpr h01 a A

/--
TR18-006 Lemma 3.20 in the coarser displayed form: under the hypotheses of
`prefixFunction_le_paper`, the restricted mass is at most `2^(6r³) ε / 2^((t + 2p + q)(r + n))`.
-/
theorem Paper.Section3.prefixFunction_le_final
    {s t p q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    (hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n)
    (B : Pairing V) (hB : PairingOrthogonal B)
    {F : HVertex (Fin ((s + (t + (p + q))) + n)) V → ℝ}
    (hF : BasisInvariant F)
    {eps : ℝ} (hpr : HPseudorandom F (s + (t + (p + q))) eps)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) (a : HVertex (Fin s) V) (A : Fin p → V) :
    lemma320RestrictedFourierMass B (lemma320PrefixFunction F a) A ≤
      lemma320FinalBound (s + (t + (p + q)))
        (lemma320PrefixDenom s t p q n) eps := by
  exact lemma320PrefixFunction_le_final hrn B hB hF hpr h01 a A

end Grassmann.Pseudorandom
