import PCP.Hastad.Verifier
import PCP.Hastad.Fourier

/-!
# Fixed-edge Fourier analysis of Håstad's verifier

For one edge `(u, v)` of the projection game, with `f = P.right v`, `g = P.left u` and
`π = G.proj u v`, this file proves the Fourier identity for the verifier's expected sign product,

  `E[f(x) g(y) f(x · (y ∘ π) · z)] = ∑_S f̂(S)² ĝ(π(S)) (1 - 2ρ)^|S|`

(`fixedEdgeCorrelation_eq_fourierSum`), where `π(S)` is the parity image; for folded `f` only odd
`S` contribute.  It also gives the Cauchy–Schwarz step
`(∑_{|S| odd} f̂(S)² |ĝ(π(S))| / √|S|)² ≤ ∑_{|S| odd} f̂(S)² ĝ(π(S))² / |S|`, the Fourier-decoding
lower bound on the probability of satisfying the edge, and the dictator acceptance probabilities
on one edge (`1 - ρ` on a satisfied edge, `1/2` otherwise).
-/

namespace PCP.Hastad

noncomputable section

section

open Probability Games

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq A] [DecidableEq B]

omit [DecidableEq B] in
/-- `χ_S` of the third query `x · (y ∘ π) · z` factors as `χ_S(x) · χ_{π(S)}(y) · χ_S(z)`. -/
theorem chi_thirdRightQuery
    (G : ProjectionGame X Y A B) (u : X) (v : Y)
    (S : Finset B) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    Boolean.Cube.χ S (thirdRightQuery G u v x y z) =
      Boolean.Cube.χ S x * Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y * Boolean.Cube.χ S z := by
  unfold thirdRightQuery
  rw [Fourier.chi_mul_pullback_mul]

/-- The test product with the third long-code value expanded in its Fourier series. -/
theorem testProduct_eq_fourier_sum_third
    (G : ProjectionGame X Y A B) (P : InnerProof G)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) (z : BoolCube B) :
    testProduct G P u v x y z =
      ∑ S : Finset B,
        Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
          (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
            (BoolCube.signEval (P.left u) y * Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
              Boolean.Cube.χ S z := by
  unfold testProduct thirdRightQuery
  rw [Fourier.fourier_expand_mul_pullback_mul (π := G.proj u v)
    (f := BoolCube.signEval (P.right v)) (x := x) (y := y) (z := z)]
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro S _hS
  ring

/-- The verifier's random choices on a fixed edge: right query `x`, left query `y` and noise `z`. -/
abbrev FixedEdgeSample (A B : Type*) :=
  (BoolCube B × BoolCube A) × BoolCube B

/-- The distribution of the verifier's choices on a fixed edge: uniform right query, uniform left
query, and noise with independent bits of bias `ρ`. -/
def fixedEdgeSampleDist (A B : Type*) [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] (ρ : NNReal) (hρ : ρ ≤ 1) :
    FDist (FixedEdgeSample A B) :=
  ((FDist.uniform (BoolCube B)).prod (FDist.uniform (BoolCube A))).prod
    (PCP.FDist.noiseCube B ρ hρ)

/-- Acceptance probability of the verifier on a fixed outer edge. -/
def fixedEdgeAcceptance
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) : ℝ :=
  by
    classical
    exact
      (fixedEdgeSampleDist A B ρ hρ).prob fun t =>
        accepts G P u v t.1.1 t.1.2 t.2

/-- The expected test product on a fixed edge, over `fixedEdgeSampleDist`. -/
def fixedEdgeCorrelation
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) : ℝ :=
  ∑ t : FixedEdgeSample A B,
    ((fixedEdgeSampleDist A B ρ hρ).p t : ℝ) *
      testProduct G P u v t.1.1 t.1.2 t.2

/-- `fixedEdgeCorrelation` written as uniform averages over `x` and `y` of the noise expectation
over `z`. -/
def fixedEdgeCorrelationAvg
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) : ℝ :=
  Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
    Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
      ∑ z : BoolCube B,
        ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * testProduct G P u v x y z))

/-- Product-distribution form of fixed-edge correlation equals the nested-average form. -/
theorem fixedEdgeCorrelation_eq_avg
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) :
    fixedEdgeCorrelation G P ρ hρ u v = fixedEdgeCorrelationAvg G P ρ hρ u v := by
  classical
  let cB : ℝ := (Fintype.card (BoolCube B) : ℝ)⁻¹
  let cA : ℝ := (Fintype.card (BoolCube A) : ℝ)⁻¹
  let η := PCP.FDist.noiseCube B ρ hρ
  let φ : BoolCube B → BoolCube A → BoolCube B → ℝ := fun x y z =>
    testProduct G P u v x y z
  unfold fixedEdgeCorrelation fixedEdgeCorrelationAvg fixedEdgeSampleDist Boolean.Cube.avg
  simp only [Probability.FDist.prod_apply, Probability.FDist.uniform_apply,
    NNReal.coe_mul, NNReal.coe_inv, one_div]
  change (∑ t : (BoolCube B × BoolCube A) × BoolCube B,
      cB * cA * ((η.p t.2 : NNReal) : ℝ) * φ t.1.1 t.1.2 t.2) =
    cB * ∑ x : BoolCube B, cA * ∑ y : BoolCube A, ∑ z : BoolCube B,
      ((η.p z : NNReal) : ℝ) * φ x y z
  rw [Fintype.sum_prod_type]
  rw [Fintype.sum_prod_type]
  calc
    (∑ x : BoolCube B, ∑ y : BoolCube A, ∑ z : BoolCube B,
        cB * cA * (((η.p z : NNReal) : ℝ)) * φ x y z)
        = ∑ x : BoolCube B, ∑ y : BoolCube A, cB * (cA * (∑ z : BoolCube B,
            ((η.p z : NNReal) : ℝ) * φ x y z)) := by
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (BoolCube B)) = Finset.univ) ?_
          intro x _hx
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (BoolCube A)) = Finset.univ) ?_
          intro y _hy
          calc
            (∑ z : BoolCube B, cB * cA * (((η.p z : NNReal) : ℝ)) * φ x y z)
                = ∑ z : BoolCube B, cB * (cA * (((η.p z : NNReal) : ℝ) * φ x y z)) := by
                  refine Finset.sum_congr
                    (rfl : (Finset.univ : Finset (BoolCube B)) = Finset.univ) ?_
                  intro z _hz
                  ring
            _ = cB * (∑ z : BoolCube B,
                  cA * (((η.p z : NNReal) : ℝ) * φ x y z)) := by
                  rw [Finset.mul_sum]
            _ = cB * (cA * (∑ z : BoolCube B,
                  ((η.p z : NNReal) : ℝ) * φ x y z)) := by
                  congr 1
                  rw [Finset.mul_sum]
    _ = ∑ x : BoolCube B, cB * (∑ y : BoolCube A, cA * (∑ z : BoolCube B,
          ((η.p z : NNReal) : ℝ) * φ x y z)) := by
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (BoolCube B)) = Finset.univ) ?_
          intro x _hx
          rw [Finset.mul_sum]
    _ = ∑ x : BoolCube B, cB * (cA * ∑ y : BoolCube A, ∑ z : BoolCube B,
          ((η.p z : NNReal) : ℝ) * φ x y z) := by
          refine Finset.sum_congr (rfl : (Finset.univ : Finset (BoolCube B)) = Finset.univ) ?_
          intro x _hx
          congr 1
          rw [Finset.mul_sum]
    _ = cB * ∑ x : BoolCube B, cA * ∑ y : BoolCube A, ∑ z : BoolCube B,
          ((η.p z : NNReal) : ℝ) * φ x y z := by
          rw [Finset.mul_sum]

/-- Averaging the test product over the noise `z` replaces `χ_S(z)` by `(1 - 2ρ)^|S|` in its
Fourier expansion. -/
theorem noise_weighted_testProduct_eq_sum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (x : BoolCube B) (y : BoolCube A) :
    (∑ z : BoolCube B,
      ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * testProduct G P u v x y z) =
      ∑ S : Finset B,
        Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
          (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
            (BoolCube.signEval (P.left u) y * Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
              (1 - 2 * (ρ : ℝ)) ^ S.card := by
  classical
  calc
    (∑ z : BoolCube B,
      ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * testProduct G P u v x y z)
        = ∑ z : BoolCube B,
            ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
              (∑ S : Finset B,
                Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    (BoolCube.signEval (P.left u) y *
                      Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                        Boolean.Cube.χ S z) := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [testProduct_eq_fourier_sum_third]
    _ = ∑ z : BoolCube B, ∑ S : Finset B,
            ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
              (Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                  (BoolCube.signEval (P.left u) y *
                    Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                      Boolean.Cube.χ S z) := by
          refine Finset.sum_congr rfl ?_
          intro z _hz
          rw [Finset.mul_sum]
    _ = ∑ S : Finset B, ∑ z : BoolCube B,
            ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
              (Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                  (BoolCube.signEval (P.left u) y *
                    Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                      Boolean.Cube.χ S z) := by
          rw [Finset.sum_comm]
    _ = ∑ S : Finset B,
        Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
          (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
            (BoolCube.signEval (P.left u) y * Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
              (1 - 2 * (ρ : ℝ)) ^ S.card := by
          refine Finset.sum_congr rfl ?_
          intro S _hS
          let C : ℝ := Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
            (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
              (BoolCube.signEval (P.left u) y * Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y)
          calc
            (∑ z : BoolCube B,
              ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
                (Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    (BoolCube.signEval (P.left u) y *
                      Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                        Boolean.Cube.χ S z))
                = ∑ z : BoolCube B, C *
                    (((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * Boolean.Cube.χ S z) := by
                    refine Finset.sum_congr rfl ?_
                    intro z _hz
                    simp [C]
                    ring
            _ = C * (∑ z : BoolCube B,
                  ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * Boolean.Cube.χ S z) := by
                    rw [Finset.mul_sum]
            _ = Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    (BoolCube.signEval (P.left u) y *
                      Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                        (1 - 2 * (ρ : ℝ)) ^ S.card := by
                    rw [Fourier.noiseCube_chi_expectation]

/-- The Fourier sum `∑_S f̂(S)² ĝ(π(S)) (1 - 2ρ)^|S|` for the edge `(u, v)`, with `f = P.right v`,
`g = P.left u` and `π = G.proj u v`.  The verifier queries the right long code twice, so the squared
coefficient is on subsets `S` of `B` and the left code is evaluated at the parity image `π(S)`. -/
def fixedEdgeFourierSum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (u : X) (v : Y) : ℝ :=
  ∑ S : Finset B,
    Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
      Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) *
        (1 - 2 * (ρ : ℝ)) ^ S.card

/-- `fixedEdgeFourierSum` restricted to nonempty `S`. -/
def fixedEdgeFourierNonemptySum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (u : X) (v : Y) : ℝ :=
  ∑ S : Finset B,
    if S.Nonempty then
      Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
        Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) *
          (1 - 2 * (ρ : ℝ)) ^ S.card
    else 0

/-- `fixedEdgeFourierSum` restricted to `S` of odd size. -/
def fixedEdgeFourierOddSum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (u : X) (v : Y) : ℝ :=
  ∑ S : Finset B,
    if Odd S.card then
      Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
        Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) *
          (1 - 2 * (ρ : ℝ)) ^ S.card
    else 0

/-- Fixed-edge projection-satisfaction probability after independently Fourier-decoding the two
folded long codes attached to the edge endpoints. -/
def fixedEdgeDecodedSatisfaction
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y)
    (hleft : BoolCube.Folded (P.left u)) (hright : BoolCube.Folded (P.right v)) : ℝ :=
  Fourier.decodedEdgeSatisfaction (G.proj u v) (P.left u) hleft (P.right v) hright

/-- The sum over nonempty `S` of `f̂(S)² ĝ(π(S))² / |S|`, which bounds the decoded edge
satisfaction from below. -/
def fixedEdgeDecodingLowerBound
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y) : ℝ :=
  ∑ S : Finset B,
    if S.Nonempty then
      Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
        Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) ^ 2 /
          (S.card : ℝ)
    else 0

/-- `fixedEdgeDecodingLowerBound` restricted to `S` of odd size. -/
def fixedEdgeDecodingOddLowerBound
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y) : ℝ :=
  ∑ S : Finset B,
    if Odd S.card then
      Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
        Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) ^ 2 /
          (S.card : ℝ)
    else 0

theorem fixedEdgeDecodedSatisfaction_nonneg
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y)
    (hleft : BoolCube.Folded (P.left u)) (hright : BoolCube.Folded (P.right v)) :
    0 ≤ fixedEdgeDecodedSatisfaction G P u v hleft hright := by
  exact Fourier.decodedEdgeSatisfaction_nonneg (G.proj u v) (P.left u) hleft (P.right v) hright

theorem fixedEdgeDecodedSatisfaction_le_one
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y)
    (hleft : BoolCube.Folded (P.left u)) (hright : BoolCube.Folded (P.right v)) :
    fixedEdgeDecodedSatisfaction G P u v hleft hright ≤ 1 := by
  exact Fourier.decodedEdgeSatisfaction_le_one (G.proj u v) (P.left u) hleft (P.right v) hright

theorem fixedEdgeDecodingLowerBound_nonneg
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y) :
    0 ≤ fixedEdgeDecodingLowerBound G P u v := by
  classical
  unfold fixedEdgeDecodingLowerBound
  refine Finset.sum_nonneg ?_
  intro S _hS
  by_cases hSnonempty : S.Nonempty
  · simp only [hSnonempty, ↓reduceIte]
    have hden : 0 ≤ (S.card : ℝ) := by
      exact_mod_cast Nat.zero_le S.card
    exact div_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)) hden
  · simp [hSnonempty]

/-- If the right long code is folded,
`fixedEdgeDecodingLowerBound = fixedEdgeDecodingOddLowerBound`. -/
theorem fixedEdgeDecodingLowerBound_eq_odd_of_right_folded
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y)
    (hfold : BoolCube.Folded (P.right v)) :
    fixedEdgeDecodingLowerBound G P u v = fixedEdgeDecodingOddLowerBound G P u v := by
  classical
  unfold fixedEdgeDecodingLowerBound fixedEdgeDecodingOddLowerBound
  refine Finset.sum_congr rfl ?_
  intro S _hS
  by_cases hodd : Odd S.card
  · have hSnonempty : S.Nonempty := by
      have hcard_ne : S.card ≠ 0 := by
        intro hzero
        rw [hzero] at hodd
        norm_num at hodd
      exact Finset.card_pos.mp (Nat.pos_iff_ne_zero.mpr hcard_ne)
    simp [hodd, hSnonempty]
  · have heven : Even S.card := Nat.not_odd_iff_even.mp hodd
    by_cases hSnonempty : S.Nonempty
    · simp [hodd, hSnonempty, Fourier.folded_fhat_eq_zero_of_even (α := B) hfold heven]
    · simp [hodd, hSnonempty]

/-- If both long codes are folded,
`fixedEdgeDecodingOddLowerBound ≤ fixedEdgeDecodedSatisfaction`. -/
theorem fixedEdgeDecodedSatisfaction_ge_decodingOddLowerBound
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y)
    (hleft : BoolCube.Folded (P.left u)) (hright : BoolCube.Folded (P.right v)) :
    fixedEdgeDecodingOddLowerBound G P u v ≤
      fixedEdgeDecodedSatisfaction G P u v hleft hright := by
  unfold fixedEdgeDecodedSatisfaction fixedEdgeDecodingOddLowerBound
  exact Fourier.decodedEdgeSatisfaction_ge_parityImage_oddSum
    (G.proj u v) (P.left u) hleft (P.right v) hright

/-- If both long codes are folded, `fixedEdgeDecodingLowerBound ≤ fixedEdgeDecodedSatisfaction`. -/
theorem fixedEdgeDecodedSatisfaction_ge_decodingLowerBound
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y)
    (hleft : BoolCube.Folded (P.left u)) (hright : BoolCube.Folded (P.right v)) :
    fixedEdgeDecodingLowerBound G P u v ≤
      fixedEdgeDecodedSatisfaction G P u v hleft hright := by
  rw [fixedEdgeDecodingLowerBound_eq_odd_of_right_folded G P u v hright]
  exact fixedEdgeDecodedSatisfaction_ge_decodingOddLowerBound G P u v hleft hright

theorem weighted_cauchy_sum_sq_le_sum_weight_mul_sq
    {ι : Type*} [Fintype ι] (w c : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i) (hsum : (∑ i, w i) = 1) :
    (∑ i, w i * c i) ^ 2 ≤ ∑ i, w i * c i ^ 2 := by
  classical
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (s := (Finset.univ : Finset ι))
    (f := fun i : ι => Real.sqrt (w i))
    (g := fun i : ι => Real.sqrt (w i) * c i)
  have hleft : (∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * c i)) =
      ∑ i : ι, w i * c i := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    have hsqrt : Real.sqrt (w i) * Real.sqrt (w i) = w i := by
      rw [← sq, Real.sq_sqrt (hw i)]
    rw [← mul_assoc, hsqrt]
  have hfirst : (∑ i : ι, Real.sqrt (w i) ^ 2) = 1 := by
    calc
      (∑ i : ι, Real.sqrt (w i) ^ 2) = ∑ i : ι, w i := by
        refine Finset.sum_congr rfl ?_
        intro i _hi
        rw [Real.sq_sqrt (hw i)]
      _ = 1 := hsum
  have hsecond : (∑ i : ι, (Real.sqrt (w i) * c i) ^ 2) =
      ∑ i : ι, w i * c i ^ 2 := by
    refine Finset.sum_congr rfl ?_
    intro i _hi
    rw [mul_pow, Real.sq_sqrt (hw i)]
  calc
    (∑ i : ι, w i * c i) ^ 2
        = (∑ i : ι, Real.sqrt (w i) * (Real.sqrt (w i) * c i)) ^ 2 := by
          rw [hleft]
    _ ≤ (∑ i : ι, Real.sqrt (w i) ^ 2) *
          ∑ i : ι, (Real.sqrt (w i) * c i) ^ 2 := hcs
    _ = ∑ i : ι, w i * c i ^ 2 := by
          rw [hfirst, hsecond, one_mul]

/-- The sum over odd `S` of `f̂(S)² |ĝ(π(S))| / √|S|`. -/
def fixedEdgeFourierCauchySum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y) : ℝ :=
  ∑ S : Finset B,
    if Odd S.card then
      Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
        (|Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
          Real.sqrt (S.card : ℝ))
    else 0

/-- Cauchy–Schwarz with the weights `f̂(S)²`, which sum to `1` by Parseval:
`fixedEdgeFourierCauchySum² ≤ fixedEdgeDecodingOddLowerBound`.  `PCP.Hastad.NoiseSoundness`
combines it with the noise estimate. -/
theorem fixedEdgeFourierCauchySum_sq_le_decodingOddLowerBound
    (G : ProjectionGame X Y A B) (P : InnerProof G) (u : X) (v : Y) :
    fixedEdgeFourierCauchySum G P u v ^ 2 ≤ fixedEdgeDecodingOddLowerBound G P u v := by
  classical
  let w : Finset B → ℝ := fun S => Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2
  let c : Finset B → ℝ := fun S =>
    if Odd S.card then
      |Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
        Real.sqrt (S.card : ℝ)
    else 0
  have hw : ∀ S, 0 ≤ w S := by
    intro S
    exact sq_nonneg _
  have hsum : (∑ S : Finset B, w S) = 1 := by
    simpa [w] using Fourier.signEval_parseval (α := B) (P.right v)
  have hcs := weighted_cauchy_sum_sq_le_sum_weight_mul_sq w c hw hsum
  have hsum_eq : (∑ S : Finset B, w S * c S) = fixedEdgeFourierCauchySum G P u v := by
    unfold fixedEdgeFourierCauchySum
    refine Finset.sum_congr rfl ?_
    intro S _hS
    by_cases hodd : Odd S.card <;> simp [w, c, hodd]
  have hrhs_eq : (∑ S : Finset B, w S * c S ^ 2) =
      fixedEdgeDecodingOddLowerBound G P u v := by
    unfold fixedEdgeDecodingOddLowerBound
    refine Finset.sum_congr rfl ?_
    intro S _hS
    by_cases hodd : Odd S.card
    · have hcard_pos_nat : 0 < S.card := Nat.pos_of_ne_zero (by
        intro hzero
        rw [hzero] at hodd
        norm_num at hodd)
      have hcard_nonneg : 0 ≤ (S.card : ℝ) := by
        exact_mod_cast Nat.zero_le S.card
      simp only [hodd, ↓reduceIte, w, c]
      calc
        Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
            (|Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S)| /
              Real.sqrt (S.card : ℝ)) ^ 2 =
          Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
            (Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) ^ 2 /
              (S.card : ℝ)) := by
            rw [div_pow, sq_abs, Real.sq_sqrt hcard_nonneg]
        _ = Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
              Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) ^ 2 /
              (S.card : ℝ) := by
            ring
    · simp [hodd, w, c]
  rw [← hsum_eq, ← hrhs_eq]
  exact hcs

/-- The fixed-edge Fourier identity: the expected test product equals
`∑_S f̂(S)² ĝ(π(S)) (1 - 2ρ)^|S|`. -/
theorem fixedEdgeCorrelation_eq_fourierSum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) :
    fixedEdgeCorrelation G P ρ hρ u v = fixedEdgeFourierSum G P ρ u v := by
  classical
  rw [fixedEdgeCorrelation_eq_avg]
  unfold fixedEdgeCorrelationAvg fixedEdgeFourierSum
  calc
    Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
      Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
        ∑ z : BoolCube B,
          ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * testProduct G P u v x y z))
        = Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
            Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
              ∑ S : Finset B,
                Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    (BoolCube.signEval (P.left u) y *
                      Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                        (1 - 2 * (ρ : ℝ)) ^ S.card)) := by
          refine congrArg (Boolean.Cube.avg (ι := B)) ?_
          funext x
          refine congrArg (Boolean.Cube.avg (ι := A)) ?_
          funext y
          rw [noise_weighted_testProduct_eq_sum]
    _ = Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
            ∑ S : Finset B,
              Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
                Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    (BoolCube.signEval (P.left u) y *
                      Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                        (1 - 2 * (ρ : ℝ)) ^ S.card)) := by
          refine congrArg (Boolean.Cube.avg (ι := B)) ?_
          funext x
          rw [Fourier.cube_avg_sum]
    _ = Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
            ∑ S : Finset B,
              Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                  Boolean.Cube.fhat (BoolCube.signEval (P.left u))
                    (Fourier.parityImage (G.proj u v) S) *
                    (1 - 2 * (ρ : ℝ)) ^ S.card) := by
          refine congrArg (Boolean.Cube.avg (ι := B)) ?_
          funext x
          refine Finset.sum_congr rfl ?_
          intro S _hS
          let C : ℝ := Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
            (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x)
          let N : ℝ := (1 - 2 * (ρ : ℝ)) ^ S.card
          let T : Finset A := Fourier.parityImage (G.proj u v) S
          calc
            Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
                Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    (BoolCube.signEval (P.left u) y * Boolean.Cube.χ (Fourier.parityImage (G.proj u v) S) y) *
                      (1 - 2 * (ρ : ℝ)) ^ S.card)
                = Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
                    (C * N) * (BoolCube.signEval (P.left u) y * Boolean.Cube.χ T y)) := by
                    refine congrArg (Boolean.Cube.avg (ι := A)) ?_
                    funext y
                    simp [C, N, T]
                    ring
            _ = (C * N) * Boolean.Cube.avg (ι := A)
                  (fun y : BoolCube A => BoolCube.signEval (P.left u) y * Boolean.Cube.χ T y) := by
                    rw [Fourier.cube_avg_const_mul]
            _ = Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                  (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                    Boolean.Cube.fhat (BoolCube.signEval (P.left u))
                      (Fourier.parityImage (G.proj u v) S) *
                      (1 - 2 * (ρ : ℝ)) ^ S.card := by
                    rw [Fourier.cube_avg_mul_chi_eq_fhat]
                    simp [C, N, T]
                    ring
    _ = ∑ S : Finset B,
          Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
            Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
              (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                Boolean.Cube.fhat (BoolCube.signEval (P.left u))
                  (Fourier.parityImage (G.proj u v) S) *
                  (1 - 2 * (ρ : ℝ)) ^ S.card) := by
          rw [Fourier.cube_avg_sum]
    _ = ∑ S : Finset B,
        Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
          Boolean.Cube.fhat (BoolCube.signEval (P.left u)) (Fourier.parityImage (G.proj u v) S) *
            (1 - 2 * (ρ : ℝ)) ^ S.card := by
          refine Finset.sum_congr rfl ?_
          intro S _hS
          let C : ℝ := Boolean.Cube.fhat (BoolCube.signEval (P.left u))
            (Fourier.parityImage (G.proj u v) S) * (1 - 2 * (ρ : ℝ)) ^ S.card
          calc
            Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
              Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S *
                (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) *
                  Boolean.Cube.fhat (BoolCube.signEval (P.left u))
                    (Fourier.parityImage (G.proj u v) S) *
                    (1 - 2 * (ρ : ℝ)) ^ S.card)
                = Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
                    (Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S * C) *
                      (BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x)) := by
                    refine congrArg (Boolean.Cube.avg (ι := B)) ?_
                    funext x
                    simp [C]
                    ring
            _ = (Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S * C) *
                  Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
                    BoolCube.signEval (P.right v) x * Boolean.Cube.χ S x) := by
                    rw [Fourier.cube_avg_const_mul]
            _ = Boolean.Cube.fhat (BoolCube.signEval (P.right v)) S ^ 2 *
                  Boolean.Cube.fhat (BoolCube.signEval (P.left u))
                    (Fourier.parityImage (G.proj u v) S) *
                    (1 - 2 * (ρ : ℝ)) ^ S.card := by
                    rw [Fourier.cube_avg_mul_chi_eq_fhat]
                    simp [C]
                    ring

/-- The advantage over `1/2` of the acceptance probability on one edge. -/
def fixedEdgeAdvantage
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) : ℝ :=
  fixedEdgeAcceptance G P ρ hρ u v - 1 / 2

/-- Fixed-edge acceptance is half plus half the expected verifier sign product. -/
theorem fixedEdgeAcceptance_eq_half_add_half_correlation
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) :
    fixedEdgeAcceptance G P ρ hρ u v =
      1 / 2 + (1 / 2) * fixedEdgeCorrelation G P ρ hρ u v := by
  classical
  let μ := fixedEdgeSampleDist A B ρ hρ
  have hmass : (∑ t : FixedEdgeSample A B, (μ.p t : ℝ)) = 1 := by
    exact_mod_cast μ.mass_one
  unfold fixedEdgeAcceptance fixedEdgeCorrelation
  change μ.prob (fun t : FixedEdgeSample A B => accepts G P u v t.1.1 t.1.2 t.2) =
    1 / 2 + 1 / 2 *
      ∑ t : FixedEdgeSample A B,
        (μ.p t : ℝ) * testProduct G P u v t.1.1 t.1.2 t.2
  unfold Probability.FDist.prob Probability.FDist.probNNReal
  rw [NNReal.coe_sum]
  calc
    (∑ t : FixedEdgeSample A B,
        ↑(if accepts G P u v t.1.1 t.1.2 t.2 then μ.p t else 0))
        =
        ∑ t : FixedEdgeSample A B,
          (μ.p t : ℝ) * acceptsIndicator G P u v t.1.1 t.1.2 t.2 := by
          refine Finset.sum_congr rfl ?_
          intro t _ht
          by_cases hacc : accepts G P u v t.1.1 t.1.2 t.2 <;>
            simp [acceptsIndicator, hacc]
    _ =
        ∑ t : FixedEdgeSample A B,
          (μ.p t : ℝ) *
            ((1 + testProduct G P u v t.1.1 t.1.2 t.2) / 2) := by
          refine Finset.sum_congr rfl ?_
          intro t _ht
          rw [accepts_indicator_eq]
    _ =
        ∑ t : FixedEdgeSample A B,
          ((1 / 2 : ℝ) * (μ.p t : ℝ) +
            (1 / 2) * ((μ.p t : ℝ) * testProduct G P u v t.1.1 t.1.2 t.2)) := by
          refine Finset.sum_congr rfl ?_
          intro t _ht
          ring
    _ =
        (1 / 2 : ℝ) * (∑ t : FixedEdgeSample A B, (μ.p t : ℝ)) +
          (1 / 2) *
            ∑ t : FixedEdgeSample A B,
              (μ.p t : ℝ) * testProduct G P u v t.1.1 t.1.2 t.2 := by
          rw [Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    _ =
        1 / 2 + 1 / 2 *
          ∑ t : FixedEdgeSample A B,
            (μ.p t : ℝ) * testProduct G P u v t.1.1 t.1.2 t.2 := by
          rw [hmass]
          ring

/-- On a satisfied edge, the verifier accepts the dictator proof with probability `1 - ρ`. -/
theorem fixedEdgeAcceptance_dictator_of_wins
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hwin : G.wins u v (σ.1 u) (σ.2 v)) :
    fixedEdgeAcceptance G (InnerProof.dictator G σ) ρ hρ u v = 1 - (ρ : ℝ) := by
  classical
  let μxy := (FDist.uniform (BoolCube B)).prod (FDist.uniform (BoolCube A))
  let η := PCP.FDist.noiseCube B ρ hρ
  unfold fixedEdgeAcceptance fixedEdgeSampleDist
  change (μxy.prod η).prob
      (fun t : FixedEdgeSample A B =>
        accepts G (InnerProof.dictator G σ) u v t.1.1 t.1.2 t.2) =
    1 - (ρ : ℝ)
  calc
    (μxy.prod η).prob
        (fun t : FixedEdgeSample A B =>
          accepts G (InnerProof.dictator G σ) u v t.1.1 t.1.2 t.2)
        = (μxy.prod η).prob (fun t : FixedEdgeSample A B => t.2 (σ.2 v) = false) := by
          exact FDist.prob_congr _ (fun t =>
            accepts_dictator_of_wins_iff G σ u v t.1.1 t.1.2 t.2 hwin)
    _ = η.prob (fun z : BoolCube B => z (σ.2 v) = false) := by
          exact FDist.prob_prod_snd_event μxy η (fun z : BoolCube B => z (σ.2 v) = false)
    _ = ((1 - ρ : NNReal) : ℝ) := by
          rw [PCP.FDist.noiseCube_coord_false_prob]
    _ = 1 - (ρ : ℝ) := by
          rw [NNReal.coe_sub hρ]
          norm_num

/-- On an unsatisfied projection edge, the fixed-edge dictator sign product has zero
correlation: the two queried left coordinates are distinct uniform signs. -/
theorem fixedEdgeCorrelation_dictator_of_not_wins
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hlose : ¬ G.wins u v (σ.1 u) (σ.2 v)) :
    fixedEdgeCorrelation G (InnerProof.dictator G σ) ρ hρ u v = 0 := by
  classical
  let a : A := σ.1 u
  let b : B := σ.2 v
  let p : A := G.proj u v b
  let η := PCP.FDist.noiseCube B ρ hρ
  let C : ℝ := ∑ z : BoolCube B, (η.p z : ℝ) * Boolean.Cube.sgn (z b)
  have hneq : a ≠ p := by
    intro h
    exact hlose (by
      unfold ProjectionGame.wins
      simpa [a, b, p] using h)
  have hyavg :
      Boolean.Cube.avg (ι := A) (fun y : BoolCube A => Boolean.Cube.sgn (y a) * Boolean.Cube.sgn (y p)) = 0 := by
    have hchar : (fun y : BoolCube A => Boolean.Cube.sgn (y a) * Boolean.Cube.sgn (y p)) =
        fun y : BoolCube A => Boolean.Cube.χ ({a, p} : Finset A) y := by
      funext y
      simp [Boolean.Cube.χ, hneq, mul_comm]
    rw [hchar]
    have hnonempty : ({a, p} : Finset A).Nonempty := by
      simp
    have hne : (∅ : Finset A) ≠ ({a, p} : Finset A) := by
      intro h
      rw [← h] at hnonempty
      simp at hnonempty
    have horth := Boolean.Cube.χ_orthonormal (A := (∅ : Finset A)) (B := ({a, p} : Finset A))
    simpa [hne] using horth
  have hsum : ∀ x : BoolCube B, ∀ y : BoolCube A,
      (∑ z : BoolCube B,
        ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
          testProduct G (InnerProof.dictator G σ) u v x y z) =
        (Boolean.Cube.sgn (y a) * Boolean.Cube.sgn (y p)) * C := by
    intro x y
    unfold C η a b p
    calc
      (∑ z : BoolCube B,
        ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
          testProduct G (InnerProof.dictator G σ) u v x y z)
          = ∑ z : BoolCube B,
              ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
                ((Boolean.Cube.sgn (y (σ.1 u)) * Boolean.Cube.sgn (y (G.proj u v (σ.2 v)))) *
                  Boolean.Cube.sgn (z (σ.2 v))) := by
              refine Finset.sum_congr rfl ?_
              intro z _hz
              rw [testProduct_dictator]
      _ = ∑ z : BoolCube B,
              (Boolean.Cube.sgn (y (σ.1 u)) * Boolean.Cube.sgn (y (G.proj u v (σ.2 v)))) *
                (((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * Boolean.Cube.sgn (z (σ.2 v))) := by
              refine Finset.sum_congr rfl ?_
              intro z _hz
              ring
      _ = (Boolean.Cube.sgn (y (σ.1 u)) * Boolean.Cube.sgn (y (G.proj u v (σ.2 v)))) *
            ∑ z : BoolCube B,
              ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) * Boolean.Cube.sgn (z (σ.2 v)) := by
              rw [Finset.mul_sum]
  rw [fixedEdgeCorrelation_eq_avg]
  unfold fixedEdgeCorrelationAvg
  calc
    Boolean.Cube.avg (ι := B) (fun x : BoolCube B =>
      Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
        ∑ z : BoolCube B,
          ((PCP.FDist.noiseCube B ρ hρ).p z : ℝ) *
            testProduct G (InnerProof.dictator G σ) u v x y z))
        = Boolean.Cube.avg (ι := B) (fun _x : BoolCube B =>
            Boolean.Cube.avg (ι := A) (fun y : BoolCube A =>
              (Boolean.Cube.sgn (y a) * Boolean.Cube.sgn (y p)) * C)) := by
          refine congrArg (Boolean.Cube.avg (ι := B)) ?_
          funext x
          refine congrArg (Boolean.Cube.avg (ι := A)) ?_
          funext y
          exact hsum x y
    _ = Boolean.Cube.avg (ι := B) (fun _x : BoolCube B =>
            Boolean.Cube.avg (ι := A) (fun y : BoolCube A => Boolean.Cube.sgn (y a) * Boolean.Cube.sgn (y p)) * C) := by
          refine congrArg (Boolean.Cube.avg (ι := B)) ?_
          funext x
          rw [Fourier.cube_avg_mul_const]
    _ = Boolean.Cube.avg (ι := B) (fun _x : BoolCube B => 0) := by
          refine congrArg (Boolean.Cube.avg (ι := B)) ?_
          funext x
          rw [hyavg]
          ring
    _ = 0 := by
          rw [Fourier.cube_avg_const]

/-- On an unsatisfied edge, the verifier accepts the dictator proof with probability `1/2`. -/
theorem fixedEdgeAcceptance_dictator_of_not_wins
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hlose : ¬ G.wins u v (σ.1 u) (σ.2 v)) :
    fixedEdgeAcceptance G (InnerProof.dictator G σ) ρ hρ u v = 1 / 2 := by
  rw [fixedEdgeAcceptance_eq_half_add_half_correlation,
    fixedEdgeCorrelation_dictator_of_not_wins G σ ρ hρ u v hlose]
  ring

/-- The acceptance probability of the dictator proof on an edge equals `dictatorEdgeAcceptance`. -/
theorem fixedEdgeAcceptance_dictator_eq_edgeAcceptance
    (G : ProjectionGame X Y A B) (σ : Strategy X Y A B) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) :
    fixedEdgeAcceptance G (InnerProof.dictator G σ) ρ hρ u v =
      dictatorEdgeAcceptance G (ρ : ℝ) σ u v := by
  classical
  by_cases hwin : G.wins u v (σ.1 u) (σ.2 v)
  · rw [fixedEdgeAcceptance_dictator_of_wins G σ ρ hρ u v hwin]
    simp [dictatorEdgeAcceptance, hwin]
  · rw [fixedEdgeAcceptance_dictator_of_not_wins G σ ρ hρ u v hwin]
    simp [dictatorEdgeAcceptance, hwin]

/-- Equivalently, twice the edge advantage is the expected verifier sign product. -/
theorem two_mul_fixedEdgeAdvantage_eq_correlation
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) :
    2 * fixedEdgeAdvantage G P ρ hρ u v =
      fixedEdgeCorrelation G P ρ hρ u v := by
  unfold fixedEdgeAdvantage
  rw [fixedEdgeAcceptance_eq_half_add_half_correlation]
  ring

/-- Twice the fixed-edge advantage equals `fixedEdgeFourierSum`. -/
theorem two_mul_fixedEdgeAdvantage_eq_fourierSum
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) :
    2 * fixedEdgeAdvantage G P ρ hρ u v =
      fixedEdgeFourierSum G P ρ u v := by
  rw [two_mul_fixedEdgeAdvantage_eq_correlation, fixedEdgeCorrelation_eq_fourierSum]

/-- For folded right long codes, the fixed-edge Fourier sum can be written over nonempty subsets:
the empty coefficient vanishes. -/
theorem fixedEdgeFourierSum_eq_nonempty_of_right_folded
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal)
    (u : X) (v : Y) (hfold : BoolCube.Folded (P.right v)) :
    fixedEdgeFourierSum G P ρ u v = fixedEdgeFourierNonemptySum G P ρ u v := by
  classical
  unfold fixedEdgeFourierSum fixedEdgeFourierNonemptySum
  refine Finset.sum_congr rfl ?_
  intro S _hS
  by_cases hSnonempty : S.Nonempty
  · simp [hSnonempty]
  · have hSempty : S = ∅ := Finset.not_nonempty_iff_eq_empty.mp hSnonempty
    simp [hSempty, Fourier.folded_fhat_empty_eq_zero (α := B) hfold]

/-- For folded right long codes, the fixed-edge Fourier sum is supported on odd subsets. -/
theorem fixedEdgeFourierSum_eq_odd_of_right_folded
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal)
    (u : X) (v : Y) (hfold : BoolCube.Folded (P.right v)) :
    fixedEdgeFourierSum G P ρ u v = fixedEdgeFourierOddSum G P ρ u v := by
  classical
  unfold fixedEdgeFourierSum fixedEdgeFourierOddSum
  refine Finset.sum_congr rfl ?_
  intro S _hS
  by_cases hodd : Odd S.card
  · simp [hodd]
  · have heven : Even S.card := Nat.not_odd_iff_even.mp hodd
    simp [hodd, Fourier.folded_fhat_eq_zero_of_even (α := B) hfold heven]

/-- If the right long code is folded, twice the fixed-edge advantage equals
`fixedEdgeFourierNonemptySum`. -/
theorem two_mul_fixedEdgeAdvantage_eq_fourierNonemptySum_of_right_folded
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hfold : BoolCube.Folded (P.right v)) :
    2 * fixedEdgeAdvantage G P ρ hρ u v =
      fixedEdgeFourierNonemptySum G P ρ u v := by
  rw [two_mul_fixedEdgeAdvantage_eq_fourierSum,
    fixedEdgeFourierSum_eq_nonempty_of_right_folded G P ρ u v hfold]

/-- If the right long code is folded, twice the fixed-edge advantage equals
`fixedEdgeFourierOddSum`. -/
theorem two_mul_fixedEdgeAdvantage_eq_fourierOddSum_of_right_folded
    (G : ProjectionGame X Y A B) (P : InnerProof G) (ρ : NNReal) (hρ : ρ ≤ 1)
    (u : X) (v : Y) (hfold : BoolCube.Folded (P.right v)) :
    2 * fixedEdgeAdvantage G P ρ hρ u v =
      fixedEdgeFourierOddSum G P ρ u v := by
  rw [two_mul_fixedEdgeAdvantage_eq_fourierSum,
    fixedEdgeFourierSum_eq_odd_of_right_folded G P ρ u v hfold]

end

end

end PCP.Hastad
