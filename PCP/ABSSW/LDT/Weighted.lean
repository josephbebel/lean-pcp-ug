import Mathlib.LinearAlgebra.Lagrange
import PCP.ALMSS.PlaneConsistency
import PCP.Composition.PaperSoundness
import PCP.DFKRS.Foundations
import PCP.ABSSW.Hadamard
import Probability.Average.Fubini

/-!
# The randomized barycentric low-degree test

The root-of-unity syntactic test of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple
algebraic proof of the PCP theorem, ECCC TR26-134, Lemma 3.3) accepts every degree-`c`
polynomial but also some polynomials of higher degree in characteristic two (the component's
`ERRATA.md`, E139). This file develops the replacement test: on a random line `u + t v`, sample
`c + 2` distinct parameters and check that the values interpolate to a polynomial of degree at
most `c`, that is, that the barycentric sum `∑ᵢ wᵢ f(u + αᵢ v)` vanishes.

## Main results

* `weightedLowDegreeTestValue_eq_zero_of_line`: perfect completeness on degree-`c` lines.
* `weightedUnivariateNearest_eventProb_le_reject`: on one line, the distance to the nearest
  degree-`c` polynomial is at most `(q - c - 1)/q` times the rejection probability.
* `weightedLowDegreeTest_soundness`: the corrected Lemma 3.3, obtained from the lines-table
  soundness theorem `PCP.ALMSS.almss_strong_unconditional` of Arora–Lund–Motwani–Sudan–Szegedy.
* `weightedLowDegreeFieldReject_half_le_binaryAdd_lineError_eventProb`: the test run on a
  binary degree-Hadamard table, compared with the field-valued test.

## Notation

In docstrings, `|agree(h, p)|` and `|disagree(h, p)|` are the cardinalities of
`weightedAgreementSet h p` and `weightedDisagreementSet h p`, and `p*` is the nearest degree-`c`
polynomial `weightedNearestDegreePolynomial c h`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The weighted test value on the line `u + t v`: the coefficient of `t^(c+1)` in the
interpolant through the `c + 2` distinct samples `f(u + αᵢ v)`. It equals the barycentric sum
`∑ᵢ wᵢ f(u + αᵢ v)` (`weightedLowDegreeTestValue_eq_barycentricSum`) and vanishes exactly when
the samples lie on a polynomial of degree at most `c`. -/
def weightedLowDegreeTestValue {ι : Type*} {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (f : (ι → F) → F) (u v : ι → F) : F :=
  (Lagrange.interpolate Finset.univ alpha
    (fun i => f (fun j => u j + alpha i * v j))).coeff (c + 1)

/-- The barycentric coefficient `wᵢ = ∏_{j ≠ i} (αᵢ - αⱼ)⁻¹` of node `i`, the leading
coefficient of its Lagrange basis polynomial. -/
def weightedBarycentricCoefficient {c : ℕ} (alpha : Fin (c + 2) ↪ F)
    (i : Fin (c + 2)) : F :=
  (∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i, (alpha i - alpha j))⁻¹

/-- The weighted test value equals the barycentric sum `∑ᵢ wᵢ f(u + αᵢ v)`. -/
theorem weightedLowDegreeTestValue_eq_barycentricSum {ι : Type*} {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (f : (ι → F) → F) (u v : ι → F) :
    weightedLowDegreeTestValue alpha f u v =
      ∑ i : Fin (c + 2), weightedBarycentricCoefficient alpha i *
        f (fun j => u j + alpha i * v j) := by
  let P : Polynomial F := Lagrange.interpolate Finset.univ alpha
    (fun i => f (fun j => u j + alpha i * v j))
  have hdegree : P.degree < (Finset.univ : Finset (Fin (c + 2))).card := by
    simpa [P] using Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun i => f (fun j => u j + alpha i * v j)) alpha.injective.injOn
  calc
    weightedLowDegreeTestValue alpha f u v = P.coeff (c + 1) := rfl
    _ = P.coeff ((Finset.univ : Finset (Fin (c + 2))).card - 1) := by simp
    _ = ∑ i ∈ (Finset.univ : Finset (Fin (c + 2))),
        P.eval (alpha i) / ∏ j ∈ (Finset.univ : Finset (Fin (c + 2))).erase i,
          (alpha i - alpha j) :=
      Lagrange.coeff_eq_sum alpha.injective.injOn hdegree
    _ = ∑ i : Fin (c + 2), weightedBarycentricCoefficient alpha i *
        f (fun j => u j + alpha i * v j) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [show P.eval (alpha i) = f (fun j => u j + alpha i * v j) by
        dsimp [P]
        exact Lagrange.eval_interpolate_at_node
          (fun i => f (fun j => u j + alpha i * v j)) alpha.injective.injOn hi]
      simp [weightedBarycentricCoefficient, div_eq_mul_inv, mul_comm]

/-- Every barycentric coefficient of an injective node tuple is nonzero. -/
theorem weightedBarycentricCoefficient_ne_zero {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (i : Fin (c + 2)) :
    weightedBarycentricCoefficient alpha i ≠ 0 := by
  unfold weightedBarycentricCoefficient
  apply inv_ne_zero
  rw [Finset.prod_ne_zero_iff]
  intro j hj
  apply sub_ne_zero.mpr
  intro hij
  exact (Finset.ne_of_mem_erase hj) (alpha.injective hij).symm

/-- The barycentric test run on a binary degree-Hadamard table `g`: the sum over nodes `i` of
the entry of `g` at the point `u + αᵢ v` and the homogeneous query `L` scaled by the
barycentric coefficient `wᵢ`. -/
def weightedLowDegreeBinaryTestValue {ι : Type*} {c t r : ℕ}
    [Algebra (ZMod 2) F] (basis : Module.Basis (Fin t) (ZMod 2) F)
    (hr : 1 ≤ r) (alpha : Fin (c + 2) ↪ F)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (u v : ι → F) (L : HomogeneousHadamardQuery t) : ZMod 2 :=
  ∑ i : Fin (c + 2),
    g (fun j => u j + alpha i * v j)
      (homogeneousHadamardDegreeQuery hr
        (homogeneousHadamardQueryFieldMul basis
          (weightedBarycentricCoefficient alpha i) L))

/-- On the honest degree-Hadamard table of `f`, the binary barycentric sum equals the binary
homogeneous query `L` applied to the field-valued weighted sum. -/
theorem weightedLowDegreeBinaryTestValue_degreeHadamardEncode
    {ι : Type*} {c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (alpha : Fin (c + 2) ↪ F) (f : (ι → F) → F)
    (u v : ι → F) (L : HomogeneousHadamardQuery t) :
    weightedLowDegreeBinaryTestValue basis hr alpha
      (fun w => degreeHadamardEncode (basis.repr (f w))) u v L =
        homogeneousHadamardFieldAddHom basis L
          (weightedLowDegreeTestValue alpha f u v) := by
  rw [weightedLowDegreeTestValue_eq_barycentricSum, map_sum]
  unfold weightedLowDegreeBinaryTestValue
  apply Finset.sum_congr rfl
  intro i hi
  exact degreeHadamardEncode_basis_homogeneousHadamardFieldMulQuery
    basis hr (weightedBarycentricCoefficient alpha i)
      (f (fun j => u j + alpha i * v j)) L

/-- An honest table passes the binary barycentric test whenever the field-valued weighted sum
vanishes. -/
theorem weightedLowDegreeBinaryTestValue_eq_zero_of_field_eq_zero
    {ι : Type*} {c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (alpha : Fin (c + 2) ↪ F) (f : (ι → F) → F)
    (u v : ι → F) (L : HomogeneousHadamardQuery t)
    (hzero : weightedLowDegreeTestValue alpha f u v = 0) :
    weightedLowDegreeBinaryTestValue basis hr alpha
      (fun w => degreeHadamardEncode (basis.repr (f w))) u v L = 0 := by
  rw [weightedLowDegreeBinaryTestValue_degreeHadamardEncode, hzero]
  exact (homogeneousHadamardFieldAddHom basis L).map_zero

/-- If every coefficient-scaled entry of `g` agrees with the honest degree-Hadamard encoding of
`f`, the binary barycentric sums of `g` and of the honest table agree. -/
theorem weightedLowDegreeBinaryTestValue_eq_of_forall_term_eq
    {ι : Type*} {c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (alpha : Fin (c + 2) ↪ F)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) (u v : ι → F) (L : HomogeneousHadamardQuery t)
    (hterm : ∀ i : Fin (c + 2),
      g (fun j => u j + alpha i * v j)
        (homogeneousHadamardDegreeQuery hr
          (homogeneousHadamardQueryFieldMul basis
            (weightedBarycentricCoefficient alpha i) L)) =
        degreeHadamardEncode (basis.repr (f (fun j => u j + alpha i * v j)))
          (homogeneousHadamardDegreeQuery hr
            (homogeneousHadamardQueryFieldMul basis
              (weightedBarycentricCoefficient alpha i) L))) :
    weightedLowDegreeBinaryTestValue basis hr alpha g u v L =
      weightedLowDegreeBinaryTestValue basis hr alpha
        (fun w => degreeHadamardEncode (basis.repr (f w))) u v L := by
  unfold weightedLowDegreeBinaryTestValue
  apply Finset.sum_congr rfl
  intro i _hi
  exact hterm i

/-- If the binary barycentric sum of the honest table is nonzero, then either the sum of `g` is
nonzero or some coefficient-scaled entry of `g` disagrees with the honest encoding. -/
theorem weightedLowDegreeBinaryTestValue_ne_zero_or_exists_term_disagreement
    {ι : Type*} {c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (alpha : Fin (c + 2) ↪ F)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) (u v : ι → F) (L : HomogeneousHadamardQuery t)
    (hideal : weightedLowDegreeBinaryTestValue basis hr alpha
      (fun w => degreeHadamardEncode (basis.repr (f w))) u v L ≠ 0) :
    weightedLowDegreeBinaryTestValue basis hr alpha g u v L ≠ 0 ∨
      ∃ i : Fin (c + 2),
        g (fun j => u j + alpha i * v j)
          (homogeneousHadamardDegreeQuery hr
            (homogeneousHadamardQueryFieldMul basis
              (weightedBarycentricCoefficient alpha i) L)) ≠
          degreeHadamardEncode (basis.repr (f (fun j => u j + alpha i * v j)))
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient alpha i) L)) := by
  by_cases htest : weightedLowDegreeBinaryTestValue basis hr alpha g u v L ≠ 0
  · exact Or.inl htest
  · right
    by_contra herror
    have hterm : ∀ i : Fin (c + 2),
        g (fun j => u j + alpha i * v j)
          (homogeneousHadamardDegreeQuery hr
            (homogeneousHadamardQueryFieldMul basis
              (weightedBarycentricCoefficient alpha i) L)) =
          degreeHadamardEncode (basis.repr (f (fun j => u j + alpha i * v j)))
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient alpha i) L)) := by
      intro i
      exact not_ne_iff.mp (not_exists.mp herror i)
    apply hideal
    rw [← weightedLowDegreeBinaryTestValue_eq_of_forall_term_eq
      basis hr alpha g f u v L hterm]
    exact not_not.mp htest

/-- If the field-valued weighted test rejects at a fixed line and node tuple, a uniform
homogeneous query detects this with probability at least one half: with that probability either
the binary test on `g` rejects or some coefficient-scaled entry of `g` disagrees with the honest
encoding of `f`. -/
theorem weightedLowDegreeFieldReject_half_le_binaryOrTermError_eventProb
    {ι : Type*} {c t r : ℕ} [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (alpha : Fin (c + 2) ↪ F)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) (u v : ι → F) :
    (1 / 2 : ℝ) * Probability.propIndicator (weightedLowDegreeTestValue alpha f u v ≠ 0) ≤
      Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
        weightedLowDegreeBinaryTestValue basis hr alpha g u v L ≠ 0 ∨
          ∃ i : Fin (c + 2),
            g (fun j => u j + alpha i * v j)
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient alpha i) L)) ≠
              degreeHadamardEncode (basis.repr (f (fun j => u j + alpha i * v j)))
                (homogeneousHadamardDegreeQuery hr
                  (homogeneousHadamardQueryFieldMul basis
                    (weightedBarycentricCoefficient alpha i) L))) := by
  by_cases hfield : weightedLowDegreeTestValue alpha f u v = 0
  · simpa [hfield, Probability.propIndicator] using Probability.eventProb_nonneg (fun L :
      HomogeneousHadamardQuery t =>
      weightedLowDegreeBinaryTestValue basis hr alpha g u v L ≠ 0 ∨
        ∃ i : Fin (c + 2),
          g (fun j => u j + alpha i * v j)
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient alpha i) L)) ≠
            degreeHadamardEncode (basis.repr (f (fun j => u j + alpha i * v j)))
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient alpha i) L)))
  · have hideal :
        Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr alpha
            (fun w => degreeHadamardEncode (basis.repr (f w))) u v L ≠ 0) =
          (1 / 2 : ℝ) := by
      have hrewrite : (fun L : HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr alpha
            (fun w => degreeHadamardEncode (basis.repr (f w))) u v L ≠ 0) =
          fun L => homogeneousHadamardFieldAddHom basis L
            (weightedLowDegreeTestValue alpha f u v) ≠ 0 := by
        funext L
        rw [weightedLowDegreeBinaryTestValue_degreeHadamardEncode]
      rw [hrewrite]
      exact homogeneousHadamardFieldAddHom_ne_zero_eventProb_eq_half basis _ hfield
    rw [show Probability.propIndicator (weightedLowDegreeTestValue alpha f u v ≠ 0) = 1 by
      simp [hfield, Probability.propIndicator], mul_one]
    calc
      (1 / 2 : ℝ) =
          Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
            weightedLowDegreeBinaryTestValue basis hr alpha
              (fun w => degreeHadamardEncode (basis.repr (f w))) u v L ≠ 0) :=
        hideal.symm
      _ ≤ Probability.eventProb (fun L : HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr alpha g u v L ≠ 0 ∨
            ∃ i : Fin (c + 2),
              g (fun j => u j + alpha i * v j)
                (homogeneousHadamardDegreeQuery hr
                  (homogeneousHadamardQueryFieldMul basis
                    (weightedBarycentricCoefficient alpha i) L)) ≠
                degreeHadamardEncode (basis.repr (f (fun j => u j + alpha i * v j)))
                  (homogeneousHadamardDegreeQuery hr
                    (homogeneousHadamardQueryFieldMul basis
                      (weightedBarycentricCoefficient alpha i) L))) := by
        apply Probability.eventProb_mono
        intro L hL
        exact weightedLowDegreeBinaryTestValue_ne_zero_or_exists_term_disagreement
          basis hr alpha g f u v L hL

/-- The one-half bound of
`weightedLowDegreeFieldReject_half_le_binaryOrTermError_eventProb`, averaged over uniform `u`,
`v` and node tuple. -/
theorem weightedLowDegreeFieldReject_half_le_binaryOrTermError_eventProb_avg
    {ι : Type*} {c t r : ℕ} [Fintype (ι → F)] [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) :
    (1 / 2 : ℝ) * Probability.eventProb (fun p :
        ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤
      Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0 ∨
          ∃ i : Fin (c + 2),
            g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
              degreeHadamardEncode
                (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
                (homogeneousHadamardDegreeQuery hr
                  (homogeneousHadamardQueryFieldMul basis
                    (weightedBarycentricCoefficient p.1.2 i) p.2))) := by
  classical
  change (1 / 2 : ℝ) * Probability.avg (fun p :
      ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
      Probability.propIndicator (weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0)) ≤
    Probability.eventProb (fun p :
      (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
        HomogeneousHadamardQuery t =>
      weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0 ∨
        ∃ i : Fin (c + 2),
          g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
            degreeHadamardEncode
              (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2)))
  rw [Probability.eventProb_prod_eq_avg_right
    (A := ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F))
    (B := HomogeneousHadamardQuery t)
    (fun p =>
      weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0 ∨
        ∃ i : Fin (c + 2),
          g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
            degreeHadamardEncode
              (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2)))]
  rw [← Probability.avg_mul_left]
  apply Probability.avg_le_avg
  intro p
  exact weightedLowDegreeFieldReject_half_le_binaryOrTermError_eventProb
    basis hr p.2 g f p.1.1 p.1.2

/-- Half the rejection probability of the field-valued weighted test is at most the rejection
probability of the binary test plus, for each node `i`, the probability that the
coefficient-scaled entry of `g` at node `i` disagrees with the honest encoding (a union bound
over nodes). -/
theorem weightedLowDegreeFieldReject_half_le_binaryAddTermErrors_eventProb
    {ι : Type*} {c t r : ℕ} [Fintype (ι → F)] [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) :
    (1 / 2 : ℝ) * Probability.eventProb (fun p :
        ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤
      Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
        ∑ i : Fin (c + 2), Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
            degreeHadamardEncode
              (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2))) := by
  calc
    (1 / 2 : ℝ) * Probability.eventProb (fun p :
        ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤
        Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0 ∨
            ∃ i : Fin (c + 2),
              g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
                (homogeneousHadamardDegreeQuery hr
                  (homogeneousHadamardQueryFieldMul basis
                    (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
                degreeHadamardEncode
                  (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
                  (homogeneousHadamardDegreeQuery hr
                    (homogeneousHadamardQueryFieldMul basis
                      (weightedBarycentricCoefficient p.1.2 i) p.2))) :=
      weightedLowDegreeFieldReject_half_le_binaryOrTermError_eventProb_avg basis hr g f
    _ ≤ Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
        Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          ∃ i : Fin (c + 2),
            g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
              degreeHadamardEncode
                (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
                (homogeneousHadamardDegreeQuery hr
                  (homogeneousHadamardQueryFieldMul basis
                    (weightedBarycentricCoefficient p.1.2 i) p.2))) :=
      Probability.eventProb_or_le _ _
    _ ≤ Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
        ∑ i : Fin (c + 2), Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
            degreeHadamardEncode
              (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2))) :=
      by
        apply add_le_add_right
        exact Probability.eventProb_exists_le_sum _

/-- For a fixed node `i`, multiplying the homogeneous query by the nonzero coefficient `wᵢ`
permutes the query space, so the disagreement probability at node `i` equals that with the
unscaled query. -/
theorem weightedLowDegreeTermError_eventProb_eq_unscaled
    {ι : Type*} {c t r : ℕ} [Fintype (ι → F)] [Fintype F] [Algebra (ZMod 2) F]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) (i : Fin (c + 2)) :
    Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
          (homogeneousHadamardDegreeQuery hr
            (homogeneousHadamardQueryFieldMul basis
              (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
          degreeHadamardEncode
            (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
            (homogeneousHadamardDegreeQuery hr
              (homogeneousHadamardQueryFieldMul basis
                (weightedBarycentricCoefficient p.1.2 i) p.2))) =
      Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
          (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode
            (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
  rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
  apply congrArg Probability.avg
  funext p
  exact homogeneousHadamardQueryFieldMul_eventProb_eq basis
    (weightedBarycentricCoefficient p.2 i)
    (weightedBarycentricCoefficient_ne_zero p.2 i)
    (fun L =>
      g (fun j => p.1.1 j + p.2 i * p.1.2 j)
        (homogeneousHadamardDegreeQuery hr L) ≠
        degreeHadamardEncode
          (basis.repr (f (fun j => p.1.1 j + p.2 i * p.1.2 j)))
          (homogeneousHadamardDegreeQuery hr L))

/-- For a fixed node `i`, the queried point `u + αᵢ v` is uniform, so the unscaled
disagreement probability at node `i` equals the disagreement probability of `g` with the honest
encoding of `f` at a uniform point and query. -/
theorem weightedLowDegreeUnscaledTermError_eventProb_eq
    {ι : Type*} {c t r : ℕ} [Fintype (ι → F)] [Fintype F] [Algebra (ZMod 2) F]
    [Nonempty (Fin (c + 2) ↪ F)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) (i : Fin (c + 2)) :
    Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
          (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode
            (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
            (homogeneousHadamardDegreeQuery hr p.2)) =
      Probability.eventProb (fun p : (ι → F) × HomogeneousHadamardQuery t =>
        g p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode (basis.repr (f p.1))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
  let e :
      ((((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
        HomogeneousHadamardQuery t) ≃
        (((ι → F) × HomogeneousHadamardQuery t) ×
          ((ι → F) × (Fin (c + 2) ↪ F))) :=
    { toFun := fun p => ((p.1.1.1, p.2), (p.1.1.2, p.1.2))
      invFun := fun p => (((p.1.1, p.2.1), p.2.2), p.1.2)
      left_inv := by intro p; cases p; rfl
      right_inv := by intro p; cases p; rfl }
  let E : ((ι → F) × HomogeneousHadamardQuery t) ×
      ((ι → F) × (Fin (c + 2) ↪ F)) → Prop :=
    fun p =>
      g (p.1.1 + (p.2.2 i) • p.2.1)
        (homogeneousHadamardDegreeQuery hr p.1.2) ≠
        degreeHadamardEncode (basis.repr (f (p.1.1 + (p.2.2 i) • p.2.1)))
          (homogeneousHadamardDegreeQuery hr p.1.2)
  calc
    Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
          (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode
            (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
            (homogeneousHadamardDegreeQuery hr p.2)) =
        Probability.eventProb (fun p => E (e p)) := by rfl
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_comp_equiv e E
    _ = Probability.eventProb (fun p : (ι → F) × HomogeneousHadamardQuery t =>
        g p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
          degreeHadamardEncode (basis.repr (f p.1))
            (homogeneousHadamardDegreeQuery hr p.2)) := by
      simpa [E] using (PCP.DFKRS.DHK.eventProb_add_shift_eq
        (V := (ι → F) × HomogeneousHadamardQuery t)
        (Rest := (ι → F) × (Fin (c + 2) ↪ F))
        (fun p => ((p.2 i) • p.1, 0))
        (fun p =>
          g p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode (basis.repr (f p.1))
              (homogeneousHadamardDegreeQuery hr p.2)))

/-- Half the rejection probability of the field-valued weighted test is at most the rejection
probability of the binary test on `g` plus `c + 2` times the probability that `g` disagrees with
the honest degree-Hadamard encoding of `f` at a uniform point and query. -/
theorem weightedLowDegreeFieldReject_half_le_binaryAdd_lineError_eventProb
    {ι : Type*} {c t r : ℕ} [Fintype (ι → F)] [Fintype F] [Algebra (ZMod 2) F]
    [Nonempty (Fin (c + 2) ↪ F)]
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hr : 1 ≤ r)
    (g : (ι → F) → DegreeHadamardQuery t r → ZMod 2)
    (f : (ι → F) → F) :
    (1 / 2 : ℝ) * Probability.eventProb (fun p :
        ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤
      Probability.eventProb (fun p :
        (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
          HomogeneousHadamardQuery t =>
        weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
        (c + 2 : ℝ) * Probability.eventProb (fun p :
          (ι → F) × HomogeneousHadamardQuery t =>
          g p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode (basis.repr (f p.1))
              (homogeneousHadamardDegreeQuery hr p.2)) := by
  calc
    (1 / 2 : ℝ) * Probability.eventProb (fun p :
        ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤
        Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
          ∑ i : Fin (c + 2), Probability.eventProb (fun p :
            (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
              HomogeneousHadamardQuery t =>
            g (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)
              (homogeneousHadamardDegreeQuery hr
                (homogeneousHadamardQueryFieldMul basis
                  (weightedBarycentricCoefficient p.1.2 i) p.2)) ≠
              degreeHadamardEncode
                (basis.repr (f (fun j => p.1.1.1 j + p.1.2 i * p.1.1.2 j)))
                (homogeneousHadamardDegreeQuery hr
                  (homogeneousHadamardQueryFieldMul basis
                    (weightedBarycentricCoefficient p.1.2 i) p.2))) :=
      weightedLowDegreeFieldReject_half_le_binaryAddTermErrors_eventProb basis hr g f
    _ = Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
        ∑ i : Fin (c + 2), Probability.eventProb (fun p :
          (ι → F) × HomogeneousHadamardQuery t =>
          g p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode (basis.repr (f p.1))
              (homogeneousHadamardDegreeQuery hr p.2)) := by
      congr 1
      apply Finset.sum_congr rfl
      intro i _
      rw [weightedLowDegreeTermError_eventProb_eq_unscaled basis hr g f i,
        weightedLowDegreeUnscaledTermError_eventProb_eq basis hr g f i]
    _ = Probability.eventProb (fun p :
          (((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F)) ×
            HomogeneousHadamardQuery t =>
          weightedLowDegreeBinaryTestValue basis hr p.1.2 g p.1.1.1 p.1.1.2 p.2 ≠ 0) +
        (c + 2 : ℝ) * Probability.eventProb (fun p :
          (ι → F) × HomogeneousHadamardQuery t =>
          g p.1 (homogeneousHadamardDegreeQuery hr p.2) ≠
            degreeHadamardEncode (basis.repr (f p.1))
              (homogeneousHadamardDegreeQuery hr p.2)) := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      push_cast
      ring

/-- An injective tuple of `n + 1` field elements is the same as an injective tuple `a` of `n`
elements together with a further element outside the image of `a`. The weighted test is
conditioned on its first `c + 1` nodes through this equivalence. -/
def splitNodeEmbeddingEquiv (n : ℕ) :
    (Fin (n + 1) ↪ F) ≃ Σ a : Fin n ↪ F, {x : F // ∀ i, x ≠ a i} where
  toFun alpha :=
    ⟨⟨fun i => alpha i.castSucc,
        fun i j h => Fin.castSucc_inj.mp (alpha.injective h)⟩,
      ⟨alpha (Fin.last n), by
        intro i h
        have hindex : Fin.last n = i.castSucc := alpha.injective h
        exact (Fin.castSucc_ne_last i) hindex.symm⟩⟩
  invFun p :=
    let f : Fin (n + 1) → F := Fin.lastCases p.2.1 p.1
    ⟨f, by
      intro i j hij
      refine (@Fin.lastCases n
        (fun i => ∀ {j : Fin (n + 1)}, f i = f j → i = j)
        ?_ ?_ i) (j := j) hij
      · intro j hij
        refine (@Fin.lastCases n
          (fun j => f (Fin.last n) = f j → Fin.last n = j)
          ?_ ?_ j) hij
        · intro _
          rfl
        · intro j hij
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim (p.2.2 j hij)
      · intro i j hij
        refine (@Fin.lastCases n
          (fun j => f i.castSucc = f j → i.castSucc = j)
          ?_ ?_ j) hij
        · intro hij
          simp only [f, Fin.lastCases_last, Fin.lastCases_castSucc] at hij
          exact False.elim (p.2.2 i hij.symm)
        · intro j hij
          simp only [f, Fin.lastCases_castSucc] at hij
          exact congrArg Fin.castSucc (p.1.injective hij)⟩
  left_inv alpha := by
    apply Function.Embedding.ext
    intro i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · change Fin.lastCases (alpha (Fin.last n)) (fun i => alpha i.castSucc)
        (Fin.last n) = alpha (Fin.last n)
      rw [Fin.lastCases_last]
    · change Fin.lastCases (alpha (Fin.last n)) (fun i => alpha i.castSucc)
        j.castSucc = alpha j.castSucc
      rw [Fin.lastCases_castSucc]
  right_inv p := by
    rcases p with ⟨a, x, hx⟩
    let a' : Fin n ↪ F := ⟨fun i => Fin.lastCases x a i.castSucc, by
      intro i j hij
      simp only [Fin.lastCases_castSucc] at hij
      exact a.injective hij⟩
    let x' : {y : F // ∀ i, y ≠ a' i} := ⟨Fin.lastCases x a (Fin.last n), by
      intro i h
      simp only [Fin.lastCases_last, a', Fin.lastCases_castSucc] at h
      exact hx i h⟩
    change (⟨a', x'⟩ : Σ a : Fin n ↪ F, {x : F // ∀ i, x ≠ a i}) =
      (⟨a, ⟨x, hx⟩⟩ : Σ a : Fin n ↪ F, {x : F // ∀ i, x ≠ a i})
    have ha : a' = a := by
      apply Function.Embedding.ext
      intro i
      change Fin.lastCases x a i.castSucc = a i
      rw [Fin.lastCases_castSucc]
    apply Sigma.ext ha
    refine (eqRec_heq (φ := fun b : Fin n ↪ F => {y : F // ∀ i, y ≠ b i}) ha x').symm.trans ?_
    apply heq_of_eq
    apply Subtype.ext
    have coe_eqRec {b b' : Fin n ↪ F} (h : b = b')
        (z : {y : F // ∀ i, y ≠ b i}) :
        ((Eq.recOn h z : {y : F // ∀ i, y ≠ b' i}) : F) = z := by
      cases h
      rfl
    calc
      ((Eq.recOn ha x' : {y : F // ∀ i, y ≠ a i}) : F) = x' := coe_eqRec ha x'
      _ = x := by
        change Fin.lastCases x a (Fin.last n) = x
        rw [Fin.lastCases_last]

/-- The weighted test on a univariate function `h`: the coefficient of `X^(c+1)` in the
interpolant through the `c + 2` values `h(αᵢ)`. -/
def weightedUnivariateTestValue {c : ℕ} (alpha : Fin (c + 2) ↪ F)
    (h : F → F) : F :=
  (Lagrange.interpolate Finset.univ alpha (fun i => h (alpha i))).coeff (c + 1)

/-- The first `c + 1` nodes of a weighted-test sample. -/
def weightedPrefixNodes {c : ℕ} (alpha : Fin (c + 2) ↪ F) : Fin (c + 1) ↪ F :=
  Fin.castSuccEmb.trans alpha

/-- The degree-`c` interpolant of the first `c + 1` sampled values. -/
def weightedPrefixInterpolation {c : ℕ} (alpha : Fin (c + 2) ↪ F)
    (h : F → F) : Polynomial F :=
  Lagrange.interpolate Finset.univ (weightedPrefixNodes alpha)
    (fun i => h (weightedPrefixNodes alpha i))

/-- The prefix interpolant agrees with every value used to define it. -/
theorem weightedPrefixInterpolation_eval_at_prefix {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (h : F → F) (i : Fin (c + 1)) :
    (weightedPrefixInterpolation alpha h).eval (alpha i.castSucc) = h (alpha i.castSucc) := by
  exact Lagrange.eval_interpolate_at_node
    (fun i => h (weightedPrefixNodes alpha i))
    (Fin.castSuccEmb.trans alpha).injective.injOn (Finset.mem_univ _)

local instance : DecidableEq F := Classical.decEq F

/-- The field values occupied by an ordered injective node tuple. -/
def weightedNodeSet {n : ℕ} [Fintype F] (a : Fin n ↪ F) : Finset F :=
  Finset.univ.image a

omit [Field F] in
/-- An injective tuple of `n` nodes occupies exactly `n` field values. -/
theorem weightedNodeSet_card {n : ℕ} [Fintype F] (a : Fin n ↪ F) :
    (weightedNodeSet a).card = n := by
  unfold weightedNodeSet
  rw [Finset.card_image_of_injective _ a.injective, Finset.card_univ]
  simp

/-- The field values occupied by a weighted-test interpolation prefix. -/
def weightedPrefixNodeSet {c : ℕ} [Fintype F]
    (alpha : Fin (c + 2) ↪ F) : Finset F :=
  weightedNodeSet (weightedPrefixNodes alpha)

/-- The set where a univariate function agrees with a polynomial. -/
def weightedAgreementSet [Fintype F] (h : F → F) (p : Polynomial F) : Finset F :=
  Finset.univ.filter fun x => h x = p.eval x

/-- The complementary set where a univariate function disagrees with a
polynomial. -/
def weightedDisagreementSet [Fintype F] (h : F → F) (p : Polynomial F) : Finset F :=
  Finset.univ.filter fun x => h x ≠ p.eval x

/-- Agreement and disagreement with a polynomial partition a finite line. -/
theorem weightedAgreementCard_add_disagreementCard [Fintype F]
    (h : F → F) (p : Polynomial F) :
    (weightedAgreementSet h p).card + (weightedDisagreementSet h p).card = Fintype.card F := by
  simpa only [weightedAgreementSet, weightedDisagreementSet, Finset.card_univ] using
    Finset.card_filter_add_card_filter_not (s := Finset.univ) (p := fun x : F => h x = p.eval x)

/-- The agreement points of the prefix interpolant outside the prefix nodes number at most
`|agree(h, p)| - (c + 1)`, for any polynomial `p` with at least as many agreements with `h` as
the prefix interpolant. The prefix nodes themselves are `c + 1` agreement points. -/
theorem weightedPrefixConditionalAgreementCard_le {c : ℕ} [Fintype F]
    (alpha : Fin (c + 2) ↪ F) (h : F → F) (p : Polynomial F)
    (hmax : (weightedAgreementSet h (weightedPrefixInterpolation alpha h)).card ≤
      (weightedAgreementSet h p).card) :
    (weightedAgreementSet h (weightedPrefixInterpolation alpha h) \
      weightedPrefixNodeSet alpha).card ≤
      (weightedAgreementSet h p).card - (c + 1) := by
  have hsubset : weightedPrefixNodeSet alpha ⊆
      weightedAgreementSet h (weightedPrefixInterpolation alpha h) := by
    intro x hx
    rw [weightedPrefixNodeSet, weightedNodeSet, Finset.mem_image] at hx
    rcases hx with ⟨i, -, rfl⟩
    simp only [weightedAgreementSet, Finset.mem_filter, Finset.mem_univ, true_and]
    exact (weightedPrefixInterpolation_eval_at_prefix alpha h i).symm
  have hcard : (weightedPrefixNodeSet alpha).card = c + 1 := by
    exact weightedNodeSet_card (weightedPrefixNodes alpha)
  calc
    (weightedAgreementSet h (weightedPrefixInterpolation alpha h) \
        weightedPrefixNodeSet alpha).card =
        (weightedAgreementSet h (weightedPrefixInterpolation alpha h)).card -
          (weightedPrefixNodeSet alpha).card := Finset.card_sdiff_of_subset hsubset
    _ ≤ (weightedAgreementSet h p).card - (weightedPrefixNodeSet alpha).card :=
      Nat.sub_le_sub_right hmax _
    _ = (weightedAgreementSet h p).card - (c + 1) := by rw [hcard]

/-- A polynomial of degree at most `c` with the largest number of agreements with `h`. It is
used only in the soundness analysis, not as a proof oracle. -/
noncomputable def weightedNearestDegreePolynomial [Fintype F] (c : ℕ)
    (h : F → F) : Polynomial.degreeLT F (c + 1) :=
  let _ : Finite (Polynomial.degreeLT F (c + 1)) :=
    Finite.of_equiv (Fin (c + 1) → F) (Polynomial.degreeLTEquiv F (c + 1)).symm
  Classical.choose (Finite.exists_max fun p : Polynomial.degreeLT F (c + 1) =>
    (weightedAgreementSet h p.1).card)

/-- `weightedNearestDegreePolynomial c h` has at least as many agreements with `h` as any
polynomial of degree at most `c`. -/
theorem weightedNearestDegreePolynomial_agreement_card_le [Fintype F]
    (c : ℕ) (h : F → F) (p : Polynomial.degreeLT F (c + 1)) :
    (weightedAgreementSet h p.1).card ≤
      (weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card := by
  let _ : Finite (Polynomial.degreeLT F (c + 1)) :=
    Finite.of_equiv (Fin (c + 1) → F) (Polynomial.degreeLTEquiv F (c + 1)).symm
  exact Classical.choose_spec (Finite.exists_max fun p : Polynomial.degreeLT F (c + 1) =>
    (weightedAgreementSet h p.1).card) p

/-- If `|F| > c + 1`, the nearest degree-`c` polynomial agrees with `h` on at least `c + 1`
points. -/
theorem weightedNearestDegreePolynomial_agreement_card_ge {c : ℕ} [Fintype F]
    (h : F → F) (hroom : c + 1 < Fintype.card F) :
    c + 1 ≤ (weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card := by
  let a : Fin (c + 1) ↪ F :=
    (Fin.castLEEmb (Nat.le_of_lt hroom)).trans (Fintype.equivFin F).symm.toEmbedding
  have hsubset : weightedNodeSet a ⊆
      weightedAgreementSet h (Lagrange.interpolate Finset.univ a (fun i => h (a i))) := by
    intro y hy
    rw [weightedNodeSet, Finset.mem_image] at hy
    rcases hy with ⟨i, -, rfl⟩
    rw [weightedAgreementSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      (Lagrange.eval_interpolate_at_node (fun i => h (a i)) a.injective.injOn
        (Finset.mem_univ _)).symm⟩
  have hpref : c + 1 ≤
      (weightedAgreementSet h (Lagrange.interpolate Finset.univ a (fun i => h (a i)))).card := by
    calc
      c + 1 = (weightedNodeSet a).card := (weightedNodeSet_card a).symm
      _ ≤ (weightedAgreementSet h
          (Lagrange.interpolate Finset.univ a (fun i => h (a i)))).card :=
        Finset.card_le_card hsubset
  let p : Polynomial.degreeLT F (c + 1) :=
    ⟨Lagrange.interpolate Finset.univ a (fun i => h (a i)), by
      rw [Polynomial.mem_degreeLT]
      simpa using Lagrange.degree_interpolate_lt (s := Finset.univ)
        (fun i => h (a i)) a.injective.injOn⟩
  have hnearest := weightedNearestDegreePolynomial_agreement_card_le c h p
  exact hpref.trans (by simpa [p] using hnearest)

/-- The prefix interpolant as an element of `Polynomial.degreeLT F (c + 1)`. -/
def weightedPrefixInterpolationDegreeLT {c : ℕ} [Fintype F]
    (alpha : Fin (c + 2) ↪ F) (h : F → F) : Polynomial.degreeLT F (c + 1) :=
  ⟨weightedPrefixInterpolation alpha h, by
    rw [Polynomial.mem_degreeLT]
    simpa [weightedPrefixInterpolation, weightedPrefixNodes] using
      Lagrange.degree_interpolate_lt (s := Finset.univ)
        (fun i => h ((Fin.castSuccEmb.trans alpha) i))
        (Fin.castSuccEmb.trans alpha).injective.injOn⟩

/-- The agreement points of the prefix interpolant outside the prefix nodes number at most
`|agree(h, p*)| - (c + 1)`, where `p*` is the nearest degree-`c` polynomial. -/
theorem weightedPrefixConditionalAgreementCard_le_nearest {c : ℕ} [Fintype F]
    (alpha : Fin (c + 2) ↪ F) (h : F → F) :
    (weightedAgreementSet h (weightedPrefixInterpolation alpha h) \
      weightedPrefixNodeSet alpha).card ≤
      (weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) := by
  apply weightedPrefixConditionalAgreementCard_le
  simpa [weightedPrefixInterpolationDegreeLT] using
    weightedNearestDegreePolynomial_agreement_card_le c h
      (weightedPrefixInterpolationDegreeLT alpha h)

omit [Field F] in
/-- Given `c + 1` distinct nodes, exactly `|F| - (c + 1)` field elements remain for the final
node. -/
theorem weightedOutsideNodeCard {c : ℕ} [Fintype F]
    (a : Fin (c + 1) ↪ F) :
    Fintype.card {x : F // ∀ i, x ≠ a i} = Fintype.card F - (c + 1) := by
  let e : {x : F // ∀ i, x ≠ a i} ≃ {x : F // ¬ x ∈ weightedNodeSet a} :=
    Equiv.subtypeEquivRight fun x => by
      constructor
      · intro hx hmem
        rw [weightedNodeSet, Finset.mem_image] at hmem
        rcases hmem with ⟨i, -, hi⟩
        exact hx i hi.symm
      · intro hx i hi
        apply hx
        rw [weightedNodeSet, Finset.mem_image]
        exact ⟨i, Finset.mem_univ _, hi.symm⟩
  calc
    Fintype.card {x : F // ∀ i, x ≠ a i} =
        Fintype.card {x : F // ¬ x ∈ weightedNodeSet a} := Fintype.card_congr e
    _ = Fintype.card F - Fintype.card {x : F // x ∈ weightedNodeSet a} := by
      rw [Fintype.card_subtype_compl (p := fun x : F => x ∈ weightedNodeSet a)]
    _ = Fintype.card F - (weightedNodeSet a).card := by
      rw [Fintype.card_of_subtype] ; simp
    _ = Fintype.card F - (c + 1) := by rw [weightedNodeSet_card]

/-- The weighted test accepts the node tuple `α` exactly when `h(α_{c+1})` agrees with the
interpolant of `h` at the first `c + 1` nodes. -/
theorem weightedUnivariateTestValue_eq_zero_iff_prefix_agrees_last {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (h : F → F) :
    weightedUnivariateTestValue alpha h = 0 ↔
      h (alpha (Fin.last (c + 1))) =
        (weightedPrefixInterpolation alpha h).eval (alpha (Fin.last (c + 1))) := by
  let p := Lagrange.interpolate Finset.univ alpha (fun i => h (alpha i))
  let pPrefix := weightedPrefixInterpolation alpha h
  have hpdegree : p.degree < (↑(c + 2) : WithBot ℕ) := by
    simpa [p] using Lagrange.degree_interpolate_lt (s := Finset.univ)
      (fun i => h (alpha i)) alpha.injective.injOn
  have hpPrefixDegree : pPrefix.degree < (↑(c + 1) : WithBot ℕ) := by
    simpa [pPrefix, weightedPrefixInterpolation, weightedPrefixNodes] using
      Lagrange.degree_interpolate_lt (s := Finset.univ)
        (fun i => h ((Fin.castSuccEmb.trans alpha) i))
        (Fin.castSuccEmb.trans alpha).injective.injOn
  constructor
  · intro hzero
    have hcoeff : p.coeff (c + 1) = 0 := by
      simpa [weightedUnivariateTestValue, p] using hzero
    have hpdegree' : p.degree < (↑(c + 1) : WithBot ℕ) := by
      rw [Polynomial.degree_lt_iff_coeff_zero]
      intro m hm
      by_cases hlast : m = c + 1
      · subst m
        exact hcoeff
      · have hlarge : c + 2 ≤ m := by omega
        exact (Polynomial.degree_lt_iff_coeff_zero p (c + 2)).mp hpdegree m hlarge
    have hpEqPrefix : p = pPrefix := by
      apply Lagrange.eq_interpolate_of_eval_eq
        (r := fun i => h (weightedPrefixNodes alpha i))
        (v := weightedPrefixNodes alpha)
        (Fin.castSuccEmb.trans alpha).injective.injOn
      · simpa using hpdegree'
      · intro i hi
        exact Lagrange.eval_interpolate_at_node (fun i => h (alpha i))
          alpha.injective.injOn (Finset.mem_univ _)
    have hlast := Lagrange.eval_interpolate_at_node (fun i => h (alpha i))
      alpha.injective.injOn (i := Fin.last (c + 1)) (Finset.mem_univ _)
    calc
      h (alpha (Fin.last (c + 1))) = p.eval (alpha (Fin.last (c + 1))) := hlast.symm
      _ = pPrefix.eval (alpha (Fin.last (c + 1))) := by rw [hpEqPrefix]
  · intro hagrees
    have hpPrefixEq : pPrefix = p := by
      apply Lagrange.eq_interpolate_of_eval_eq
        (r := fun i => h (alpha i)) (v := alpha) alpha.injective.injOn
      · simpa using hpPrefixDegree.trans
          (show (↑(c + 1) : WithBot ℕ) < ↑(c + 2) by
            exact_mod_cast (by omega : c + 1 < c + 2))
      · intro i hi
        refine Fin.lastCases ?_ (fun j => ?_) i
        · simpa [pPrefix] using hagrees.symm
        · exact Lagrange.eval_interpolate_at_node
            (fun i => h (weightedPrefixNodes alpha i))
            (Fin.castSuccEmb.trans alpha).injective.injOn (Finset.mem_univ _)
    change p.coeff (c + 1) = 0
    rw [← hpPrefixEq]
    exact (Polynomial.degree_lt_iff_coeff_zero pPrefix (c + 1)).mp hpPrefixDegree _ le_rfl

/-- The node tuple obtained by appending an element `x` outside the image of `a` to the
prefix `a`: the inverse of `splitNodeEmbeddingEquiv`. -/
def weightedNodeCompletion {c : ℕ} (a : Fin (c + 1) ↪ F)
    (x : {x : F // ∀ i, x ≠ a i}) : Fin (c + 2) ↪ F :=
  (splitNodeEmbeddingEquiv (F := F) (c + 1)).symm ⟨a, x⟩

omit [Field F] in
/-- Completing a prefix with an outside node places that node in the final
coordinate. -/
theorem weightedNodeCompletion_last {c : ℕ}
    (a : Fin (c + 1) ↪ F) (x : {x : F // ∀ i, x ≠ a i}) :
    weightedNodeCompletion a x (Fin.last (c + 1)) = x := by
  let alpha := weightedNodeCompletion a x
  have hsplit : splitNodeEmbeddingEquiv (F := F) (c + 1) alpha = ⟨a, x⟩ := by
    exact (splitNodeEmbeddingEquiv (F := F) (c + 1)).apply_symm_apply ⟨a, x⟩
  simpa [alpha, splitNodeEmbeddingEquiv] using
    congrArg (fun p : Σ b : Fin (c + 1) ↪ F, {y : F // ∀ i, y ≠ b i} => p.2.1) hsplit

omit [Field F] in
/-- Completing a prefix preserves every prefix coordinate. -/
theorem weightedPrefixNodes_completion {c : ℕ}
    (a : Fin (c + 1) ↪ F) (x : {x : F // ∀ i, x ≠ a i}) :
    weightedPrefixNodes (weightedNodeCompletion a x) = a := by
  let alpha := weightedNodeCompletion a x
  have hsplit : splitNodeEmbeddingEquiv (F := F) (c + 1) alpha = ⟨a, x⟩ := by
    exact (splitNodeEmbeddingEquiv (F := F) (c + 1)).apply_symm_apply ⟨a, x⟩
  apply Function.Embedding.ext
  intro i
  have hi := congrArg
    (fun p : Σ b : Fin (c + 1) ↪ F, {y : F // ∀ i, y ≠ b i} => p.1 i) hsplit
  change alpha i.castSucc = a i
  change alpha i.castSucc = a i at hi
  exact hi

omit [Field F] in
/-- Splitting an ordered node tuple and then completing its prefix recovers
the original tuple exactly. -/
theorem weightedNodeCompletion_splitNodeEmbeddingEquiv {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) :
    weightedNodeCompletion
      ((splitNodeEmbeddingEquiv (F := F) (c + 1) alpha).1)
      ((splitNodeEmbeddingEquiv (F := F) (c + 1) alpha).2) = alpha := by
  change (splitNodeEmbeddingEquiv (F := F) (c + 1)).symm
      (splitNodeEmbeddingEquiv (F := F) (c + 1) alpha) = alpha
  exact (splitNodeEmbeddingEquiv (F := F) (c + 1)).symm_apply_apply alpha

/-- The probability of an event of the weighted test value is the same under the uniform
distribution on node tuples and under its image by `splitNodeEmbeddingEquiv`, a prefix and an
outside final node. -/
theorem weightedUnivariateTestValue_eventProb_eq_sigma {c : ℕ} [Fintype F]
    (h : F → F) (P : F → Prop) :
    Probability.eventProb (fun alpha : Fin (c + 2) ↪ F => P (weightedUnivariateTestValue alpha h)) =
      Probability.eventProb (fun s : Σ a : Fin (c + 1) ↪ F, {x : F // ∀ i, x ≠ a i} =>
        P (weightedUnivariateTestValue (weightedNodeCompletion s.1 s.2) h)) := by
  let e := splitNodeEmbeddingEquiv (F := F) (c + 1)
  let E : (Σ a : Fin (c + 1) ↪ F, {x : F // ∀ i, x ≠ a i}) → Prop :=
    fun s => P (weightedUnivariateTestValue (weightedNodeCompletion s.1 s.2) h)
  calc
    Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
        P (weightedUnivariateTestValue alpha h)) =
        Probability.eventProb (fun alpha : Fin (c + 2) ↪ F => E (e alpha)) := by
      apply congrArg Probability.eventProb
      funext alpha
      dsimp [E, e]
      rw [weightedNodeCompletion_splitNodeEmbeddingEquiv]
    _ = Probability.eventProb E := PCP.DFKRS.DHK.eventProb_comp_equiv e E

/-- The rejection probability of the weighted test computed on (prefix, final node) pairs
through `splitNodeEmbeddingEquiv`. -/
theorem weightedUnivariateTestReject_eventProb_eq_sigma {c : ℕ} [Fintype F]
    (h : F → F) :
    Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
      weightedUnivariateTestValue alpha h ≠ 0) =
      Probability.eventProb (fun s : Σ a : Fin (c + 1) ↪ F, {x : F // ∀ i, x ≠ a i} =>
        weightedUnivariateTestValue (weightedNodeCompletion s.1 s.2) h ≠ 0) := by
  exact weightedUnivariateTestValue_eventProb_eq_sigma h (fun x => x ≠ 0)

/-- If, for every prefix of `c + 1` distinct nodes, the test accepts with probability at most
`δ` over the final node, then it accepts with probability at most `δ` over uniform node
tuples. -/
theorem weightedSigmaAccept_eventProb_le_of_fiber {c : ℕ} [Fintype F]
    (h : F → F) {δ : ℝ} (hroom : c + 1 < Fintype.card F)
    (hfiber : ∀ a : Fin (c + 1) ↪ F,
      Probability.eventProb (fun x : {x : F // ∀ i, x ≠ a i} =>
        weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0) ≤ δ) :
    Probability.eventProb (fun s : Σ a : Fin (c + 1) ↪ F, {x : F // ∀ i, x ≠ a i} =>
      weightedUnivariateTestValue (weightedNodeCompletion s.1 s.2) h = 0) ≤ δ := by
  let a0 : Fin (c + 1) ↪ F :=
    (Fin.castLEEmb (Nat.le_of_lt hroom)).trans (Fintype.equivFin F).symm.toEmbedding
  have houtside0 : Nonempty {x : F // ∀ i, x ≠ a0 i} := by
    rw [← Fintype.card_pos_iff, weightedOutsideNodeCard]
    omega
  have hsample : Nonempty (Σ a : Fin (c + 1) ↪ F, {x : F // ∀ i, x ≠ a i}) :=
    ⟨a0, Classical.choice houtside0⟩
  have hdenom : 0 < ∑ a : Fin (c + 1) ↪ F,
      (Fintype.card {x : F // ∀ i, x ≠ a i} : ℝ) := by
    rw [← Nat.cast_sum, ← Fintype.card_sigma]
    exact_mod_cast (Fintype.card_pos_iff.mpr hsample)
  have hfiberMul : ∀ a : Fin (c + 1) ↪ F,
      (∑ x : {x : F // ∀ i, x ≠ a i},
        if weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0 then (1 : ℝ) else 0) ≤
        δ * (Fintype.card {x : F // ∀ i, x ≠ a i} : ℝ) := by
    intro a
    have hcard : 0 < (Fintype.card {x : F // ∀ i, x ≠ a i} : ℝ) := by
      rw [weightedOutsideNodeCard]
      exact_mod_cast Nat.sub_pos_of_lt hroom
    have hbound := hfiber a
    unfold Probability.eventProb Probability.avg at hbound
    rw [div_le_iff₀ hcard] at hbound
    exact hbound
  unfold Probability.eventProb Probability.avg
  rw [Fintype.sum_sigma, Fintype.card_sigma]
  push_cast
  apply (div_le_iff₀ hdenom).mpr
  calc
    (∑ i : Fin (c + 1) ↪ F,
      ∑ j : {x : F // ∀ k, x ≠ i k},
        if weightedUnivariateTestValue (weightedNodeCompletion i j) h = 0 then (1 : ℝ) else 0) ≤
        ∑ i : Fin (c + 1) ↪ F, δ * (Fintype.card {x : F // ∀ k, x ≠ i k} : ℝ) := by
      exact Finset.sum_le_sum fun i _ => hfiberMul i
    _ = δ * ∑ i : Fin (c + 1) ↪ F, (Fintype.card {x : F // ∀ k, x ≠ i k} : ℝ) := by
      rw [Finset.mul_sum]

theorem weightedUnivariateTestValue_splitNodeEmbeddingEquiv_symm_eq_zero_iff {c : ℕ}
    (a : Fin (c + 1) ↪ F) (x : {x : F // ∀ i, x ≠ a i}) (h : F → F) :
    weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0 ↔
      h (x : F) =
        (Lagrange.interpolate Finset.univ a (fun i => h (a i))).eval (x : F) := by
  let alpha := weightedNodeCompletion a x
  have hlast : alpha (Fin.last (c + 1)) = x := weightedNodeCompletion_last a x
  have hprefix : weightedPrefixNodes alpha = a := weightedPrefixNodes_completion a x
  change weightedUnivariateTestValue alpha h = 0 ↔ _
  rw [weightedUnivariateTestValue_eq_zero_iff_prefix_agrees_last]
  rw [hlast]
  simp only [weightedPrefixInterpolation, hprefix]

/-- For a fixed prefix `a`, the final nodes on which the test accepts correspond bijectively to
the agreement points of the prefix interpolant outside the prefix. -/
def weightedCompletedNodeAcceptanceEquiv {c : ℕ} [Fintype F]
    (a : Fin (c + 1) ↪ F) (h : F → F) :
    {x : {x : F // ∀ i, x ≠ a i} //
      weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0} ≃
      {y : F // y ∈ weightedAgreementSet h
        (Lagrange.interpolate Finset.univ a (fun i => h (a i))) \
        weightedNodeSet a} where
  toFun x :=
    ⟨x.1.1, by
      rw [Finset.mem_sdiff]
      constructor
      · rw [weightedAgreementSet, Finset.mem_filter]
        exact ⟨Finset.mem_univ _,
          (weightedUnivariateTestValue_splitNodeEmbeddingEquiv_symm_eq_zero_iff a x.1 h).mp x.2⟩
      · intro hx
        rw [weightedNodeSet, Finset.mem_image] at hx
        rcases hx with ⟨i, -, hi⟩
        exact x.1.2 i hi.symm⟩
  invFun y := by
    have hy := Finset.mem_sdiff.mp y.2
    refine ⟨⟨y.1, by
      intro i hi
      apply hy.2
      unfold weightedNodeSet
      rw [Finset.mem_image]
      exact ⟨i, Finset.mem_univ _, hi.symm⟩⟩, by
      apply (weightedUnivariateTestValue_splitNodeEmbeddingEquiv_symm_eq_zero_iff a _ h).mpr
      exact (Finset.mem_filter.mp hy.1).2⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv y := by
    apply Subtype.ext
    rfl

/-- The number of accepting final-node samples is exactly the number of
prefix-interpolant agreement points outside the prefix. -/
theorem weightedCompletedNodeAcceptanceCard {c : ℕ} [Fintype F]
    (a : Fin (c + 1) ↪ F) (h : F → F) :
    (Finset.univ.filter fun x : {x : F // ∀ i, x ≠ a i} =>
      weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0).card =
      (weightedAgreementSet h
        (Lagrange.interpolate Finset.univ a (fun i => h (a i))) \
        weightedNodeSet a).card := by
  calc
    (Finset.univ.filter fun x : {x : F // ∀ i, x ≠ a i} =>
        weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0).card =
        Fintype.card {x : {x : F // ∀ i, x ≠ a i} //
          weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0} :=
      Fintype.card_subtype _ |>.symm
    _ = Fintype.card {y : F // y ∈ weightedAgreementSet h
        (Lagrange.interpolate Finset.univ a (fun i => h (a i))) \
        weightedNodeSet a} :=
      Fintype.card_congr (weightedCompletedNodeAcceptanceEquiv a h)
    _ = (weightedAgreementSet h
        (Lagrange.interpolate Finset.univ a (fun i => h (a i))) \
        weightedNodeSet a).card := by
      rw [Fintype.card_subtype]
      congr 1
      ext x
      simp

/-- For a fixed prefix, the number of accepting final nodes is at most
`|agree(h, p*)| - (c + 1)`, where `p*` is the nearest degree-`c` polynomial. -/
theorem weightedPrefixAgreementOutsideCard_le_nearest {c : ℕ} [Fintype F]
    (a : Fin (c + 1) ↪ F) (h : F → F)
    (hroom : c + 1 < Fintype.card F) :
    (weightedAgreementSet h
      (Lagrange.interpolate Finset.univ a (fun i => h (a i))) \
      weightedNodeSet a).card ≤
      (weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) := by
  have houtside : Nonempty {x : F // ∀ i, x ≠ a i} := by
    rw [← Fintype.card_pos_iff, weightedOutsideNodeCard]
    omega
  let x := Classical.choice houtside
  let alpha := weightedNodeCompletion a x
  have hprefix : weightedPrefixNodes alpha = a := weightedPrefixNodes_completion a x
  have hbound := weightedPrefixConditionalAgreementCard_le_nearest alpha h
  simpa [weightedPrefixInterpolation, weightedPrefixNodeSet, hprefix] using hbound

/-- For a fixed prefix, the test accepts with probability at most
`(|agree(h, p*)| - (c + 1)) / (|F| - (c + 1))` over the final node, where `p*` is the nearest
degree-`c` polynomial. -/
theorem weightedCompletedNodeAccept_eventProb_le {c : ℕ} [Fintype F]
    (a : Fin (c + 1) ↪ F) (h : F → F)
    (hroom : c + 1 < Fintype.card F) :
    Probability.eventProb (fun x : {x : F // ∀ i, x ≠ a i} =>
      weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0) ≤
      (((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) : ℕ) : ℝ) /
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) := by
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div, weightedCompletedNodeAcceptanceCard,
    weightedOutsideNodeCard]
  exact div_le_div_of_nonneg_right
    (by exact_mod_cast weightedPrefixAgreementOutsideCard_le_nearest a h hroom)
    (Nat.cast_nonneg _)

/-- For a fixed prefix, the test rejects with probability at least
`|disagree(h, p*)| / (|F| - (c + 1))` over the final node, where `p*` is the nearest degree-`c`
polynomial. -/
theorem weightedCompletedNodeReject_eventProb_ge_nearestDisagreement {c : ℕ} [Fintype F]
    (a : Fin (c + 1) ↪ F) (h : F → F)
    (hroom : c + 1 < Fintype.card F) :
    ((weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) /
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) ≤
      1 - Probability.eventProb (fun x : {x : F // ∀ i, x ≠ a i} =>
        weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0) := by
  have hprefixSubset : weightedNodeSet a ⊆
      weightedAgreementSet h (Lagrange.interpolate Finset.univ a (fun i => h (a i))) := by
    intro y hy
    rw [weightedNodeSet, Finset.mem_image] at hy
    rcases hy with ⟨i, -, rfl⟩
    rw [weightedAgreementSet, Finset.mem_filter]
    exact ⟨Finset.mem_univ _,
      (Lagrange.eval_interpolate_at_node (fun i => h (a i)) a.injective.injOn
        (Finset.mem_univ _)).symm⟩
  have hprefixAgreement : c + 1 ≤
      (weightedAgreementSet h (Lagrange.interpolate Finset.univ a (fun i => h (a i)))).card := by
    calc
      c + 1 = (weightedNodeSet a).card := (weightedNodeSet_card a).symm
      _ ≤ (weightedAgreementSet h
          (Lagrange.interpolate Finset.univ a (fun i => h (a i)))).card :=
        Finset.card_le_card hprefixSubset
  have hnearest :
      (weightedAgreementSet h (Lagrange.interpolate Finset.univ a (fun i => h (a i)))).card ≤
        (weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card := by
    let p : Polynomial.degreeLT F (c + 1) :=
      ⟨Lagrange.interpolate Finset.univ a (fun i => h (a i)), by
        rw [Polynomial.mem_degreeLT]
        simpa using Lagrange.degree_interpolate_lt (s := Finset.univ)
          (fun i => h (a i)) a.injective.injOn⟩
    simpa [p] using weightedNearestDegreePolynomial_agreement_card_le c h p
  have hnearestAgreement : c + 1 ≤
      (weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card :=
    hprefixAgreement.trans hnearest
  have haccept := weightedCompletedNodeAccept_eventProb_le a h hroom
  have hpartition := weightedAgreementCard_add_disagreementCard h
    (weightedNearestDegreePolynomial c h).1
  have hdenom : 0 < ((Fintype.card F - (c + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hroom
  have haccept' :
      Probability.eventProb (fun x : {x : F // ∀ i, x ≠ a i} =>
        weightedUnivariateTestValue (weightedNodeCompletion a x) h = 0) *
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) ≤
        ((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) : ℕ) := by
    apply (le_div_iff₀ hdenom).mp
    simpa only using haccept
  apply (div_le_iff₀ hdenom).mpr
  have hcastAgreement :
      (((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) : ℕ) : ℝ) =
        ((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) - (c + 1 : ℝ) := by
    rw [Nat.cast_sub hnearestAgreement]
    norm_num
  have hcastDenom :
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) = (Fintype.card F : ℝ) - (c + 1 : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hroom)]
    norm_num
  have hcastPartition :
      ((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) +
        (weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card = Fintype.card F := by
    exact_mod_cast hpartition
  rw [hcastAgreement, hcastDenom] at haccept'
  rw [hcastDenom]
  linarith

/-- The acceptance bound of `weightedCompletedNodeAccept_eventProb_le`, averaged over all
prefixes: it holds for uniform node tuples. -/
theorem weightedUnivariateTestAccept_eventProb_le_nearest {c : ℕ} [Fintype F]
    (h : F → F) (hroom : c + 1 < Fintype.card F) :
    Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
      weightedUnivariateTestValue alpha h = 0) ≤
      (((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) : ℕ) : ℝ) /
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) := by
  rw [weightedUnivariateTestValue_eventProb_eq_sigma h (fun x => x = 0)]
  apply weightedSigmaAccept_eventProb_le_of_fiber h hroom
  intro a
  exact weightedCompletedNodeAccept_eventProb_le a h hroom

/-- Univariate soundness of the barycentric test: `|disagree(h, p*)| / (|F| - (c + 1))` is at
most the rejection probability over uniform tuples of `c + 2` distinct nodes, where `p*` is the
nearest degree-`c` polynomial. -/
theorem weightedUnivariateTestReject_eventProb_ge_nearestDisagreement {c : ℕ} [Fintype F]
    (h : F → F) (hroom : c + 1 < Fintype.card F) :
    ((weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) /
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) ≤
      Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
        weightedUnivariateTestValue alpha h ≠ 0) := by
  let a : Fin (c + 1) ↪ F :=
    (Fin.castLEEmb (Nat.le_of_lt hroom)).trans (Fintype.equivFin F).symm.toEmbedding
  have houtside : Nonempty {x : F // ∀ i, x ≠ a i} := by
    rw [← Fintype.card_pos_iff, weightedOutsideNodeCard]
    omega
  have hsample : Nonempty (Fin (c + 2) ↪ F) :=
    ⟨weightedNodeCompletion a (Classical.choice houtside)⟩
  have hcomplement := @Probability.eventProb_not_eq_one_sub (Fin (c + 2) ↪ F) _ hsample
    (fun alpha => weightedUnivariateTestValue alpha h = 0)
  rw [show (fun alpha : Fin (c + 2) ↪ F =>
      weightedUnivariateTestValue alpha h ≠ 0) =
      fun alpha => ¬ weightedUnivariateTestValue alpha h = 0 from rfl,
    hcomplement]
  have haccept := weightedUnivariateTestAccept_eventProb_le_nearest h hroom
  have hnearestAgreement := weightedNearestDegreePolynomial_agreement_card_ge h hroom
  have hpartition := weightedAgreementCard_add_disagreementCard h
    (weightedNearestDegreePolynomial c h).1
  have hdenom : 0 < ((Fintype.card F - (c + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hroom
  have haccept' :
      Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
        weightedUnivariateTestValue alpha h = 0) *
        ((Fintype.card F - (c + 1) : ℕ) : ℝ) ≤
        ((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) : ℕ) := by
    apply (le_div_iff₀ hdenom).mp
    simpa only using haccept
  apply (div_le_iff₀ hdenom).mpr
  have hcastAgreement :
      (((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card - (c + 1) : ℕ) : ℝ) =
        ((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) - (c + 1 : ℝ) := by
    rw [Nat.cast_sub hnearestAgreement]
    norm_num
  have hcastDenom :
      ((Fintype.card F - (c + 1) : ℕ) : ℝ) = (Fintype.card F : ℝ) - (c + 1 : ℝ) := by
    rw [Nat.cast_sub (Nat.le_of_lt hroom)]
    norm_num
  have hcastPartition :
      ((weightedAgreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) +
        (weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card = Fintype.card F := by
    exact_mod_cast hpartition
  rw [hcastAgreement, hcastDenom] at haccept'
  rw [hcastDenom]
  linarith

/-- The fraction of points where `h` differs from its nearest degree-`c` polynomial is at most
`(q - c - 1)/q` times the rejection probability of the barycentric test, `q = |F|`. -/
theorem weightedUnivariateNearest_eventProb_le_reject {c : ℕ} [Fintype F]
    (h : F → F) (hroom : c + 1 < Fintype.card F) :
    Probability.eventProb (fun x : F =>
      h x ≠ (weightedNearestDegreePolynomial c h).1.eval x) ≤
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
          weightedUnivariateTestValue alpha h ≠ 0) := by
  rw [PCP.DFKRS.DHK.eventProb_eq_card_filter_div]
  change ((weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) /
      (Fintype.card F : ℝ) ≤ _
  have hglobal := weightedUnivariateTestReject_eventProb_ge_nearestDisagreement h hroom
  have hdenom : 0 < ((Fintype.card F - (c + 1) : ℕ) : ℝ) := by
    exact_mod_cast Nat.sub_pos_of_lt hroom
  have hglobal' :
      ((weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) ≤
        Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
          weightedUnivariateTestValue alpha h ≠ 0) *
          ((Fintype.card F - (c + 1) : ℕ) : ℝ) := by
    exact (div_le_iff₀ hdenom).mp hglobal
  have hfield : 0 < (Fintype.card F : ℝ) := by
    exact_mod_cast Fintype.card_pos
  apply (div_le_iff₀ hfield).mpr
  calc
    ((weightedDisagreementSet h (weightedNearestDegreePolynomial c h).1).card : ℝ) ≤
        Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
          weightedUnivariateTestValue alpha h ≠ 0) *
          ((Fintype.card F - (c + 1) : ℕ) : ℝ) := hglobal'
    _ = (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
          weightedUnivariateTestValue alpha h ≠ 0) * (Fintype.card F : ℝ) := by
      field_simp

/-- The line table assigning to each line its nearest degree-`c` univariate polynomial. It is
used only in the soundness analysis, as the line table supplied to the lines-table soundness
theorem `PCP.ALMSS.almss_strong_unconditional`. -/
noncomputable def weightedNearestLineOracle {m c : ℕ} [Fintype F]
    (f : (Fin m → F) → F) : PCP.ALMSS.LineOracle F m :=
  fun uv => (weightedNearestDegreePolynomial c
    (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t))).1

/-- Every entry of `weightedNearestLineOracle` has degree at most `c`. -/
theorem weightedNearestLineOracle_degreeLE {m c : ℕ} [Fintype F]
    (f : (Fin m → F) → F) :
    PCP.ALMSS.OracleDegreeLE (weightedNearestLineOracle (c := c) f) c := by
  intro uv
  change (weightedNearestDegreePolynomial c
    (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t))).1.natDegree ≤ c
  by_cases hzero : (weightedNearestDegreePolynomial c
      (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t))).1 = 0
  · simp [hzero]
  · apply Polynomial.natDegree_le_of_degree_le
    rw [Polynomial.degree_eq_natDegree hzero]
    have hdegree := (weightedNearestDegreePolynomial c
      (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t))).2
    rw [Polynomial.mem_degreeLT, Polynomial.degree_eq_natDegree hzero] at hdegree
    have hnat : (weightedNearestDegreePolynomial c
        (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t))).1.natDegree < c + 1 := by
      exact_mod_cast hdegree
    exact_mod_cast Nat.le_of_lt_succ hnat

/-- The line-failure rate of `weightedNearestLineOracle` is at most `(q - c - 1)/q` times the
rejection probability of the barycentric test on a uniform line, by averaging
`weightedUnivariateNearest_eventProb_le_reject` over lines. -/
theorem weightedNearestLineOracle_lineFailRate_le_weightedReject
    {m c : ℕ} [Fintype F] (f : (Fin m → F) → F)
    (hroom : c + 1 < Fintype.card F) :
    PCP.ALMSS.lineFailRate f (weightedNearestLineOracle (c := c) f) ≤
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  unfold PCP.ALMSS.lineFailRate
  rw [Probability.eventProb_prod_eq_avg_right, Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.avg (fun uv : (Fin m → F) × (Fin m → F) =>
        Probability.eventProb (fun t : F =>
          (weightedNearestLineOracle (c := c) f uv).eval t ≠
            f (PCP.ALMSS.lineMap uv.1 uv.2 t))) ≤
        Probability.avg (fun uv : (Fin m → F) × (Fin m → F) =>
          (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
              weightedLowDegreeTestValue alpha f uv.1 uv.2 ≠ 0)) := by
      apply Probability.avg_le_avg
      intro uv
      change Probability.eventProb (fun t : F =>
        (weightedNearestLineOracle (c := c) f uv).eval t ≠
          f (PCP.ALMSS.lineMap uv.1 uv.2 t)) ≤
        (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
            weightedUnivariateTestValue alpha
              (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t)) ≠ 0)
      simpa only [weightedNearestLineOracle, ne_comm] using
        weightedUnivariateNearest_eventProb_le_reject
          (fun t => f (PCP.ALMSS.lineMap uv.1 uv.2 t)) hroom
    _ = (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.avg (fun uv : (Fin m → F) × (Fin m → F) =>
          Probability.eventProb (fun alpha : Fin (c + 2) ↪ F =>
            weightedLowDegreeTestValue alpha f uv.1 uv.2 ≠ 0)) := by
      rw [Probability.avg_mul_left]

/-- Soundness of the barycentric test (the corrected Lemma 3.3, `ERRATA.md` E139): if
`100000 (c + 1)³ ≤ |F|` and `ε = (q - c - 1)/q · Pr[reject] ≤ 10⁻⁵`, then `f` differs from some
polynomial of total degree at most `c` on at most a `2ε` fraction of points. The proof applies
`PCP.ALMSS.almss_strong_unconditional` to `weightedNearestLineOracle`. -/
theorem weightedLowDegreeTest_soundness {m c : ℕ} [Fintype F]
    (f : (Fin m → F) → F)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤ 1 / 100000) :
    ∃ Q : MvPolynomial (Fin m) F,
      Q.totalDegree ≤ c ∧
        Probability.eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x Q) ≤
          2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) × (Fin (c + 2) ↪ F) =>
              weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  obtain ⟨Q, hQdegree, hQdist⟩ := PCP.ALMSS.almss_strong_unconditional c f hfield
    (weightedNearestLineOracle (c := c) f)
    (weightedNearestLineOracle_degreeLE (c := c) f) (by
      calc
        PCP.ALMSS.lineFailRate f (weightedNearestLineOracle (c := c) f) ≤
            (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
              Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) × (Fin (c + 2) ↪ F) =>
                weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) :=
          weightedNearestLineOracle_lineFailRate_le_weightedReject f hroom
        _ ≤ 1 / 100000 := hsmall)
  refine ⟨Q, hQdegree, ?_⟩
  calc
    Probability.eventProb (fun x : Fin m → F => f x ≠ MvPolynomial.eval x Q) =
        PCP.ALMSS.dist f (fun x => MvPolynomial.eval x Q) := rfl
    _ ≤ 2 * PCP.ALMSS.lineFailRate f (weightedNearestLineOracle (c := c) f) := hQdist
    _ ≤ 2 *
        ((((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) × (Fin (c + 2) ↪ F) =>
            weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0)) := by
      exact mul_le_mul_of_nonneg_left
        (weightedNearestLineOracle_lineFailRate_le_weightedReject f hroom) (by norm_num)
    _ = 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((Fin m → F) × (Fin m → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
      ring

/-- The equivalence `(Fin n → F) ≃ (ι → F)` induced by `e : ι ≃ Fin n`. -/
def coordinateFunctionEquiv {ι : Type*} {n : ℕ} (e : ι ≃ Fin n) :
    (Fin n → F) ≃ (ι → F) where
  toFun x i := x (e i)
  invFun x j := x (e.symm j)
  left_inv x := by
    funext j
    simp
  right_inv x := by
    funext i
    simp

/-- The weighted-test rejection probability is unchanged by reindexing a
finite coordinate set to `Fin n`. -/
theorem weightedLowDegreeTest_eventProb_reindex {ι : Type} {n c : ℕ} [Fintype ι]
    [DecidableEq ι] [Fintype F] (e : ι ≃ Fin n) (f : (ι → F) → F) :
    Probability.eventProb (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
      weightedLowDegreeTestValue p.2
        (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) =
      Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
        weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  let ePoint := coordinateFunctionEquiv (F := F) e
  let eSample := (ePoint.prodCongr ePoint).prodCongr (Equiv.refl (Fin (c + 2) ↪ F))
  let E : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) → Prop := fun p =>
    weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0
  have hevent : (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
      weightedLowDegreeTestValue p.2
        (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) =
      fun p => E (eSample p) := by
    funext p
    change (weightedLowDegreeTestValue p.2
      (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 ≠ 0) =
      (weightedLowDegreeTestValue p.2 f
        (coordinateFunctionEquiv e p.1.1) (coordinateFunctionEquiv e p.1.2) ≠ 0)
    rw [show weightedLowDegreeTestValue p.2
        (fun x : Fin n → F => f (coordinateFunctionEquiv e x)) p.1.1 p.1.2 =
        weightedLowDegreeTestValue p.2 f
          (coordinateFunctionEquiv e p.1.1) (coordinateFunctionEquiv e p.1.2) by
          unfold weightedLowDegreeTestValue coordinateFunctionEquiv
          congr 3]
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv eSample E]

/-- Reindexing coordinates and renaming variables preserves the pointwise
error probability between a function and a multivariate polynomial. -/
theorem coordinatePolynomial_eventProb_reindex {ι : Type} {n : ℕ} [Fintype ι]
    [DecidableEq ι] [Fintype F] (e : ι ≃ Fin n) (f : (ι → F) → F)
    (Q : MvPolynomial (Fin n) F) :
    Probability.eventProb (fun x : Fin n → F =>
      f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) =
      Probability.eventProb (fun w : ι → F => f w ≠
        MvPolynomial.eval w (MvPolynomial.rename e.symm Q)) := by
  let ePoint := coordinateFunctionEquiv (F := F) e
  let E : (ι → F) → Prop := fun w => f w ≠
    MvPolynomial.eval w (MvPolynomial.rename e.symm Q)
  have hevent : (fun x : Fin n → F =>
      f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) =
      fun x => E (ePoint x) := by
    funext x
    change (f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) =
      (f (coordinateFunctionEquiv e x) ≠
        MvPolynomial.eval (coordinateFunctionEquiv e x)
          (MvPolynomial.rename e.symm Q))
    rw [MvPolynomial.eval_rename]
    congr 1
    apply congrArg (fun y : Fin n → F => MvPolynomial.eval y Q)
    funext j
    simp [coordinateFunctionEquiv]
  rw [hevent, PCP.DFKRS.DHK.eventProb_comp_equiv ePoint E]

/-- `weightedLowDegreeTest_soundness` for functions on `ι → F`, for any finite `ι` with
`ι ≃ Fin n`; the polynomial has variables indexed by `ι`. -/
theorem weightedLowDegreeTest_soundness_of_equiv {ι : Type} {n c : ℕ}
    [Fintype ι] [DecidableEq ι] [Fintype F] (e : ι ≃ Fin n) (f : (ι → F) → F)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (hsmall :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) ≤ 1 / 100000) :
      ∃ P : MvPolynomial ι F,
      P.totalDegree ≤ c ∧
        Probability.eventProb (fun w : ι → F => f w ≠ MvPolynomial.eval w P) ≤
          2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
            Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
              weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
  let f' : (Fin n → F) → F := fun x => f (coordinateFunctionEquiv e x)
  have hsmall' :
      (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
        Probability.eventProb (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
          weightedLowDegreeTestValue p.2 f' p.1.1 p.1.2 ≠ 0) ≤ 1 / 100000 := by
    dsimp [f']
    have hreindex := weightedLowDegreeTest_eventProb_reindex (c := c) e f
    simp only [ne_eq] at hreindex ⊢
    rw [hreindex]
    exact hsmall
  obtain ⟨Q, hQdegree, hQdist⟩ := weightedLowDegreeTest_soundness
    (F := F) (m := n) (c := c) f' hroom hfield hsmall'
  refine ⟨MvPolynomial.rename e.symm Q, ?_, ?_⟩
  · simpa only [MvPolynomial.renameEquiv_apply] using
      MvPolynomial.totalDegree_renameEquiv e.symm Q |>.le.trans hQdegree
  · calc
      Probability.eventProb (fun w : ι → F => f w ≠
          MvPolynomial.eval w (MvPolynomial.rename e.symm Q)) =
          Probability.eventProb (fun x : Fin n → F =>
            f (coordinateFunctionEquiv e x) ≠ MvPolynomial.eval x Q) := by
        rw [coordinatePolynomial_eventProb_reindex e f Q]
      _ ≤ 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun p : ((Fin n → F) × (Fin n → F)) × (Fin (c + 2) ↪ F) =>
            weightedLowDegreeTestValue p.2 f' p.1.1 p.1.2 ≠ 0) := hQdist
      _ = 2 * (((Fintype.card F - (c + 1) : ℕ) : ℝ) / (Fintype.card F : ℝ)) *
          Probability.eventProb (fun p : ((ι → F) × (ι → F)) × (Fin (c + 2) ↪ F) =>
            weightedLowDegreeTestValue p.2 f p.1.1 p.1.2 ≠ 0) := by
        rw [weightedLowDegreeTest_eventProb_reindex (c := c) e f]

/-- Perfect completeness of the barycentric test: if `f` restricted to the line `u + t v` is a
polynomial of degree at most `c` in `t`, the test value is `0` for every node tuple. -/
theorem weightedLowDegreeTestValue_eq_zero_of_line {ι : Type*} {c : ℕ}
    (alpha : Fin (c + 2) ↪ F) (f : (ι → F) → F) (u v : ι → F)
    (p : Polynomial F) (hp : p.natDegree ≤ c)
    (hline : ∀ t, f (fun j => u j + t * v j) = p.eval t) :
    weightedLowDegreeTestValue alpha f u v = 0 := by
  unfold weightedLowDegreeTestValue
  rw [show (fun i => f (fun j => u j + alpha i * v j)) =
      fun i => p.eval (alpha i) from funext fun i => hline (alpha i)]
  have hdegree : p.degree < (Finset.univ : Finset (Fin (c + 2))).card := by
    calc
      p.degree ≤ ↑p.natDegree := Polynomial.degree_le_natDegree
      _ < ↑(c + 2) := by
        exact_mod_cast (lt_of_le_of_lt hp (by omega : c < c + 2))
      _ = ↑(Finset.univ : Finset (Fin (c + 2))).card := by simp
  have heq : Lagrange.interpolate Finset.univ alpha (fun i => p.eval (alpha i)) = p := by
    symm
    exact Lagrange.eq_interpolate alpha.injective.injOn hdegree
  rw [heq]
  exact Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)

end

end
end PCP.ABSSW
