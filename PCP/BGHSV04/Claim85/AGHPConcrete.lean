import PCP.BGHSV04.Claim85.AGHPBinary
import PCP.BGHSV04.Claim85.RepairDensity
import PCP.BGHSV04.Claim85.LineSection
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Claim 8.5: the line sampler built from the binary AGHP generator

This file applies the line-repair bound of Claim 8.5
(`claim85_canonical_line_repair_probability_ge_of_smallBias`) to the binary trace generator of
Alon, Goldreich, Håstad and Peralta (`galoisTraceIndexedDirection`), for Ben-Sasson, Goldreich,
Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter PCPs and Applications to Coding*.

The directions are indexed by the seed pair `K × K` with `K = GaloisField 2 r`, and the
probability space is uniform on `K × K` (a multiset of directions, not its image set); the
small-bias bound is proved on this space. Its size is less than `4 (log |F^m| / λ + 1)^2`, the
squared bound used in Sections 6–8, not the bound printed in Lemma B.1 (`ERRATA.md` E142).

## Main results

* `exists_claim85_indexed_galoisTrace_endpoint`: for a suitable `r` and shift, the generator is
  `λ`-biased, never zero, and the repair event of Claim 8.5 has probability at least `1 - δ/4` over
  the canonical lines.
* `exists_claim85_indexed_galoisTrace_canonicalCarrier_bound`: the number of canonical lines
  (`canonicalLineCarrier`, one basepoint per line of each direction) is less than
  `4 (log |F^m| / λ + 1)^2 · |F|^(m-1)`.
-/

namespace PCP.BGHSV04
section
open PCP.MRLowDegree

open DHK
open PCP.BGHSV04
open PCP.RobustLTC
open scoped BigOperators
open Probability

noncomputable section

/-- The binary AGHP direction sampler: the seed `(a, b) ∈ GaloisField 2 r × GaloisField 2 r` is sent
to the `m · [F : 𝔽₂]` trace coordinates `traceEvaluationDirection a b`, read as a vector of `F^m`
by `binaryCoordinateEquiv` and translated by `shift`. -/
def galoisTraceIndexedDirection
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] (m r : ℕ) (shift : Fin m → F) :
    GaloisField 2 r × GaloisField 2 r → (Fin m → F) :=
  fun ab => binaryCoordinateEquiv (F := F) m
      (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift

/-- **Claim 8.5 with the binary AGHP sampler.** If `F^m` is larger than
`4 (m [F : 𝔽₂] / λ + 1)^2`, there are `r > 0` and a shift such that the seed space
`GaloisField 2 r × GaloisField 2 r` has fewer than `4 (m [F : 𝔽₂] / λ + 1)^2` elements, the sampled
directions are nonzero and `λ`-biased, and, under the parameter hypotheses of
`claim85_canonical_line_repair_probability_ge_of_smallBias`, for every choice of degree-`≤ d`
line polynomials `correctedPoly` that restrict `corrected` to the canonical lines, the local repair
event `claim85LocalRepairEvent` has probability at least `1 - δ/4` over the canonical lines. -/
theorem exists_claim85_indexed_galoisTrace_endpoint
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m : ℕ}
    (actual corrected : (Fin m → F) → F)
    (A B : (Fin m → F) → Prop) (hsub : ∀ x, B x → A x)
    {d : ℕ} {lambda δ δ' : ℝ}
    (hlambda : 0 < lambda) (hdelta : 0 < δ) (hmu : 0 < eventProb A)
    (hglobal : eventProb (fun x => actual x ≠ corrected x) ≤ 1 / 4)
    (hglobal_input : δ' * eventProb A ≤ eventProb B)
    (hdelta_lt : δ < δ') (hdelta'_le_one : δ' ≤ 1)
    (hparam : 419904 * (1 / (Fintype.card F : ℝ) + lambda) /
        (δ ^ 2 * eventProb A) ≤ δ / 12)
    (hproof_param : (1 / (Fintype.card F : ℝ) + lambda) * (1 / 4 : ℝ) /
        (1 / 12 : ℝ) ^ (2 : ℕ) ≤ δ / 12)
    (hdegree_param : ((d + 1 : ℕ) : ℝ) / (Fintype.card F : ℝ) ≤ 1 / 6)
    (hcard : d + 1 ≤ Fintype.card F)
    (hN : 0 < m * Module.finrank (ZMod 2) F)
    (hlarge : 4 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 <
      (Fintype.card (Fin m → F) : ℕ)) :
    ∃ r : ℕ, 0 < r ∧
      ((Fintype.card (GaloisField 2 r × GaloisField 2 r) : ℕ) : ℝ) <
        4 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 ∧
      ∃ shift : Fin m → F,
        ∃ hdir : ∀ ab : GaloisField 2 r × GaloisField 2 r,
            galoisTraceIndexedDirection (F := F) m r shift ab ≠ 0,
          finiteFieldSmallBias
              (galoisTraceIndexedDirection (F := F) m r shift) lambda ∧
            ∀ (correctedPoly : canonicalLineCarrier (F := F)
                (nonzeroDirectionPivot (F := F)
                  (galoisTraceIndexedDirection (F := F) m r shift) hdir) → Polynomial F),
              (∀ (s : canonicalLineCarrier (F := F)
                  (nonzeroDirectionPivot (F := F)
                    (galoisTraceIndexedDirection (F := F) m r shift) hdir)) (t : F),
                (correctedPoly s).eval t = corrected
                  (s.2.1 + subfieldLineMap (K := F) (F := F) m
                    (galoisTraceIndexedDirection (F := F) m r shift s.1) t)) →
              (∀ s, (correctedPoly s).natDegree ≤ d) →
              1 - δ / 4 ≤
                eventProb (fun s : canonicalLineCarrier (F := F)
                    (nonzeroDirectionPivot (F := F)
                      (galoisTraceIndexedDirection (F := F) m r shift) hdir) =>
                  claim85LocalRepairEvent
                    (fun _ t => actual
                      (s.2.1 + subfieldLineMap (K := F) (F := F) m
                        (galoisTraceIndexedDirection (F := F) m r shift s.1) t))
                    correctedPoly
                    (claim85InputRepairDistance
                      (fun s => finiteFieldLineEventDensity (F := F) A
                        (galoisTraceIndexedDirection (F := F) m r shift)
                        (s.1, s.2.1))
                      (fun s => finiteFieldLineEventDensity (F := F) B
                        (galoisTraceIndexedDirection (F := F) m r shift)
                        (s.1, s.2.1)))
                    d (δ' - δ / 324) s) := by
  obtain ⟨r, hr, hseed⟩ :=
    exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget
      (F := F) hN hlambda hlarge
  rcases hseed with ⟨shift, hdir, hsmall, hcard_seed⟩
  refine ⟨r, hr, hcard_seed, shift, hdir, ?_, ?_⟩
  · change finiteFieldSmallBias
        (fun ab : GaloisField 2 r × GaloisField 2 r =>
          binaryCoordinateEquiv (F := F) m
            (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift)
        lambda
    exact hsmall
  intro correctedPoly hpoly hdegree
  exact claim85_canonical_line_repair_probability_ge_of_smallBias
    (actual := actual) (corrected := corrected)
    (direction := galoisTraceIndexedDirection (F := F) m r shift)
    hdir correctedPoly hpoly A B hsub lambda δ δ' hsmall
    (le_of_lt hlambda) hdelta hmu hglobal hglobal_input hdelta_lt
    hdelta'_le_one hdegree hparam hproof_param hdegree_param hcard

/-- With the binary AGHP sampler, there are `r > 0` and a shift for which the sampled directions
are nonzero and `λ`-biased and the number of canonical lines is less than
`4 (m [F : 𝔽₂] / λ + 1)^2 · |F|^(m-1)`. -/
theorem exists_claim85_indexed_galoisTrace_canonicalCarrier_bound
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    [Algebra (ZMod 2) F] {m : ℕ}
    {lambda : ℝ} (hlambda : 0 < lambda)
    (hN : 0 < m * Module.finrank (ZMod 2) F)
    (hlarge : 4 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 <
      (Fintype.card (Fin m → F) : ℕ)) :
    ∃ r : ℕ, 0 < r ∧
      ∃ shift : Fin m → F,
        ∃ hdir : ∀ ab : GaloisField 2 r × GaloisField 2 r,
            galoisTraceIndexedDirection (F := F) m r shift ab ≠ 0,
          finiteFieldSmallBias
              (galoisTraceIndexedDirection (F := F) m r shift) lambda ∧
          ((Fintype.card (canonicalLineCarrier (F := F)
              (nonzeroDirectionPivot (F := F)
                (galoisTraceIndexedDirection (F := F) m r shift) hdir)) : ℕ) : ℝ) <
            4 * ((((m * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 *
              (Fintype.card F : ℝ) ^ (m - 1) := by
  have hm : 0 < m := by
    by_contra hm
    have hm0 : m = 0 := Nat.eq_zero_of_not_pos hm
    subst m
    simp at hN
  obtain ⟨r, hr, shift, hdir, hsmall, hseed⟩ :=
    exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget
      (F := F) hN hlambda hlarge
  refine ⟨r, hr, shift, hdir, ?_, ?_⟩
  · change finiteFieldSmallBias
        (fun ab : GaloisField 2 r × GaloisField 2 r =>
          binaryCoordinateEquiv (F := F) m
            (traceEvaluationDirection (n := m * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift)
        lambda
    exact hsmall
  · have hcarrier := card_canonicalLineCarrier
      (F := F) (Y := GaloisField 2 r × GaloisField 2 r) hm
        (nonzeroDirectionPivot (F := F)
          (galoisTraceIndexedDirection (F := F) m r shift) hdir)
    rw [hcarrier, Nat.cast_mul, Nat.cast_pow]
    exact mul_lt_mul_of_pos_right hseed (by positivity)

end
end
end PCP.BGHSV04
