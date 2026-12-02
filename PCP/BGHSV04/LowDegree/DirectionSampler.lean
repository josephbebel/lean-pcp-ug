import PCP.BGHSV04.LowDegree.TheoremB4
import PCP.BGHSV04.Claim85.AGHPBinary

/-!
# A λ-biased direction sampler for canonical lines in general dimension

In the Main Construct of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of
Proximity*, Theorem B.4 (`PCP.BGHSV04.LowDegree.TheoremB4`) needs a `λ`-biased set `S ⊆ F^m` with
`λ ≤ α/(m log|F|)`, and the canonical lines additionally need every direction to be nonzero
(otherwise the pivot coordinate that parametrizes a line does not exist).  In ambient dimension
one this is `nonzeroScalarDirection`, the nonzero field scalars, whose bias is `1/(|F| - 1)`; that
family is specific to `Fin 1`.

In general dimension the set comes from
`PCP.BGHSV04.exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget`, the construction of
Alon, Goldreich, Håstad and Peralta (AGHP) used in Lemma B.1: a translated trace-evaluation
family over `F^m` with every direction nonzero and index set of size
`< 4(m·log₂|F|/λ + 1)²`, matching Lemma B.1's `(log|F^m|)/λ²` up to constants.

`exists_generalDimension_canonicalLineSampler` gives this as the data the general-dimension
canonical lines and Theorem B.4 use: a finite nonempty index `Y`, a `direction`, a `pivot` with
`direction y (pivot y) ≠ 0`, the small-bias bound, and the size bound.  `fieldBitSize_eq_finrank`
identifies `fieldBitSize F` with `finrank (ZMod 2) F` for a binary field, which turns Theorem B.4's
`λ ≤ α/(m log|F|)` into a statement about the AGHP seed length.

The hypothesis `hlarge` is a numeric condition on `(|F|, m, λ)`: the AGHP index set must fit inside
`F^m`.  It holds for every fixed `m` and `λ` once `|F|` is large enough, since its left side is
polynomial in `log|F|` while `|F^m|` is exponential in it.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- For a finite field of characteristic two, the paper's `log|F|` is the `𝔽₂`-dimension. -/
theorem fieldBitSize_eq_finrank
    (F : Type*) [Field F] [Fintype F] [Algebra (ZMod 2) F] :
    fieldBitSize F = (Module.finrank (ZMod 2) F : ℝ) := by
  have hcard : Fintype.card F = 2 ^ Module.finrank (ZMod 2) F := by
    rw [Module.card_eq_pow_finrank (K := ZMod 2) (V := F), ZMod.card]
  have hcast : ((Fintype.card F : ℕ) : ℝ) = (2 : ℝ) ^ Module.finrank (ZMod 2) F := by
    rw [hcard]
    push_cast
    ring
  unfold fieldBitSize
  rw [hcast, Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  ring

/-- **The general-dimension canonical-line sampler.**

For a binary field `F`, ambient dimension `n + 1` and bias `λ > 0` with
`4((n + 1)·dim F/λ + 1)² < |F^{n+1}|`, there are a finite nonempty index set `Y`, a family of
directions that is `λ`-biased and everywhere nonzero, a pivot coordinate at which each direction is
nonzero, and the Lemma B.1 bound `|Y| < 4((n + 1)·dim F/λ + 1)²` (the `log|S_λ|` part of the paper's
randomness count `log|S_λ| + (m-1)log|F|`).

This is the general-`m` counterpart of `nonzeroScalarDirection` with
`finiteFieldSmallBias_nonzeroScalarDirection` and the pivot `fun _ => 0` of ambient dimension
one. -/
theorem exists_generalDimension_canonicalLineSampler
    {F : Type} [Field F] [Fintype F] [DecidableEq F] [CharP F 2] [Algebra (ZMod 2) F]
    {n : ℕ} {lambda : ℝ}
    (hN : 0 < (n + 1) * Module.finrank (ZMod 2) F)
    (hlambda : 0 < lambda)
    (hlarge :
      4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 <
        (Fintype.card (Fin (n + 1) → F) : ℕ)) :
    ∃ (Y : Type) (_ : Fintype Y) (_ : Nonempty Y)
        (direction : Y → (Fin (n + 1) → F)) (pivot : Y → Fin (n + 1)),
      (∀ y : Y, direction y ≠ 0) ∧
      (∀ y : Y, direction y (pivot y) ≠ 0) ∧
      finiteFieldSmallBias (F := F) direction lambda ∧
      ((Fintype.card Y : ℕ) : ℝ) <
        4 * (((((n + 1) * Module.finrank (ZMod 2) F : ℕ) : ℝ) / lambda) + 1) ^ 2 := by
  classical
  obtain ⟨r, hr, shift, hnonzero, hbias, hcard⟩ :=
    exists_nonzero_galoisTraceEvaluation_basis_of_largeTarget
      (F := F) (m := n + 1) (lambda := lambda) hN hlambda hlarge
  refine ⟨GaloisField 2 r × GaloisField 2 r, inferInstance, inferInstance,
    (fun ab : GaloisField 2 r × GaloisField 2 r =>
      binaryCoordinateEquiv (F := F) (n + 1)
        (traceEvaluationDirection
          (n := (n + 1) * Module.finrank (ZMod 2) F) ab.1 ab.2) + shift),
    nonzeroDirectionPivot (F := F) _ hnonzero, hnonzero, ?_, hbias, hcard⟩
  intro y
  exact nonzeroDirectionPivot_spec (F := F) _ hnonzero y

end

end
end PCP.BGHSV04
