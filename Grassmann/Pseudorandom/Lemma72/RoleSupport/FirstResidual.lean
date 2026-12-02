import Grassmann.Pseudorandom.Lemma72.FinalTermOneIdentification
import Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualColumnReadout
import Grassmann.Pseudorandom.Lemma72.PaperNativeTermOne
import Grassmann.Pseudorandom.Lemma72.SharedRoleTrade
import Grassmann.Pseudorandom.FinePartition.Step1Y.Form18Recoordination

/-!
# Lemma 7.2: the K1 residual shift depends only on the residual role

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of equation (30).  `K₁` is the
block of inputs of `λ₁` that is Fourier-expanded in §7; the *K1 shift* is the `σ` part that the
fourth frequency induces on the `K₁` frequency.  The trade identity `termOneRoleShiftTrade` (in
`Grassmann.Pseudorandom.Lemma72.SharedRoleTrade`) holds for an arbitrary residual-dependent K1
shift

```text
shift : TermOneResidual V σ₃ σ₄ ψ₇ₐ δ₁ → (ClearedK1Index … → V).
```

This file proves that the K1 shift arising in Lemma 7.2 has that shape.

## The paper's statement

Equation (29) displays the first frequency as

```text
V₁ = (S+Q+σ(B,Z),  D+σ(B,Z),  X+N+σ(B,Z),  W+σ(B),  P+σ(B),  Y,  T)
```

Every `σ` occurring in `V₁` is a linear form in `B` and `Z` only, i.e. in the `A₄` and `A₃`
blocks of the fourth frequency, which in Term₁ role coordinates are `residual.B` and
`residual.Z` (`Eq29.PaperFrequency.productEquivTermOneRoles`).  So the induced K1 shift is a
function of the residual role alone, not of the shared role `(W, Y, D)` or of the private-left
role `(Q, N, P, T)`.  `firstResidualK1SourceShift_termOneRoles_eq` states this in the form:
setting the shared and private-left roles to zero does not change the shift.

## Column support

The proof is column by column (`firstResidualK1SourceShift_column_eq_zero`).  On the four clean
`Y` targets it uses the support of `a2SigmaYTail`; on `P₀` and `P₀''` it uses the common-basis
shear of §5.5 Step 1 recorded in `Basis26.NormalForm` for the four `Y`-pivot head blocks (the
Lemma A.2 blocks `A₁`, `A₂`, `A₅`, `A₆`, which have a `y` pivot), together with explicit `A₇`/`A₈`
coordinate readouts; on `P₁` it uses the absorption of `p_{Δ₁}` by `A₈` rows. Here `P₀`, `P₀''`,
`P₁` are the coordinates `p_{Δ₀'}`, `p_{Δ₀''}`, `p_{Δ₁}`.
Only the `A₃` and `A₄` columns remain, as equation (20) requires.

The file ends with `m3TradedRoleLiveFrequency_injective`: after the trade the M₃ role family is
still injective, so the M₃ bound still applies.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

namespace MainTheorem.Eq30

/-- The K1 residual shift at the source level: the `K₁` source frequency induced by a `K₄` source
frequency `fourth` through the `σ` residual of the fourth row
(`MainTheorem.Eq30.fourthK4ResidualAfterThirdShear`), read at the `K₁` targets by
`Eq29.residualShift1`.

`firstResidualLiveShift` is this composed with `dualFrequencyAction k1Map`
(`firstResidualLiveShift_eq_dualFrequencyAction`).  The trade identity `termOneRoleShiftTrade`
is a statement about K1 source frequencies, so it applies to this map. -/
def firstResidualK1SourceShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (fourth : Eq29.ClearedK4Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.delta1Count → V) :
    Eq29.ClearedK1Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V :=
  dualFrequencyAction
    (Eq29.residualShift1 data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count
      (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal))
    fourth

/-- The live K1 shift is the source-level shift pushed through `k1Map` (true by `rfl`). -/
theorem firstResidualLiveShift_eq_dualFrequencyAction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (paper : Eq29.PaperFrequency.Product V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count) :
    MainTheorem.Eq30.firstResidualLiveShift data hnormal paper =
      dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (firstResidualK1SourceShift data hnormal
          (Eq29.PaperFrequency.kSourceFourOfProduct paper).2.2.2) := rfl

/-- The zero shared Term₁ role `(W, Y, D)`. -/
def zeroTermOneShared
    {V : Type v} [AddCommGroup V] (sigma1 sigma2 d0Right : ℕ) :
    Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right where
  W := 0
  Y := 0
  D := 0

/-- The zero private-left Term₁ role `(Q, N, P, T)`. -/
def zeroTermOneLeft
    {V : Type v} [AddCommGroup V] (psi7a delta1 phi5 phi6 : ℕ) :
    Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 where
  Q := 0
  N := 0
  P := 0
  T := 0

/-- **The K1 residual shift as a function of the residual role alone.**

This is the `shift` argument of `termOneRoleShiftTrade`: the paper's `σ(B)` / `σ(B,Z)` of
eq. (29), read at the K1 target coordinates, with the shared and private-left roles set to
zero. -/
def firstResidualRoleShift
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count) :
    Eq29.ClearedK1Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.a7ComplementCount
      data.source.delta1Count → V :=
  firstResidualK1SourceShift data hnormal
    (Eq29.PaperFrequency.kSourceFourOfProduct
      ((Eq29.PaperFrequency.productEquivTermOneRoles V
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count).symm
        (zeroTermOneShared data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.a7ComplementCount,
          zeroTermOneLeft data.source.a7Rank data.source.delta1Count
            data.source.sharedA2.n5 data.source.sharedA2.n6,
          residual))).2.2.2

/-! ### The column reduction

`firstResidualK1SourceShift` is `dualFrequencyAction` of a fixed coefficient map applied to the
K4 source, hence linear in that source.  So the role-support statement reduces to a statement
about the columns of that coefficient map: the K4 basis vectors outside the `A₃`/`A₄` blocks
are sent to zero.
-/

/-- **Column criterion for `dualFrequencyAction`.**

Two frequency assignments induce the same dual frequency if, at every source coordinate, either
they agree or the column of the coefficient map vanishes.  Together with the column-support fact
`firstResidualK1SourceShift_column_eq_zero` this gives
`firstResidualK1SourceShift_termOneRoles_eq`. -/
theorem dualFrequencyAction_congr_of_column
    {κ ι : Type*} [Fintype κ] [DecidableEq κ]
    {V : Type v} [AddCommMonoid V] [Module F2 V]
    (map : (κ → F2) →ₗ[F2] (ι → F2)) (T T' : κ → V)
    (h : ∀ k, T k = T' k ∨ map (Pi.single k 1) = 0) :
    dualFrequencyAction map T = dualFrequencyAction map T' := by
  funext i
  unfold dualFrequencyAction
  refine Finset.sum_congr rfl ?_
  intro k _
  rcases h k with hk | hk
  · rw [hk]
  · rw [hk]
    simp

/-- The two K4 blocks the paper's `σ(B, Z)` is allowed to read: `A₃` (the `Z3`
block, the Term₁ residual role `Z`) and `A₄` (the `B4` block, the residual role
`B`).  Every other K4 block carries a shared or private-left role. -/
def IsResidualK4Column
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a delta1 : ℕ} :
    Eq29.ClearedK4Index sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a
      delta1 → Prop
  | Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr _)))) => True
  | Sum.inl (Sum.inl (Sum.inl (Sum.inr _))) => True
  | _ => False

set_option maxRecDepth 4096 in
/-- The column-support fact: eq. (20) of TR18-006, read column by column.

`Eq29.residualShift1` reads the fourth-row residual at the seven `eq29ClearedK1Target` clean
coordinates `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}`
(`Eq29.firstThreeSection`, first component).  The statement is that the six K4 columns other
than `A₃` and `A₄` contribute nothing there.

## The paper's reason

After §5.5 Steps 1–3 the basis for `rowspan(M₄)` is eq. (20) of TR18-006, and the eight K4
blocks read

```text
A₁  = { a_i + y_j + z_k                                      }   -- no σ
A₂  = { a_i + y_j             + σ(q, w)                      }   -- no p, no y
A₃  = { a_i       + z_k       + σ(p, u)                      }   -- σ(Z): p allowed
A₄  = { a_i                   + σ(v,p,u,q,w) + σ(y_{Φ₁,Φ₅})  }   -- σ(B): p, y allowed
A₅  = {       y_j + z_k                                      }   -- no σ
A₆  = {       y_j             + σ(q, w)                      }   -- no p, no y
A₇a = {             z_k + p_s                                }   -- clean Δ₀' pivot
A₈  = { p_i                   + σ(q)         + σ(v, w)       }   -- clean Δ₁ pivot
```

so `A₁, A₂, A₅, A₆, A₇a, A₈` have zero `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}` component and zero
`y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` component beyond their clean rows, while `A₃` and `A₄` are the
two blocks that keep a `σ(p, …)`, matching eq. (29)'s
`V₁ = (S+Q+σ(B,Z), D+σ(B,Z), X+N+σ(B,Z), W+σ(B), P+σ(B), Y, T)`.

`A₁, A₂, A₅, A₆` are `p`-free by Step 1 of §5.5: "`(v, p, u)` variables can be absorbed into
the pivot `y`-variables".  Each of `Φ₁, Φ₂, Φ₅, Φ₆` supplies a `y`-pivot to exactly one of
those four blocks, so the triangular ambient substitution `y_j ↦ y_j + σ(v, p, u)` removes
their whole `σ(v,p,u)` part at once.  It preserves form (18) because
`rowspan(M₁) = Span(v, p, u, y)`, so the new `y` still spans the same complement.  `A₃` has
only a `z`-pivot (which absorbs `v, q, w`, not `p, u`) and `A₄` has only an `a`-pivot (which
absorbs nothing), which is why those two, and only those, retain a `σ(p, u)`.

## Proof

On the four clean `Y` targets the core sigma vanishes
(`Basis26.FourthRow.a2SigmaCoordinates_apply_clean`), and the only remaining head contribution,
`Basis26.FourthRow.a2SigmaYTail`, is supported on the `A₄` block.  On `P₀ = p_{Δ₀'}` and
`P₀'' = p_{Δ₀''}` the proof uses the Step-1 common-basis shear recorded in
`Basis26.NormalForm`: the four `Y`-pivot head coefficients are evaluated after that shear, with
the clean and `Δ₀`-`p` row laws of
`Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualColumnReadout`.  On `P₁` every head lift
is `A8.absorb`-normalised (`FinePartition.A8.deltaOneProjection_absorb`). -/
theorem firstResidualK1SourceShift_column_eq_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (k : Eq29.ClearedK4Index
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.sharedA2.n5 data.source.sharedA2.n6
      data.source.a7Rank data.source.delta1Count)
    (hk : ¬ IsResidualK4Column k) :
    Eq29.residualShift1 data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6
        data.source.a7Rank data.source.a7ComplementCount
        data.source.delta1Count
        (MainTheorem.Eq30.fourthK4ResidualAfterThirdShear data hnormal)
        (Pi.single k 1) = 0 := by
  classical
  funext target
  simp only [Eq29.residualShift1, Eq29.residualShiftTriple, fourthK4ResidualAfterThirdShear,
    LinearMap.comp_apply]
  change
    data.source.fourthResidualAfterThirdShear A hnormal data.hUsup
        (Sum.elim (Pi.single k 1) 0)
        (eq29ClearedK1Target
          (sigma3 := data.source.sharedA2.n3)
          (sigma4 := data.source.sharedA2.n4) target) = 0
  rw [data.source.fourthResidualAfterThirdShear_eq_fourthSigmaMap
    A hnormal data.hUsup]
  have hdelta0 (delta0 : data.source.sharedA2.qDelta0SplitIndex
      data.source.finePartition) :
      data.source.fourthSigmaMap A hnormal data.hUsup
          (Sum.elim (Pi.single k 1) 0)
          (Sum.inr
            (data.source.privatePLiveIndex (Sum.inl delta0))) = 0 := by
    rcases k with (((((a1 | a2) | a3) | a4) | a5) | a6) | (a7 | d1)
    · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a1))))
      let pivot : FinePartition.Step1.YPivotIndex data.source.sharedA2 :=
        Sum.inl (Sum.inl (Sum.inl a1))
      simpa [head] using
        (fourthSigmaMap_single_yPivotHead_apply_deltaZeroP_eq_zero
          data hnormal head pivot (by
            simp [head, pivot, Basis26.FourthRow.headA2Index,
              Basis26.FourthRow.a2IndexEquivHead,
              FinePartition.Step1.yPivotColumn]) delta0)
    · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
        Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr a2))))
      let pivot : FinePartition.Step1.YPivotIndex data.source.sharedA2 :=
        Sum.inl (Sum.inl (Sum.inr a2))
      simpa [head] using
        (fourthSigmaMap_single_yPivotHead_apply_deltaZeroP_eq_zero
          data hnormal head pivot (by
            simp [head, pivot, Basis26.FourthRow.headA2Index,
              Basis26.FourthRow.a2IndexEquivHead,
              FinePartition.Step1.yPivotColumn]) delta0)
    · exact (hk trivial).elim
    · exact (hk trivial).elim
    · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
        Sum.inl (Sum.inr a5)
      let pivot : FinePartition.Step1.YPivotIndex data.source.sharedA2 :=
        Sum.inl (Sum.inr a5)
      simpa [head] using
        (fourthSigmaMap_single_yPivotHead_apply_deltaZeroP_eq_zero
          data hnormal head pivot (by
            simp [head, pivot, Basis26.FourthRow.headA2Index,
              Basis26.FourthRow.a2IndexEquivHead,
              FinePartition.Step1.yPivotColumn]) delta0)
    · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 := Sum.inr a6
      let pivot : FinePartition.Step1.YPivotIndex data.source.sharedA2 := Sum.inr a6
      simpa [head] using
        (fourthSigmaMap_single_yPivotHead_apply_deltaZeroP_eq_zero
          data hnormal head pivot (by
            simp [head, pivot, Basis26.FourthRow.headA2Index,
              Basis26.FourthRow.a2IndexEquivHead,
              FinePartition.Step1.yPivotColumn]) delta0)
    · exact fourthSigmaMap_single_a7Range_apply_deltaZeroP_eq_zero
        data hnormal a7 delta0
    · exact fourthSigmaMap_single_deltaOne_apply_deltaZeroP_eq_zero
        data hnormal d1 delta0
  rcases target with yTarget | ((p0 | p0pp) | p1)
  · have hy (clean : CleanKAYZCopiesIndex
        data.source.sharedA2.n1 data.source.sharedA2.n2
        data.source.sharedA2.n3 data.source.sharedA2.n4
        data.source.sharedA2.n5 data.source.sharedA2.n6) :
        data.source.fourthSigmaMap A hnormal data.hUsup
          (Sum.elim (Pi.single k 1) 0) (Sum.inl clean) = 0 := by
      rcases k with (((((a1 | a2) | a3) | a4) | a5) | a6) | (a7 | d1)
      · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
          Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a1))))
        apply fourthSigmaMap_single_head_apply_clean_eq_zero_of_yTail
          data hnormal head clean
        simp [head, Basis26.FourthRow.headA2Index,
          Basis26.FourthRow.a2IndexEquivHead,
          Basis26.FourthRow.a2SigmaYTail]
      · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
          Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr a2))))
        apply fourthSigmaMap_single_head_apply_clean_eq_zero_of_yTail
          data hnormal head clean
        simp [head, Basis26.FourthRow.headA2Index,
          Basis26.FourthRow.a2IndexEquivHead,
          Basis26.FourthRow.a2SigmaYTail]
      · exact (hk trivial).elim
      · exact (hk trivial).elim
      · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 :=
          Sum.inl (Sum.inr a5)
        apply fourthSigmaMap_single_head_apply_clean_eq_zero_of_yTail
          data hnormal head clean
        simp [head, Basis26.FourthRow.headA2Index,
          Basis26.FourthRow.a2IndexEquivHead,
          Basis26.FourthRow.a2SigmaYTail]
      · let head : Basis26.FourthRow.HeadIndex data.source.sharedA2 := Sum.inr a6
        apply fourthSigmaMap_single_head_apply_clean_eq_zero_of_yTail
          data hnormal head clean
        simp [head, Basis26.FourthRow.headA2Index,
          Basis26.FourthRow.a2IndexEquivHead,
          Basis26.FourthRow.a2SigmaYTail]
      · exact fourthSigmaMap_single_a7Range_apply_clean_eq_zero
          data hnormal a7 clean
      · exact fourthSigmaMap_single_deltaOne_apply_clean_eq_zero
          data hnormal d1 clean
    rcases yTarget with ((y1 | y2) | y5) | y6
    · exact hy (cleanKAYZ_Y1Index y1)
    · exact hy (cleanKAYZ_Y2Index y2)
    · exact hy (cleanKAYZ_Y5Index y5)
    · exact hy (cleanKAYZ_Y6Index y6)
  · simpa [eq29ClearedK1Target, Basis26.Source.privatePLiveIndex] using
      hdelta0 (Sum.inl p0)
  · simpa [eq29ClearedK1Target, Basis26.Source.privatePLiveIndex] using
      hdelta0 (Sum.inr p0pp)
  · simpa [eq29ClearedK1Target, data.source.deltaOneIndexEquiv_eq] using
      (fourthSigmaMap_k4_deltaOneP_eq_zero A hnormal data.hUsup data.source
        (Pi.single k 1) (data.source.deltaOneIndexEquiv.symm p1))

/-- The K1 residual shift does not see the shared role `(W, Y, D)` or the private-left role
`(Q, N, P, T)`: replacing both by zero leaves it unchanged.

This is the shape `termOneRoleShiftTrade` requires of its `shift` argument, and it is the
paper's reading of eq. (29): every `σ` in `V₁` is `σ(B)` or `σ(B,Z)`, a linear form in the
`A₄` and `A₃` blocks of the fourth frequency, which are `residual.B` and `residual.Z`.

The proof applies `dualFrequencyAction_congr_of_column` with the column-support fact
`firstResidualK1SourceShift_column_eq_zero`: every shared and private-left K4 column vanishes
at the seven `eq29ClearedK1Target` coordinates. -/
theorem firstResidualK1SourceShift_termOneRoles_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count) :
    firstResidualK1SourceShift data hnormal
        (Eq29.PaperFrequency.kSourceFourOfProduct
          ((Eq29.PaperFrequency.productEquivTermOneRoles V
            data.source.sharedA2.n1 data.source.sharedA2.n2
            data.source.sharedA2.n3 data.source.sharedA2.n4
            data.source.sharedA2.n5 data.source.sharedA2.n6
            data.source.a7Rank data.source.a7ComplementCount
            data.source.delta1Count).symm
            (shared, left, residual))).2.2.2 =
      firstResidualRoleShift data hnormal residual := by
  classical
  refine dualFrequencyAction_congr_of_column _ _ _ ?_
  intro k
  by_cases hk : IsResidualK4Column k
  · left
    revert hk
    rcases k with (((((j | j) | j) | j) | j) | j) | (j | j) <;> intro hk <;>
      first
        | rfl
        | exact absurd hk not_false
  · exact Or.inr (firstResidualK1SourceShift_column_eq_zero data hnormal k hk)

/-- The live-coordinate form of
`firstResidualK1SourceShift_termOneRoles_eq`: the whole K1 gap at a Term₁ role
triple is `k1Map` applied to a shift that depends only on the residual role. -/
theorem firstResidualLiveShift_termOneRoles_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (shared : Eq29.ClearedFrequency.TermOneShared V
      data.source.sharedA2.n1 data.source.sharedA2.n2
      data.source.a7ComplementCount)
    (left : Eq29.ClearedFrequency.TermOneLeft V
      data.source.a7Rank data.source.delta1Count
      data.source.sharedA2.n5 data.source.sharedA2.n6)
    (residual : Eq29.PaperFrequency.TermOneResidual V
      data.source.sharedA2.n3 data.source.sharedA2.n4
      data.source.a7Rank data.source.delta1Count) :
    MainTheorem.Eq30.firstResidualLiveShift data hnormal
        ((Eq29.PaperFrequency.productEquivTermOneRoles V
          data.source.sharedA2.n1 data.source.sharedA2.n2
          data.source.sharedA2.n3 data.source.sharedA2.n4
          data.source.sharedA2.n5 data.source.sharedA2.n6
          data.source.a7Rank data.source.a7ComplementCount
          data.source.delta1Count).symm (shared, left, residual)) =
      dualFrequencyAction (Basis26.FirstRow.k1Map data)
        (firstResidualRoleShift data hnormal residual) := by
  rw [firstResidualLiveShift_eq_dualFrequencyAction data hnormal,
    firstResidualK1SourceShift_termOneRoles_eq data hnormal shared left
      residual]

/-! ### The traded M₃ family still satisfies the M₃ bound -/

/-- A shared-role translation depending on the residual role is injective on
`(shared, residual)` pairs (it is a bijection: each translation is an involution over `F₂` and
the residual component is unchanged). -/
theorem sharedRoleTradeMap_injective
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (u : Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right) :
    Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 =>
        (sharedRoleTranslateEquiv (u p.2) p.1, p.2)) := by
  rintro ⟨shared, residual⟩ ⟨shared', residual'⟩ h
  have hres : residual = residual' := congrArg Prod.snd h
  subst hres
  have hsh :
      sharedRoleTranslateEquiv (u residual) shared =
        sharedRoleTranslateEquiv (u residual) shared' :=
    congrArg Prod.fst h
  exact Prod.ext ((sharedRoleTranslateEquiv (u residual)).injective hsh) rfl

/-- The traded M₃ role family is still injective.

The M₃ bound `avg_avg_sum_thirdHoistedConditionalSquareMass_le_zoomAvgSq` is proved by
`sum_comp_injective_le_sum_univ` on the family `p ↦ m3RoleLiveFrequency data hnormal p.1 p.2`:
a Bessel bound over distinct frequencies, not a Parseval identity over the residual roles.  The
traded family is the original family precomposed with a bijection of the index, hence still
injective, so the same step gives the same bound `‖f_{=i}‖₂²` after the trade of
`termOneRoleShiftTrade`. -/
theorem m3TradedRoleLiveFrequency_injective
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (hnormal :
      ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
    (u : Eq29.PaperFrequency.TermOneResidual V
        data.HN.carriers.sigma3 data.HN.carriers.sigma4
        data.HN.carriers.psi7a data.HN.carriers.delta1 →
      Eq29.ClearedFrequency.TermOneShared V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.d0Right) :
    Function.Injective
      (fun p : Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right ×
          Eq29.PaperFrequency.TermOneResidual V
            data.HN.carriers.sigma3 data.HN.carriers.sigma4
            data.HN.carriers.psi7a data.HN.carriers.delta1 =>
        MainTheorem.Eq30.m3RoleLiveFrequency data
          (sharedRoleTranslateEquiv (u p.2) p.1) p.2) := by
  intro p q h
  have hpair :
      (sharedRoleTranslateEquiv (u p.2) p.1, p.2) =
        (sharedRoleTranslateEquiv (u q.2) q.1, q.2) :=
    MainTheorem.Eq30.m3RoleLiveFrequency_injective data hnormal h
  exact sharedRoleTradeMap_injective u hpair

end MainTheorem.Eq30

end Grassmann.Pseudorandom
