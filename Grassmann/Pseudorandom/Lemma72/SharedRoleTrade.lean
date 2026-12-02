import Grassmann.Pseudorandom.Lemma72.RoleSupport.AffineRoleReindex

/-!
# TR18-006 Lemma 7.2: trading the shared-slot shift before factorisation

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, "Pseudorandom sets in Grassmann graph have
near-perfect expansion" (ECCC TR18-006), the bound on Term₁ of equation (30), which pairs
`λ̂₁(V₁)` with `λ̂₃(V₃)`. Here `V₁ = (S+Q+σ(B,Z), D+σ(B,Z), X+N+σ(B,Z), W+σ(B), P+σ(B), Y, T)`
and `V₃ = (W, Y, Z, B, S, D, X)` are the paper's frequencies of `λ₁` and `λ₃`, written in the
eleven frequency blocks of equation (29). The roles are grouped as in the paper: *shared*
`(W, Y, D)`, occurring in both; *private-left* `(Q, N, P, T)`, occurring only in `V₁`; and the
*residual* `(Z, B, S, X)`.

In the proof of Lemma 7.2 the paper removes the shift that the `A₄` tail induces on `V₁`
in two stages, before the `∑_{W,Y,D}` factorisation:

1. private absorption: reindex the private roles `Q, N, P, T`, which is allowed because they
   do not occur in `V₃`;
2. shared transport: reindex the shared summation variables
   `W ↦ W − σ(B)`, `D ↦ D − σ(B,Z)` across the whole eleven-tuple joint sum,
   which moves the shift onto `V₃`.

This file performs both stages at once, as a single involutive reindexing of the
Term₁ role index type. Write `K1` and `K3` for the cleared input blocks `K₁` and `K₃` of `λ₁`
and `λ₃` (§7; `Eq29.ClearedK1Index`, `Eq29.ClearedK3Index`). The result is the trade identity

```text
∑_r M1(K1 r + s(res r)) · M3(K3 r)
  = ∑_r M1(K1 r) · M3(K3 r + t(res r))
```

for an arbitrary residual-dependent K1 shift `s`, with `t` the shared part of
`s` read on K3's `(A₁, A₂, PQ₀'')` blocks (`termOneRoleShiftTrade`). Everything here is
finite combinatorics on the role index type: no geometry, no `BasisInvariant`, no
`PairingOrthogonal`, and no use of the role Cauchy–Schwarz factorisation, which comes
afterwards.

Block names: in `K1`, `Y₁, Y₂, Y₅, Y₆` are the coordinates `y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` and
`P₀, P₀'', P₁` are `p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}`; in `K3`, `A₁, A₂` are `a_{Σ₁}, a_{Σ₂}` (coordinate
blocks, not the families `A₁, A₂` of basis (19)) and `PQ₀''` is `(p+q)_{Δ₀''}`.

## Why the shift is traded rather than removed

`K1`'s `(Y₁, Y₂, P₀'')` slots and `K3`'s `(A₁, A₂, PQ₀'')` slots are the same three shared
variables `W, Y, D`, so no reindexing can translate `K1` while fixing `K3` (see the module
docstring of `Grassmann.Pseudorandom.Lemma72.RoleSupport.FirstResidualPQSupport`). The
trade identity accounts for this exactly: the private part of the shift (`Y₅, Y₆, P₀,
P₁` = `P, T, Q, N`) is absorbed (stage 1), and the
shared part is moved onto `M3` (stage 2). Over `F₂` the
shift appears twice on the `M1` side and cancels, which is why the identity has no sign.

Clearing `t` inside `λ̂₃` by the K3-input shear is a separate step and is not done here.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe v

namespace MainTheorem.Eq30

/-! ### Translations of the individual role records -/

/-- Translate the shared Term₁ role `(W, Y, D)` by a fixed shared vector.  Over
`F₂` this is an involution, hence an `Equiv`. -/
def sharedRoleTranslateEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 d0Right : ℕ}
    (u : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right) :
    Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ≃
      Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right :=
  (Eq29.ClearedFrequency.termOneSharedEquivTuple V sigma1 sigma2 d0Right).trans
    ((MainTheorem.Eq30.f2TranslationEquiv
        (Eq29.ClearedFrequency.termOneSharedEquivTuple V sigma1 sigma2
          d0Right u)).trans
      (Eq29.ClearedFrequency.termOneSharedEquivTuple V sigma1 sigma2
        d0Right).symm)

@[simp] theorem sharedRoleTranslateEquiv_W
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 d0Right : ℕ}
    (u shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (i : Fin sigma1) :
    (sharedRoleTranslateEquiv u shared).W i = shared.W i + u.W i := rfl

@[simp] theorem sharedRoleTranslateEquiv_Y
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 d0Right : ℕ}
    (u shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (i : Fin sigma2) :
    (sharedRoleTranslateEquiv u shared).Y i = shared.Y i + u.Y i := rfl

@[simp] theorem sharedRoleTranslateEquiv_D
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 d0Right : ℕ}
    (u shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (i : Fin d0Right) :
    (sharedRoleTranslateEquiv u shared).D i = shared.D i + u.D i := rfl

/-- Translate the private-left Term₁ role `(Q, N, P, T)` by a fixed left
vector. -/
def leftRoleTranslateEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {psi7a delta1 phi5 phi6 : ℕ}
    (u : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ≃
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 :=
  (Eq29.ClearedFrequency.termOneLeftEquivTuple V psi7a delta1 phi5 phi6).trans
    ((MainTheorem.Eq30.f2TranslationEquiv
        (Eq29.ClearedFrequency.termOneLeftEquivTuple V psi7a delta1 phi5
          phi6 u)).trans
      (Eq29.ClearedFrequency.termOneLeftEquivTuple V psi7a delta1 phi5
        phi6).symm)

@[simp] theorem leftRoleTranslateEquiv_Q
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {psi7a delta1 phi5 phi6 : ℕ}
    (u left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (i : Fin psi7a) :
    (leftRoleTranslateEquiv u left).Q i = left.Q i + u.Q i := rfl

@[simp] theorem leftRoleTranslateEquiv_N
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {psi7a delta1 phi5 phi6 : ℕ}
    (u left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (i : Fin delta1) :
    (leftRoleTranslateEquiv u left).N i = left.N i + u.N i := rfl

@[simp] theorem leftRoleTranslateEquiv_P
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {psi7a delta1 phi5 phi6 : ℕ}
    (u left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (i : Fin phi5) :
    (leftRoleTranslateEquiv u left).P i = left.P i + u.P i := rfl

@[simp] theorem leftRoleTranslateEquiv_T
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {psi7a delta1 phi5 phi6 : ℕ}
    (u left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (i : Fin phi6) :
    (leftRoleTranslateEquiv u left).T i = left.T i + u.T i := rfl

/-! ### Splitting a K1 shift into its shared and private halves -/

/-- The **shared half** of a K1 frequency: its `(Y₁, Y₂, P₀'')` blocks, which by
`termOneK1SourceOfRoles_surjective` are exactly the shared roles `(W, Y, D)`. -/
def sharedOfK1Shift
    {V : Type v}
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (s : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 → V) :
    Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right where
  W i := s (eq29ClearedK1_Y1 i)
  Y i := s (eq29ClearedK1_Y2 i)
  D i := s (eq29ClearedK1_P0pp i)

/-- The **private half** of a K1 frequency: its `(P₀, P₁, Y₅, Y₆)` blocks, which
are exactly the private-left roles `(Q, N, P, T)`.  These are the four slots the
paper absorbs outright, since they do not occur in `V₃`. -/
def leftOfK1Shift
    {V : Type v}
    {sigma1 sigma2 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (s : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 → V) :
    Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 where
  Q i := s (eq29ClearedK1_P0 i)
  N i := s (eq29ClearedK1_P1 i)
  P i := s (eq29ClearedK1_Y5 i)
  T i := s (eq29ClearedK1_Y6 i)

/-- The shared half of a K1 shift, read on the K3 index's `(A₁, A₂, PQ₀'')`
blocks.  This is the paper's `σ(B)`/`σ(B,Z)` arriving in `V₃`. -/
def sharedK3Embed
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 psi7a d0Right delta1 : ℕ}
    (u : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right) :
    Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 → V :=
  Eq29.PaperFrequency.termOneK3SourceOfRoles u
    ({ Q := 0, N := 0, P := 0, T := 0 } :
      Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 0 0)
    ({ Z := 0, B := 0, S := 0, X := 0 } :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1)

/-! ### The two source-translation identities -/

/-- **Stages 1 and 2 on the `M₁` side.**  Translating the shared role by the
shared half of `s` and the private-left role by the private half of `s` moves
the K1 source by exactly `s`.  All seven K1 blocks are hit. -/
theorem termOneK1SourceOfRoles_roleTranslate
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (s : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.PaperFrequency.termOneK1SourceOfRoles
        (sharedRoleTranslateEquiv (sharedOfK1Shift s) shared)
        (leftRoleTranslateEquiv (leftOfK1Shift s) left) residual =
      Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual + s := by
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [Eq29.PaperFrequency.termOneK1SourceOfRoles, Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles, eq29PaperK1SourceOf,
      eq29ClearedK1SourceOf, Eq29.PaperFrequency.ofProduct, sharedOfK1Shift, leftOfK1Shift,
      eq29ClearedK1_Y1, eq29ClearedK1_Y2, eq29ClearedK1_Y5,
      eq29ClearedK1_Y6, eq29ClearedK1_P0, eq29ClearedK1_P0pp,
      eq29ClearedK1_P1, ← add_assoc, add_self_eq_zero_of_f2]

/-- **The traded shift on the `M₃` side.**  The same shared-role translation moves
the K3 source by the shared half of `s`, re-read on `(A₁, A₂, PQ₀'')`.  The
private-left translation is invisible here — `termOneK3SourceOfRoles` does not
read `left` at all. -/
theorem termOneK3SourceOfRoles_roleTranslate
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (s : Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 → V)
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right)
    (left left' : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6)
    (residual :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) :
    Eq29.PaperFrequency.termOneK3SourceOfRoles
        (sharedRoleTranslateEquiv (sharedOfK1Shift s) shared) left' residual =
      Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual +
        sharedK3Embed (sigma3 := sigma3) (sigma4 := sigma4)
          (sharedOfK1Shift s) := by
  funext k
  rcases k with (((i | i) | i) | i) | ((i | i) | i) <;>
    simp [Eq29.PaperFrequency.termOneK3SourceOfRoles,
      Eq29.PaperFrequency.kSourceFourOfProduct,
      Eq29.PaperFrequency.productEquivTermOneRoles,
      Eq29.PaperFrequency.ofProduct, eq29ClearedK3SourceOf, sharedK3Embed,
      sharedOfK1Shift]

/-! ### The aggregate reindex and the trade identity -/

/-- The joint, residual-dependent reindexing of the complete Term₁ role index type
that performs both stages of the paper at once: the shared role is translated by the shared
half and the private-left role by the private half of the shift at the residual role. Over
`F₂` each half is an involution, so the map is its own inverse. -/
def termOneSharedTradeEquiv
    {V : Type v} [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (shift :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
        (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → V)) :
    (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
        Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) ≃
      (Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
        Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1) where
  toFun roles :=
    (sharedRoleTranslateEquiv (sharedOfK1Shift (shift roles.2.2)) roles.1,
      leftRoleTranslateEquiv (leftOfK1Shift (shift roles.2.2)) roles.2.1,
      roles.2.2)
  invFun roles :=
    (sharedRoleTranslateEquiv (sharedOfK1Shift (shift roles.2.2)) roles.1,
      leftRoleTranslateEquiv (leftOfK1Shift (shift roles.2.2)) roles.2.1,
      roles.2.2)
  left_inv roles := by
    rcases roles with ⟨shared, left, residual⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (sharedRoleTranslateEquiv
        (sharedOfK1Shift (shift residual))).symm_apply_apply shared
    · exact (leftRoleTranslateEquiv
        (leftOfK1Shift (shift residual))).symm_apply_apply left
  right_inv roles := by
    rcases roles with ⟨shared, left, residual⟩
    refine Prod.ext ?_ (Prod.ext ?_ rfl)
    · exact (sharedRoleTranslateEquiv
        (sharedOfK1Shift (shift residual))).symm_apply_apply shared
    · exact (leftRoleTranslateEquiv
        (leftOfK1Shift (shift residual))).symm_apply_apply left

/-- The trade identity of TR18-006 Lemma 7.2 (both stages).

A residual-dependent translation of the K1 source may be exchanged, across the
*joint* role sum, for the corresponding translation of the K3 source by the
shift's shared half.  Over `F₂` the `M₁` side sees the shift twice and it cancels.

The K1 shift cannot be removed by translating the `M₁` factor alone; the exchange is taken
across the joint sum.  It must be applied before the role Cauchy–Schwarz factorisation
`∑_shared (∑_left M1)(∑_residual M3)`: a residual-dependent
translation of a shared slot does not commute with that factorisation, which is
why the paper orders its steps this way. -/
theorem termOneRoleShiftTrade
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (M1 : (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
      delta1 → V) → ℝ)
    (M3 : (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 → V) → ℝ)
    (shift :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
        (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → V)) :
    (∑ roles :
        Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1,
      M1 (Eq29.PaperFrequency.termOneK1SourceOfRoles roles.1 roles.2.1
            roles.2.2 + shift roles.2.2) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles roles.1 roles.2.1
            roles.2.2)) =
      ∑ roles :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1,
        M1 (Eq29.PaperFrequency.termOneK1SourceOfRoles roles.1 roles.2.1
              roles.2.2) *
          M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles roles.1 roles.2.1
                roles.2.2 +
              sharedK3Embed (sigma3 := sigma3) (sigma4 := sigma4)
                (sharedOfK1Shift (shift roles.2.2))) := by
  classical
  rw [← Equiv.sum_comp (termOneSharedTradeEquiv shift)
    (fun roles =>
      M1 (Eq29.PaperFrequency.termOneK1SourceOfRoles roles.1 roles.2.1
            roles.2.2) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles roles.1 roles.2.1
              roles.2.2 +
            sharedK3Embed (sigma3 := sigma3) (sigma4 := sigma4)
              (sharedOfK1Shift (shift roles.2.2))))]
  refine Finset.sum_congr rfl ?_
  rintro ⟨shared, left, residual⟩ -
  have hK1 :
      Eq29.PaperFrequency.termOneK1SourceOfRoles
          (sharedRoleTranslateEquiv (sharedOfK1Shift (shift residual)) shared)
          (leftRoleTranslateEquiv (leftOfK1Shift (shift residual)) left)
          residual =
        Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual +
          shift residual :=
    termOneK1SourceOfRoles_roleTranslate (shift residual) shared left residual
  have hK3 :
      Eq29.PaperFrequency.termOneK3SourceOfRoles
          (sharedRoleTranslateEquiv (sharedOfK1Shift (shift residual)) shared)
          (leftRoleTranslateEquiv (leftOfK1Shift (shift residual)) left)
          residual +
          sharedK3Embed (sigma3 := sigma3) (sigma4 := sigma4)
            (sharedOfK1Shift (shift residual)) =
        Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual := by
    rw [termOneK3SourceOfRoles_roleTranslate (shift residual) shared left
      (leftRoleTranslateEquiv (leftOfK1Shift (shift residual)) left) residual,
      add_assoc, add_self_eq_zero_of_f2, add_zero]
  show
    M1 (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual +
          shift residual) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual) =
      M1 (Eq29.PaperFrequency.termOneK1SourceOfRoles
            (sharedRoleTranslateEquiv (sharedOfK1Shift (shift residual)) shared)
            (leftRoleTranslateEquiv (leftOfK1Shift (shift residual)) left)
            residual) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles
              (sharedRoleTranslateEquiv (sharedOfK1Shift (shift residual))
                shared)
              (leftRoleTranslateEquiv (leftOfK1Shift (shift residual)) left)
              residual +
            sharedK3Embed (sigma3 := sigma3) (sigma4 := sigma4)
              (sharedOfK1Shift (shift residual)))
  rw [hK1, hK3]

/-- The trade identity at live frequencies.

In `MainTheorem.Eq30.finalFirstThirdBatchMass_eq_finalFirstThirdTradedRoleMass` the `M₁`
factor is read at a *live* frequency, `dualFrequencyAction (k1Map data) (K1 source)`, and
`dualFrequencyAction_k1Map_paperRoleTranslatedSource_first` shows the K4
residual translation moves it by `dualFrequencyAction (k1Map data)` of the K1
source shift.  Additivity of the dual action turns that into the source-level
translation `termOneRoleShiftTrade` handles.

`k1` is left completely general: only its linearity is used. -/
theorem termOneRoleShiftTrade_dualFrequencyAction
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {ι : Type*} [Fintype ι]
    {sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ}
    (k1 : (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
        delta1 → F2) →ₗ[F2] (ι → F2))
    (M1 : (ι → V) → ℝ)
    (M3 : (Eq29.ClearedK3Index sigma1 sigma2 sigma3 sigma4 psi7a d0Right
      delta1 → V) → ℝ)
    (shift :
      Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1 →
        (Eq29.ClearedK1Index sigma1 sigma2 phi5 phi6 psi7a d0Right
          delta1 → V)) :
    (∑ roles :
        Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
          Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
          Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1,
      M1 (fun i =>
            dualFrequencyAction k1
              (Eq29.PaperFrequency.termOneK1SourceOfRoles roles.1 roles.2.1
                roles.2.2) i +
            dualFrequencyAction k1 (shift roles.2.2) i) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles roles.1 roles.2.1
            roles.2.2)) =
      ∑ roles :
          Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6 ×
            Eq29.PaperFrequency.TermOneResidual V sigma3 sigma4 psi7a delta1,
        M1 (dualFrequencyAction k1
              (Eq29.PaperFrequency.termOneK1SourceOfRoles roles.1 roles.2.1
                roles.2.2)) *
          M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles roles.1 roles.2.1
                roles.2.2 +
              sharedK3Embed (sigma3 := sigma3) (sigma4 := sigma4)
                (sharedOfK1Shift (shift roles.2.2))) := by
  classical
  refine Eq.trans (Finset.sum_congr rfl ?_)
    (termOneRoleShiftTrade
      (fun source => M1 (dualFrequencyAction k1 source)) M3 shift)
  rintro ⟨shared, left, residual⟩ -
  have hadd :
      dualFrequencyAction k1
          (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual +
            shift residual) =
        fun i =>
          dualFrequencyAction k1
            (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
              residual) i +
          dualFrequencyAction k1 (shift residual) i :=
    dualFrequencyAction_add k1
      (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual)
      (shift residual)
  show
    M1 (fun i =>
          dualFrequencyAction k1
            (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left
              residual) i +
          dualFrequencyAction k1 (shift residual) i) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual) =
      M1 (dualFrequencyAction k1
            (Eq29.PaperFrequency.termOneK1SourceOfRoles shared left residual +
              shift residual)) *
        M3 (Eq29.PaperFrequency.termOneK3SourceOfRoles shared left residual)
  rw [hadd]

end MainTheorem.Eq30

end Grassmann.Pseudorandom
