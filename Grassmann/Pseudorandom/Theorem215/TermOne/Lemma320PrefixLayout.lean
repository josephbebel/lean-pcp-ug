import Grassmann.Pseudorandom.Theorem215.TermOne.K3SourceFrequencySlice

/-!
# Lemma 3.20 prefix layout

Coordinate facts for the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006), the bound on `Term₁` of
equation (30), which pairs `λ₁` on `M₁` with `λ₃` on `M₃`. In the rank layout of Lemma 3.20 a
first-factor frequency is `(pref, Qt, shared, left)`: the `s`-block prefix, the `t`-block `Qt`
of static coordinates private to `M₁`, and the role blocks `shared = (W, Y, D)` (the `p`-block)
and `left = (Q, N, P, T)` (the `q`-block), frequency blocks of (29). The block sizes are the
§5.5 block counts `data.HN.carriers`. `K₁` and `K₃ = (a, (p+q)_{Δ₀∪Δ₁})` are the §7 live
variables of `M₁` and `M₃`; the `(p+q)` coordinates of `K₃` have a `P` copy and a `Q` copy among
the live coordinates.

The file contains the truncated Lemma 3.20 prefix layout at these counts, the zero-vertex
character identity, the `freq`-independence of the Term₁ live frequency, injectivity of the K₁
dual-frequency action, and the K₁/K₃ source readouts of the M₁ and M₃ live projections, ending
with the matched `P`/`Q`-copy agreement of the K₃ source readouts.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
The truncated Lemma 3.20 prefix
`s := idx.1 - (t + (p + q))` at the §5.5 block counts satisfies
`s + (t + (p + q)) = idx.1`, by `termOneRankBlocks_le_dataRank` and
`termOnePrefixRankLayout`. -/
theorem termOnePrefixRankLayout_data {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                data.HN.carriers.phi6)))) +
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
            data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
              data.HN.carriers.phi6))) =
      idx.1 :=
  termOnePrefixRankLayout _ _ _ idx.1 (termOneRankBlocks_le_dataRank data)

/-! ## Source-coordinate reshape identities -/

/-- The tuple character evaluated at the zero vertex is the constant one. This is the
point-at-zero counterpart of `hCharacter_zero`, which sets the frequency to zero. -/
@[simp] theorem hCharacter_zero_vertex {ι : Type u} {V : Type v} [Fintype ι]
    [AddCommGroup V] [Module F2 V] (B : Pairing V) (T : ι → V) :
    hCharacter B T (0 : HVertex ι V) = 1 := by
  unfold hCharacter
  apply Finset.prod_eq_one
  intro i _
  simp [walsh]

/-- The shared Term₁ frequency blocks concatenated into one tuple `W ++ Y ++ D` of length
`σ₁ + σ₂ + d0Right`. -/
def termOneSharedTail {V : Type v} {sigma1 sigma2 d0Right : ℕ}
    (shared : Eq29.ClearedFrequency.TermOneShared V sigma1 sigma2 d0Right) :
    Fin (sigma1 + sigma2 + d0Right) → V :=
  Fin.append (Fin.append shared.W shared.Y) shared.D

/-- The left Term₁ frequency blocks concatenated into one tuple `Q ++ N ++ P ++ T` of length
`ψ₇a + δ₁ + φ₅ + φ₆`. -/
def termOneLeftTail {V : Type v} {psi7a delta1 phi5 phi6 : ℕ}
    (left : Eq29.ClearedFrequency.TermOneLeft V psi7a delta1 phi5 phi6) :
    Fin (psi7a + delta1 + phi5 + phi6) → V :=
  Fin.append (Fin.append (Fin.append left.Q left.N) left.P) left.T

theorem termOneSharedTail_injective {V : Type v} {sigma1 sigma2 d0Right : ℕ} :
    Function.Injective
      (termOneSharedTail (V := V) (sigma1 := sigma1) (sigma2 := sigma2)
        (d0Right := d0Right)) := by
  intro shared shared' h
  obtain ⟨W, Y, D⟩ := shared
  obtain ⟨W', Y', D'⟩ := shared'
  dsimp [termOneSharedTail] at h
  have hpair : (Fin.append W Y, D) = (Fin.append W' Y', D') := by
    apply (Fin.appendEquiv (α := V) (sigma1 + sigma2) d0Right).injective
    change Fin.append (Fin.append W Y) D = Fin.append (Fin.append W' Y') D'
    exact h
  have hWY : Fin.append W Y = Fin.append W' Y' := congrArg Prod.fst hpair
  have hD : D = D' := congrArg Prod.snd hpair
  have hpairWY : (W, Y) = (W', Y') := by
    apply (Fin.appendEquiv (α := V) sigma1 sigma2).injective
    change Fin.append W Y = Fin.append W' Y'
    exact hWY
  have hW : W = W' := congrArg Prod.fst hpairWY
  have hY : Y = Y' := congrArg Prod.snd hpairWY
  cases hW
  cases hY
  cases hD
  rfl

theorem termOneLeftTail_injective {V : Type v} {psi7a delta1 phi5 phi6 : ℕ} :
    Function.Injective
      (termOneLeftTail (V := V) (psi7a := psi7a) (delta1 := delta1)
        (phi5 := phi5) (phi6 := phi6)) := by
  intro left left' h
  obtain ⟨Q, N, P, T⟩ := left
  obtain ⟨Q', N', P', T'⟩ := left'
  dsimp [termOneLeftTail] at h
  have hpair : (Fin.append (Fin.append Q N) P, T) =
      (Fin.append (Fin.append Q' N') P', T') := by
    apply (Fin.appendEquiv (α := V) (psi7a + delta1 + phi5) phi6).injective
    change Fin.append (Fin.append (Fin.append Q N) P) T =
      Fin.append (Fin.append (Fin.append Q' N') P') T'
    exact h
  have hQNP : Fin.append (Fin.append Q N) P = Fin.append (Fin.append Q' N') P' :=
    congrArg Prod.fst hpair
  have hT : T = T' := congrArg Prod.snd hpair
  have hpairQNP : (Fin.append Q N, P) = (Fin.append Q' N', P') := by
    apply (Fin.appendEquiv (α := V) (psi7a + delta1) phi5).injective
    change Fin.append (Fin.append Q N) P = Fin.append (Fin.append Q' N') P'
    exact hQNP
  have hQN : Fin.append Q N = Fin.append Q' N' := congrArg Prod.fst hpairQNP
  have hP : P = P' := congrArg Prod.snd hpairQNP
  have hpairQN : (Q, N) = (Q', N') := by
    apply (Fin.appendEquiv (α := V) psi7a delta1).injective
    change Fin.append Q N = Fin.append Q' N'
    exact hQN
  have hQ : Q = Q' := congrArg Prod.fst hpairQN
  have hN : N = N' := congrArg Prod.snd hpairQN
  cases hQ
  cases hN
  cases hP
  cases hT
  rfl

/-- The Term₁ frequency tuple of length `i = idx.1` in the Lemma 3.20 rank layout: the free
prefix `pref`, then the block `Qt`, then the shared tail `termOneSharedTail shared`, then the
left tail `termOneLeftTail left`, cast to `Fin idx.1` along `termOnePrefixRankLayout_data`. -/
def termOneRankLayoutFrequency {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (pref :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    Fin idx.1 → V :=
  finTupleCast (termOnePrefixRankLayout_data data)
    (Fin.append pref
      (Fin.append Qt (Fin.append (termOneSharedTail shared) (termOneLeftTail left))))

theorem termOneRankLayoutFrequency_eq_iff {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (pref pref' :
      Fin (idx.1 -
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V)
    (Qt Qt' : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared shared' :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left left' :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneRankLayoutFrequency data pref Qt shared left =
        termOneRankLayoutFrequency data pref' Qt' shared' left' ↔
      pref = pref' ∧ Qt = Qt' ∧ shared = shared' ∧ left = left' := by
  constructor
  · intro h
    have hsrc :
        Fin.append pref
            (Fin.append Qt (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) =
          Fin.append pref'
            (Fin.append Qt' (Fin.append (termOneSharedTail shared')
              (termOneLeftTail left'))) := by
      apply (finTupleCastEquiv (V := V) (termOnePrefixRankLayout_data data)).injective
      exact h
    have hpair : (pref,
        Fin.append Qt (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) =
        (pref',
          Fin.append Qt' (Fin.append (termOneSharedTail shared') (termOneLeftTail left'))) := by
      apply (Fin.appendEquiv (α := V)
        (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))))
        ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.v + data.HN.carriers.gammaBar) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
              data.HN.carriers.d0Right) +
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5 + data.HN.carriers.phi6)))).injective
      change
        Fin.append pref
            (Fin.append Qt (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) =
          Fin.append pref'
            (Fin.append Qt' (Fin.append (termOneSharedTail shared')
              (termOneLeftTail left')))
      exact hsrc
    have hpref : pref = pref' := congrArg Prod.fst hpair
    have htail :
        Fin.append Qt (Fin.append (termOneSharedTail shared) (termOneLeftTail left)) =
          Fin.append Qt' (Fin.append (termOneSharedTail shared') (termOneLeftTail left')) :=
      congrArg Prod.snd hpair
    have hpairTail : (Qt,
        Fin.append (termOneSharedTail shared) (termOneLeftTail left)) =
        (Qt',
          Fin.append (termOneSharedTail shared') (termOneLeftTail left')) := by
      apply (Fin.appendEquiv (α := V)
        (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6))).injective
      change
        Fin.append Qt (Fin.append (termOneSharedTail shared) (termOneLeftTail left)) =
          Fin.append Qt' (Fin.append (termOneSharedTail shared') (termOneLeftTail left'))
      exact htail
    have hQt : Qt = Qt' := congrArg Prod.fst hpairTail
    have hroles :
        Fin.append (termOneSharedTail shared) (termOneLeftTail left) =
          Fin.append (termOneSharedTail shared') (termOneLeftTail left') :=
      congrArg Prod.snd hpairTail
    have hpairRoles : (termOneSharedTail shared, termOneLeftTail left) =
        (termOneSharedTail shared', termOneLeftTail left') := by
      apply (Fin.appendEquiv (α := V)
        (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right)
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)).injective
      change
        Fin.append (termOneSharedTail shared) (termOneLeftTail left) =
          Fin.append (termOneSharedTail shared') (termOneLeftTail left')
      exact hroles
    have hsharedTail : termOneSharedTail shared = termOneSharedTail shared' :=
      congrArg Prod.fst hpairRoles
    have hleftTail : termOneLeftTail left = termOneLeftTail left' :=
      congrArg Prod.snd hpairRoles
    exact ⟨hpref, hQt, termOneSharedTail_injective hsharedTail,
      termOneLeftTail_injective hleftTail⟩
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    rfl

/--
The Term₁ live frequency does not depend on the residual `(Z,B)` block.

`termOneLiveFreqOfRoles data shared left freq` is built by `T1`, which (`eq29ClearedT1`) reads
only the `W1,Y2,Y5,T6,Q0,D0pp,N1` blocks of the forced product, that is the roles
`(shared.W, shared.Y, left.P, left.T, left.Q, shared.D, left.N)`, and never the `Z3,B4` blocks
(`= freq.Z, freq.B`). Hence a sum over `freq` of an expression that depends on `freq` only
through this live frequency is `card (TermOneFreq)` times one summand. The proof is `rfl`. -/
theorem termOneLiveFreqOfRoles_freq_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq freq' : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4) :
    termOneLiveFreqOfRoles data shared left freq =
      termOneLiveFreqOfRoles data shared left freq' := by
  rfl


/--
The K₁ dual-frequency action is injective. Since
`dualFrequencyAction (eq29ClearedK1Map …) T (eq29ClearedK1Target k0) = T k0`
(`dualFrequencyAction_eq29ClearedK1Map_target`), the K₁-coordinate values of
`T` are recovered from `dualFrequencyAction K1Map T`, so the map `T ↦
dualFrequencyAction K1Map T` is injective. -/
theorem dualFrequencyAction_eq29ClearedK1Map_injective
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1 : ℕ) :
    Function.Injective
      (dualFrequencyAction
        (eq29ClearedK1Map sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a d0Right delta1)
          (V := V)) := by
  intro T1 T2 h
  funext k0
  have hk := congrFun h
    (eq29ClearedK1Target (sigma3 := sigma3) (sigma4 := sigma4) k0)
  rw [dualFrequencyAction_eq29ClearedK1Map_target,
    dualFrequencyAction_eq29ClearedK1Map_target] at hk
  exact hk

/--
K₁-source dual-action readout. The
`dualFrequencyAction` of the seven-coordinate K₁-source map `m1K1SourceMap` at a
K₁ slot `k` is the repr-coefficient dual action `reprCoeffMapFun 0` read at
the ambient live coordinate `blockSplitEquiv.symm (Sum.inr (K1Target k))`. This is the
K₁ analogue of `dualFrequencyAction_m1LiveCoeffMap_apply`: `m1K1SourceMap` is
`(funLeft … (fun k => blockSplitEquiv.symm (Sum.inr (K1Target k)))) ∘ reprCoeffMapFun 0`,
so `dualFrequencyAction_comp` and `dualFrequencyAction_funLeft_apply` collapse it. -/
theorem Basis26.NormalForm.dualFrequencyAction_m1K1SourceMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m1K1SourceMap T k =
      dualFrequencyAction (data.reprCoeffMapFun 0) T
        (data.blockSplitEquiv.symm (Sum.inr
          (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
            (sigma4 := data.HN.carriers.sigma4) k))) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.m1K1SourceMap,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]

/--
At a named K₁ target coordinate, the M₁ live projection is exactly the
seven-slot K₁ source readout.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m1LiveCoeffMap_K1Target
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m1LiveCoeffMap T
        (eq29ClearedK1Target (sigma3 := data.HN.carriers.sigma3)
          (sigma4 := data.HN.carriers.sigma4) k) =
      dualFrequencyAction data.m1K1SourceMap T k := by
  rw [data.dualFrequencyAction_m1LiveCoeffMap_apply,
    data.dualFrequencyAction_m1K1SourceMap_apply]

/--
K₃-source dual-action readout, `P`-copy convention.
The dual-frequency action of `m3K3SourceMap` at a K₃ slot is the
`reprCoeffMapFun 2` dual action read at the ambient live coordinate
`blockSplitEquiv.symm (Sum.inr (K3TargetP k))`. This is the M₃ analogue of
`dualFrequencyAction_m1K1SourceMap_apply`; it records the definitional content
of the `P`-copy convention. The matched-copy agreement is
`dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ`.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3K3SourceMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m3K3SourceMap T k =
      dualFrequencyAction (data.reprCoeffMapFun 2) T
        (data.blockSplitEquiv.symm
          (Sum.inr (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k))) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.m3K3SourceMap,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]

/--
K₃-source dual-action readout, `Q`-copy convention. This is the companion
projection to `m3K3SourceMap`: it reads the `reprCoeffMapFun 2` entries
at the matched `Q`-copy live coordinates. The matched-copy statement
`dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ` is the equality between this readout
and the `P`-copy `m3K3SourceMap`.
-/
noncomputable def Basis26.NormalForm.m3K3SourceMapQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun k => data.blockSplitEquiv.symm (Sum.inr
      (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
        (phi6 := data.HN.carriers.phi6) k)))).comp
    (data.reprCoeffMapFun 2)

/--
The dual-frequency action of the `Q`-copy `m3K3SourceMapQ` is the
`reprCoeffMapFun 2` dual action read at the matched `K3TargetQ` coordinate.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3K3SourceMapQ_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m3K3SourceMapQ T k =
      dualFrequencyAction (data.reprCoeffMapFun 2) T
        (data.blockSplitEquiv.symm
          (Sum.inr (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
            (phi6 := data.HN.carriers.phi6) k))) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.m3K3SourceMapQ,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]

/--
At a named K₃ `P`-copy target coordinate, the M₃ live projection is exactly the
seven-slot K₃ source readout. This is only the `P`-copy convention readout; the
matched-`P/Q` agreement is a separate statement.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3LiveCoeffMap_K3TargetP
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m3LiveCoeffMap T
        (eq29ClearedK3TargetP (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      dualFrequencyAction data.m3K3SourceMap T k := by
  rw [data.dualFrequencyAction_m3LiveCoeffMap_apply,
    data.dualFrequencyAction_m3K3SourceMap_apply]

/--
At a named K₃ `Q`-copy target coordinate, the M₃ live projection is exactly the
`Q`-copy seven-slot source readout. Pairing this theorem with the `P`-copy readout
reduces the matched-copy agreement to
`dualFrequencyAction data.m3K3SourceMap T =
 dualFrequencyAction data.m3K3SourceMapQ T`.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3LiveCoeffMap_K3TargetQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction data.m3LiveCoeffMap T
        (eq29ClearedK3TargetQ (phi5 := data.HN.carriers.phi5)
          (phi6 := data.HN.carriers.phi6) k) =
      dualFrequencyAction data.m3K3SourceMapQ T k := by
  rw [data.dualFrequencyAction_m3LiveCoeffMap_apply,
    data.dualFrequencyAction_m3K3SourceMapQ_apply]

/--
Full M₃ `P`/`Q`-copy agreement reduces to the three `PQ` copy families.
The four `A`-block K₃ coordinates are shared by `K3TargetP` and `K3TargetQ`
definitionally; only the `P0/Q0`, `P0''/Q0''`, and `P1/Q1` facts about the rows of `M₃`
remain as the matched-copy content.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ_of_pq
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (hP0 : ∀ j : Fin data.HN.carriers.psi7a,
      dualFrequencyAction data.m3K3SourceMap T (Sum.inr (Sum.inl (Sum.inl j))) =
        dualFrequencyAction data.m3K3SourceMapQ T (Sum.inr (Sum.inl (Sum.inl j))))
    (hP0pp : ∀ j : Fin data.HN.carriers.d0Right,
      dualFrequencyAction data.m3K3SourceMap T (Sum.inr (Sum.inl (Sum.inr j))) =
        dualFrequencyAction data.m3K3SourceMapQ T (Sum.inr (Sum.inl (Sum.inr j))))
    (hP1 : ∀ j : Fin data.HN.carriers.delta1,
      dualFrequencyAction data.m3K3SourceMap T (Sum.inr (Sum.inr j)) =
        dualFrequencyAction data.m3K3SourceMapQ T (Sum.inr (Sum.inr j))) :
    ∀ k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1,
      dualFrequencyAction data.m3K3SourceMap T k =
        dualFrequencyAction data.m3K3SourceMapQ T k := by
  intro k
  rcases k with (((k | k) | k) | k) | ((k | k) | k)
  · rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    simp [eq29ClearedK3TargetP, eq29ClearedK3TargetQ]
  · rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    simp [eq29ClearedK3TargetP, eq29ClearedK3TargetQ]
  · rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    simp [eq29ClearedK3TargetP, eq29ClearedK3TargetQ]
  · rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    simp [eq29ClearedK3TargetP, eq29ClearedK3TargetQ]
  · exact hP0 k
  · exact hP0pp k
  · exact hP1 k

/--
The matched-`PQ` theorem `reprCoeffMapFun_two_matchedPQCopies` (`M₃` reads `p + q`, so its
coefficients at matched `P` and `Q` copies agree) gives equality of the `P`-copy and
`Q`-copy K₃ source readouts for every frequency tuple. The proof is the
dual-action lift of that coefficient-level theorem, followed by the
finite case split over the seven K₃ source blocks.
-/
theorem Basis26.NormalForm.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V) :
    ∀ k : Eq29.ClearedK3Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.psi7a
        data.HN.carriers.d0Right data.HN.carriers.delta1,
      dualFrequencyAction data.m3K3SourceMap T k =
        dualFrequencyAction data.m3K3SourceMapQ T k := by
  classical
  refine data.dualFrequencyAction_m3K3SourceMap_eq_m3K3SourceMapQ_of_pq T ?_ ?_ ?_
  · intro j
    rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    unfold dualFrequencyAction
    apply Finset.sum_congr rfl
    intro k _
    rw [(data.reprCoeffMapFun_two_matchedPQCopies (Pi.single k 1)).1 j]
  · intro j
    rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    unfold dualFrequencyAction
    apply Finset.sum_congr rfl
    intro k _
    rw [(data.reprCoeffMapFun_two_matchedPQCopies (Pi.single k 1)).2.1 j]
  · intro j
    rw [data.dualFrequencyAction_m3K3SourceMap_apply,
      data.dualFrequencyAction_m3K3SourceMapQ_apply]
    unfold dualFrequencyAction
    apply Finset.sum_congr rfl
    intro k _
    rw [(data.reprCoeffMapFun_two_matchedPQCopies (Pi.single k 1)).2.2 j]

end Grassmann.Pseudorandom
