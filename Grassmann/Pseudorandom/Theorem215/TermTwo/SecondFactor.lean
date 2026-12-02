import Grassmann.Pseudorandom.Theorem215.TermOne.HbaseMainCaseSigmaAbsorption
import Grassmann.Pseudorandom.Lemma73.SecondRowFrequency

/-!
# Theorem 2.15, Term₂: the first-factor bound

Part of the proof of Lemma 7.3 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), which bounds `Term₂` of equation (30), the term pairing
`M₄` (the first factor) with `M₂` (its companion). The bound
`MainTheorem.TermTwo.SecondFactor.termTwo_hbase_reprCoeff` is the `Term₂` counterpart of the
`Term₁` bound `MainTheorem.TermOne.FirstFactor.termOne_hbase_reprCoeff` of Lemma 7.2, and the
proofs follow the `Term₁` proofs step by step.

The roles are the frequency blocks `W, Y, Z, B, P, T, Q, N, S, D, X` of equation (29), split into
*shared* blocks (read by both factors), *left* blocks (private to the first factor) and the
residual *freq* blocks (read only by the companion). `t`, `p`, `q` are the sizes of the blocks of
Lemma 3.20 (`t` averaged, `p` fixed characters, `q` summed frequencies); the `t`-block is `Qt`.
`K₄` is the set of inputs of `λ₄` on which it is Fourier-expanded (§7), and the *live*
coordinates are the `K` variables, the *static* ones the remaining basis-(26) coordinates.

## Role dictionary (Lemma 7.3 vs. Lemma 7.2)

```
Term₁ (Lemma 7.2, `(1,3)` block)         Term₂ (Lemma 7.3, `(4,2)` block)
shared = TermOneShared (W,Y,D)           shared = TermTwoShared (W,Z,P,Q)
left   = TermOneLeft   (Q,N,P,T)         left   = TermTwoLeft   (Y,B,T,N)
freq   = TermOneFreq   (Z,B)             freq   = TermTwoFreq   (D)
K-index = Eq29.ClearedK1Index     K-index = Eq29.ClearedK4Index
T-freq  = Eq29.ClearedFrequency.T1  T-freq = Eq29.ClearedFrequency.T4
coeffMap index = 0 (`M₁`)                coeffMap index = 3 (`M₄`)
t = r13+deltaTail+omega1+omega2+v+gammaBar  t = r24+deltaTail+omega1+omega2+gamma+psi7b
p = sigma1+sigma2+d0Right                p = sigma1+sigma3+phi5+psi7a
q = psi7a+delta1+phi5+phi6                q = sigma2+sigma4+phi6+delta1
```

The `K₄` source (`Eq29.ClearedK4Index`) carries the shared and left `Term₂` roles and omits the
`D` frequency, which only the companion `M₂` reads. The role-frequency identities, the `M₄`
coefficient expansion and the restricted-mass estimate lead to the first-factor bound below.

The `Term₂` rank bound is not obtained from a fourth-row analogue of the `Term₁` display
equality. The Section 5.5 construction instead proves the inequality needed by Lemma 7.3
directly, from the decomposition of `M₄` into its Lemma A.2, mixed and pure-left parts; it is
the field `data.termTwoRankBlocks_le`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v

/-! ## Term₂ role-derived frequencies (mirror of `termOneLiveFreqOfRoles`/
`termOneK1SourceOfRoles`; `K4`/`T4` side) -/

/--
**Term₂ role-derived live frequency.**  Mirror of `termOneLiveFreqOfRoles`,
reading the §7 cleared `λ₄` frequency `T4` of the forced-product frequency
reconstructed from the Term₂ role tuple `(shared, left, freq)` via
`forcedProductEquivTermTwoRoles`.  Lands in the live block
`CleanKVariableIndex → V`.
-/
def termTwoLiveFreqOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  Eq29.ClearedFrequency.T4
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The role-derived §7 cleared `λ₂` frequency `T2` for the Term₂ role tuple.
It reads the shared `(W,Z,P,Q)` block, the residual `D` block, and the forced
zero slots `S0 = 0`, `X1 = 0`; it is the live-frequency counterpart of
`termTwoK2SourceOfRoles`.
-/
def termTwoSecondLiveFreqOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  Eq29.ClearedFrequency.T2
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
**Term₂ K₄-source frequency from the §7 roles.**  Mirror of
`termOneK1SourceOfRoles`, reading the realizing source tuple on the eight `K₄`
coordinates (`W1,Y2,Z3,B4,P5,T6,Q0,N1`) via `eq29ClearedK4SourceOf`.
-/
def termTwoK4SourceOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    Eq29.ClearedK4Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.delta1 → V :=
  eq29ClearedK4SourceOf
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/--
**Term₂ K₂-source frequency from the §7 roles.**  The M₂ live source tuple
realizing `T2` in the `(shared,left,freq)` role split.  It reads the Term₂ shared
block `(W,Z,P,Q)` and residual `D`, with the forced-support zero slots
`S0 = 0`, `X1 = 0`; it is independent of the private-left role.
-/
def termTwoK2SourceOfRoles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    Eq29.ClearedK2Index data.HN.carriers.sigma1 data.HN.carriers.sigma3
      data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1 → V :=
  eq29ClearedK2SourceOf
    (Eq29.ClearedFrequency.ofForcedProduct
      ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1).symm (shared, left, freq)))

/-- The Term₂ K₂ role source does not read the private-left role block. -/
theorem termTwoK2SourceOfRoles_left_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoK2SourceOfRoles data shared left freq =
      termTwoK2SourceOfRoles data shared left' freq := by
  funext k
  rcases k with (((i | i) | i) | (i | i)) | (i | i) <;>
    simp [termTwoK2SourceOfRoles, eq29ClearedK2SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles]

/-- K₂ slot `Z1` reads the shared `W` role. -/
theorem termTwoK2SourceOfRoles_Z1 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.sigma1) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl i)))) =
      shared.W i := by
  rfl

/-- K₂ slot `Z3` reads the shared `Z` role. -/
theorem termTwoK2SourceOfRoles_Z3 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.sigma3) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr i)))) =
      shared.Z i := by
  rfl

/-- K₂ slot `Z5` reads the shared `P` role. -/
theorem termTwoK2SourceOfRoles_Z5 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.phi5) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inl (Sum.inl (Sum.inr i))) =
      shared.P i := by
  rfl

/-- K₂ slot `Q0` is the forced-support zero coordinate `S0 = 0`. -/
theorem termTwoK2SourceOfRoles_Q0 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.psi7a) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inl (Sum.inr (Sum.inl i))) =
      0 := by
  rfl

/-- K₂ slot `Z0` reads the shared `Q` role. -/
theorem termTwoK2SourceOfRoles_Z0 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.psi7a) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inl (Sum.inr (Sum.inr i))) =
      shared.Q i := by
  rfl

/-- K₂ slot `Q0pp` reads the residual `D` role. -/
theorem termTwoK2SourceOfRoles_Q0pp {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.d0Right) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inr (Sum.inl i)) =
      freq.D i := by
  rfl

/-- K₂ slot `Q1` is the forced-support zero coordinate `X1 = 0`. -/
theorem termTwoK2SourceOfRoles_Q1 {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (i : Fin data.HN.carriers.delta1) :
    termTwoK2SourceOfRoles data shared left freq
        (Sum.inr (Sum.inr i)) =
      0 := by
  rfl

/--
The Term₂ K₂ source tuple is an injective repackaging of the shared
`(W,Z,P,Q)` block together with the residual `D` block.  The private-left role is
ignored by K₂.
-/
theorem termTwoK2SourceOfRoles_injective_shared_freq {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermTwoShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma3 data.HN.carriers.phi5
      data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq freq' : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (h : termTwoK2SourceOfRoles data shared left freq =
        termTwoK2SourceOfRoles data shared' left' freq') :
    shared = shared' ∧ freq = freq' := by
  classical
  obtain ⟨W, Z, P, Q⟩ := shared
  obtain ⟨W', Z', P', Q'⟩ := shared'
  obtain ⟨D⟩ := freq
  obtain ⟨D'⟩ := freq'
  have hslot : ∀ k, termTwoK2SourceOfRoles data ⟨W, Z, P, Q⟩ left ⟨D⟩ k =
      termTwoK2SourceOfRoles data ⟨W', Z', P', Q'⟩ left' ⟨D'⟩ k :=
    fun k => congrFun h k
  have hW : W = W' := by
    funext i
    simpa [termTwoK2SourceOfRoles, eq29ClearedK2SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inl i))))
  have hZ : Z = Z' := by
    funext i
    simpa [termTwoK2SourceOfRoles, eq29ClearedK2SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inl (Sum.inr i))))
  have hP : P = P' := by
    funext i
    simpa [termTwoK2SourceOfRoles, eq29ClearedK2SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (Sum.inl (Sum.inl (Sum.inr i)))
  have hQ : Q = Q' := by
    funext i
    simpa [termTwoK2SourceOfRoles, eq29ClearedK2SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (Sum.inl (Sum.inr (Sum.inr i)))
  have hD : D = D' := by
    funext i
    simpa [termTwoK2SourceOfRoles, eq29ClearedK2SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (Sum.inr (Sum.inl i))
  exact ⟨by rw [hW, hZ, hP, hQ], by rw [hD]⟩

/--
The Term₂ role-derived `T2` live frequency is realized by the K₂ source tuple
through the cleared equation-(29) K₂ map.
-/
theorem termTwoSecondLiveFreqOfRoles_eq_dualFrequencyAction_K2Map
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoSecondLiveFreqOfRoles data shared left freq =
      dualFrequencyAction
        (eq29ClearedK2Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termTwoK2SourceOfRoles data shared left freq) := by
  exact
    T2_eq_dualFrequencyAction_eq29ClearedK2Map
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
      (Eq29.ClearedFrequency.ofForcedProduct
        ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The Term₂ role-derived `T2` live frequency determines the shared
`(W,Z,P,Q)` block and the frozen `D` block.  The private-left role is invisible
to `T2`, so it is intentionally not recovered.
-/
theorem termTwoSecondLiveFreqOfRoles_injective_shared_freq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermTwoShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma3 data.HN.carriers.phi5
      data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq freq' : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (h :
      termTwoSecondLiveFreqOfRoles data shared left freq =
        termTwoSecondLiveFreqOfRoles data shared' left' freq') :
    shared = shared' ∧ freq = freq' := by
  have hsource :
      termTwoK2SourceOfRoles data shared left freq =
        termTwoK2SourceOfRoles data shared' left' freq' := by
    apply
      dualFrequencyAction_eq29ClearedK2Map_injective
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
    simpa [termTwoSecondLiveFreqOfRoles_eq_dualFrequencyAction_K2Map] using h
  exact termTwoK2SourceOfRoles_injective_shared_freq data shared shared' left left'
    freq freq' hsource

/--
At a named K₂ target coordinate, the role-derived `T2` live frequency reads the
corresponding seven-slot K₂ source component.
-/
theorem termTwoSecondLiveFreqOfRoles_K2Target
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (k :
      Eq29.ClearedK2Index data.HN.carriers.sigma1 data.HN.carriers.sigma3
        data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1) :
    termTwoSecondLiveFreqOfRoles data shared left freq
        (eq29ClearedK2Target (sigma2 := data.HN.carriers.sigma2)
          (sigma4 := data.HN.carriers.sigma4) (phi6 := data.HN.carriers.phi6) k) =
      termTwoK2SourceOfRoles data shared left freq k := by
  rw [termTwoSecondLiveFreqOfRoles_eq_dualFrequencyAction_K2Map,
    dualFrequencyAction_eq29ClearedK2Map_target]

/-- The role-derived Term₂ `T2` live frequency does not read the private-left role. -/
theorem termTwoSecondLiveFreqOfRoles_left_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoSecondLiveFreqOfRoles data shared left freq =
      termTwoSecondLiveFreqOfRoles data shared left' freq := by
  rw [termTwoSecondLiveFreqOfRoles_eq_dualFrequencyAction_K2Map,
    termTwoSecondLiveFreqOfRoles_eq_dualFrequencyAction_K2Map,
    termTwoK2SourceOfRoles_left_irrel data shared left left' freq]

/--
**Term₂ live frequency is independent of the frozen `D` residual block.**
Mirror of `termOneLiveFreqOfRoles_freq_irrel`: `T4` reads only the eight
`W1,Y2,Z3,B4,P5,T6,Q0,N1` blocks, never `D0pp = freq.D`. -/
theorem termTwoLiveFreqOfRoles_freq_irrel {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq freq' : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoLiveFreqOfRoles data shared left freq =
      termTwoLiveFreqOfRoles data shared left freq' := by
  rfl

/--
**Term₂ K₄-source role injectivity.**  Mirror of
`termOneK1SourceOfRoles_injective_roles`: the eight-slot K₄ source is an
injective repackaging of `(shared, left)`, independent of the frozen
`freq = D` block. -/
theorem termTwoK4SourceOfRoles_injective_roles {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermTwoShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma3 data.HN.carriers.phi5
      data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq freq' : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (h : termTwoK4SourceOfRoles data shared left freq =
        termTwoK4SourceOfRoles data shared' left' freq') :
    shared = shared' ∧ left = left' := by
  classical
  obtain ⟨W, Z, P, Q⟩ := shared
  obtain ⟨W', Z', P', Q'⟩ := shared'
  obtain ⟨Y, B, T, N⟩ := left
  obtain ⟨Y', B', T', N'⟩ := left'
  have hslot : ∀ k, termTwoK4SourceOfRoles data ⟨W, Z, P, Q⟩ ⟨Y, B, T, N⟩ freq k =
      termTwoK4SourceOfRoles data ⟨W', Z', P', Q'⟩ ⟨Y', B', T', N'⟩ freq' k :=
    fun k => congrFun h k
  have hW : W = W' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_W1, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_W1 i)
  have hY : Y = Y' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_Y2, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_Y2 i)
  have hZ : Z = Z' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_Z3, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_Z3 i)
  have hB : B = B' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_B4, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_B4 i)
  have hP : P = P' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_P5, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_P5 i)
  have hT : T = T' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_T6, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_T6 i)
  have hQ : Q = Q' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_Q0, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_Q0 i)
  have hN : N = N' := by
    funext i
    simpa [termTwoK4SourceOfRoles, eq29ClearedK4SourceOf,
      eq29ClearedK4_N1, Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles] using
      hslot (eq29ClearedK4_N1 i)
  exact ⟨by rw [hW, hZ, hP, hQ], by rw [hY, hB, hT, hN]⟩

/--
The Term₂ role-derived `T4` live frequency is realized by the K₄ source tuple
through the cleared equation-(29) K₄ map.
-/
theorem termTwoLiveFreqOfRoles_eq_dualFrequencyAction_K4Map
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoLiveFreqOfRoles data shared left freq =
      dualFrequencyAction
        (eq29ClearedK4Map data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1)
        (termTwoK4SourceOfRoles data shared left freq) := by
  exact
    T4_eq_dualFrequencyAction_eq29ClearedK4Map
      data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
      data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
      data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
      (Eq29.ClearedFrequency.ofForcedProduct
        ((Eq29.ClearedFrequency.forcedProductEquivTermTwoRoles V
          data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
          data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
          data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1).symm (shared, left, freq)))

/--
The Term₂ role-derived `T4` live frequency determines the shared
`(W,Z,P,Q)` block and the private-left `(Y,B,T,N)` block.  The frozen `D`
residual is invisible to `T4`, so it is intentionally not recovered.
-/
theorem termTwoLiveFreqOfRoles_injective_roles
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared shared' : Eq29.ClearedFrequency.TermTwoShared V
      data.HN.carriers.sigma1 data.HN.carriers.sigma3 data.HN.carriers.phi5
      data.HN.carriers.psi7a)
    (left left' : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq freq' : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (h :
      termTwoLiveFreqOfRoles data shared left freq =
        termTwoLiveFreqOfRoles data shared' left' freq') :
    shared = shared' ∧ left = left' := by
  have hsource :
      termTwoK4SourceOfRoles data shared left freq =
        termTwoK4SourceOfRoles data shared' left' freq' := by
    apply
      dualFrequencyAction_eq29ClearedK4Map_injective
        data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
        data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
        data.HN.carriers.psi7a data.HN.carriers.d0Right data.HN.carriers.delta1
    simpa [termTwoLiveFreqOfRoles_eq_dualFrequencyAction_K4Map] using h
  exact termTwoK4SourceOfRoles_injective_roles data shared shared' left left'
    freq freq' hsource

/-! ## Term₂ `M₄` coefficient object (mirror of `termOneM1Coeff`) -/

/--
**Generalized `commonAmbientFactor` fixed-static expansion.**  The generalization of
`m1_commonAmbientFactor_fixedStatic_expand` to an arbitrary factor index `s : Fin 4`; that
lemma is the special case `s = 0`, and the proof does not use anything specific about `0`. -/
theorem commonAmbientFactor_fixedStatic_expand
    {l d : ℕ} {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (e : Fin d ≃ S ⊕ L) (static : HVertex S V) (liveFreq : L → V) :
    fourierCoeff B
        (fun live : HVertex L V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s
            (fun i => Sum.elim static live (e i))) liveFreq =
      ∑ staticFreq : S → V,
        (∑ T : Fin idx.1 → V,
          fourierCoeff B (theorem213ZoomLevelTable F idx) T *
            (if dualFrequencyAction
                ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T =
                (fun i => Sum.elim staticFreq liveFreq (e i))
              then 1 else 0)) *
          hCharacter B staticFreq static := by
  rw [fourierCoeff_restrict_fixedStatic_ofSplit B hB e
    (fun y : HVertex (Fin d) V => CommonAmbient.Factor.commonAmbientFactor F idx C s y)
    static liveFreq]
  apply Finset.sum_congr rfl
  intro staticFreq _
  rw [CommonAmbient.Factor.commonAmbientFactor_fourierCoeff_eq_sum_if B hB F idx C s
    (fun i => Sum.elim staticFreq liveFreq (e i))]

/--
**Generalized `commonAmbientFactor` fixed-static cleared form.**  Mirror of
`m1_commonAmbientFactor_fixedStatic_cleared`, generalized to arbitrary
`s : Fin 4` (same proof, `0 ↦ s` throughout). -/
theorem commonAmbientFactor_fixedStatic_cleared
    {l d : ℕ} {S L : Type*} {V : Type u}
    [Fintype S] [DecidableEq S] [Fintype L] [DecidableEq L]
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (idx : Fin (l + 1))
    (C : Fin 4 → FullRowRankMap (Fin idx.1) (Fin d)) (s : Fin 4)
    (e : Fin d ≃ S ⊕ L) (static : HVertex S V) (liveFreq : L → V) :
    fourierCoeff B
        (fun live : HVertex L V =>
          CommonAmbient.Factor.commonAmbientFactor F idx C s
            (fun i => Sum.elim static live (e i))) liveFreq =
      ∑ T : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T *
          (if (fun l : L =>
                dualFrequencyAction
                  ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                    (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inr l))) =
              liveFreq
            then
              hCharacter B
                (fun sIdx : S =>
                  dualFrequencyAction
                    ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                      (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inl sIdx)))
                static
            else 0) := by
  classical
  rw [commonAmbientFactor_fixedStatic_expand B hB F idx C s e static liveFreq]
  have key : ∀ T : Fin idx.1 → V,
      (∑ sf : S → V,
        (if dualFrequencyAction
            ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
              (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T =
            (fun i => Sum.elim sf liveFreq (e i)) then (1 : ℝ) else 0) *
          hCharacter B sf static) =
      (if (fun l : L =>
            dualFrequencyAction
              ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inr l))) = liveFreq
        then
          hCharacter B
            (fun s' : S =>
              dualFrequencyAction
                ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
                  (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T (e.symm (Sum.inl s')))
            static
        else 0) := by
    intro T
    set dfT :=
      dualFrequencyAction
        ((C s : FullRowRankMap (Fin idx.1) (Fin d)) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin d → F2)) T with hdfT
    set staticProj : S → V := fun s' => dfT (e.symm (Sum.inl s')) with hsp
    set liveProj : L → V := fun l => dfT (e.symm (Sum.inr l)) with hlp
    have hproj : Sum.elim staticProj liveProj = fun j => dfT (e.symm j) := by
      funext j; rcases j with s' | l <;> rfl
    have hiff : ∀ sf : S → V,
        (dfT = (fun i => Sum.elim sf liveFreq (e i))) ↔
          (sf = staticProj ∧ liveFreq = liveProj) := by
      intro sf
      constructor
      · intro h
        refine ⟨?_, ?_⟩
        · funext s'
          have hs := congrFun h (e.symm (Sum.inl s'))
          simpa [hsp] using hs.symm
        · funext l
          have hl := congrFun h (e.symm (Sum.inr l))
          simpa [hlp] using hl.symm
      · rintro ⟨h1, h2⟩
        funext i
        rw [h1, h2, hproj]
        show dfT i = dfT (e.symm (e i))
        rw [Equiv.symm_apply_apply]
    calc
      (∑ sf : S → V,
          (if dfT = (fun i => Sum.elim sf liveFreq (e i)) then (1 : ℝ) else 0) *
            hCharacter B sf static)
          = ∑ sf : S → V,
              (if (sf = staticProj ∧ liveFreq = liveProj) then (1 : ℝ) else 0) *
                hCharacter B sf static := by
            apply Finset.sum_congr rfl
            intro sf _
            rw [if_congr (hiff sf) rfl rfl]
      _ = (if liveProj = liveFreq then hCharacter B staticProj static else 0) := by
            by_cases hlive : liveFreq = liveProj
            · rw [ite_eq_left hlive.symm,
                Finset.sum_eq_single staticProj
                  (fun sf _ hsf => by rw [ite_eq_right (fun h => hsf h.1), zero_mul])
                  (fun h => absurd (Finset.mem_univ staticProj) h)]
              rw [ite_eq_left (And.intro rfl hlive), one_mul]
            · have hne : liveProj ≠ liveFreq := fun h => hlive h.symm
              rw [ite_eq_right hne]
              apply Finset.sum_eq_zero
              intro sf _
              rw [ite_eq_right (fun h => hlive h.2), zero_mul]
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro T _
  rw [← key T, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro sf _
  ring

/--
Mirror of `termOneCreprFin_dualFrequencyAction_split` at the `M₄` index `3`.
This identity transports the static/live coordinate split to row 4. -/
theorem termTwoCreprFin_dualFrequencyAction_split
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V)
    (x : CleanKAmbientSplitIndex data.HN.carriers.g data.HN.carriers.rRows
      data.HN.carriers.v data.HN.carriers.deltaTail data.HN.carriers.omega1
      data.HN.carriers.omega2 data.HN.carriers.gamma data.HN.carriers.gammaBar
      data.HN.carriers.w data.HN.carriers.psi7b data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.sigma3 data.HN.carriers.sigma4
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    dualFrequencyAction
        ((termOneCreprFin data 3 :
          FullRowRankMap (Fin idx.1) (Fin (Fintype.card data.form18BasisIndex))) :
          (Fin idx.1 → F2) →ₗ[F2] (Fin (Fintype.card data.form18BasisIndex) → F2))
        T ((termOneReprSplit data).symm x) =
      dualFrequencyAction
        (data.reprCoeffMapFun 3 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2))
        T (data.blockSplitEquiv.symm x) := by
  rw [termOneCreprFin, FullRowRankMap.dualFrequencyAction_codomainEquivAction]
  simp only []
  rw [Basis26.NormalForm.coe_reprCoeffFullRowRankMap]
  congr 1
  show (termOneReprAmbientEquiv data).symm ((termOneReprSplit data).symm x) =
    data.blockSplitEquiv.symm x
  simp only [termOneReprSplit, Equiv.symm_trans_apply, Equiv.symm_symm,
    Equiv.symm_apply_apply]

/--
**The M₄ live-coordinate coefficient map.**  The live projection of the
repr coefficient map `reprCoeffMapFun 3`.
-/
noncomputable def Basis26.NormalForm.m4LiveCoeffMap
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A) :
    (Fin i → F2) →ₗ[F2]
      (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1 → F2) :=
  (LinearMap.funLeft F2 F2
    (fun live => data.blockSplitEquiv.symm (Sum.inr live))).comp
    (data.reprCoeffMapFun 3)

/-- The dual-frequency action of `m4LiveCoeffMap` reads `reprCoeffMapFun 3` at
the corresponding live ambient coordinate. -/
theorem Basis26.NormalForm.dualFrequencyAction_m4LiveCoeffMap_apply
    {i l : ℕ} {A : Fin 4 → FullRowRankMap (Fin i) (Fin l)}
    (data : Basis26.NormalForm A)
    {V : Type*} [AddCommMonoid V] [Module F2 V]
    (T : Fin i → V)
    (live : CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
      data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
      data.HN.carriers.delta1) :
    dualFrequencyAction data.m4LiveCoeffMap T live =
      dualFrequencyAction (data.reprCoeffMapFun 3) T
        (data.blockSplitEquiv.symm (Sum.inr live)) := by
  classical
  let := NormalForm.Assembly.generatedFactorFirstThreeForm18FullVariableIndexFintype A data.U
  rw [Basis26.NormalForm.m4LiveCoeffMap,
    ← dualFrequencyAction_comp, dualFrequencyAction_funLeft_apply]

/--
**Term₂ `M₄` coefficient.**  Mirror of `termOneM1Coeff`:
the Fourier coefficient of the `M₄` factor
`CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 3`,
restricted to the live block with the static block fixed to `0`, at the
role-derived live frequency `termTwoLiveFreqOfRoles`. -/
def termTwoM4Coeff {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex]
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) : ℝ :=
  fourierCoeff B
    (fun live : HVertex
        (CleanKVariableIndex data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
          data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
          data.HN.carriers.delta1) V =>
      CommonAmbient.Factor.commonAmbientFactor F idx (termOneCreprFin data) 3
        (fun j => Sum.elim (0 : HVertex _ V) live (termOneReprSplit data j)))
    (termTwoLiveFreqOfRoles data shared left freq)

/--
**Term₂ `M₄` coefficient equals the `M₄` cleared sum in the repr
coefficient coordinates.**  Mirror of `termOneM1Coeff_eq_reprCleared`. -/
theorem termTwoM4Coeff_eq_reprCleared
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (shared : Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left : Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1)
    (freq : Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoM4Coeff data B F shared left freq =
      ∑ T : Fin idx.1 → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx) T *
          (if (fun live => dualFrequencyAction
                (data.reprCoeffMapFun 3 :
                  (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T
                (data.blockSplitEquiv.symm (Sum.inr live))) =
                termTwoLiveFreqOfRoles data shared left freq
            then
              hCharacter B
                (fun s => dualFrequencyAction
                  (data.reprCoeffMapFun 3 :
                    (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T
                  (data.blockSplitEquiv.symm (Sum.inl s)))
                (0 : HVertex _ V)
            else 0) := by
  refine (commonAmbientFactor_fixedStatic_cleared B hB F idx
      (termOneCreprFin data) 3 (termOneReprSplit data) (0 : HVertex _ V)
      (termTwoLiveFreqOfRoles data shared left freq)).trans ?_
  simp only [termTwoCreprFin_dualFrequencyAction_split]

/-! ## Term₂ rank layout -/

/--
**Term₂ Lemma 3.20 role blocks fit inside the source rank `idx.1`.**

Term₁ reads its bound from the full display of the `M₁` line of (26).  Term₂ uses the rank
inequality `data.termTwoRankBlocks_le` proved by the Section 5.5 construction; the analogue
`fourthInputRows = idx.1` of the Term₁ display identity does not hold in general.
-/
theorem termTwoRankBlocks_le_dataRank {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    FinePartition.FourthRowRank.termTwoRankBlocksFit data.HN.carriers := by
  exact data.termTwoRankBlocks_le

/-- **Term₂ prefix rank layout.**  This is derived from
`termTwoRankBlocks_le_dataRank` via the term-agnostic
`termOnePrefixRankLayout`. -/
theorem termTwoPrefixRankLayout_data {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                data.HN.carriers.delta1)))) +
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
            data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
              data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
              data.HN.carriers.delta1))) =
      idx.1 :=
  termOnePrefixRankLayout _ _ _ idx.1 (termTwoRankBlocks_le_dataRank data)

/-! ## Term₂ rank-layout finite reindexing -/

/-- The shared Term₂ frequency blocks concatenated into one tuple `W ++ Z ++ P ++ Q` of length
`σ₁ + σ₃ + φ₅ + ψ₇a`. -/
def termTwoSharedTail {V : Type v} {sigma1 sigma3 phi5 psi7a : ℕ}
    (shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a) :
    Fin (sigma1 + sigma3 + phi5 + psi7a) → V :=
  Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P) shared.Q

/-- The private-left Term₂ frequency blocks concatenated into one tuple `Y ++ B ++ T ++ N` of
length `σ₂ + σ₄ + φ₆ + δ₁`. -/
def termTwoLeftTail {V : Type v} {sigma2 sigma4 phi6 delta1 : ℕ}
    (left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1) :
    Fin (sigma2 + sigma4 + phi6 + delta1) → V :=
  Fin.append (Fin.append (Fin.append left.Y left.B) left.T) left.N

/-- The Term₂ frequency tuple of length `i = idx.1` in the Lemma 3.20 rank layout: the free
prefix `pref`, then the block `Qt`, then `termTwoSharedTail shared`, then
`termTwoLeftTail left`, cast to `Fin idx.1` along `termTwoPrefixRankLayout_data`. -/
def termTwoRankLayoutFrequency {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v}
    (data : Basis26.NormalForm A)
    (pref :
      Fin (idx.1 -
        ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
            data.HN.carriers.omega1 + data.HN.carriers.omega2 +
            data.HN.carriers.gamma + data.HN.carriers.psi7b) +
          ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
              data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
              data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V)
    (Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.gamma + data.HN.carriers.psi7b) → V)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a)
    (left :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1) :
    Fin idx.1 → V :=
  finTupleCast (termTwoPrefixRankLayout_data data)
    (Fin.append pref
      (Fin.append Qt (Fin.append (termTwoSharedTail shared) (termTwoLeftTail left))))

/-! ## Term₂ denominator reconciliation (mirror of `termOne_lemma320PrefixDenom_eq`;
pure arithmetic) -/

/--
**Term₂ Lemma 3.20 denominator reconciliation.**  Mirror of
`termOne_lemma320PrefixDenom_eq`, using `FourWiseGeneral.termTwoDim_eq_
lemma320_parts` in place of `termOneDim_eq_lemma320_parts`. -/
theorem termTwo_lemma320PrefixDenom_eq
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4
      phi6 delta1 s n : ℕ) :
    lemma320PrefixDenom s (r24 + deltaTail + omega1 + omega2 + gamma + psi7b)
        (sigma1 + sigma3 + phi5 + psi7a) (sigma2 + sigma4 + phi6 + delta1) n =
      FourWiseGeneral.termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3
          phi5 psi7a sigma2 sigma4 phi6 delta1 *
        ((s + ((r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
            ((sigma1 + sigma3 + phi5 + psi7a) + (sigma2 + sigma4 + phi6 + delta1)))) + n) := by
  rw [FourWiseGeneral.termTwoDim_eq_lemma320_parts]
  unfold lemma320PrefixDenom
  ring

/-! ## Term₂ corrected first factor (mirror of `termOneCorrectedFirstFactor`) -/

/--
**The Term₂ first factor of Lemma 7.3 / eq. (30)** (mirror of
`termOneCorrectedFirstFactor`).  The `t`-block `Qt` and the `q`-block
`left` are summed outside the square; the compression `s`-prefix is the only
sum inside the square; the `p`-block is pinned to `shared = (W,Z,P,Q)`.
Independent of `TermTwoFreq` (the `D`-frequency, which belongs to the
companion Parseval factor). -/
def termTwoCorrectedFirstFactor {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) : ℝ :=
  ∑ Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
      data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
    ∑ left :
      Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
        data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
      (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                data.HN.carriers.delta1)))) → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
          (finTupleCast (termTwoPrefixRankLayout_data data)
            (Fin.append pref
              (Fin.append Qt
                (Fin.append
                  (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P)
                    shared.Q)
                  (Fin.append (Fin.append (Fin.append left.Y left.B) left.T)
                    left.N)))))) ^ 2

theorem termTwoCorrectedFirstFactor_nonneg {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    0 ≤ termTwoCorrectedFirstFactor data B F shared := by
  unfold termTwoCorrectedFirstFactor
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/--
The corrected Term₂ first factor is the double prefix-pair expansion of the
M₄ square.  This is the Lemma 7.3 mirror of
`termOneCorrectedFirstFactor_eq_prefixPairSum`: the private `left` and `Qt`
blocks are outside the square, while only the compression prefix is paired.
-/
theorem termTwoCorrectedFirstFactor_eq_prefixPairSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    termTwoCorrectedFirstFactor data B F shared =
      ∑ Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ left :
          Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
          let coeffAt :
              (Fin (idx.1 -
                ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                      data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                    (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                      data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V) → ℝ :=
            fun pref =>
              fourierCoeff B (theorem213ZoomLevelTable F idx)
                (finTupleCast (termTwoPrefixRankLayout_data data)
                  (Fin.append pref
                    (Fin.append Qt
                      (Fin.append
                        (Fin.append (Fin.append (Fin.append shared.W shared.Z)
                          shared.P) shared.Q)
                        (Fin.append (Fin.append (Fin.append left.Y left.B) left.T)
                          left.N)))))
          ∑ pref₁, ∑ pref₂, coeffAt pref₁ * coeffAt pref₂ := by
  classical
  unfold termTwoCorrectedFirstFactor
  apply Finset.sum_congr rfl
  intro Qt _
  apply Finset.sum_congr rfl
  intro left _
  rw [finset_sum_sq_eq_sum_sum_mul]

/--
Square form of `termTwoCorrectedFirstFactor` in terms of the rank-layout frequency
`termTwoRankLayoutFrequency`.

This is the M₄ first-factor mass exactly as Lemma 7.3 uses it: for fixed shared
`(W,Z,P,Q)`, sum over the private `(Qt,left)` role and square the
prefix-collapsed Fourier coefficient.
-/
theorem termTwoCorrectedFirstFactor_eq_rankLayoutPrefixSumSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a) :
    termTwoCorrectedFirstFactor data B F shared =
      ∑ Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ left :
          Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
          (∑ pref :
            Fin (idx.1 -
              ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                    data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                  (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                    data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx)
              (termTwoRankLayoutFrequency data pref Qt shared left)) ^ 2 := by
  classical
  unfold termTwoCorrectedFirstFactor
  apply Finset.sum_congr rfl
  intro Qt _
  apply Finset.sum_congr rfl
  intro left _
  apply congrArg (fun x : ℝ => x ^ 2)
  apply Finset.sum_congr rfl
  intro pref _
  simp [termTwoRankLayoutFrequency, termTwoSharedTail, termTwoLeftTail]

/-! ## Term₂ restricted Fourier mass identity -/

/--
**Term₂ private-left block reindexing.**  Mirror of `sum_termOneLeft_append_
eq_sum`, using `termTwoLeftEquivTuple` in place of `termOneLeftEquivTuple`. -/
theorem sum_termTwoLeft_append_eq_sum {V : Type v} [Fintype V]
    (sigma2 sigma4 phi6 delta1 : ℕ)
    (g : (Fin (sigma2 + sigma4 + phi6 + delta1) → V) → ℝ) :
    (∑ left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1,
      g (Fin.append (Fin.append (Fin.append left.Y left.B) left.T) left.N)) =
      ∑ S : Fin (sigma2 + sigma4 + phi6 + delta1) → V, g S := by
  classical
  have htuple :
      (∑ left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1,
        g (Fin.append (Fin.append (Fin.append left.Y left.B) left.T) left.N)) =
        ∑ Y : Fin sigma2 → V, ∑ B : Fin sigma4 → V, ∑ T : Fin phi6 → V,
          ∑ N : Fin delta1 → V,
          g (Fin.append (Fin.append (Fin.append Y B) T) N) := by
    rw [Fintype.sum_equiv
      (Eq29.ClearedFrequency.termTwoLeftEquivTuple V sigma2 sigma4 phi6 delta1)
      (fun left => g (Fin.append (Fin.append (Fin.append left.Y left.B) left.T) left.N))
      (fun tup => g (Fin.append (Fin.append (Fin.append tup.1 tup.2.1) tup.2.2.1) tup.2.2.2))
      (fun left => rfl)]
    simp [Fintype.sum_prod_type]
  rw [htuple]
  exact sum_finAppend4_eq_sum g

/--
**Term₂ shared block reindexing.**  Mirror of
`sum_termOneShared_append_eq_sum`, flattening the `(W,Z,P,Q)` shared block.
-/
theorem sum_termTwoShared_append_eq_sum {V : Type v} [Fintype V]
    (sigma1 sigma3 phi5 psi7a : ℕ)
    (g : (Fin (sigma1 + sigma3 + phi5 + psi7a) → V) → ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
      g (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P) shared.Q)) =
      ∑ S : Fin (sigma1 + sigma3 + phi5 + psi7a) → V, g S := by
  classical
  have htuple :
      (∑ shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
        g (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P) shared.Q)) =
        ∑ W : Fin sigma1 → V, ∑ Z : Fin sigma3 → V, ∑ P : Fin phi5 → V,
          ∑ Q : Fin psi7a → V,
          g (Fin.append (Fin.append (Fin.append W Z) P) Q) := by
    rw [Fintype.sum_equiv
      (Eq29.ClearedFrequency.termTwoSharedEquivTuple V sigma1 sigma3 phi5 psi7a)
      (fun shared => g (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P)
        shared.Q))
      (fun tup => g (Fin.append (Fin.append (Fin.append tup.1 tup.2.1) tup.2.2.1)
        tup.2.2.2))
      (fun shared => rfl)]
    simp [Fintype.sum_prod_type]
  rw [htuple]
  exact sum_finAppend4_eq_sum g

/--
**Term₂ role-tail reindexing.**  Summing over the shared `(W,Z,P,Q)` block and
private-left `(Y,B,T,N)` block is the same as summing over the flattened `p+q`
tail used by the Term₂ rank-layout split.
-/
theorem sum_termTwoSharedLeftTail_eq_sum {V : Type v} [Fintype V]
    (sigma1 sigma3 phi5 psi7a sigma2 sigma4 phi6 delta1 : ℕ)
    (g :
      (Fin ((sigma1 + sigma3 + phi5 + psi7a) + (sigma2 + sigma4 + phi6 + delta1)) →
          V) →
        ℝ) :
    (∑ shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
      ∑ left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1,
        g (Fin.append (termTwoSharedTail shared) (termTwoLeftTail left))) =
      ∑ roles :
        Fin ((sigma1 + sigma3 + phi5 + psi7a) + (sigma2 + sigma4 + phi6 + delta1)) →
          V,
        g roles := by
  classical
  calc
    (∑ shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
      ∑ left : Eq29.ClearedFrequency.TermTwoLeft V sigma2 sigma4 phi6 delta1,
        g (Fin.append (termTwoSharedTail shared) (termTwoLeftTail left)))
        = ∑ shared : Eq29.ClearedFrequency.TermTwoShared V sigma1 sigma3 phi5 psi7a,
            ∑ leftTail : Fin (sigma2 + sigma4 + phi6 + delta1) → V,
              g (Fin.append (termTwoSharedTail shared) leftTail) := by
          apply Finset.sum_congr rfl
          intro shared _
          exact sum_termTwoLeft_append_eq_sum sigma2 sigma4 phi6 delta1
            (fun leftTail => g (Fin.append (termTwoSharedTail shared) leftTail))
    _ = ∑ sharedTail : Fin (sigma1 + sigma3 + phi5 + psi7a) → V,
          ∑ leftTail : Fin (sigma2 + sigma4 + phi6 + delta1) → V,
            g (Fin.append sharedTail leftTail) := by
          exact sum_termTwoShared_append_eq_sum sigma1 sigma3 phi5 psi7a
            (fun sharedTail =>
              ∑ leftTail : Fin (sigma2 + sigma4 + phi6 + delta1) → V,
                g (Fin.append sharedTail leftTail))
    _ = ∑ roles :
          Fin ((sigma1 + sigma3 + phi5 + psi7a) +
              (sigma2 + sigma4 + phi6 + delta1)) → V,
          g roles := sum_finAppend_eq_sum g

/--
**Term₂ rank-layout frequency reindexing.**  A raw frequency
`T : Fin idx.1 → V` can be summed equivalently as the paper's Term₂
`(pref, Qt, shared, left)` coordinates.
-/
theorem sum_termTwoRankLayoutFrequency_eq_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (g : (Fin idx.1 → V) → ℝ) :
    (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
      ∑ Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ shared :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ left :
            Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
            g (termTwoRankLayoutFrequency data pref Qt shared left)) =
      ∑ T : Fin idx.1 → V, g T := by
  classical
  simp only [termTwoRankLayoutFrequency, termTwoSharedTail, termTwoLeftTail]
  calc
    (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
      ∑ Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ shared :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ left :
            Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
            g (finTupleCast (termTwoPrefixRankLayout_data data)
              (Fin.append pref
                (Fin.append Qt
                  (Fin.append
                    (Fin.append (Fin.append (Fin.append shared.W shared.Z) shared.P)
                      shared.Q)
                    (Fin.append (Fin.append (Fin.append left.Y left.B) left.T)
                      left.N)))))) =
        ∑ pref :
          Fin (idx.1 -
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                  data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                  data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
          ∑ Qt : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
            ∑ roles :
              Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                    data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                  (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                    data.HN.carriers.phi6 + data.HN.carriers.delta1)) → V,
              g (finTupleCast (termTwoPrefixRankLayout_data data)
                (Fin.append pref (Fin.append Qt roles))) := by
          apply Finset.sum_congr rfl
          intro pref _
          apply Finset.sum_congr rfl
          intro Qt _
          exact sum_termTwoSharedLeftTail_eq_sum data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a
            data.HN.carriers.sigma2 data.HN.carriers.sigma4
            data.HN.carriers.phi6 data.HN.carriers.delta1
            (fun roles =>
              g (finTupleCast (termTwoPrefixRankLayout_data data)
                (Fin.append pref (Fin.append Qt roles))))
    _ = ∑ T : Fin idx.1 → V, g T :=
          sum_rankLayoutFinTupleCast_eq_sum (termTwoPrefixRankLayout_data data) g

/--
**Term₂ paired rank-layout reindexing.**  The raw first/third frequency pair
sum is equivalently a sum over two copies of the Term₂
`(pref, Qt, shared, left)` layout.
-/
theorem sum_termTwoRankLayoutFrequency_pair_eq_sum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (g : (Fin idx.1 → V) → (Fin idx.1 → V) → ℝ) :
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
      ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ shared1 :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ left1 :
            Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
            ∑ pref2 :
              Fin (idx.1 -
                ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                      data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                    (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                      data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
              ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                ∑ shared2 :
                  Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
                  ∑ left2 :
                    Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                      data.HN.carriers.sigma4 data.HN.carriers.phi6
                      data.HN.carriers.delta1,
                    g (termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1)
                      (termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2)) =
      ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V, g T1 T3 := by
  classical
  calc
    (∑ pref1 :
        Fin (idx.1 -
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
      ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ shared1 :
          Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
            data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
          ∑ left1 :
            Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
              data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
            ∑ pref2 :
              Fin (idx.1 -
                ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                      data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                    (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                      data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
              ∑ Qt2 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
                ∑ shared2 :
                  Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                    data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
                  ∑ left2 :
                    Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                      data.HN.carriers.sigma4 data.HN.carriers.phi6
                      data.HN.carriers.delta1,
                    g (termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1)
                      (termTwoRankLayoutFrequency data pref2 Qt2 shared2 left2))
        = ∑ pref1 :
            Fin (idx.1 -
              ((data.HN.carriers.r24 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.gamma + data.HN.carriers.psi7b) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 +
                    data.HN.carriers.phi5 + data.HN.carriers.psi7a) +
                  (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 +
                    data.HN.carriers.phi6 + data.HN.carriers.delta1)))) → V,
          ∑ Qt1 : Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
            ∑ shared1 :
              Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
                data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a,
              ∑ left1 :
                Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
                  data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
                ∑ T3 : Fin idx.1 → V,
                  g (termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1) T3 := by
          apply Finset.sum_congr rfl
          intro pref1 _
          apply Finset.sum_congr rfl
          intro Qt1 _
          apply Finset.sum_congr rfl
          intro shared1 _
          apply Finset.sum_congr rfl
          intro left1 _
          exact sum_termTwoRankLayoutFrequency_eq_sum data
            (fun T3 => g (termTwoRankLayoutFrequency data pref1 Qt1 shared1 left1) T3)
    _ = ∑ T1 : Fin idx.1 → V, ∑ T3 : Fin idx.1 → V, g T1 T3 :=
          sum_termTwoRankLayoutFrequency_eq_sum data
            (fun T1 => ∑ T3 : Fin idx.1 → V, g T1 T3)

/--
**Term₂ corrected first-factor mass = Lemma 3.20 restricted Fourier mass.**
Mirror of `termOne_reprClearedAvgSq_le_restrictedMass_semidiagonal` (at `a = 0`,
with equality): the inner `∑ pref` collapses to the `a = 0` prefix restriction
(`sum_fourierCoeff_append_eq_fourierCoeff_zeroPrefix`), and by Parseval
(`lemma320RestrictedFourierMass_eq_sum_sq`) the right-hand side matches term by term.
These identities and
`termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff` do not depend on the
term and are used unchanged; the Term₂-specific input is `sum_termTwoLeft_append_eq_sum`. -/
theorem termTwo_reprClearedAvgSq_le_restrictedMass_semidiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (_hBasis : BasisInvariant F)
    (_hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a ×
        Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (s : ℕ)
    (hs :
      s +
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                data.HN.carriers.delta1))) =
        idx.1)
    (hlenF :
      (s +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1)))) +
          (l - idx.1) =
        l) :
    ∃ a : HVertex (Fin s) V,
      (∑ Qt :
          Fin (data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) → V,
        ∑ left :
          Eq29.ClearedFrequency.TermTwoLeft V data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1,
          (∑ pref : Fin s → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx)
              (finTupleCast hs
                (Fin.append pref
                  (Fin.append Qt
                    (Fin.append
                      (Fin.append (Fin.append (Fin.append shared.1.W shared.1.Z) shared.1.P)
                        shared.1.Q)
                      (Fin.append (Fin.append (Fin.append left.Y left.B) left.T)
                        left.N)))))) ^ 2) ≤
        lemma320RestrictedFourierMass B
          (lemma320PrefixFunction
            (s := s)
            (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
            (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
              data.HN.carriers.psi7a)
            (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
              data.HN.carriers.delta1)
            (n := l - idx.1)
            (recastTupleFunction hlenF F) a)
          (Fin.append (Fin.append (Fin.append shared.1.W shared.1.Z) shared.1.P)
            shared.1.Q) := by
  classical
  refine ⟨0, ?_⟩
  apply le_of_eq
  rw [lemma320RestrictedFourierMass_eq_sum_sq B hB
    (lemma320PrefixFunction
      (s := s)
      (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
        data.HN.carriers.psi7a)
      (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
        data.HN.carriers.delta1)
      (n := l - idx.1)
      (recastTupleFunction hlenF F) (0 : HVertex (Fin s) V))
    (Fin.append (Fin.append (Fin.append shared.1.W shared.1.Z) shared.1.P) shared.1.Q)]
  refine Finset.sum_congr rfl (fun Qt _ => ?_)
  rw [← sum_termTwoLeft_append_eq_sum data.HN.carriers.sigma2 data.HN.carriers.sigma4
    data.HN.carriers.phi6 data.HN.carriers.delta1
    (fun Tf =>
      (fourierCoeff B
        (lemma320PrefixFunction (recastTupleFunction hlenF F) (0 : HVertex (Fin s) V))
        (Fin.append Qt
          (Fin.append (Fin.append (Fin.append (Fin.append shared.1.W shared.1.Z) shared.1.P)
            shared.1.Q) Tf))) ^ 2)]
  refine Finset.sum_congr rfl (fun left _ => ?_)
  rw [termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff B hB F hs hlenF]

/-! ## Term₂ first-factor bound for `idx.1 < l` (mirror of
`termOne_reprCleared_avgSq_le_final_semidiagonal`) -/

/--
**Term₂ first-factor bound.**  Mirror of
`termOne_reprCleared_avgSq_le_final_semidiagonal`: the corrected first factor is
`≤ lemma320FinalBound idx.1 (termTwoDim · l) eps` when the zoom tail is nonempty, `idx.1 < l`.
The proof combines the restricted-mass identity, `lemma320PrefixFunction_le_final` and the
denominator reconciliation, using `termTwoRankBlocks_le_dataRank` through
`termTwoPrefixRankLayout_data`. -/
theorem termTwo_reprCleared_avgSq_le_final_semidiagonal
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (_hε : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a ×
        Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right)
    (hlt : idx.1 < l) :
    termTwoCorrectedFirstFactor data B F shared.1 ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termTwoDim data.HN.carriers.r24 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 * l)
        eps := by
  classical
  set s : ℕ :=
    idx.1 -
      ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
          data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
            data.HN.carriers.psi7a) +
          (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
            data.HN.carriers.delta1))) with hsdef
  have hs :
        s +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1))) =
          idx.1 :=
    termTwoPrefixRankLayout_data data
  have hlenF :
      (s +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1)))) +
          (l - idx.1) =
        l := by
    rw [hs]; omega
  have hF' : BasisInvariant (recastTupleFunction hlenF F) :=
    recastTupleFunction_basisInvariant hlenF hBasis
  have h01' : ∀ x, recastTupleFunction hlenF F x = 0 ∨ recastTupleFunction hlenF F x = 1 :=
    fun x => h01 _
  have hpr' :
      HPseudorandom (recastTupleFunction hlenF F)
        (s +
          ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                data.HN.carriers.psi7a) +
              (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                data.HN.carriers.delta1)))) eps :=
    (HPseudorandom.recastTupleFunction hlenF hpr).mono_rank (le_of_eq hs)
  have hrn :
      s +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1))) <
          (s +
                ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                      data.HN.carriers.omega2 + data.HN.carriers.gamma +
                        data.HN.carriers.psi7b) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                      data.HN.carriers.psi7a) +
                    (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                      data.HN.carriers.delta1)))) +
            (l - idx.1) := by
    rw [hs]; omega
  obtain ⟨a, ha⟩ :=
    termTwo_reprClearedAvgSq_le_restrictedMass_semidiagonal data B hB F hBasis hb
      shared s hs hlenF
  have hfinal :=
    lemma320PrefixFunction_le_final
      (s := s)
      (t := data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
        data.HN.carriers.psi7a)
      (q := data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
        data.HN.carriers.delta1)
      (n := l - idx.1)
      hrn B hB (F := recastTupleFunction hlenF F) hF' hpr' h01'
      a
      (Fin.append (Fin.append (Fin.append shared.1.W shared.1.Z) shared.1.P) shared.1.Q)
  have hbound_eq :
      lemma320FinalBound
          (s +
            ((data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
                  data.HN.carriers.psi7a) +
                (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
                  data.HN.carriers.delta1))))
          (lemma320PrefixDenom s
            (data.HN.carriers.r24 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.gamma + data.HN.carriers.psi7b)
            (data.HN.carriers.sigma1 + data.HN.carriers.sigma3 + data.HN.carriers.phi5 +
              data.HN.carriers.psi7a)
            (data.HN.carriers.sigma2 + data.HN.carriers.sigma4 + data.HN.carriers.phi6 +
              data.HN.carriers.delta1)
            (l - idx.1)) eps =
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim data.HN.carriers.r24 data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
            data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 * l)
          eps := by
    rw [termTwo_lemma320PrefixDenom_eq data.HN.carriers.r24 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
      data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
      data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
      data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 s (l - idx.1)]
    rw [hs]
    have hll : idx.1 + (l - idx.1) = l := by omega
    rw [hll]
  rw [hbound_eq] at hfinal
  exact ha.trans hfinal

/--
The Term₂ first-factor bound `termTwoCorrectedFirstFactor ≤ lemma320FinalBound idx.1
(termTwoDim · l) eps`, mirror of `termOne_reprCleared_avgSq_le_final`.  It assumes
`idx.1 < l`; the degenerate case `idx.1 = l` (empty zoom tail) is outside the paper's range. -/
theorem termTwo_reprCleared_avgSq_le_final
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (hε : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidx : idx.1 < l)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a ×
        Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right) :
    termTwoCorrectedFirstFactor data B F shared.1 ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termTwoDim data.HN.carriers.r24 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
          data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
          data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
          data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 * l)
        eps :=
  termTwo_reprCleared_avgSq_le_final_semidiagonal data B hB F hBasis h01 hε hpr hb
    shared hidx

/-! ## The Term₂ first-factor bound -/

/--
The Term₂ Lemma 3.20 first-factor bound: for every shared block, the corrected first factor
is at most `lemma320FinalBound idx.1 (termTwoDim · l) eps`.  It assumes basis invariance, a
`{0,1}`-valued `F`, pseudorandomness, a nonempty zoom tail `idx.1 < l`, and
`data.form18Basis = data.migratedForm18Basis`.  The proof applies
`termTwo_reprCleared_avgSq_le_final`; its rank budget is supplied by
`termTwoRankBlocks_le_dataRank`. -/
theorem MainTheorem.TermTwo.SecondFactor.termTwo_hbase_reprCoeff
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hBasis : BasisInvariant F) (h01 : ∀ x, F x = 0 ∨ F x = 1)
    {eps : ℝ} (hε : 0 ≤ eps) (hpr : HPseudorandom F idx.1 eps)
    (hidx : idx.1 < l)
    (hb :
      data.form18Basis = data.migratedForm18Basis) :
    ∀ shared :
      Eq29.ClearedFrequency.TermTwoShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma3 data.HN.carriers.phi5 data.HN.carriers.psi7a ×
        Eq29.ClearedFrequency.TermTwoFreq V data.HN.carriers.d0Right,
      termTwoCorrectedFirstFactor data B F shared.1 ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termTwoDim data.HN.carriers.r24 data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.gamma
            data.HN.carriers.psi7b data.HN.carriers.sigma1 data.HN.carriers.sigma3
            data.HN.carriers.phi5 data.HN.carriers.psi7a data.HN.carriers.sigma2
            data.HN.carriers.sigma4 data.HN.carriers.phi6 data.HN.carriers.delta1 * l) eps := by
  intro shared
  exact termTwo_reprCleared_avgSq_le_final data B hB F hBasis h01 hε hpr hidx hb shared

end Grassmann.Pseudorandom
