import Grassmann.Pseudorandom.Theorem215.TermOne.HbaseMainCaseSigmaAbsorption

/-!
# The Term₁ first factor in the D1 case

Part of the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006), for the D1 case of Term₁. The level-`idx.1` coordinates
are laid out as a prefix of length `termOneD1PrefixLength`, a static tail `Qt`, and the shared
`(W,Y,D)` and private-left `(Q,N,P,T)` role blocks.

The file proves:

* rank-layout expansions of the first factor `termOneCorrectedFirstFactor`, as a double
  prefix-pair sum and as a sum of squares;
* the definition of the prefix-parametrized Lemma 3.20 mass `termOneD1PrefixFirstFactor` at a
  value prefix `a`, and its equality with the prefix-twisted first factor
  `termOneCorrectedFirstFactorAtPrefix` (at `a = 0`, with `termOneCorrectedFirstFactor`);
* the expression of `termOneD1PrefixFirstFactor` as the average over `Qt` of the fiber masses
  `termOneD1PrefixTailFiberMass`;
* the bound of `termOneD1PrefixFirstFactor` by `lemma320FinalBound`, uniform in the prefix, and
  the resulting bound on the maximum over keys used in the Lemma A.5 step.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

universe v

/--
`termOneCorrectedFirstFactor` written as a double sum over prefix-pair frequencies, with the
frequencies built by `termOneRankLayoutFrequency` as in the D1 aggregate.
-/
theorem termOneCorrectedFirstFactor_eq_rankLayoutPrefixPairSum
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneCorrectedFirstFactor data B F shared =
      ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ left :
          Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
          ∑ pref₁ :
            Fin (idx.1 -
              ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
            ∑ pref₂ :
              Fin (idx.1 -
                ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                      data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                      data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
              fourierCoeff B (theorem213ZoomLevelTable F idx)
                  (termOneRankLayoutFrequency data pref₁ Qt shared left) *
                fourierCoeff B (theorem213ZoomLevelTable F idx)
                  (termOneRankLayoutFrequency data pref₂ Qt shared left) := by
  classical
  rw [termOneCorrectedFirstFactor_eq_prefixPairSum data B F shared]
  apply Finset.sum_congr rfl
  intro Qt _
  apply Finset.sum_congr rfl
  intro left _
  simp [termOneRankLayoutFrequency, termOneSharedTail, termOneLeftTail]

/--
`termOneCorrectedFirstFactor` as a sum of squares: for fixed shared `(W,Y,D)`, the sum over the
private `(Qt, left)` role of the square of the Fourier coefficient summed over the prefix
frequency. This is the M₁ mass of Lemma 7.2, the zero-shift case of the shifted fixed-static
autocorrelation of the D1 argument.
-/
theorem termOneCorrectedFirstFactor_eq_rankLayoutPrefixSumSq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneCorrectedFirstFactor data B F shared =
      ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
        ∑ left :
          Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
          (∑ pref :
            Fin (idx.1 -
              ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                  data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                  data.HN.carriers.v + data.HN.carriers.gammaBar) +
                ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
            fourierCoeff B (theorem213ZoomLevelTable F idx)
              (termOneRankLayoutFrequency data pref Qt shared left)) ^ 2 := by
  classical
  unfold termOneCorrectedFirstFactor
  apply Finset.sum_congr rfl
  intro Qt _
  apply Finset.sum_congr rfl
  intro left _
  apply congrArg (fun x : ℝ => x ^ 2)
  apply Finset.sum_congr rfl
  intro pref _
  simp [termOneRankLayoutFrequency, termOneSharedTail, termOneLeftTail]

/-- The length of the prefix retained by the Term₁ Lemma 3.20 fiber. -/
abbrev termOneD1PrefixLength
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : ℕ :=
  idx.1 -
    ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar) +
      ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)))

/-- The number of source coordinates before the seven `K₁` role blocks: the prefix followed by
the static tail. -/
abbrev termOneD1PrefixStaticTailLength
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) : ℕ :=
  termOneD1PrefixLength data +
    (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar)

/-- The prefix, the static tail and the seven `K₁` role blocks together have length `idx.1`. -/
theorem termOneD1PrefixStaticTail_add_liveRoleLength
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    termOneD1PrefixStaticTailLength data +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6)) =
      idx.1 := by
  have h := termOnePrefixRankLayout_data data
  dsimp only [termOneD1PrefixStaticTailLength, termOneD1PrefixLength]
  omega

/-- The Term₁ source level `idx.1` plus the zoom tail `l - idx.1` is the ambient length `l`. -/
theorem termOneD1PrefixZoomLength
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    (data : Basis26.NormalForm A) :
    (termOneD1PrefixLength data +
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) +
        (l - idx.1) = l := by
  rw [termOnePrefixRankLayout_data data]
  omega

/--
The Term₁ first-factor mass at a fixed value prefix `a`: the Lemma 3.20 restricted Fourier mass
of the prefix function `lemma320PrefixFunction` at `a`, at the shared frequency `(W,Y,D)`.
At `a = 0` it is `termOneCorrectedFirstFactor`
(`termOneCorrectedFirstFactor_eq_prefixFirstFactor_zero`); Lemma 7.2 needs it at arbitrary `a`,
and the Lemma 3.20 bound `termOneD1PrefixFirstFactor_le_final` is uniform in `a`.
-/
noncomputable def termOneD1PrefixFirstFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  lemma320RestrictedFourierMass B
    (lemma320PrefixFunction
      (s := termOneD1PrefixLength data)
      (t := data.HN.carriers.r13 + data.HN.carriers.deltaTail +
        data.HN.carriers.omega1 + data.HN.carriers.omega2 +
        data.HN.carriers.v + data.HN.carriers.gammaBar)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
        data.HN.carriers.d0Right)
      (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
        data.HN.carriers.phi5 + data.HN.carriers.phi6)
      (n := l - idx.1)
      (recastTupleFunction (termOneD1PrefixZoomLength data) F) a)
    (Fin.append (Fin.append shared.W shared.Y) shared.D)

/--
`termOneCorrectedFirstFactor` equals `termOneD1PrefixFirstFactor` at the zero prefix: the sum over
prefix frequencies collapses to restriction at the zero prefix, and Parseval identifies the
remaining private-role sum with `lemma320RestrictedFourierMass`.
-/
theorem termOneCorrectedFirstFactor_eq_prefixFirstFactor_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneCorrectedFirstFactor data B F shared =
      termOneD1PrefixFirstFactor data B F 0 shared := by
  classical
  unfold termOneCorrectedFirstFactor termOneD1PrefixFirstFactor
  rw [lemma320RestrictedFourierMass_eq_sum_sq B hB
    (lemma320PrefixFunction
      (recastTupleFunction (termOneD1PrefixZoomLength data) F)
      (0 : HVertex (Fin (termOneD1PrefixLength data)) V))
    (Fin.append (Fin.append shared.W shared.Y) shared.D)]
  apply Finset.sum_congr rfl
  intro Qt _
  rw [← sum_termOneLeft_append_eq_sum data.HN.carriers.psi7a
    data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6
    (fun leftTail =>
      (fourierCoeff B
        (lemma320PrefixFunction
          (recastTupleFunction (termOneD1PrefixZoomLength data) F)
          (0 : HVertex (Fin (termOneD1PrefixLength data)) V))
        (Fin.append Qt
          (Fin.append (Fin.append (Fin.append shared.W shared.Y) shared.D)
            leftTail))) ^ 2)]
  apply Finset.sum_congr rfl
  intro left _
  rw [termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff
    B hB F (termOnePrefixRankLayout_data data) (termOneD1PrefixZoomLength data)]

/--
Restricting the level-`idx.1` zoom table to the prefix `a` gives the Lemma 3.20 prefix function
at `a`. This generalizes
`theorem213ZoomLevelTable_finTupleCast_append_zero_eq_lemma320PrefixFunction` from the zero prefix
to an arbitrary one; both recastings of `F` agree by `zoomLevel_rankCast`.
-/
theorem theorem213ZoomLevelTable_finTupleCast_append_eq_lemma320PrefixFunction
    {l : ℕ} {idx : Fin (l + 1)} {V : Type v}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    {s t p q : ℕ}
    (F : HVertex (Fin l) V → ℝ)
    (hs : s + (t + (p + q)) = idx.1)
    (hlenF : (s + (t + (p + q))) + (l - idx.1) = l)
    (a : HVertex (Fin s) V)
    (rest : Fin (t + (p + q)) → V) :
    theorem213ZoomLevelTable F idx (finTupleCast hs (Fin.append a rest)) =
      lemma320PrefixFunction (s := s) (t := t) (p := p) (q := q) (n := l - idx.1)
        (recastTupleFunction hlenF F) a rest := by
  have hrank :=
    zoomLevel_rankCast hs (recastTupleFunction hlenF F) (Fin.append a rest)
  rw [recastTupleFunction_recastTupleFunction] at hrank
  unfold theorem213ZoomLevelTable lemma320PrefixFunction
  exact hrank

/--
At a value prefix `a`, the sum over prefix frequencies `pref` of the zoom-table Fourier
coefficient at `pref ++ rest` weighted by `hCharacter B pref a` is the Fourier coefficient at
`rest` of the Lemma 3.20 prefix function at `a`. This is `fourierCoeff_restrict_fixedStatic`
transported to the zoom table; at `a = 0` all weights are `1` (compare
`termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff`).
-/
theorem termOne_sum_pref_hCharacter_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff
    {l : ℕ} {idx : Fin (l + 1)} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {s t p q : ℕ}
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hs : s + (t + (p + q)) = idx.1)
    (hlenF : (s + (t + (p + q))) + (l - idx.1) = l)
    (a : HVertex (Fin s) V)
    (rest : Fin (t + (p + q)) → V) :
    (∑ pref : Fin s → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx)
          (finTupleCast hs (Fin.append pref rest)) *
        hCharacter B pref a) =
      fourierCoeff B
        (lemma320PrefixFunction (s := s) (t := t) (p := p) (q := q)
          (n := l - idx.1) (recastTupleFunction hlenF F) a) rest := by
  classical
  have hlemA :=
    fourierCoeff_restrict_fixedStatic B hB
      (recastTupleFunction hs (theorem213ZoomLevelTable F idx)) a rest
  simp only [fourierCoeff_recastTupleFunction] at hlemA
  have hfun :
      (fun z : HVertex (Fin (t + (p + q))) V =>
          recastTupleFunction hs (theorem213ZoomLevelTable F idx)
            (Fin.append a z)) =
        lemma320PrefixFunction (s := s) (t := t) (p := p) (q := q)
          (n := l - idx.1) (recastTupleFunction hlenF F) a := by
    funext z
    exact theorem213ZoomLevelTable_finTupleCast_append_eq_lemma320PrefixFunction
      F hs hlenF a z
  rw [hfun] at hlemA
  exact hlemA.symm

/--
The Term₁ first factor twisted by a value prefix `a`: `termOneCorrectedFirstFactor` with the inner
sum over prefix frequencies `pref` weighted by `hCharacter B pref a`. At `a = 0` it is
`termOneCorrectedFirstFactor` (`termOneCorrectedFirstFactorAtPrefix_zero`).
-/
noncomputable def termOneCorrectedFirstFactorAtPrefix
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
    ∑ left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
      (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
            (finTupleCast (termOnePrefixRankLayout_data data)
              (Fin.append pref
                (Fin.append Qt
                  (Fin.append
                    (Fin.append (Fin.append shared.W shared.Y) shared.D)
                    (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                      left.T))))) *
          hCharacter B pref a) ^ 2

/-- At the zero prefix the twisted first factor is `termOneCorrectedFirstFactor`. -/
theorem termOneCorrectedFirstFactorAtPrefix_zero
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneCorrectedFirstFactorAtPrefix data B F 0 shared =
      termOneCorrectedFirstFactor data B F shared := by
  unfold termOneCorrectedFirstFactorAtPrefix termOneCorrectedFirstFactor
  simp only [hCharacter_zero_vertex, mul_one]

/--
For every value prefix `a`, the prefix-twisted first factor
`termOneCorrectedFirstFactorAtPrefix` equals the Lemma 3.20 mass `termOneD1PrefixFirstFactor`
at `a`. The zero-prefix case is `termOneCorrectedFirstFactor_eq_prefixFirstFactor_zero`; Lemma
7.2 uses arbitrary `a`.

The proof writes the Lemma 3.20 mass as a `(Qt, left)`-indexed sum of squared coefficients
(`lemma320RestrictedFourierMass_eq_sum_sq`), flattens the private-left role sum
(`sum_termOneLeft_append_eq_sum`), and collapses the prefix-frequency sum by
`termOne_sum_pref_hCharacter_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff`.
-/
theorem termOneCorrectedFirstFactorAtPrefix_eq_prefixFirstFactor
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneCorrectedFirstFactorAtPrefix data B F a shared =
      termOneD1PrefixFirstFactor data B F a shared := by
  classical
  unfold termOneCorrectedFirstFactorAtPrefix termOneD1PrefixFirstFactor
  rw [lemma320RestrictedFourierMass_eq_sum_sq B hB
    (lemma320PrefixFunction
      (recastTupleFunction (termOneD1PrefixZoomLength data) F) a)
    (Fin.append (Fin.append shared.W shared.Y) shared.D)]
  apply Finset.sum_congr rfl
  intro Qt _
  rw [← sum_termOneLeft_append_eq_sum data.HN.carriers.psi7a
    data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6
    (fun leftTail =>
      (fourierCoeff B
        (lemma320PrefixFunction
          (recastTupleFunction (termOneD1PrefixZoomLength data) F) a)
        (Fin.append Qt
          (Fin.append (Fin.append (Fin.append shared.W shared.Y) shared.D)
            leftTail))) ^ 2)]
  apply Finset.sum_congr rfl
  intro left _
  rw [termOne_sum_pref_hCharacter_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff
    B hB F (termOnePrefixRankLayout_data data)
    (termOneD1PrefixZoomLength data) a]

/-- The M₁ square mass at a fixed value prefix `a`, static-tail value `Qt` and shared `(W,Y,D)`
frequency: the sum over private-left frequencies `(Q,N,P,T)` of the squared prefix Fourier
coefficient. The average over `Qt` is taken in Lemma 7.2. -/
noncomputable def termOneD1PrefixTailFiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V) : ℝ :=
  ∑ left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
    (prefixFourierCoefficientFunction B
      (lemma320PrefixFunction
        (s := termOneD1PrefixLength data)
        (t := data.HN.carriers.r13 + data.HN.carriers.deltaTail +
          data.HN.carriers.omega1 + data.HN.carriers.omega2 +
          data.HN.carriers.v + data.HN.carriers.gammaBar)
        (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right)
        (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)
        (n := l - idx.1)
        (recastTupleFunction (termOneD1PrefixZoomLength data) F) a)
      (Fin.append (termOneSharedTail shared) (termOneLeftTail left)) Qt) ^ 2

/-- The average over static-tail values `Qt` of `termOneD1PrefixTailFiberMass` is the
prefix-parametrized Lemma 3.20 mass `termOneD1PrefixFirstFactor`. -/
theorem termOneD1PrefixFirstFactor_eq_avg_prefixTailFiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneD1PrefixFirstFactor data B F a shared =
      Probability.avg (termOneD1PrefixTailFiberMass data B F a shared) := by
  classical
  unfold termOneD1PrefixFirstFactor lemma320RestrictedFourierMass
  unfold termOneD1PrefixTailFiberMass
  apply Probability.avg_eq_of_const
  intro Qt
  exact (sum_termOneLeft_append_eq_sum data.HN.carriers.psi7a
    data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6
    (fun leftTail =>
      (prefixFourierCoefficientFunction B
        (lemma320PrefixFunction
          (recastTupleFunction (termOneD1PrefixZoomLength data) F) a)
        (Fin.append (termOneSharedTail shared) leftTail) Qt) ^ 2)).symm

/-- The shared and private-left Term₁ role records together are equivalent to the tuples on the
`p + q` role coordinates. -/
noncomputable def termOneD1RoleTailEquiv
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A) :
    (Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) ≃
      (Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
          data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
          data.HN.carriers.phi5 + data.HN.carriers.phi6)) → V) := by
  let f := fun roles :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6 =>
    Fin.append (termOneSharedTail roles.1) (termOneLeftTail roles.2)
  refine Equiv.ofBijective f ?_
  rw [Fintype.bijective_iff_injective_and_card]
  refine ⟨?_, ?_⟩
  · rintro ⟨shared, left⟩ ⟨shared', left'⟩ h
    have hpairs :
        (termOneSharedTail shared, termOneLeftTail left) =
          (termOneSharedTail shared', termOneLeftTail left') := by
      exact (Fin.appendEquiv _ _).injective h
    have hshared := termOneSharedTail_injective (congrArg Prod.fst hpairs)
    have hleft := termOneLeftTail_injective (congrArg Prod.snd hpairs)
    exact Prod.ext hshared hleft
  · simp [Eq29.ClearedFrequency.card_termOneShared,
      Eq29.ClearedFrequency.card_termOneLeft, Nat.pow_add]

@[simp] theorem termOneD1RoleTailEquiv_apply
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V]
    (data : Basis26.NormalForm A)
    (roles :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    termOneD1RoleTailEquiv data roles =
      Fin.append (termOneSharedTail roles.1) (termOneLeftTail roles.2) := by
  rfl

/-- Evaluating the level-`idx.1` zoom table at a Term₁ rank layout with prefix `a` gives the
Lemma 3.20 prefix function at `a`. -/
theorem theorem213ZoomLevelTable_termOneRankLayoutFrequency_eq_prefixFunction
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6) :
    theorem213ZoomLevelTable F idx
        (termOneRankLayoutFrequency data a Qt shared left) =
      lemma320PrefixFunction
        (recastTupleFunction (termOneD1PrefixZoomLength data) F) a
        (Fin.append Qt
          (Fin.append (termOneSharedTail shared) (termOneLeftTail left))) := by
  have hrank :=
    zoomLevel_rankCast (termOnePrefixRankLayout_data data)
      (recastTupleFunction (termOneD1PrefixZoomLength data) F)
      (Fin.append a
        (Fin.append Qt
          (Fin.append (termOneSharedTail shared) (termOneLeftTail left))))
  rw [recastTupleFunction_recastTupleFunction] at hrank
  unfold theorem213ZoomLevelTable lemma320PrefixFunction
  exact hrank

/-- Parseval over the `p + q` role coordinates at a fixed prefix `a` and static tail `Qt`. The
Fourier frequencies split into the shared `(W,Y,D)` and private-left `(Q,N,P,T)` blocks, which
gives the sum over shared blocks of the fiber masses `termOneD1PrefixTailFiberMass`. -/
theorem avg_sq_termOneRankLayoutFrequency_eq_sum_prefixTailFiberMass
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
      data.HN.carriers.omega1 + data.HN.carriers.omega2 +
      data.HN.carriers.v + data.HN.carriers.gammaBar) → V) :
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6 =>
              (theorem213ZoomLevelTable F idx
                (termOneRankLayoutFrequency data a Qt shared left)) ^ 2)) =
      ∑ sharedFreq :
          Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
        termOneD1PrefixTailFiberMass data B F a sharedFreq Qt := by
  classical
  let H := lemma320PrefixFunction
    (recastTupleFunction (termOneD1PrefixZoomLength data) F) a
  let G :
      HVertex
        (Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
            data.HN.carriers.phi5 + data.HN.carriers.phi6))) V → ℝ :=
    fun roles => H (Fin.append Qt roles)
  calc
    Probability.avg
        (fun shared :
            Eq29.ClearedFrequency.TermOneShared V
              data.HN.carriers.sigma1 data.HN.carriers.sigma2
              data.HN.carriers.d0Right =>
          Probability.avg
            (fun left :
                Eq29.ClearedFrequency.TermOneLeft V
                  data.HN.carriers.psi7a data.HN.carriers.delta1
                  data.HN.carriers.phi5 data.HN.carriers.phi6 =>
              (theorem213ZoomLevelTable F idx
                (termOneRankLayoutFrequency data a Qt shared left)) ^ 2)) =
      Probability.avg (fun roles :
          Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6 =>
        (theorem213ZoomLevelTable F idx
          (termOneRankLayoutFrequency data a Qt roles.1 roles.2)) ^ 2) := by
          exact (Probability.avg_prod_eq_avg_avg
            (f := fun shared left =>
              (theorem213ZoomLevelTable F idx
                (termOneRankLayoutFrequency data a Qt shared left)) ^ 2)).symm
    _ =
      Probability.avg (fun roles :
          Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6 =>
        (G (termOneD1RoleTailEquiv data roles)) ^ 2) := by
          apply Probability.avg_eq_of_const
          intro roles
          rw [termOneD1RoleTailEquiv_apply]
          exact congrArg (fun x : ℝ => x ^ 2)
            (theorem213ZoomLevelTable_termOneRankLayoutFrequency_eq_prefixFunction
              data F a Qt roles.1 roles.2)
    _ = Probability.avg (fun roles => (G roles) ^ 2) := by
          exact avg_comp_equiv (termOneD1RoleTailEquiv data)
            (fun roles => (G roles) ^ 2)
    _ = ∑ roleFreq, (fourierCoeff B G roleFreq) ^ 2 := by
          exact (sum_fourierCoeff_sq_eq_avg_sq B hB G).symm
    _ = ∑ roleFreq :
          Eq29.ClearedFrequency.TermOneShared V
                data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.d0Right ×
            Eq29.ClearedFrequency.TermOneLeft V
              data.HN.carriers.psi7a data.HN.carriers.delta1
              data.HN.carriers.phi5 data.HN.carriers.phi6,
        (fourierCoeff B G (termOneD1RoleTailEquiv data roleFreq)) ^ 2 := by
          exact (Equiv.sum_comp (termOneD1RoleTailEquiv data)
            (fun roleFreq => (fourierCoeff B G roleFreq) ^ 2)).symm
    _ = ∑ sharedFreq :
          Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right,
        termOneD1PrefixTailFiberMass data B F a sharedFreq Qt := by
          simp [termOneD1PrefixTailFiberMass, Fintype.sum_prod_type,
            prefixFourierCoefficientFunction, G, H]

/-- The prefix-parametrized Term₁ first factor is nonnegative. -/
theorem termOneD1PrefixFirstFactor_nonneg
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    0 ≤ termOneD1PrefixFirstFactor data B F a shared := by
  unfold termOneD1PrefixFirstFactor lemma320RestrictedFourierMass
  exact Probability.avg_nonneg fun _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/--
Lemma 3.20 of TR18-006 for the Term₁ first factor: if `F` is `0/1`-valued, basis invariant and
`(idx.1, eps)`-pseudorandom with `idx.1 < l`, then `termOneD1PrefixFirstFactor` at every value
prefix `a` and shared frequency is at most `lemma320FinalBound idx.1 (termOneDim … * l) eps`.
The bound is uniform in `a`.
-/
theorem termOneD1PrefixFirstFactor_le_final
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) {eps : ℝ}
    (hpr : HPseudorandom F idx.1 eps) (hidx : idx.1 < l)
    (a : HVertex (Fin (termOneD1PrefixLength data)) V)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    termOneD1PrefixFirstFactor data B F a shared ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6 * l) eps := by
  let s := termOneD1PrefixLength data
  let t := data.HN.carriers.r13 + data.HN.carriers.deltaTail +
    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
    data.HN.carriers.v + data.HN.carriers.gammaBar
  let p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
    data.HN.carriers.d0Right
  let q := data.HN.carriers.psi7a + data.HN.carriers.delta1 +
    data.HN.carriers.phi5 + data.HN.carriers.phi6
  let n := l - idx.1
  have hs : s + (t + (p + q)) = idx.1 := by
    exact termOnePrefixRankLayout_data data
  have hlen : (s + (t + (p + q))) + n = l := by
    dsimp only [n]
    rw [hs]
    omega
  have hrn : s + (t + (p + q)) < (s + (t + (p + q))) + n := by
    omega
  have hF' : BasisInvariant (recastTupleFunction hlen F) :=
    recastTupleFunction_basisInvariant hlen hBasis
  have h01' :
      ∀ x, recastTupleFunction hlen F x = 0 ∨ recastTupleFunction hlen F x = 1 :=
    fun x => h01 _
  have hpr' : HPseudorandom (recastTupleFunction hlen F)
      (s + (t + (p + q))) eps :=
    (HPseudorandom.recastTupleFunction hlen hpr).mono_rank (le_of_eq hs)
  have hfinal := lemma320PrefixFunction_le_final hrn B hB hF' hpr' h01' a
    (Fin.append (Fin.append shared.W shared.Y) shared.D)
  have hdenom :
      lemma320PrefixDenom s t p q n =
        FourWiseGeneral.termOneDim data.HN.carriers.r13
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5
            data.HN.carriers.phi6 * l := by
    dsimp only [t, p, q, n]
    rw [termOne_lemma320PrefixDenom_eq]
    rw [hs]
    congr 1
    omega
  change
    lemma320RestrictedFourierMass B
        (lemma320PrefixFunction (recastTupleFunction hlen F) a)
        (Fin.append (Fin.append shared.W shared.Y) shared.D) ≤ _
  have hbound :
      lemma320FinalBound (s + (t + (p + q)))
          (lemma320PrefixDenom s t p q n) eps =
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim data.HN.carriers.r13
            data.HN.carriers.deltaTail data.HN.carriers.omega1
            data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right data.HN.carriers.psi7a
            data.HN.carriers.delta1 data.HN.carriers.phi5
            data.HN.carriers.phi6 * l) eps := by
    rw [hs, hdenom]
  exact hfinal.trans_eq hbound

/--
The maximum over keys `(a, shared)` (a value prefix and a shared `(W,Y,D)` frequency) of the
average over `Qt` of `termOneD1PrefixTailFiberMass` is at most
`lemma320FinalBound idx.1 (termOneDim … * l) eps`, under the hypotheses of
`termOneD1PrefixFirstFactor_le_final`. This is the maximum term of the Lemma A.5 bound for the
Term₁ first factor.
-/
theorem termOneD1PrefixTailFiberMass_max_le_final
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    [FiniteDimensional F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (hB : PairingOrthogonal B)
    (F : HVertex (Fin l) V → ℝ) (hBasis : BasisInvariant F)
    (h01 : ∀ x, F x = 0 ∨ F x = 1) {eps : ℝ}
    (hpr : HPseudorandom F idx.1 eps) (hidx : idx.1 < l) :
    ((Finset.univ : Finset
        (HVertex (Fin (termOneD1PrefixLength data)) V ×
          Eq29.ClearedFrequency.TermOneShared V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right)).image
        (fun key => Probability.avg
          (termOneD1PrefixTailFiberMass data B F key.1 key.2))).max'
      (by
        exact Finset.image_nonempty.mpr Finset.univ_nonempty) ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13
          data.HN.carriers.deltaTail data.HN.carriers.omega1
          data.HN.carriers.omega2 data.HN.carriers.v data.HN.carriers.gammaBar
          data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a
          data.HN.carriers.delta1 data.HN.carriers.phi5
          data.HN.carriers.phi6 * l) eps := by
  apply max'_univ_image_le_of_forall_le
  intro key
  rw [← termOneD1PrefixFirstFactor_eq_avg_prefixTailFiberMass]
  exact termOneD1PrefixFirstFactor_le_final data B hB F hBasis h01 hpr hidx
    key.1 key.2

end Grassmann.Pseudorandom
