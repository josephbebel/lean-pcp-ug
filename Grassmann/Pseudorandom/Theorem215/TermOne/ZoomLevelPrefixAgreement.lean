import Grassmann.Pseudorandom.Theorem215.TermOne.MatchedCopyAgreement

/-!
# The Term₁ first factor and the zero-prefix agreement

From the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006). The file defines the Term₁ first factor
`termOneCorrectedFirstFactor` and proves:

* the zoom-level table, read in rank-layout coordinates at a point with zero prefix, agrees with
  the Lemma 3.20 fixed-prefix function at prefix `a = 0`;
* summing its Fourier coefficients over all prefix frequencies gives the Fourier coefficient of
  that fixed-prefix function
  (`termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff`);
* the first factor expands as a double sum over pairs of prefixes;
* the M₁ K₁ source map reads a rank-layout frequency exactly at its seven role blocks
  (`termOne_m1K1Source_rankLayout_eq`).
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
The zoom-level table `theorem213ZoomLevelTable F idx`, composed with the rank-layout cast
`finTupleCast hs` and evaluated at `0 ++ rest`, equals the Lemma 3.20 fixed-prefix function
`lemma320PrefixFunction` of the recast function at prefix `0`, evaluated at `rest`. The proof
is `zoomLevel_rankCast`, applied to two ways of recasting `F` from length `l` to the rank
layout `s + (t + (p + q))`, which agree by proof irrelevance. -/
theorem theorem213ZoomLevelTable_finTupleCast_append_zero_eq_lemma320PrefixFunction
    {l : ℕ} {idx : Fin (l + 1)} {V : Type v} [Fintype V] [AddCommGroup V] [Module F2 V]
    {s t p q : ℕ}
    (F : HVertex (Fin l) V → ℝ)
    (hs : s + (t + (p + q)) = idx.1)
    (hlenF : (s + (t + (p + q))) + (l - idx.1) = l)
    (rest : Fin (t + (p + q)) → V) :
    theorem213ZoomLevelTable F idx
        (finTupleCast hs (Fin.append (0 : HVertex (Fin s) V) rest)) =
      lemma320PrefixFunction (s := s) (t := t) (p := p) (q := q) (n := l - idx.1)
        (recastTupleFunction hlenF F) 0 rest := by
  have hrank :=
    zoomLevel_rankCast hs (recastTupleFunction hlenF F)
      (Fin.append (0 : HVertex (Fin s) V) rest)
  rw [recastTupleFunction_recastTupleFunction] at hrank
  unfold theorem213ZoomLevelTable lemma320PrefixFunction
  exact hrank

/--
**Prefix Fourier collapse for the zoom-level table.** Summing the Fourier coefficient of
`theorem213ZoomLevelTable F idx`, precomposed with the rank-layout cast `finTupleCast hs`, over
all prefix frequencies `pref : Fin s → V` gives the Fourier coefficient at the tail frequency
`rest` of the Lemma 3.20 fixed-prefix function at prefix `0`. The proof combines
`sum_fourierCoeff_append_eq_fourierCoeff_zeroPrefix`, `fourierCoeff_recastTupleFunction` and
`theorem213ZoomLevelTable_finTupleCast_append_zero_eq_lemma320PrefixFunction`. -/
theorem termOne_sum_pref_fourierCoeff_eq_lemma320PrefixFunction_fourierCoeff
    {l : ℕ} {idx : Fin (l + 1)} {V : Type v}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {s t p q : ℕ}
    (B : Pairing V) (hB : PairingOrthogonal B) (F : HVertex (Fin l) V → ℝ)
    (hs : s + (t + (p + q)) = idx.1)
    (hlenF : (s + (t + (p + q))) + (l - idx.1) = l)
    (rest : Fin (t + (p + q)) → V) :
    (∑ pref : Fin s → V,
      fourierCoeff B (theorem213ZoomLevelTable F idx)
        (finTupleCast hs (Fin.append pref rest))) =
      fourierCoeff B
        (lemma320PrefixFunction (s := s) (t := t) (p := p) (q := q) (n := l - idx.1)
          (recastTupleFunction hlenF F) 0) rest := by
  classical
  have hlemA :=
    sum_fourierCoeff_append_eq_fourierCoeff_zeroPrefix B hB
      (recastTupleFunction hs (theorem213ZoomLevelTable F idx)) rest
  simp only [fourierCoeff_recastTupleFunction] at hlemA
  have hfun :
      (fun z : HVertex (Fin (t + (p + q))) V =>
          recastTupleFunction hs (theorem213ZoomLevelTable F idx)
            (Fin.append (0 : HVertex (Fin s) V) z)) =
        lemma320PrefixFunction (s := s) (t := t) (p := p) (q := q) (n := l - idx.1)
          (recastTupleFunction hlenF F) 0 := by
    funext z
    exact theorem213ZoomLevelTable_finTupleCast_append_zero_eq_lemma320PrefixFunction F hs hlenF z
  rw [hfun] at hlemA
  exact hlemA

/--
**The Term₁ first factor of Lemma 7.2 (eq. (30)).** For a fixed shared block
`shared = (W, Y, D)`,
`∑_{Qt} ∑_{left} (∑_{pref} f̂(pref, Qt, shared, left))²`,
where `f̂` is the Fourier coefficient of `theorem213ZoomLevelTable F idx` and the frequency is
assembled in rank-layout coordinates: the prefix `pref` of length `idx.1 - (t + (p + q))` is
summed inside the square, and the `t`-block `Qt` and the private-left block `left` outside it.
It does not depend on the `(Z,B)` frequency, which enters the other Parseval factor, so it
takes no `TermOneFreq` argument.
-/
def termOneCorrectedFirstFactor {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) : ℝ :=
  ∑ Qt : Fin (data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
      data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) → V,
    ∑ left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6,
      (∑ pref :
        Fin (idx.1 -
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                data.HN.carriers.phi6)))) → V,
        fourierCoeff B (theorem213ZoomLevelTable F idx)
          (finTupleCast (termOnePrefixRankLayout_data data)
            (Fin.append pref
              (Fin.append Qt
                (Fin.append
                  (Fin.append (Fin.append shared.W shared.Y) shared.D)
                  (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                    left.T)))))) ^ 2

theorem termOneCorrectedFirstFactor_nonneg {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (B : Pairing V) (F : HVertex (Fin l) V → ℝ)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right) :
    0 ≤ termOneCorrectedFirstFactor data B F shared := by
  unfold termOneCorrectedFirstFactor
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem finset_sum_sq_eq_sum_sum_mul {α : Type*} [Fintype α] (f : α → ℝ) :
    (∑ x : α, f x) ^ 2 = ∑ x : α, ∑ y : α, f x * f y := by
  rw [sq, Finset.sum_mul_sum]

/--
Expansion of the square: `termOneCorrectedFirstFactor data B F shared` equals
`∑_{Qt} ∑_{left} ∑_{pref₁} ∑_{pref₂} f̂(pref₁, Qt, shared, left) · f̂(pref₂, Qt, shared, left)`.
In the Lemma 7.2 source-filter collapse, the `(T₁, T₃)` part of the sum takes this form.
-/
theorem termOneCorrectedFirstFactor_eq_prefixPairSum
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
          let coeffAt :
              (Fin (idx.1 -
                ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                    data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                    data.HN.carriers.v + data.HN.carriers.gammaBar) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                      data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                      data.HN.carriers.phi5 + data.HN.carriers.phi6)))) → V) → ℝ :=
            fun pref =>
              fourierCoeff B (theorem213ZoomLevelTable F idx)
                (finTupleCast (termOnePrefixRankLayout_data data)
                  (Fin.append pref
                    (Fin.append Qt
                      (Fin.append
                        (Fin.append (Fin.append shared.W shared.Y) shared.D)
                        (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                          left.T)))))
          ∑ pref₁, ∑ pref₂, coeffAt pref₁ * coeffAt pref₂ := by
  classical
  unfold termOneCorrectedFirstFactor
  apply Finset.sum_congr rfl
  intro Qt _
  apply Finset.sum_congr rfl
  intro left _
  rw [finset_sum_sq_eq_sum_sum_mul]

/--
The Term₁ role tail `((W ++ Y) ++ D) ++ (((Q ++ N) ++ P) ++ T)`, read at the K₁ tail offset of
the basis (26), is the seven-coordinate K₁ source tuple.
-/
theorem termOne_roleTail_firstRowK1TailOffset
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (shared :
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
        data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left :
      Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4)
    (k : Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
      data.HN.carriers.d0Right data.HN.carriers.delta1) :
    (Fin.append
        (Fin.append (Fin.append shared.W shared.Y) shared.D)
        (Fin.append (Fin.append (Fin.append left.Q left.N) left.P) left.T))
      ⟨termOneFirstRowK1TailOffset k, by
        have := termOneFirstRowK1TailOffset_lt_total k
        omega⟩ =
      termOneK1SourceOfRoles data shared left freq k := by
  rcases k with (((j | j) | j) | j) | ((j | j) | j)
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inl (Sum.inl (Sum.inl (Sum.inl j)))), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inl (Sum.inl (Sum.inl (Sum.inl j))) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.castAdd
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6)
          (Fin.castAdd data.HN.carriers.d0Right
            (Fin.castAdd data.HN.carriers.sigma2 j)) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inl (Sum.inl (Sum.inl (Sum.inr j)))), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inl (Sum.inl (Sum.inl (Sum.inr j))) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.castAdd
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6)
          (Fin.castAdd data.HN.carriers.d0Right
            (Fin.natAdd data.HN.carriers.sigma1 j)) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inl (Sum.inl (Sum.inr j))), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inl (Sum.inl (Sum.inr j)) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.natAdd
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right)
          (Fin.castAdd data.HN.carriers.phi6
            (Fin.natAdd
              (data.HN.carriers.psi7a + data.HN.carriers.delta1) j)) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
      omega
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inl (Sum.inr j)), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inl (Sum.inr j) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.natAdd
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right)
          (Fin.natAdd
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
              data.HN.carriers.phi5) j) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
      omega
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inr (Sum.inl (Sum.inl j))), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inr (Sum.inl (Sum.inl j)) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.natAdd
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right)
          (Fin.castAdd data.HN.carriers.phi6
            (Fin.castAdd data.HN.carriers.phi5
              (Fin.castAdd data.HN.carriers.delta1 j))) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inr (Sum.inl (Sum.inr j))), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inr (Sum.inl (Sum.inr j)) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.castAdd
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6)
          (Fin.natAdd
            (data.HN.carriers.sigma1 + data.HN.carriers.sigma2) j) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]
  · have hidx :
        (⟨termOneFirstRowK1TailOffset (Sum.inr (Sum.inr j)), by
          have := termOneFirstRowK1TailOffset_lt_total
            (Sum.inr (Sum.inr j) :
              Eq29.ClearedK1Index data.HN.carriers.sigma1 data.HN.carriers.sigma2
                data.HN.carriers.phi5 data.HN.carriers.phi6 data.HN.carriers.psi7a
                data.HN.carriers.d0Right data.HN.carriers.delta1)
          omega⟩ :
          Fin (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                data.HN.carriers.phi5 + data.HN.carriers.phi6))) =
        Fin.natAdd
          (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
            data.HN.carriers.d0Right)
          (Fin.castAdd data.HN.carriers.phi6
            (Fin.castAdd data.HN.carriers.phi5
              (Fin.natAdd data.HN.carriers.psi7a j))) := by
      apply Fin.ext
      simp [termOneFirstRowK1TailOffset]
      omega
    rw [hidx]
    simp [termOneK1SourceOfRoles, eq29ClearedK1SourceOf,
      Eq29.ClearedFrequency.ofForcedProduct,
      Eq29.ClearedFrequency.forcedProductEquivTermOneRoles]

/--
The M₁ K₁ source map `m1K1SourceMap` reads the frequency with rank-layout coordinates
`(pref, Qt, shared, left)` exactly at its seven role blocks: the result is
`termOneK1SourceOfRoles data shared left freq` for every `freq`. The prefix and the `t` block are
not read. This connects the row selector `m1K1SourceMap` with the role split
`(shared, left, freq)` of §7.
-/
theorem termOne_m1K1Source_rankLayout_eq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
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
        data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq :
      Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
        data.HN.carriers.sigma4) :
    dualFrequencyAction data.m1K1SourceMap
        (finTupleCast (termOnePrefixRankLayout_data data)
          (Fin.append pref
            (Fin.append Qt
              (Fin.append
                (Fin.append (Fin.append shared.W shared.Y) shared.D)
                (Fin.append (Fin.append (Fin.append left.Q left.N) left.P)
                  left.T))))) =
      termOneK1SourceOfRoles data shared left freq := by
  classical
  funext k
  rw [data.m1K1SourceMap_eq_funLeft_m1FirstRowK1SourceRow,
    dualFrequencyAction_funLeft_apply]
  have hidx :
      Fin.cast (termOnePrefixRankLayout_data data).symm (data.m1FirstRowK1SourceRow k) =
        Fin.natAdd
          (idx.1 -
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail +
                data.HN.carriers.omega1 + data.HN.carriers.omega2 +
                data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                  data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                  data.HN.carriers.phi5 + data.HN.carriers.phi6))))
          (Fin.natAdd
            (data.HN.carriers.r13 + data.HN.carriers.deltaTail +
              data.HN.carriers.omega1 + data.HN.carriers.omega2 +
              data.HN.carriers.v + data.HN.carriers.gammaBar)
            (⟨termOneFirstRowK1TailOffset k, by
              have := termOneFirstRowK1TailOffset_lt_total k
              omega⟩ :
              Fin ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 +
                    data.HN.carriers.d0Right) +
                  (data.HN.carriers.psi7a + data.HN.carriers.delta1 +
                    data.HN.carriers.phi5 + data.HN.carriers.phi6)))) := by
    apply Fin.ext
    simp [Basis26.NormalForm.m1FirstRowK1SourceRow_apply]
    have hsplit := termOnePrefixRankLayout_data data
    omega
  rw [finTupleCast_apply, hidx]
  simp only [Fin.append, Fin.addCases_right]
  simpa [Fin.append] using termOne_roleTail_firstRowK1TailOffset data shared left freq k

end Grassmann.Pseudorandom
