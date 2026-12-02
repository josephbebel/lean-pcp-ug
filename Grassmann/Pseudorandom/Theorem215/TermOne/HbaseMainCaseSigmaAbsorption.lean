import Grassmann.Pseudorandom.Theorem215.TermOne.PairedM1K3OverlapVanishing

/-!
# The Term₁ first-factor bound via σ-absorption

The Term₁ first-factor bound (`hbase`) in the proof of Theorem 2.15 of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006), when the zoom
tail is nonempty (`idx.1 < l`): the first factor `termOneCorrectedFirstFactor` is at most
`lemma320FinalBound idx.1 (termOneDim · l) eps` for a basis-invariant Boolean function `F` that
is `eps`-pseudorandom at level `idx.1`. The proof combines the σ-absorption
restricted-mass identity with the Lemma 3.20 first-factor bound. The file ends with the
characteristic-two regrouping of the Term₁ combined-frequency indicator into paired role form
(step (c₀) of the eq. (30) argument).

The bounds assume `hb : data.form18Basis = data.migratedForm18Basis`: the
form-(18) basis of the normal form `data` is basis (26) of the paper, indexed by the form-(18)
names. `Basis26.exists_normalForm` provides a normal form with this property.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v


/--
Term₁ `hbase` bound in the main case, via σ-absorption.

Let `F` be a basis-invariant `{0,1}`-valued function that is `HPseudorandom F idx.1 eps`, and
assume `hb` and `idx.1 < l` (nonempty zoom tail). Then the first factor
`termOneCorrectedFirstFactor` is at most `lemma320FinalBound idx.1 (termOneDim · l) eps`.
Proof outline:
* the σ-absorption restricted-mass identity
  `termOne_reprClearedAvgSq_le_restrictedMass_semidiagonal` bounds the first factor by a
  restricted Fourier mass at a semi-diagonally translated fixed prefix `a`;
* the Lemma 3.20 first-factor bound `lemma320PrefixFunction_le_final`, applied to that prefix
  `a`, is where the pseudorandomness of `F` is used;
* the denominator identity `termOne_lemma320PrefixDenom_eq` matches the Lemma 3.20
  denominator with `termOneDim · l`.
-/
theorem termOne_reprCleared_avgSq_le_final_semidiagonal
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
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4)
    (hlt : idx.1 < l) :
    termOneCorrectedFirstFactor data B F shared.1 ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps := by
  classical
  -- The Lemma 3.20 prefix rank `s = idx.1 - (t + (p + q))`, the rank used in
  -- `termOneCorrectedFirstFactor`.
  set s : ℕ :=
    idx.1 -
      ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
          data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
        ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
          (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
            data.HN.carriers.phi6))) with hsdef
  have hs :
        s +
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                  data.HN.carriers.phi6))) =
          idx.1 :=
    termOnePrefixRankLayout_data data
  have hlenF :
      (s +
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                  data.HN.carriers.phi6)))) +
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
          ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
            ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
              (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                data.HN.carriers.phi6)))) eps :=
    (HPseudorandom.recastTupleFunction hlenF hpr).mono_rank (le_of_eq hs)
  have hrn :
      s +
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                  data.HN.carriers.phi6))) <
          (s +
                ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                      data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
                  ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
                    (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                      data.HN.carriers.phi6)))) +
            (l - idx.1) := by
    rw [hs]; omega
  -- Lemma 3.20 restricted-mass identity (σ-absorption), producing the witness prefix `a`;
  -- the left side of `ha` is definitionally `termOneCorrectedFirstFactor`.
  obtain ⟨a, ha⟩ :=
    termOne_reprClearedAvgSq_le_restrictedMass_semidiagonal data B hB F hBasis hb
      shared s hs hlenF
  -- Lemma 3.20 first-factor bound at the translated prefix `a` (uses pseudorandomness `hpr'`).
  have hfinal :=
    lemma320PrefixFunction_le_final
      (s := s)
      (t := data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar)
      (p := data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right)
      (q := data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
        data.HN.carriers.phi6)
      (n := l - idx.1)
      hrn B hB (F := recastTupleFunction hlenF F) hF' hpr' h01'
      a
      (Fin.append (Fin.append shared.1.W shared.1.Y) shared.1.D)
  -- Match the Lemma 3.20 level and denominator with `idx.1` and `termOneDim · l`.
  have hbound_eq :
      lemma320FinalBound
          (s +
            ((data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
                  data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
              ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
                (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
                  data.HN.carriers.phi6))))
          (lemma320PrefixDenom s
            (data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
              data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar)
            (data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right)
            (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
              data.HN.carriers.phi6)
            (l - idx.1)) eps =
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim data.HN.carriers.r13 data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
            data.HN.carriers.gammaBar data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps := by
    rw [termOne_lemma320PrefixDenom_eq data.HN.carriers.r13 data.HN.carriers.deltaTail
      data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
      data.HN.carriers.gammaBar data.HN.carriers.sigma1 data.HN.carriers.sigma2
      data.HN.carriers.d0Right data.HN.carriers.psi7a data.HN.carriers.delta1
      data.HN.carriers.phi5 data.HN.carriers.phi6 s (l - idx.1)]
    rw [hs]
    have hll : idx.1 + (l - idx.1) = l := by omega
    rw [hll]
  rw [hbound_eq] at hfinal
  exact ha.trans hfinal

/--
Term₁ `hbase` bound in the main case: under the hypotheses of
`termOne_reprCleared_avgSq_le_final_semidiagonal`, including `idx.1 < l`, the first factor
`termOneCorrectedFirstFactor` is at most `lemma320FinalBound idx.1 (termOneDim · l) eps`.  This is
`termOne_reprCleared_avgSq_le_final_semidiagonal` with the hypotheses reordered.  The
endpoint `idx.1 = l` (empty zoom tail, `n = 0`) lies outside the
nonempty-tail regime of Lemmas 3.19/3.20 and is excluded by the hypothesis `hidx`.
-/
theorem termOne_reprCleared_avgSq_le_final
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
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4) :
    termOneCorrectedFirstFactor data B F shared.1 ≤
      lemma320FinalBound idx.1
        (FourWiseGeneral.termOneDim data.HN.carriers.r13 data.HN.carriers.deltaTail
          data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
          data.HN.carriers.gammaBar data.HN.carriers.sigma1 data.HN.carriers.sigma2
          data.HN.carriers.d0Right data.HN.carriers.psi7a data.HN.carriers.delta1
          data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps := by
  classical
  -- The zoom tail has length `n = l - idx.1`.  The Lemma 3.20 first-factor bound needs a
  -- nonempty tail; the paper's regime `r ≤ ell/2` for Lemmas 3.19/3.20 provides one, and here
  -- it is assumed in the weaker form `idx.1 < l` (`hidx`).
  exact termOne_reprCleared_avgSq_le_final_semidiagonal data B hB F hBasis h01 hε hpr
    hb shared hidx

/-! ## The Term₁ first-factor bound for every shared block -/

/--
The Term₁ first-factor bound (`hbase`): if `idx.1 < l`, then for every `shared`,
`termOneCorrectedFirstFactor data B F shared.1 ≤ lemma320FinalBound idx.1 (termOneDim · l) eps`.
This is the `∀ shared` form of `termOne_reprCleared_avgSq_le_final`.

The denominator `termOneDim · l` equals the Lemma 3.20 prefix denominator
`lemma320PrefixDenom s t p q n` under the Term₁ role identification
```
t = r13 + deltaTail + omega1 + omega2 + v + gammaBar
p = sigma1 + sigma2 + d0Right
q = psi7a + delta1 + phi5 + phi6
s + (t + (p + q)) = idx.1        (prefix rank = level rank)
n = l - idx.1                    (zoom tail length),
```
by `termOne_lemma320PrefixDenom_eq`. Since this is an equality, the bound is exactly the
right-hand side `lemma320FinalBound (s + (t + (p + q))) (lemma320PrefixDenom s t p q n) eps` of
`lemma320PrefixFunction_le_final`, with no monotonicity loss.
-/
theorem MainTheorem.TermOne.FirstFactor.termOne_hbase_reprCoeff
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
      Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
          data.HN.carriers.sigma2 data.HN.carriers.d0Right ×
        Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
          data.HN.carriers.sigma4,
      termOneCorrectedFirstFactor data B F shared.1 ≤
        lemma320FinalBound idx.1
          (FourWiseGeneral.termOneDim data.HN.carriers.r13 data.HN.carriers.deltaTail
            data.HN.carriers.omega1 data.HN.carriers.omega2 data.HN.carriers.v
            data.HN.carriers.gammaBar data.HN.carriers.sigma1 data.HN.carriers.sigma2
            data.HN.carriers.d0Right data.HN.carriers.psi7a data.HN.carriers.delta1
            data.HN.carriers.phi5 data.HN.carriers.phi6 * l) eps := by
  intro shared
  have _hle : (data.HN.carriers.r13 + data.HN.carriers.deltaTail + data.HN.carriers.omega1 +
        data.HN.carriers.omega2 + data.HN.carriers.v + data.HN.carriers.gammaBar) +
      ((data.HN.carriers.sigma1 + data.HN.carriers.sigma2 + data.HN.carriers.d0Right) +
        (data.HN.carriers.psi7a + data.HN.carriers.delta1 + data.HN.carriers.phi5 +
          data.HN.carriers.phi6)) ≤ idx.1 := termOneRankBlocks_le_dataRank data
  have _hlayout := termOnePrefixRankLayout_data data
  exact termOne_reprCleared_avgSq_le_final data B hB F hBasis h01 hε hpr hidx hb shared

/-! ### Term₁ D1 combined-frequency role regrouping (step (c₀) of eq. (30))

Character orthogonality in step (b) of eq. (30) produces the common-ambient vanishing indicator
`[∀ j, M₀·T1 j + M₂·T2 j + M₀·T3 j + M₂·T4 j = 0]` of the four frequencies. Step (c₀) rewrites
it in the paired role form `[M₀·(T1+T3) = M₂·(T2+T4)]` of the paper, grouping the two first-factor
(`M₀`) frequencies `(T1,T3)` against the two third-factor (`M₂`) frequencies `(T2,T4)`. -/

/-- In a module over `F₂`, `a + b + c + d = 0` if and only if `a + c = b + d`. This is the scalar
step of the `(1,3)`/`(2,4)` regrouping of the Term₁ combined-frequency indicator. -/
theorem f2_add4_eq_zero_iff {W : Type*} [AddCommGroup W] [Module F2 W]
    (a b c d : W) : a + b + c + d = 0 ↔ a + c = b + d := by
  constructor
  · intro h
    have h2 : (a + c) + (b + d) = 0 := by rw [← h]; abel
    have h3 := congrArg (· + (b + d)) h2
    simpa [add_assoc, add_self_eq_zero_of_f2] using h3
  · intro h
    calc a + b + c + d = (a + c) + (b + d) := by abel
      _ = (b + d) + (b + d) := by rw [h]
      _ = 0 := add_self_eq_zero_of_f2 _

/-- Term₁ D1 combined-frequency role regrouping (step (c₀)): the common-ambient vanishing condition
`∀ j, M₀·T1 j + M₂·T2 j + M₀·T3 j + M₂·T4 j = 0` is equivalent to the paired role form
`M₀·(T1+T3) = M₂·(T2+T4)`, by additivity of the dual frequency action
(`dualFrequencyAction_add`) and `f2_add4_eq_zero_iff`.

It is stated as an `Iff` on the condition, rather than as an equality of `ite`s, so that
`simp only [dualFrequencyAction_pairRegroup_iff]` rewrites it inside any `if` whatever the
`Decidable` instance. -/
theorem dualFrequencyAction_pairRegroup_iff {i d : ℕ} {W : Type*}
    [Fintype W] [AddCommGroup W] [Module F2 W]
    (M0 M2 : (Fin i → F2) →ₗ[F2] (Fin d → F2)) (T1 T2 T3 T4 : Fin i → W) :
    (∀ j : Fin d,
          dualFrequencyAction M0 T1 j + dualFrequencyAction M2 T2 j +
              dualFrequencyAction M0 T3 j + dualFrequencyAction M2 T4 j = 0) ↔
      dualFrequencyAction M0 (fun k => T1 k + T3 k) =
        dualFrequencyAction M2 (fun k => T2 k + T4 k) := by
  rw [dualFrequencyAction_add M0 T1 T3, dualFrequencyAction_add M2 T2 T4, funext_iff]
  exact forall_congr' fun j => f2_add4_eq_zero_iff _ _ _ _


end Grassmann.Pseudorandom
