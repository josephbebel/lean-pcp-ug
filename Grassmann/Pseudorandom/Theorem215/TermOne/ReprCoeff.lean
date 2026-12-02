import Grassmann.Pseudorandom.Basis26.FirstRowSupport.Basic
import Grassmann.Pseudorandom.Theorem215.TermOne.PrefixArithmetic
import Grassmann.Pseudorandom.Theorem215.TermOne.HbaseMainCaseSigmaAbsorption

/-!
# The M₁ coefficient map on live coordinates

For Term₁ of the Cauchy–Schwarz bound (30), which pairs `λ₁` (matrix `M₁`) with `λ₃` (`M₃`), in
the proof of Lemma 7.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have
near-perfect expansion* (ECCC TR18-006): the coefficient map `reprCoeffMapFun 0` of the first
matrix M₁ (Lean index 0), restricted to the live coordinates
(`blockSplitEquiv.symm (Sum.inr live)`), evaluated at a source frequency. The *live* coordinates
are the variables of the §7 `K_s` expansions (`CleanKVariableIndex`), as opposed to the static
coordinates held fixed. Under role and canonical-source hypotheses this restriction equals the
role-derived frequency `termOneLiveFreqOfRoles` (`termOneM1Coeff_liveProj_eq_termOneLiveFreq`),
where a role tuple `(shared, left, freq)` consists of the Lemma 7.2 blocks `(W,Y,D)`,
`(Q,N,P,T)` and `(Z,B)` of equation (29); in general it is the dual-frequency action of
`m1LiveCoeffMap` (`termOne_liveGuard_lhs_eq`). The file ends with two evaluation lemmas for
`Fin.append`.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Fourier.NormalForm
open scoped BigOperators
open Boolean

universe u v

/-! ## The M₁ coefficient map on live coordinates -/

/--
Under `hb` (the basis `form18Basis` is basis (26), `migratedForm18Basis`), the live coordinates
of the coefficient map `data.reprCoeffMapFun 0` at the source frequency `q.1.1` form the
role-derived frequency `termOneLiveFreqOfRoles data shared left freq`, provided (a) `freqOf13`
sends `q` to the forced-product frequency of the role tuple `(shared, left, freq)` (`hroles`),
and (b) the seven K₁ source blocks of `freqOf13 q` (the variables
`p_{Δ₀'}, p_{Δ₀''}, p_{Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}` of `K₁`) agree with
`dualFrequencyAction m1K1SourceMap q.1.1` (`hcanon`). The proof is
`Basis26.firstLiveCoeff_apply`.
-/
theorem termOneM1Coeff_liveProj_eq_termOneLiveFreq
    {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    (hb :
      data.form18Basis = data.migratedForm18Basis)
    (freqOf13 : NormalForm.SourceFrequencies idx.1 V →
      Eq29.ClearedFrequency V data.HN.carriers.sigma1 data.HN.carriers.sigma2
        data.HN.carriers.sigma3 data.HN.carriers.sigma4 data.HN.carriers.phi5
        data.HN.carriers.phi6 data.HN.carriers.psi7a data.HN.carriers.d0Right
        data.HN.carriers.delta1)
    (q : NormalForm.SourceFrequencies idx.1 V)
    (shared : Eq29.ClearedFrequency.TermOneShared V data.HN.carriers.sigma1
      data.HN.carriers.sigma2 data.HN.carriers.d0Right)
    (left : Eq29.ClearedFrequency.TermOneLeft V data.HN.carriers.psi7a
      data.HN.carriers.delta1 data.HN.carriers.phi5 data.HN.carriers.phi6)
    (freq : Eq29.ClearedFrequency.TermOneFreq V data.HN.carriers.sigma3
      data.HN.carriers.sigma4)
    (hroles :
      freqOf13 q =
        Eq29.ClearedFrequency.ofForcedProduct
          ((Eq29.ClearedFrequency.forcedProductEquivTermOneRoles V
            data.HN.carriers.sigma1 data.HN.carriers.sigma2 data.HN.carriers.sigma3
            data.HN.carriers.sigma4 data.HN.carriers.phi5 data.HN.carriers.phi6
            data.HN.carriers.psi7a data.HN.carriers.d0Right
            data.HN.carriers.delta1).symm (shared, left, freq)))
    (hcanon :
      eq29ClearedK1SourceOf (freqOf13 q) =
        dualFrequencyAction data.m1K1SourceMap q.1.1) :
    (fun live => dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)) q.1.1
        (data.blockSplitEquiv.symm (Sum.inr live))) =
      termOneLiveFreqOfRoles data shared left freq := by
  funext live
  rw [Basis26.firstLiveCoeff_apply
    (data := data) (hread := Basis26.readsM1Block_of_migrated data hb)
    (freqOf13 := freqOf13)
    (q := q) (live := live) (hcanon := hcanon)]
  simp only [termOneLiveFreqOfRoles, hroles]

/-! ## Live coordinates as `m1LiveCoeffMap`, and `Fin.append` evaluation -/

/--
The live coordinates of the coefficient map `reprCoeffMapFun 0` at `T` form the dual-frequency
action of `m1LiveCoeffMap`:
```
(fun live => dualFrequencyAction (reprCoeffMapFun 0) T (blockSplitEquiv.symm (inr live)))
  = dualFrequencyAction m1LiveCoeffMap T.
```
This is `dualFrequencyAction_m1LiveCoeffMap_apply` in function form; it brings the Term₁
condition into the form to which the factorization `m1LiveCoeffMap_eq_K1Map_comp` applies. -/
theorem termOne_liveGuard_lhs_eq {l : ℕ} {idx : Fin (l + 1)}
    {A : Fin 4 → FullRowRankMap (Fin idx.1) (Fin l)}
    {V : Type v} [AddCommGroup V] [Module F2 V]
    (data : Basis26.NormalForm A)
    [Fintype data.form18BasisIndex] [DecidableEq data.form18BasisIndex]
    (T : Fin idx.1 → V) :
    (fun live => dualFrequencyAction
        (data.reprCoeffMapFun 0 :
          (Fin idx.1 → F2) →ₗ[F2] (data.form18BasisIndex → F2)) T
        (data.blockSplitEquiv.symm (Sum.inr live))) =
      dualFrequencyAction data.m1LiveCoeffMap T := by
  funext live
  exact (data.dualFrequencyAction_m1LiveCoeffMap_apply T live).symm

/-- Read a `Fin.append` at a coordinate below the left block, by value. -/
theorem finAppend_apply_of_val_lt {m n : ℕ} {α : Type*}
    (u : Fin m → α) (v : Fin n → α) (j : Fin (m + n)) (h : (j : ℕ) < m) :
    Fin.append u v j = u ⟨(j : ℕ), h⟩ := by
  rw [← Fin.append_left u v (⟨(j : ℕ), h⟩ : Fin m)]
  congr 1

/-- Read a `Fin.append` at a coordinate in the right block, by value. -/
theorem finAppend_apply_of_le_val {m n : ℕ} {α : Type*}
    (u : Fin m → α) (v : Fin n → α) (j : Fin (m + n)) (h : m ≤ (j : ℕ)) :
    Fin.append u v j = v ⟨(j : ℕ) - m, by omega⟩ := by
  rw [← Fin.append_right u v (⟨(j : ℕ) - m, by omega⟩ : Fin n)]
  congr 1
  apply Fin.ext
  simp only [Fin.natAdd_mk]
  omega

end Grassmann.Pseudorandom
