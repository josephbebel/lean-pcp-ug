import Slice.Harmonic.Gaussian.Measure
import Slice.Harmonic.Gaussian.Parseval
import Slice.Harmonic.Gaussian.PureDegree
import Invariance.FKMW.Influence.Coeff.PureDegree
import Invariance.FKMW.Influence.PairwiseGeneralBridge
import Slice.YoungBasis.Basic
open Slice.MultilinearPoly
open Finset

namespace Invariance.FKMW
open Boolean Slice

open BigOperators

section BcTwoPureDegree

variable {m r d : ℕ} [DecidableEq (Fin (m + 2))]

/-!
# Gaussian mean of `bcTwo` in the pure-degree case

If `p` is harmonic and of pure degree `d + 1`, the coefficient-difference polynomial `bcTwo p i j`
is harmonic of pure degree `d`, so its Gaussian second moment is a single-degree coefficient sum:
`gaussianMeanP m q (bcTwo p i j)² = (q(1-q))^d · ∑_S (bcTwo p i j)̂(S)²`. This is a step in the
argument of Lemma 6.3 of Filmus.
-/

/-- For `p` harmonic of pure degree `d + 1` with `d ≤ min r (m - r)` and `0 ≤ q(1-q)`,
`gaussianMeanP m q (fun x => (bcTwo p i j).eval x ^ 2) = (q(1-q))^d · ∑_S (bcTwo p i j)̂(S)²`. -/
lemma gaussianMeanP_eval_sq_bcTwo_of_harmonic_pureDegree
    (p : MultilinearPoly (m + 2)) (i j : Fin (m + 2))
    (hrn : r ≤ m)
    (hp_harm : MultilinearPoly.harmonicOp p = 0)
    (hp_deg : p.hasDegreeAtMost (d + 1))
    (hpure : Slice.MultilinearPoly.hasPureDegree p (d + 1))
    (hdeg : d ≤ min r (m - r))
    (q : ℝ) (hq : 0 ≤ q * (1 - q)) :
    gaussianMeanP m q (fun x => ((bcTwo (p := p) i j).eval x) ^ 2) =
      (q * (1 - q)) ^ d *
        ∑ S : Finset (Fin m), (bcTwo (p := p) i j).coeff S ^ 2 := by
  classical
  -- Apply the general pure-degree harmonic scaling formula to `bcTwo`.
  have hbc_harm : MultilinearPoly.harmonicOp (bcTwo (p := p) i j) = 0 := by
    simpa using
      (harmonicOp_bcTwo (m := m) (p := p) (i := i) (j := j) hp_harm)
  have hbc_deg' : (bcTwo (p := p) i j).hasDegreeAtMost d := by
    -- `bcTwo` drops the degree by one.
    simpa using
      (hasDegreeAtMost_bcTwo (m := m) (d := d) (p := p) (i := i) (j := j) hp_deg)
  have hbc_deg : (bcTwo (p := p) i j).hasDegreeAtMost (min r (m - r)) := by
    exact MultilinearPoly.hasDegreeAtMost_mono hdeg hbc_deg'
  have hbc_pure : Slice.MultilinearPoly.hasPureDegree (bcTwo (p := p) i j) d := by
    simpa using
      (hasPureDegree_bcTwo (m := m) (d := d) (p := p) (i := i) (j := j) hpure)
  -- Use the generic lemma for harmonic pure-degree polynomials.
  simpa using
    (gaussianMeanP_eval_sq_of_harmonic_pureDegree (n := m) (r := r)
      (p := bcTwo (p := p) i j) hrn hbc_harm
      (hp_deg := hbc_deg) (hpure := hbc_pure) q hq)

end BcTwoPureDegree

end Invariance.FKMW
