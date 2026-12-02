import PCP.ALMSS.Lemma66
import PCP.ALMSS.LineLocal

/-!
# ALMSS strong form, conditional on plane consistency

The strong form of the Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) line-vs-point low-degree test.
`almss_strong`: for every degree-`≤ r` line oracle `B`, the corrected table `fhat f r` is
represented by a total-degree-`≤ r` polynomial `g` with `Δ(f, g) ≤ 2·lineFailRate(B)`,
provided `fhat f r` is line-low-degree.

The proof combines:
* `dist_fhat_le_two_lineFailRate` (Lemma 66): `Δ(f, fhat) ≤ 2·lineFailRate(best)`;
* `bestLineOracle_fail_le` (Prop 64): `lineFailRate(best) ≤ lineFailRate(B)`;
* `totalDegree_le_of_isLineLowDegree`: a line-low-degree table has a degree-`≤ r`
  representative `g`.

The hypothesis `hcons : IsLineLowDegree (fhat f r) r` is the conclusion of the
plane-consistency argument; it is proved as `fhat_isLineLowDegree` in
`PCP.ALMSS.PlaneConsistency`, which also states the unconditional form
`almss_strong_unconditional`.
-/

namespace PCP.ALMSS
section

open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m : ℕ}

/-- **ALMSS strong form.**  If the corrected table `fhat f r` is line-low-degree (the
plane-consistency conclusion) and `2r < |F|`, then for every degree-`≤ r` line oracle `B`
there is a total-degree-`≤ r` polynomial `g` with `Δ(f, g) ≤ 2·lineFailRate(B)`; the proof
takes for `g` the representative of `fhat f r`. -/
theorem almss_strong (r : ℕ) (f : (Fin m → F) → F)
    (hq : 2 * r < Fintype.card F)
    (hcons : IsLineLowDegree (fhat f r) r)
    (B : LineOracle F m) (hB : OracleDegreeLE B r) :
    ∃ g : MvPolynomial (Fin m) F,
      g.totalDegree ≤ r ∧
        dist f (fun x => MvPolynomial.eval x g) ≤ 2 * lineFailRate f B := by
  obtain ⟨g, hgdeg, hgeval⟩ := totalDegree_le_of_isLineLowDegree r (fhat f r) hq hcons
  refine ⟨g, hgdeg, ?_⟩
  have hdist_eq : dist f (fun x => MvPolynomial.eval x g) = dist f (fhat f r) := by
    unfold dist
    refine congrArg eventProb ?_
    funext x
    dsimp only
    rw [hgeval x]
  rw [hdist_eq]
  have hprop64 := bestLineOracle_fail_le f r B hB
  calc dist f (fhat f r)
      ≤ 2 * lineFailRate f (bestLineOracle f r) := dist_fhat_le_two_lineFailRate f r
    _ ≤ 2 * lineFailRate f B := by linarith

end

end
end PCP.ALMSS
