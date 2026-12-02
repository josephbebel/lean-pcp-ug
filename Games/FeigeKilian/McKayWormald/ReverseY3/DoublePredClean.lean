import Games.FeigeKilian.McKayWormald.ReverseY3.Scale

/-!
# McKay–Wormald: the clean reverse `Y₃` overlap on the predecessor class

This file specializes the finite bound on the clean reverse-`Y₃` overlap to the predecessor class
`mckayWormaldClassIndexDoublePred i` (one double link fewer), which is the class over which the
inverse switchings of Lemma 4.4 of McKay–Wormald are averaged. The bound is on the class sum;
the normalization by the class size and `M₂²` is in
`Games.FeigeKilian.McKayWormald.ReverseY3.Guarded`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- On the predecessor class of a loop-free, triple-free class `i` of `d`-regular pairings, the
class sum of the clean reverse-`Y₃` overlap counts is at most
`10¹² · |𝒞| · n d (d - 1) · (d² + d)`, where `|𝒞|` is the size of the predecessor class, under
explicit smallness conditions on `d` and the number of double links relative to `n`. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_doublePred_classAggregate_le_regularScale
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (hn : 0 < n) (hn2 : 2 ≤ n) (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscale :
      512 * (i.2.1.1 - 1) +
          4096 * (d * (d + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdelta : ((i.2.1.1 - 1 : ℕ) : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1)
    (hloop : i.1.1 = 0) (htriple : i.2.2.1 = 0) :
    ((∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i),
      Fintype.card
        {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
      10 ^ 12 * (Fintype.card (mckayWormaldConfigurationClass
        (mckayWormaldClassIndexDoublePred i)) : ℝ) *
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
        ((d : ℝ) ^ 2 + (d : ℝ)) := by
  have hiell :
      ((mckayWormaldClassIndexDoublePred i).1.1 : ℕ) = 0 := by
    simpa only [mckayWormaldClassIndexDoublePred] using hloop
  have hit :
      ((mckayWormaldClassIndexDoublePred i).2.2.1 : ℕ) = 0 := by
    simpa only [mckayWormaldClassIndexDoublePred] using htriple
  have hgEq : mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, by omega⟩
  have hscale' :
      512 * ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℕ) +
          4096 * ((mckayWormaldDegreeMaximum (fun _ : Fin n => d)) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2) := by
    simpa only [hgEq, mckayWormaldClassIndexDoublePred] using hscale
  have hdelta' :
      ((mckayWormaldClassIndexDoublePred i).2.1.1 : ℝ) ≤ (n : ℝ) := by
    simpa only [mckayWormaldClassIndexDoublePred] using hdelta
  exact
    mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_le_regularEndpointScale
      hiell hit hn hn2 hd hparity hscale' hquad hdelta' hBscale

end
end
end Games.FeigeKilian
