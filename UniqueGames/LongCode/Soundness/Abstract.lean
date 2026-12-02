import UniqueGames.LongCode.Labeling

/-!
# Global soundness of the long-code composition from cloud lists

Abstract global soundness for the long-code composition theorem.

This file combines two ingredients:

* a large-measure set of good left clouds from an acceptance gap,
* a combinatorial rounding lemma from good left labels and bounded right lists.

The theorems assume that each good cloud has a label with the stated propagation lower bound into
the bounded right lists. Under the listed scalar hypotheses, they derive an outer labeling from
excess verifier acceptance, and, contrapositively, an acceptance bound from outer soundness.
-/

namespace UniqueGames
section

noncomputable section

/-- If the verifier accepts `F` with probability above `B + 2δ` (`B < 1`, `δ ≥ 0`), and every
left cloud accepting above `B + δ` has a label sending at least a `c`-fraction of its edges into
right lists of size at most `M`, then some outer labeling has value at least
`(δ / (1 - B)) · c / M`. -/
theorem exists_longCodeOuterLabeling_of_cloudLists
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ B δ c : ℝ) (F : LongCodeProofFamily (q := q) G)
    (L : G.V → Finset (Fin R))
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hM : 0 < M)
    (hL : ∀ v, (L v).card ≤ M)
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F)
    (hcloud :
      ∀ u : G.U,
        B + δ < longCodeCloudAcceptance (q := q) G ρ F u →
        ∃ ell : Fin R,
          c ≤ Probability.avg (fun k : Fin D =>
            if G.edgePerm u k ell ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0)) :
    ∃ labU : G.U → Fin R, ∃ labV : G.V → Fin R,
      (δ / (1 - B)) * c / M ≤ longCodeOuterValue G labU labV := by
  classical
  let good : G.U → Prop := fun u => B + δ < longCodeCloudAcceptance (q := q) G ρ F u
  have hcloud' :
      ∀ u : G.U,
        good u →
        ∃ ell : Fin R,
          c ≤ Probability.avg (fun k : Fin D =>
            if G.edgePerm u k ell ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0) := by
    intro u hu
    exact hcloud u hu
  choose hell hgoodProp using hcloud'
  rcases exists_longCodeOuterLabeling_of_good_lists
      (G := G) (good := good) (ℓ := hell) (L := L) (c := c)
      hM hL hgoodProp with ⟨labU, labV, hround⟩
  refine ⟨labU, labV, ?_⟩
  have hgoodMeasure :
      δ / (1 - B)
        ≤
      Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) :=
    good_cloud_set_large_of_verifierAcceptance_gt
      (q := q) (G := G) (ρ := ρ) (F := F) (B := B) (δ := δ) hρ hB hδ hacc
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  have hmul :
      (δ / (1 - B)) * c
        ≤
      Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c := by
    exact mul_le_mul_of_nonneg_right hgoodMeasure hc
  have hdiv :
      (δ / (1 - B)) * c / M
        ≤
      Probability.avg (fun u : G.U => if good u then (1 : ℝ) else 0) * c / M := by
    exact (div_le_div_of_nonneg_right hmul (le_of_lt hMpos))
  exact le_trans hdiv hround

/-- Contrapositive of `exists_longCodeOuterLabeling_of_cloudLists`: if every outer labeling has
value below `(δ / (1 - B)) · c / M`, the verifier accepts `F` with probability at most
`B + 2δ`. -/
theorem longCodeVerifierAcceptance_le_of_outerValue_lt_all
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U]
    (ρ B δ c : ℝ) (F : LongCodeProofFamily (q := q) G)
    (L : G.V → Finset (Fin R))
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1)
    (hB : B < 1) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hM : 0 < M)
    (hL : ∀ v, (L v).card ≤ M)
    (hcloud :
      ∀ u : G.U,
        B + δ < longCodeCloudAcceptance (q := q) G ρ F u →
        ∃ ell : Fin R,
          c ≤ Probability.avg (fun k : Fin D =>
            if G.edgePerm u k ell ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0))
    (hval :
      ∀ labU : G.U → Fin R, ∀ labV : G.V → Fin R,
        longCodeOuterValue G labU labV < (δ / (1 - B)) * c / M) :
    longCodeVerifierAcceptance (q := q) G ρ F ≤ B + 2 * δ := by
  by_contra hcontra
  have hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F := by
    linarith
  rcases exists_longCodeOuterLabeling_of_cloudLists
      (G := G) (ρ := ρ) (B := B) (δ := δ) (c := c) (F := F) (L := L)
      hρ hB hδ hc hM hL hacc hcloud with ⟨labU, labV, hout⟩
  have := hval labU labV
  linarith

end

end
end UniqueGames
