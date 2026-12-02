import UniqueGames.LongCode.LinearForms

/-!
# Composition theorems for the long-code inner gadget

Composition theorems for the folded `q`-ary long-code inner gadget, stated with the explicit set
of good clouds `longCodeGoodCloudSet`:

* an acceptance gap produces many good left clouds;
* if good clouds admit label choices propagating into bounded right lists, then the outer
  instance has nontrivial value;
* the contrapositive soundness statement.
-/

namespace UniqueGames
section

noncomputable section

/-- The good left clouds: those `u` whose cloud acceptance probability exceeds `B + δ`. -/
def longCodeGoodCloudSet
    {q R D : ℕ} [NeZero q] (G : LongCodeOuter R D)
    (ρ B δ : ℝ) (F : LongCodeProofFamily (q := q) G) : Finset G.U :=
  Finset.univ.filter fun u => B + δ < longCodeCloudAcceptance (q := q) G ρ F u

/-- If the verifier accepts with probability above `B + 2δ`, the good clouds have measure at
least `δ / (1 - B)`. -/
theorem longCodeGoodCloudMeasure_ge_of_acceptance_gt
    {q R D : ℕ} [NeZero q] [NeZero D] (G : LongCodeOuter R D) [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ : ℝ) (F : LongCodeProofFamily (q := q) G)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hB : B < 1) (hδ : 0 ≤ δ)
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    δ / (1 - B)
      ≤
    Probability.avg (fun u : G.U => if u ∈ longCodeGoodCloudSet G ρ B δ F then (1 : ℝ) else 0) := by
  simpa [longCodeGoodCloudSet] using
    (good_cloud_set_large_of_verifierAcceptance_gt
      (q := q) (G := G) (ρ := ρ) (F := F) (B := B) (δ := δ) hρ hB hδ hacc)

/-- An acceptance gap above `B + 2δ`, together with labels for the good clouds sending a
`c`-fraction of edges into right lists of size at most `M`, yields an outer labeling of value at
least `(δ / (1 - B)) · c / M`. -/
theorem exists_longCodeOuterLabeling_of_acceptance_gap
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ c : ℝ) (F : LongCodeProofFamily (q := q) G)
    (L : G.V → Finset (Fin R))
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hB : B < 1) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hM : 0 < M)
    (hL : ∀ v, (L v).card ≤ M)
    (hcloud :
      ∀ u : G.U,
        u ∈ longCodeGoodCloudSet G ρ B δ F →
        ∃ ell : Fin R,
          c ≤ Probability.avg (fun k : Fin D =>
            if G.edgePerm u k ell ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0))
    (hacc : B + 2 * δ < longCodeVerifierAcceptance (q := q) G ρ F) :
    ∃ labU : G.U → Fin R, ∃ labV : G.V → Fin R,
      (δ / (1 - B)) * c / M ≤ longCodeOuterValue G labU labV := by
  refine exists_longCodeOuterLabeling_of_cloudLists
    (G := G) (ρ := ρ) (B := B) (δ := δ) (c := c) (F := F) (L := L)
    hρ hB hδ hc hM hL hacc ?_
  intro u hu
  have hu' : u ∈ longCodeGoodCloudSet G ρ B δ F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  exact hcloud u hu'

/-- Soundness of the composition: if every outer labeling has value below
`(δ / (1 - B)) · c / M`, the verifier accepts with probability at most `B + 2δ`. -/
theorem longCodeVerifierAcceptance_le_baseline_of_outerValue_lt
    {q R D M : ℕ} [NeZero q] [NeZero R] [NeZero D] (G : LongCodeOuter R D)
    [Nonempty G.U] [DecidableEq G.U]
    (ρ B δ c : ℝ) (F : LongCodeProofFamily (q := q) G)
    (L : G.V → Finset (Fin R))
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) (hB : B < 1) (hδ : 0 ≤ δ) (hc : 0 ≤ c) (hM : 0 < M)
    (hL : ∀ v, (L v).card ≤ M)
    (hcloud :
      ∀ u : G.U,
        u ∈ longCodeGoodCloudSet G ρ B δ F →
        ∃ ell : Fin R,
          c ≤ Probability.avg (fun k : Fin D =>
            if G.edgePerm u k ell ∈ L (G.edgeVertex u k) then (1 : ℝ) else 0))
    (hval :
      ∀ labU : G.U → Fin R, ∀ labV : G.V → Fin R,
        longCodeOuterValue G labU labV < (δ / (1 - B)) * c / M) :
    longCodeVerifierAcceptance (q := q) G ρ F ≤ B + 2 * δ := by
  refine longCodeVerifierAcceptance_le_of_outerValue_lt_all
    (G := G) (ρ := ρ) (B := B) (δ := δ) (c := c) (F := F) (L := L)
    hρ hB hδ hc hM hL ?_ hval
  intro u hu
  have hu' : u ∈ longCodeGoodCloudSet G ρ B δ F := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ u, hu⟩
  exact hcloud u hu'

end

end
end UniqueGames
