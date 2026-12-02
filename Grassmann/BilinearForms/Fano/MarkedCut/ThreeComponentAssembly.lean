import Grassmann.BilinearForms.Fano.MarkedCut.AlignedRowAssembly
import Grassmann.BilinearForms.Fano.MarkedCut.CyclePureAssembly

/-!
# Three disconnected Fano column components

Given three pairwise non-`FanoColumnConnected` column-side planes `n`, `a`, `b`, this file finds a
single cross close to `g`.  If the three normals form a dual Fano line, two of them share a row
direction `x` at their common point, and `exists_decoded_alignedCross_close` gives a row cross or
a mixed cross through `x` built from the rounded overlap sketch.  Otherwise their row directions
form a cyclic orientation, and `exists_pureCross_close_of_fanoCycle_orientation` gives a pure row
or pure column cross.
-/

noncomputable section

namespace Grassmann.BilinearForms
section



namespace Cross

/-- Three pairwise non-connected column-side planes `n`, `a`, `b` yield a cross close to `g`:
either a row cross `rowSketch x` or a mixed cross through `x`, both built from
`fanoRoundedConditionalOverlapSketch`, within Hamming distance `343` times the average distance
of the local crosses to `g`; or a pure row sketch or pure column sketch within `35` times that
average.  The proof gives the first alternative when `n + a + b = 0` and the second otherwise. -/
theorem exists_stitchedCross_of_three_pairwise_disconnected_components
    {q : ℕ} (localCross : NonzeroVector 3 → Cross 3 q)
    (g : MatrixSpace 3 q → Sign)
    (s : Finset (NonzeroVector 3))
    (houtside : ∀ u ∈ s, u ∉ fanoOffsetTypePlanes localCross)
    (hdisconnected : ∀ u ∈ s, ∀ v ∈ s, u ≠ v →
      ¬FanoColumnConnected localCross u v)
    (n a b : NonzeroVector 3) (hn : n ∈ s) (ha : a ∈ s) (hb : b ∈ s)
    (hna : n ≠ a) (hnb : n ≠ b) (hab : a ≠ b) :
    ((∃ x : NonzeroVector 3,
        hammingDistance
            (fun T ↦ Cross.rowSketch x.1
              (fanoRoundedConditionalOverlapSketch
                (fun m T ↦ localCross m T) x) T) g ≤
          343 * Probability.avg (fun m : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross m T) g)) ∨
      ∃ (x : NonzeroVector 3) (v : NonzeroVector q) (sigma : F2)
          (psi : (Fin 3 → F2) → Sign),
        hammingDistance
            (fun T ↦ Cross.mixedCross x.1 v.1 x.2 v.2 sigma
              (fanoRoundedConditionalOverlapSketch
                (fun m T ↦ localCross m T) x) psi T) g ≤
          343 * Probability.avg (fun m : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross m T) g)) ∨
    ((∃ (x : NonzeroVector 3) (phi : FanoRowSketch q),
        hammingDistance (fun T ↦ Cross.rowSketch x.1 phi T) g ≤
          35 * Probability.avg (fun m : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross m T) g)) ∨
      ∃ (v : NonzeroVector q) (psi : (Fin 3 → F2) → Sign),
        hammingDistance (fun T ↦ Cross.columnSketch v.1 psi T) g ≤
          35 * Probability.avg (fun m : NonzeroVector 3 ↦
            hammingDistance (fun T ↦ localCross m T) g)) := by
  by_cases hline : n.1 + a.1 + b.1 = 0
  · obtain ⟨x, hxn, hxa, hxb, hpairs⟩ :=
      exists_common_rowDirection_pair_of_fanoLine
        localCross s houtside hdisconnected n a b hn ha hb hna hnb hab hline
    left
    rcases hpairs with hnaRow | hnbRow | habRow
    · rcases exists_decoded_alignedCross_close
          localCross g n x hxn hnaRow.1 with hrow | hmixed
      · exact Or.inl ⟨x, hrow⟩
      · rcases hmixed with ⟨v, sigma, psi, hmixed⟩
        exact Or.inr ⟨x, v, sigma, psi, hmixed⟩
    · rcases exists_decoded_alignedCross_close
          localCross g n x hxn hnbRow.1 with hrow | hmixed
      · exact Or.inl ⟨x, hrow⟩
      · rcases hmixed with ⟨v, sigma, psi, hmixed⟩
        exact Or.inr ⟨x, v, sigma, psi, hmixed⟩
    · rcases exists_decoded_alignedCross_close
          localCross g a x hxa habRow.1 with hrow | hmixed
      · exact Or.inl ⟨x, hrow⟩
      · rcases hmixed with ⟨v, sigma, psi, hmixed⟩
        exact Or.inr ⟨x, v, sigma, psi, hmixed⟩
  · right
    have hcycle :=
      (fanoLine_or_cyclic_rowDirections_of_three_pairwise_not_connected
        localCross s houtside hdisconnected n a b hn ha hb hna hnb hab).resolve_left hline
    exact exists_pureCross_close_of_fanoCycle_orientation
      localCross g n a b hna hnb hab hline hcycle

end Cross

end
end Grassmann.BilinearForms
