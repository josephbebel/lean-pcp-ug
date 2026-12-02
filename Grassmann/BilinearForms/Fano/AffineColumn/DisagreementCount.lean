import Grassmann.BilinearForms.Fano.AffineColumn.Paste

/-!
# Counting disagreements of an affine Fano component paste

Every point at which the paste `fanoPlanePatchPaste` differs from the patch of a component plane
maps injectively to an ordered pair of component planes whose patches disagree at that point.
This is the counting form of `fanoPlanePatchPaste_disagreement_witness`.
-/

noncomputable section

namespace Grassmann.BilinearForms
section

attribute [local instance] Classical.propDecidable

/-- The pairs `(n, y)` of a component plane `n` and a point `y ∈ n` at which the paste
`fanoPlanePatchPaste` differs from the patch of `n`. -/
def fanoPlanePatchPasteMismatches
    (component : Finset (NonzeroVector 3)) (fallback : NonzeroVector 3)
    (patch : (n : NonzeroVector 3) → fanoPlane n → Sign) :
    Finset (NonzeroVector 3 × (Fin 3 → F2)) :=
  Finset.univ.filter fun index ↦
    index.1 ∈ component ∧
      ∃ hy : index.2 ∈ fanoPlane index.1,
        fanoPlanePatchPaste component fallback patch index.2 ≠
          patch index.1 ⟨index.2, hy⟩

/-- Ordered component-plane pairs whose fixed patches disagree at a common
ambient point. -/
def fanoPlanePatchPairDisagreements
    (component : Finset (NonzeroVector 3))
    (patch : (n : NonzeroVector 3) → fanoPlane n → Sign) :
    Finset ((NonzeroVector 3 × NonzeroVector 3) × (Fin 3 → F2)) :=
  Finset.univ.filter fun index ↦
    index.1.1 ∈ component ∧ index.1.2 ∈ component ∧
      ∃ hn : index.2 ∈ fanoPlane index.1.1,
        ∃ hm : index.2 ∈ fanoPlane index.1.2,
          patch index.1.2 ⟨index.2, hm⟩ ≠ patch index.1.1 ⟨index.2, hn⟩

/-- The number of plane-point mismatches with the paste is at most the number of ordered
common-point disagreements between component patches. The injection sends a mismatch of plane
`n` at `y` to the pair formed by `n` and the carrier plane of `y`. -/
theorem card_fanoPlanePatchPasteMismatches_le_pairDisagreements
    (component : Finset (NonzeroVector 3)) (fallback : NonzeroVector 3)
    (patch : (n : NonzeroVector 3) → fanoPlane n → Sign) :
    (fanoPlanePatchPasteMismatches component fallback patch).card ≤
      (fanoPlanePatchPairDisagreements component patch).card := by
  let witness := fun index : NonzeroVector 3 × (Fin 3 → F2) ↦
    ((index.1, fanoPlanePatchCarrier component fallback index.2), index.2)
  refine Finset.card_le_card_of_injOn witness ?_ ?_
  · intro index hindex
    change index ∈ fanoPlanePatchPasteMismatches component fallback patch at hindex
    change witness index ∈ fanoPlanePatchPairDisagreements component patch
    simp only [fanoPlanePatchPasteMismatches, Finset.mem_filter, Finset.mem_univ,
      true_and] at hindex
    obtain ⟨hnComponent, hy, hdisagree⟩ := hindex
    have hmComponent : fanoPlanePatchCarrier component fallback index.2 ∈ component :=
      fanoPlanePatchCarrier_mem component fallback index.1 index.2 hnComponent hy
    have hm :
        index.2 ∈ fanoPlane (fanoPlanePatchCarrier component fallback index.2) :=
      fanoPlanePatchCarrier_contains component fallback index.1 index.2 hnComponent hy
    have hpaste :=
      fanoPlanePatchPaste_eq_carrier component fallback index.1 patch index.2
        hnComponent hy
    have hpair :
        patch (fanoPlanePatchCarrier component fallback index.2) ⟨index.2, hm⟩ ≠
          patch index.1 ⟨index.2, hy⟩ := by
      intro hequal
      exact hdisagree (hpaste.trans hequal)
    simp only [fanoPlanePatchPairDisagreements, Finset.mem_filter, Finset.mem_univ,
      true_and]
    exact ⟨hnComponent, hmComponent, hy, hm, hpair⟩
  · intro first _ second _ hequal
    rcases first with ⟨firstPlane, firstPoint⟩
    rcases second with ⟨secondPlane, secondPoint⟩
    simp only [witness, Prod.mk.injEq] at hequal ⊢
    exact ⟨hequal.1.1, hequal.2⟩

end
end Grassmann.BilinearForms
