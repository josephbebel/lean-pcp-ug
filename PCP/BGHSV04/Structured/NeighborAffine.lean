import PCP.BGHSV04.Structured.Neighbor
import PCP.RobustLTC.Proximity
import Probability.Events.Basic

/-!
# The structured neighbor map is a bijection

The structured neighbor map `structuredNeighborOne b hh t u` adds the basis element `b u` to the
`t`-th coordinate of a point of `F^m`, so it is a bijection of `F^m`.  The Edge test reads the
successor assignment at the image of a random point under this map; this file shows that the
reindexing preserves relative distances and disagreement probabilities, so the distance of the
successor assignment can be measured at a uniformly random point.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The structured neighbor map, which adds a basis element to one coordinate, is a bijection of
`F^m`. -/
theorem structuredNeighborOne_bijective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hh : h ≤ f)
    (t : Fin m) (u : Fin h) :
    Function.Bijective (structuredNeighborOne b hh t u) := by
  let c : F := b ⟨u.1, Nat.lt_of_lt_of_le u.2 hh⟩
  constructor
  · intro x y hxy
    funext q
    by_cases hq : q = t
    · subst q
      have hxy' := congrFun hxy t
      have hxy'' : x t + c = y t + c := by
        simpa [structuredNeighborOne, c] using hxy'
      exact add_right_cancel hxy''
    · simpa [structuredNeighborOne, hq] using congrFun hxy q
  · intro y
    let x : Fin m → F := Function.update y t (y t - c)
    refine ⟨x, ?_⟩
    funext q
    by_cases hq : q = t
    · subst q
      simp [structuredNeighborOne, x, c]
    · simp [structuredNeighborOne, x, hq]

theorem structuredNeighborOneAt_bijective
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ) :
    Function.Bijective (structuredNeighborOneAt b hhf hm hhh i) := by
  exact structuredNeighborOne_bijective b hhf
    ⟨(i / h) % m, Nat.mod_lt _ hm⟩ ⟨i % h, Nat.mod_lt _ hhh⟩

/-- Precomposing both functions with `structuredNeighborOneAt` preserves their relative
distance. -/
theorem relativeDistance_comp_structuredNeighborOneAt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ)
    (r s : (Fin m → F) → F) :
    relativeDistance
        (fun x => r (structuredNeighborOneAt b hhf hm hhh i x))
        (fun x => s (structuredNeighborOneAt b hhf hm hhh i x)) =
      relativeDistance r s := by
  let e : (Fin m → F) ≃ (Fin m → F) :=
    Equiv.ofBijective (structuredNeighborOneAt b hhf hm hhh i)
      (structuredNeighborOneAt_bijective b hhf hm hhh i)
  simpa [e] using (relativeDistance_comp_equiv e r s)

/-- Precomposing both functions with `structuredNeighborOneAt` preserves the probability that
they disagree at a uniformly random point. -/
theorem eventProb_ne_comp_structuredNeighborOneAt
    {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F]
    {f h m : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F) (hhf : h ≤ f)
    (hm : 0 < m) (hhh : 0 < h) (i : ℕ)
    (r s : (Fin m → F) → F) :
    Probability.eventProb
        (fun x => r (structuredNeighborOneAt b hhf hm hhh i x) ≠
          s (structuredNeighborOneAt b hhf hm hhh i x)) =
      Probability.eventProb (fun x => r x ≠ s x) := by
  let e : (Fin m → F) ≃ (Fin m → F) :=
    Equiv.ofBijective (structuredNeighborOneAt b hhf hm hhh i)
      (structuredNeighborOneAt_bijective b hhf hm hhh i)
  exact Probability.eventProb_equiv e
    (fun x => r (e x) ≠ s (e x)) (fun x => r x ≠ s x)
    (fun _ => Iff.rfl)

end

end
end PCP.BGHSV04
