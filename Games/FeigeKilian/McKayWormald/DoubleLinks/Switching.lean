import Games.FeigeKilian.McKayWormald.ConfigurationClasses

/-!
# McKay--Wormald: the labelled `d`-switching

The second switching in the configuration-class argument of McKay--Wormald, *Asymptotic
enumeration by degree sequence of graphs with degrees `o(n^(1/2))`* (1991), removes one double
link.  The four old pairs are
`{p1,p5}`, `{p2,p6}`, `{p3,p7}`, and `{p4,p8}`; the four new pairs are
`{p1,p2}`, `{p3,p4}`, `{p5,p6}`, and `{p7,p8}`.  The paper additionally requires
`p2,p3` and `p6,p7` to lie in the same cells while the cells of
`p1,p2,p4,p5,p6,p8` are distinct.  This file defines the switched pairing
`mckayWormaldDSwitching` and proves that it is again a fixed-point-free involution.  The changes
in cell multiplicities and the resulting class incidence estimates are proved in other modules.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The eight labelled points of a `d`-switching, in paper order. -/
def mckayWormaldDSwitchingPointMap {α : Type*}
    (p1 p2 p3 p4 p5 p6 p7 p8 : α) : Fin 8 → α :=
  ![p1, p2, p3, p4, p5, p6, p7, p8]

/-- The cells of the six points `p1,p2,p4,p5,p6,p8`, which a `d`-switching requires to be
distinct. -/
def mckayWormaldDSwitchingCellMap {n d : ℕ}
    (p1 p2 _p3 p4 p5 p6 _p7 p8 : Fin n × Fin d) : Fin 6 → Fin n :=
  ![p1.1, p2.1, p4.1, p5.1, p6.1, p8.1]

/-- The cells of `p1,p2,p4,p5,p6,p8` are pairwise distinct. -/
def mckayWormaldDSwitchingSixCellsDistinct {n d : ℕ}
    (p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d) : Prop :=
  Function.Injective (mckayWormaldDSwitchingCellMap p1 p2 p3 p4 p5 p6 p7 p8)

lemma mckayWormaldDSwitchingSixCellsDistinct_ne
    {n d : ℕ} {p1 p2 p3 p4 p5 p6 p7 p8 : Fin n × Fin d}
    (hcells : mckayWormaldDSwitchingSixCellsDistinct p1 p2 p3 p4 p5 p6 p7 p8)
    {i j : Fin 6} (hij : i ≠ j) :
    mckayWormaldDSwitchingCellMap p1 p2 p3 p4 p5 p6 p7 p8 i ≠
      mckayWormaldDSwitchingCellMap p1 p2 p3 p4 p5 p6 p7 p8 j := by
  intro heq
  exact hij (hcells heq)

/-- The new pairing of the eight labelled endpoints. -/
def mckayWormaldDSwitchingNewIndex : Fin 8 → Fin 8 :=
  ![1, 0, 3, 2, 5, 4, 7, 6]

/-- The old pairing of the eight labelled endpoints. -/
def mckayWormaldDSwitchingOldIndex : Fin 8 → Fin 8 :=
  ![4, 5, 6, 7, 0, 1, 2, 3]

lemma mckayWormaldDSwitchingNewIndex_involutive :
    Function.Involutive mckayWormaldDSwitchingNewIndex := by
  intro i
  fin_cases i <;> rfl

lemma mckayWormaldDSwitchingNewIndex_fixedFree :
    ∀ i, mckayWormaldDSwitchingNewIndex i ≠ i := by
  intro i
  fin_cases i <;> decide

lemma mckayWormaldDSwitchingOldIndex_involutive :
    Function.Involutive mckayWormaldDSwitchingOldIndex := by
  intro i
  fin_cases i <;> rfl

lemma mckayWormaldDSwitchingOldIndex_fixedFree :
    ∀ i, mckayWormaldDSwitchingOldIndex i ≠ i := by
  intro i
  fin_cases i <;> decide

lemma mckayWormaldDSwitchingPointMap_ne
    {α : Type*} {p1 p2 p3 p4 p5 p6 p7 p8 : α}
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    {i j : Fin 8} (hij : i ≠ j) :
    mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i ≠
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 j := by
  intro heq
  exact hij (hpoints heq)

/-- The d-switching endpoint map: use the four new pairs on the selected endpoints and retain the
old pairing everywhere else. -/
def mckayWormaldDSwitchingMate {α : Type*}
    (q : FinitePairingOn α) (p1 p2 p3 p4 p5 p6 p7 p8 x : α) : α :=
  if hx : x ∈ Set.range (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) then
    mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
      (mckayWormaldDSwitchingNewIndex (Classical.choose hx))
  else
    q.1 x

lemma mckayWormaldDSwitchingMate_apply
    {α : Type*} (q : FinitePairingOn α)
    (p1 p2 p3 p4 p5 p6 p7 p8 : α)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)) (i : Fin 8) :
    mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) =
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
        (mckayWormaldDSwitchingNewIndex i) := by
  have hi : mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i ∈
      Set.range (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) :=
    ⟨i, rfl⟩
  unfold mckayWormaldDSwitchingMate
  rw [dite_eq_left hi]
  have hchoose :
      Classical.choose (show
        mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i ∈
          Set.range (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) from hi) = i := by
    apply hpoints
    exact Classical.choose_spec (show
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i ∈
        Set.range (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) from hi)
  rw [hchoose]

/-- If `q` pairs `p1` with `p5`, `p2` with `p6`, `p3` with `p7` and `p4` with `p8`, then `q`
acts on the eight labelled points by `mckayWormaldDSwitchingOldIndex`. -/
lemma mckayWormaldDSwitchingOldPairLaw
    {α : Type*} (q : FinitePairingOn α)
    (p1 p2 p3 p4 p5 p6 p7 p8 : α)
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8) :
    ∀ i, q.1
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) =
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
        (mckayWormaldDSwitchingOldIndex i) := by
  intro i
  fin_cases i
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h15
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h26
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h37
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h48
  · have h := q.property.1 p1
    rw [h15] at h
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h
  · have h := q.property.1 p2
    rw [h26] at h
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h
  · have h := q.property.1 p3
    rw [h37] at h
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h
  · have h := q.property.1 p4
    rw [h48] at h
    simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingOldIndex] using h

lemma mckayWormaldDSwitchingMate_involutive
    {α : Type*} (q : FinitePairingOn α)
    (p1 p2 p3 p4 p5 p6 p7 p8 : α)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (hold : ∀ i, q.1
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) =
      mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
        (mckayWormaldDSwitchingOldIndex i)) :
    Function.Involutive
      (mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8) := by
  intro x
  by_cases hx : x ∈ Set.range
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)
  · rcases hx with ⟨i, rfl⟩
    rw [mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints i]
    rw [mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints
      (mckayWormaldDSwitchingNewIndex i)]
    exact congrArg
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)
      (mckayWormaldDSwitchingNewIndex_involutive i)
  · have hqx : q.1 x ∉ Set.range
        (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8) := by
      intro hq
      rcases hq with ⟨i, hi⟩
      apply hx
      refine ⟨mckayWormaldDSwitchingOldIndex i, ?_⟩
      calc
        mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8
              (mckayWormaldDSwitchingOldIndex i) =
            q.1 (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8 i) :=
          (hold i).symm
        _ = q.1 (q.1 x) := by rw [hi]
        _ = x := q.property.1 x
    unfold mckayWormaldDSwitchingMate
    rw [dite_eq_right hx, dite_eq_right hqx]
    exact q.property.1 x

lemma mckayWormaldDSwitchingMate_fixedFree
    {α : Type*} (q : FinitePairingOn α)
    (p1 p2 p3 p4 p5 p6 p7 p8 : α)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)) :
    ∀ x, mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 x ≠ x := by
  intro x
  by_cases hx : x ∈ Set.range
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8)
  · rcases hx with ⟨i, rfl⟩
    rw [mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints i]
    intro heq
    exact mckayWormaldDSwitchingNewIndex_fixedFree i (hpoints heq)
  · unfold mckayWormaldDSwitchingMate
    rw [dite_eq_right hx]
    exact q.property.2 x

/-- The finite pairing produced by one valid labelled `d`-switching. -/
def mckayWormaldDSwitching {α : Type*}
    (q : FinitePairingOn α) (p1 p2 p3 p4 p5 p6 p7 p8 : α)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8) :
    FinitePairingOn α :=
  ⟨mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8,
    ⟨mckayWormaldDSwitchingMate_involutive q p1 p2 p3 p4 p5 p6 p7 p8 hpoints
        (mckayWormaldDSwitchingOldPairLaw q p1 p2 p3 p4 p5 p6 p7 p8 h15 h26 h37 h48),
      mckayWormaldDSwitchingMate_fixedFree q p1 p2 p3 p4 p5 p6 p7 p8 hpoints⟩⟩

/-- The switched pairing contains the four new pairs `{p1,p2}`, `{p3,p4}`, `{p5,p6}` and
`{p7,p8}`. -/
lemma mckayWormaldDSwitching_apply_points
    {α : Type*} (q : FinitePairingOn α)
    (p1 p2 p3 p4 p5 p6 p7 p8 : α)
    (hpoints : Function.Injective
      (mckayWormaldDSwitchingPointMap p1 p2 p3 p4 p5 p6 p7 p8))
    (h15 : q.1 p1 = p5) (h26 : q.1 p2 = p6)
    (h37 : q.1 p3 = p7) (h48 : q.1 p4 = p8) :
    (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48).1 p1 = p2 ∧
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48).1 p3 = p4 ∧
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48).1 p5 = p6 ∧
      (mckayWormaldDSwitching q p1 p2 p3 p4 p5 p6 p7 p8 hpoints h15 h26 h37 h48).1 p7 = p8 := by
  change mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p1 = p2 ∧
    mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p3 = p4 ∧
    mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p5 = p6 ∧
    mckayWormaldDSwitchingMate q p1 p2 p3 p4 p5 p6 p7 p8 p7 = p8
  constructor
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 0
  constructor
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 2
  constructor
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 4
  · simpa [mckayWormaldDSwitchingPointMap, mckayWormaldDSwitchingNewIndex] using
      mckayWormaldDSwitchingMate_apply q p1 p2 p3 p4 p5 p6 p7 p8 hpoints 6

end
end
end Games.FeigeKilian
