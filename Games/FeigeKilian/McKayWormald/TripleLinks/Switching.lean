import Games.FeigeKilian.McKayWormald.ConfigurationClasses
import Games.FeigeKilian.McKayWormald.Loops.Switching

/-!
# McKay--Wormald: the labelled `t`-switching

The third switching of McKay--Wormald, *Asymptotic enumeration by degree sequence of graphs with
degrees `o(n^{1/2})`*, removes one triple link.  Its source is a triple link
`{p1, p1'}, {p2, p2'}, {p3, p3'}` (with `p1, p2, p3` in one cell and `p1', p2', p3'` in another)
and three single links `{p4, p4'}, {p5, p5'}, {p6, p6'}`, eight distinct cells in all; the six
pairs are replaced by `{p1, p4}, {p2, p5}, {p3, p6}, {p1', p4'}, {p2', p5'}, {p3', p6'}`.  Points
are `(cell, port)` pairs in `Fin n × Fin d` and `v(p)` denotes the cell of `p`; the degree sequence
is `d`-regular, so `M = n d` and `M₃ = n d (d - 1) (d - 2)`.

This file defines the operation on twelve labelled endpoints, shows that it maps a truncated
pairing of class `(ℓ, δ, t)` to one of class `(ℓ, δ, t - 1)` and that the inverse switching undoes
it, and then counts forward and inverse switchings.  This is the counting in the proof of
Lemma 4.1 of the paper; the resulting two-sided bound on `|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}|` is put in
the paper's normalized form in `mckayWormaldTSwitching_adjacentClass_ratio_relative_bounds`.

## Main results

* `mckayWormaldTSwitching`: the pairing produced by one labelled `t`-switching.
* `mckayWormaldTSwitching_classIndex_eq_triplePred`: a `t`-switching lowers the triple-link count
  by one and keeps the loop and double-link counts.
* `mckayWormaldTSwitchingTruncatedAdjacentClassFiberEquiv`: forward switchings from class
  `(ℓ, δ, t)` are in bijection with inverse switchings from class `(ℓ, δ, t - 1)`.
* `mckayWormaldTSwitchingForwardLabel_card_ge`, `mckayWormaldTSwitchingForwardLabel_card_le_raw`:
  the number of `t`-switchings of a pairing is `12 t S³` up to an explicit error, where `S` is
  the number of single-link endpoints.
* `mckayWormaldTSwitching_reverseLabel_card_ge`,
  `mckayWormaldTSwitching_reverseLabelFiber_card_le_starSquare`: the number of inverse
  switchings is `M₃²` up to an explicit error.
* `mckayWormaldTSwitching_adjacentClass_ratio_le`, `mckayWormaldTSwitching_adjacentClass_ratio_ge`:
  the resulting upper and lower bounds on the class ratio.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The twelve labelled endpoints of a `t`-switching, in paper order. -/
def mckayWormaldTSwitchingPointMap {α : Type*}
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α) : Fin 12 → α :=
  ![p1, p1', p2, p2', p3, p3', p4, p4', p5, p5', p6, p6']

/-- The six old pairs removed by a `t`-switching, as an involution of the twelve positions of
`mckayWormaldTSwitchingPointMap`: position `2k` is paired with `2k + 1`, i.e. the pairs are `{p1,
p1'}, …, {p6, p6'}`. -/
def mckayWormaldTSwitchingOldIndex : Fin 12 → Fin 12 :=
  ![1, 0, 3, 2, 5, 4, 7, 6, 9, 8, 11, 10]

/-- The six new pairs created by a `t`-switching, as an involution of the twelve positions: position
`k` is paired with `k + 6 mod 12`, i.e. the pairs are `{p1, p4}, {p1', p4'}, {p2, p5}, {p2', p5'},
{p3, p6}, {p3', p6'}`. -/
def mckayWormaldTSwitchingNewIndex : Fin 12 → Fin 12 :=
  ![6, 7, 8, 9, 10, 11, 0, 1, 2, 3, 4, 5]

/-- The eight cells involved in a `t`-switching: the two cells of the triple link and the two cells
of each single link. Their distinctness is `mckayWormaldTSwitchingEightCellsDistinct`. -/
def mckayWormaldTSwitchingCellMap {n d : ℕ}
    (p1 p1' p4 p4' p5 p5' p6 p6' : Fin n × Fin d) : Fin 8 → Fin n :=
  ![p1.1, p1'.1, p4.1, p4'.1, p5.1, p5'.1, p6.1, p6'.1]

/-- The eight cells `v(p1), v(p1'), v(p4), v(p4'), v(p5), v(p5'), v(p6), v(p6')` of a `t`-switching
are pairwise distinct (the paper's condition that eight distinct cells are involved). -/
def mckayWormaldTSwitchingEightCellsDistinct {n d : ℕ}
    (p1 p1' p4 p4' p5 p5' p6 p6' : Fin n × Fin d) : Prop :=
  Function.Injective (mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6')

lemma mckayWormaldTSwitchingEightCellsDistinct_ne
    {n d : ℕ}
    {p1 p1' p4 p4' p5 p5' p6 p6' : Fin n × Fin d}
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    {i j : Fin 8} (hij : i ≠ j) :
    mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6' i ≠
      mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6' j := by
  intro heq
  exact hij (hcells heq)

lemma mckayWormaldTSwitchingOldIndex_involutive :
    Function.Involutive mckayWormaldTSwitchingOldIndex := by
  intro i
  fin_cases i <;> rfl

lemma mckayWormaldTSwitchingOldIndex_fixedFree :
    ∀ i, mckayWormaldTSwitchingOldIndex i ≠ i := by
  intro i
  fin_cases i <;> decide

lemma mckayWormaldTSwitchingNewIndex_involutive :
    Function.Involutive mckayWormaldTSwitchingNewIndex := by
  intro i
  fin_cases i <;> rfl

lemma mckayWormaldTSwitchingNewIndex_fixedFree :
    ∀ i, mckayWormaldTSwitchingNewIndex i ≠ i := by
  intro i
  fin_cases i <;> decide

lemma mckayWormaldTSwitchingPointMap_ne
    {α : Type*}
    {p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α}
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    {i j : Fin 12} (hij : i ≠ j) :
    mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i ≠
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' j := by
  intro heq
  exact hij (hpoints heq)

/-- If `q` pairs `p_k` with `p_k'` for `k = 1, …, 6`, then `q` acts on the twelve labelled endpoints
as `mckayWormaldTSwitchingOldIndex`. -/
lemma mckayWormaldTSwitchingOldPairLaw
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6') :
    ∀ i, q.1
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i) =
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        (mckayWormaldTSwitchingOldIndex i) := by
  intro i
  fin_cases i
  · simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h11
  · have h := q.property.1 p1
    rw [h11] at h
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h
  · simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h22
  · have h := q.property.1 p2
    rw [h22] at h
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h
  · simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h33
  · have h := q.property.1 p3
    rw [h33] at h
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h
  · simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h44
  · have h := q.property.1 p4
    rw [h44] at h
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h
  · simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h55
  · have h := q.property.1 p5
    rw [h55] at h
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h
  · simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h66
  · have h := q.property.1 p6
    rw [h66] at h
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingOldIndex] using h

/-- The mate map of a `t`-switching of `q` at an injective point map `P : Fin 12 → α`: the point `P
k` is paired with `P (mckayWormaldTSwitchingNewIndex k)`, and every other point keeps its mate in
`q`. -/
def mckayWormaldTSwitchingMateOnMap {α : Type*}
    (q : FinitePairingOn α) (P : Fin 12 → α) (x : α) : α :=
  if hx : x ∈ Set.range P then
    P (mckayWormaldTSwitchingNewIndex (Classical.choose hx))
  else
    q.1 x

/-- The endpoint map of a `t`-switching, before it is packaged as a pairing. -/
def mckayWormaldTSwitchingMate {α : Type*}
    (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x : α) : α :=
  mckayWormaldTSwitchingMateOnMap q
    (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') x

lemma mckayWormaldTSwitchingMateOnMap_apply
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P) (i : Fin 12) :
    mckayWormaldTSwitchingMateOnMap q P (P i) =
      P (mckayWormaldTSwitchingNewIndex i) := by
  have hi : P i ∈ Set.range P := ⟨i, rfl⟩
  unfold mckayWormaldTSwitchingMateOnMap
  rw [dite_eq_left hi]
  have hchoose : Classical.choose (show P i ∈ Set.range P from hi) = i := by
    apply hP
    exact Classical.choose_spec (show P i ∈ Set.range P from hi)
  rw [hchoose]

lemma mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α) {x : α}
    (hx : x ∉ Set.range P) :
    mckayWormaldTSwitchingMateOnMap q P x = q.1 x := by
  simp [mckayWormaldTSwitchingMateOnMap, hx]

lemma mckayWormaldTSwitchingMateOnMap_involutive
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i)) :
    Function.Involutive (mckayWormaldTSwitchingMateOnMap q P) := by
  intro x
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    rw [mckayWormaldTSwitchingMateOnMap_apply q P hP i]
    rw [mckayWormaldTSwitchingMateOnMap_apply q P hP
      (mckayWormaldTSwitchingNewIndex i)]
    exact congrArg P (mckayWormaldTSwitchingNewIndex_involutive i)
  · have hqx : q.1 x ∉ Set.range P := by
      intro hq
      rcases hq with ⟨i, hi⟩
      apply hx
      refine ⟨mckayWormaldTSwitchingOldIndex i, ?_⟩
      calc
        P (mckayWormaldTSwitchingOldIndex i) = q.1 (P i) := (hold i).symm
        _ = q.1 (q.1 x) := by rw [hi]
        _ = x := q.property.1 x
    simp only [mckayWormaldTSwitchingMateOnMap, dite_eq_right hx, dite_eq_right hqx]
    exact q.property.1 x

lemma mckayWormaldTSwitchingMateOnMap_fixedFree
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P) :
    ∀ x, mckayWormaldTSwitchingMateOnMap q P x ≠ x := by
  intro x
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    rw [mckayWormaldTSwitchingMateOnMap_apply q P hP i]
    intro heq
    exact mckayWormaldTSwitchingNewIndex_fixedFree i (hP heq)
  · simp only [mckayWormaldTSwitchingMateOnMap, dite_eq_right hx]
    exact q.property.2 x

/-- The finite pairing obtained from `q` by the `t`-switching at an injective point map `P` whose
points `q` pairs according to `mckayWormaldTSwitchingOldIndex`. -/
def mckayWormaldTSwitchingOnMap {α : Type*}
    (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i)) :
    FinitePairingOn α :=
  ⟨mckayWormaldTSwitchingMateOnMap q P,
    ⟨mckayWormaldTSwitchingMateOnMap_involutive q P hP hold,
      mckayWormaldTSwitchingMateOnMap_fixedFree q P hP⟩⟩

lemma mckayWormaldTSwitchingOnMap_apply
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i)) (x : α) :
    (mckayWormaldTSwitchingOnMap q P hP hold).1 x =
      mckayWormaldTSwitchingMateOnMap q P x := by
  rfl

/-- If no selected endpoint in cell `u` is paired into cell `v`, either by `q` or by the switching,
the multiplicity of the cell pair `(u, v)` is unchanged. -/
theorem mckayWormaldTSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (P : Fin 12 → Fin n × Fin d)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i))
    (u v : Fin n)
    (holdCell : ∀ i, (P i).1 = u →
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠ v)
    (hnewCell : ∀ i, (P i).1 = u →
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠ v) :
    pairingCellMultiplicity
        (mckayWormaldTSwitchingOnMap q P hP hold) u v =
      pairingCellMultiplicity q u v := by
  let r := mckayWormaldTSwitchingOnMap q P hP hold
  have hval (x : Fin n × Fin d) : r.1 x =
      mckayWormaldTSwitchingMateOnMap q P x := by
    exact mckayWormaldTSwitchingOnMap_apply q P hP hold x
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (u, i)).1 = v)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (u, i)).1 = v)
  have hs : sR = sQ := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hrange : (u, i) ∈ Set.range P
    · rcases hrange with ⟨j, hj⟩
      have hsource : (P j).1 = u := by
        simpa using congrArg Prod.fst hj
      have hRvalue : r.1 (u, i) = P
          (mckayWormaldTSwitchingNewIndex j) := by
        rw [← hj]
        calc
          r.1 (P j) = mckayWormaldTSwitchingMateOnMap q P (P j) := hval _
          _ = P (mckayWormaldTSwitchingNewIndex j) :=
            mckayWormaldTSwitchingMateOnMap_apply q P hP j
      have hQvalue : q.1 (u, i) = P
          (mckayWormaldTSwitchingOldIndex j) := by
        rw [← hj]
        exact hold j
      have hRfalse : (r.1 (u, i)).1 ≠ v := by
        intro hv
        rw [hRvalue] at hv
        exact hnewCell j hsource hv
      have hQfalse : (q.1 (u, i)).1 ≠ v := by
        intro hv
        rw [hQvalue] at hv
        exact holdCell j hsource hv
      simp [hRfalse, hQfalse]
    · have hvalue : r.1 (u, i) = q.1 (u, i) := by
        calc
          r.1 (u, i) = mckayWormaldTSwitchingMateOnMap q P (u, i) := hval _
          _ = q.1 (u, i) :=
            mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range q P hrange
      simp [hvalue]
  have hcardR : pairingCellMultiplicity r u v = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q u v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, hcardQ]

/-- If exactly one selected endpoint `P i` in cell `u` gets a new mate in cell `v`, and no selected
endpoint in `u` had its old mate in `v`, the multiplicity of `(u, v)` goes up by one. -/
theorem mckayWormaldTSwitching_pairingCellMultiplicity_add_one_of_new_pair
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (P : Fin 12 → Fin n × Fin d)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i))
    (u v : Fin n) (i : Fin 12)
    (hi : (P i).1 = u)
    (hnew : (P (mckayWormaldTSwitchingNewIndex i)).1 = v)
    (holdCell : ∀ j, (P j).1 = u →
      (P (mckayWormaldTSwitchingOldIndex j)).1 ≠ v)
    (hnewCell : ∀ j, (P j).1 = u → j ≠ i →
      (P (mckayWormaldTSwitchingNewIndex j)).1 ≠ v) :
    pairingCellMultiplicity
        (mckayWormaldTSwitchingOnMap q P hP hold) u v =
      pairingCellMultiplicity q u v + 1 := by
  let r := mckayWormaldTSwitchingOnMap q P hP hold
  have hval (x : Fin n × Fin d) : r.1 x =
      mckayWormaldTSwitchingMateOnMap q P x := by
    exact mckayWormaldTSwitchingOnMap_apply q P hP hold x
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j =>
    (r.1 (u, j)).1 = v)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j =>
    (q.1 (u, j)).1 = v)
  have hpoint : (u, (P i).2) = P i := by
    apply Prod.ext
    · exact hi.symm
    · rfl
  have hRvalue : r.1 (u, (P i).2) =
      P (mckayWormaldTSwitchingNewIndex i) := by
    rw [hpoint]
    calc
      r.1 (P i) = mckayWormaldTSwitchingMateOnMap q P (P i) := hval _
      _ = P (mckayWormaldTSwitchingNewIndex i) :=
        mckayWormaldTSwitchingMateOnMap_apply q P hP i
  have hQvalue : q.1 (u, (P i).2) =
      P (mckayWormaldTSwitchingOldIndex i) := by
    rw [hpoint]
    exact hold i
  have hRmem : (r.1 (u, (P i).2)).1 = v := by
    rw [hRvalue]
    exact hnew
  have hQnotmem : (q.1 (u, (P i).2)).1 ≠ v := by
    intro hv
    rw [hQvalue] at hv
    exact holdCell i hi hv
  have hs : sR = insert (P i).2 sQ := by
    ext j
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hji : j = (P i).2
    · subst j
      simp [hRmem, hQnotmem]
    · by_cases hrange : (u, j) ∈ Set.range P
      · rcases hrange with ⟨k, hkj⟩
        have hsource : (P k).1 = u := by
          simpa using congrArg Prod.fst hkj
        have hki : k ≠ i := by
          intro hki
          subst k
          exact hji (congrArg Prod.snd hkj).symm
        have hRvalue' : r.1 (u, j) =
            P (mckayWormaldTSwitchingNewIndex k) := by
          rw [← hkj]
          calc
            r.1 (P k) = mckayWormaldTSwitchingMateOnMap q P (P k) := hval _
            _ = P (mckayWormaldTSwitchingNewIndex k) :=
              mckayWormaldTSwitchingMateOnMap_apply q P hP k
        have hQvalue' : q.1 (u, j) =
            P (mckayWormaldTSwitchingOldIndex k) := by
          rw [← hkj]
          exact hold k
        have hRfalse : (r.1 (u, j)).1 ≠ v := by
          intro hv'
          rw [hRvalue'] at hv'
          exact hnewCell k hsource hki hv'
        have hQfalse : (q.1 (u, j)).1 ≠ v := by
          intro hv'
          rw [hQvalue'] at hv'
          exact holdCell k hsource hv'
        simp [hRfalse, hQfalse, hji]
      · have hvalue : r.1 (u, j) = q.1 (u, j) := by
          calc
            r.1 (u, j) = mckayWormaldTSwitchingMateOnMap q P (u, j) := hval _
            _ = q.1 (u, j) :=
              mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range q P hrange
        simp [hvalue, hji]
  have hnotmem : (P i).2 ∉ sQ := by
    simp [sQ, hQnotmem]
  have hcardR : pairingCellMultiplicity r u v = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q u v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, Finset.card_insert_of_notMem hnotmem, hcardQ]

/-- If exactly one selected endpoint `P i` in cell `u` had its old mate in cell `v`, and no selected
endpoint in `u` gets a new mate in `v`, the multiplicity of `(u, v)` goes down by one. -/
theorem mckayWormaldTSwitching_pairingCellMultiplicity_sub_one_of_old_pair
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (P : Fin 12 → Fin n × Fin d)
    (hP : Function.Injective P)
    (hold : ∀ j, q.1 (P j) = P (mckayWormaldTSwitchingOldIndex j))
    (u v : Fin n) (i : Fin 12)
    (hi : (P i).1 = u)
    (holdi : (P (mckayWormaldTSwitchingOldIndex i)).1 = v)
    (holdCell : ∀ j, (P j).1 = u → j ≠ i →
      (P (mckayWormaldTSwitchingOldIndex j)).1 ≠ v)
    (hnewCell : ∀ j, (P j).1 = u →
      (P (mckayWormaldTSwitchingNewIndex j)).1 ≠ v) :
    pairingCellMultiplicity
        (mckayWormaldTSwitchingOnMap q P hP hold) u v + 1 =
      pairingCellMultiplicity q u v := by
  let r := mckayWormaldTSwitchingOnMap q P hP hold
  have hval (x : Fin n × Fin d) : r.1 x =
      mckayWormaldTSwitchingMateOnMap q P x := by
    exact mckayWormaldTSwitchingOnMap_apply q P hP hold x
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j =>
    (r.1 (u, j)).1 = v)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun j =>
    (q.1 (u, j)).1 = v)
  have hpoint : (u, (P i).2) = P i := by
    apply Prod.ext
    · exact hi.symm
    · rfl
  have hRvalue : r.1 (u, (P i).2) =
      P (mckayWormaldTSwitchingNewIndex i) := by
    rw [hpoint]
    calc
      r.1 (P i) = mckayWormaldTSwitchingMateOnMap q P (P i) := hval _
      _ = P (mckayWormaldTSwitchingNewIndex i) :=
        mckayWormaldTSwitchingMateOnMap_apply q P hP i
  have hQvalue : q.1 (u, (P i).2) =
      P (mckayWormaldTSwitchingOldIndex i) := by
    rw [hpoint]
    exact hold i
  have hRnotmem : (r.1 (u, (P i).2)).1 ≠ v := by
    intro hv
    rw [hRvalue] at hv
    exact hnewCell i hi hv
  have hQmem : (q.1 (u, (P i).2)).1 = v := by
    rw [hQvalue]
    exact holdi
  have hs : sR = sQ.erase (P i).2 := by
    ext j
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hji : j = (P i).2
    · subst j
      simp [hRnotmem, hQmem]
    · by_cases hrange : (u, j) ∈ Set.range P
      · rcases hrange with ⟨k, hkj⟩
        have hsource : (P k).1 = u := by
          simpa using congrArg Prod.fst hkj
        have hki : k ≠ i := by
          intro hki
          subst k
          exact hji (congrArg Prod.snd hkj).symm
        have hRvalue' : r.1 (u, j) =
            P (mckayWormaldTSwitchingNewIndex k) := by
          rw [← hkj]
          calc
            r.1 (P k) = mckayWormaldTSwitchingMateOnMap q P (P k) := hval _
            _ = P (mckayWormaldTSwitchingNewIndex k) :=
              mckayWormaldTSwitchingMateOnMap_apply q P hP k
        have hQvalue' : q.1 (u, j) =
            P (mckayWormaldTSwitchingOldIndex k) := by
          rw [← hkj]
          exact hold k
        have hRfalse : (r.1 (u, j)).1 ≠ v := by
          intro hv'
          rw [hRvalue'] at hv'
          exact hnewCell k hsource hv'
        have hQfalse : (q.1 (u, j)).1 ≠ v := by
          intro hv'
          rw [hQvalue'] at hv'
          exact holdCell k hsource hki hv'
        simp [hRfalse, hQfalse, hji]
      · have hvalue : r.1 (u, j) = q.1 (u, j) := by
          calc
            r.1 (u, j) = mckayWormaldTSwitchingMateOnMap q P (u, j) := hval _
            _ = q.1 (u, j) :=
              mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range q P hrange
        simp [hvalue, hji]
  have hmem : (P i).2 ∈ sQ := by
    simp [sQ, hQmem]
  have hcardR : pairingCellMultiplicity r u v = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q u v = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, hcardQ]
  exact Finset.card_erase_add_one hmem

lemma mckayWormaldTSwitchingMate_apply
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (i : Fin 12) :
    mckayWormaldTSwitchingMate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i) =
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        (mckayWormaldTSwitchingNewIndex i) := by
  have hi : mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i ∈
      Set.range
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') :=
    ⟨i, rfl⟩
  simp only [mckayWormaldTSwitchingMate, mckayWormaldTSwitchingMateOnMap,
    dite_eq_left hi]
  have hchoose : Classical.choose (show
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i ∈
        Set.range
          (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') from hi) = i := by
    apply hpoints
    exact Classical.choose_spec (show
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i ∈
        Set.range
          (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') from hi)
  rw [hchoose]

lemma mckayWormaldTSwitchingMate_involutive
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (hold : ∀ i, q.1
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i) =
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        (mckayWormaldTSwitchingOldIndex i)) :
    Function.Involutive
      (mckayWormaldTSwitchingMate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') := by
  intro x
  by_cases hx : x ∈ Set.range
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')
  · rcases hx with ⟨i, rfl⟩
    rw [mckayWormaldTSwitchingMate_apply q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints i]
    rw [mckayWormaldTSwitchingMate_apply q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints (mckayWormaldTSwitchingNewIndex i)]
    exact congrArg
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')
      (mckayWormaldTSwitchingNewIndex_involutive i)
  · have hqx : q.1 x ∉ Set.range
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') := by
      intro hq
      rcases hq with ⟨i, hi⟩
      apply hx
      refine ⟨mckayWormaldTSwitchingOldIndex i, ?_⟩
      calc
        mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
              (mckayWormaldTSwitchingOldIndex i) =
            q.1 (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i) :=
          (hold i).symm
        _ = q.1 (q.1 x) := by rw [hi]
        _ = x := q.property.1 x
    simp only [mckayWormaldTSwitchingMate, mckayWormaldTSwitchingMateOnMap,
      dite_eq_right hx, dite_eq_right hqx]
    exact q.property.1 x

lemma mckayWormaldTSwitchingMate_fixedFree
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')) :
    ∀ x, mckayWormaldTSwitchingMate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x ≠ x := by
  intro x
  by_cases hx : x ∈ Set.range
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')
  · rcases hx with ⟨i, rfl⟩
    rw [mckayWormaldTSwitchingMate_apply q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints i]
    intro heq
    exact mckayWormaldTSwitchingNewIndex_fixedFree i (hpoints heq)
  · simp only [mckayWormaldTSwitchingMate, mckayWormaldTSwitchingMateOnMap,
      dite_eq_right hx]
    exact q.property.2 x

/-- Another name for `mckayWormaldTSwitchingMate`, the underlying function of
`mckayWormaldTSwitching`. -/
def mckayWormaldTSwitchingVal {α : Type*}
    (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x : α) : α :=
  mckayWormaldTSwitchingMate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x

lemma mckayWormaldTSwitchingVal_eq_onMap
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x : α) :
    mckayWormaldTSwitchingVal q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x =
      mckayWormaldTSwitchingMateOnMap q
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') x := by
  rfl

/-- The finite pairing produced from `q` by the labelled `t`-switching at `p1, p1', …, p6, p6'`,
given that the twelve points are distinct and that `q` pairs `p_k` with `p_k'` for `k = 1, …, 6`. -/
def mckayWormaldTSwitching {α : Type*}
    (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6') :
    FinitePairingOn α :=
  mckayWormaldTSwitchingOnMap q
    (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')
    hpoints
    (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      h11 h22 h33 h44 h55 h66)

lemma mckayWormaldTSwitching_val_eq_mate
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (x : α) :
    (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66).1 x =
      mckayWormaldTSwitchingMate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x := rfl

lemma mckayWormaldTSwitchingMate_eq_of_not_mem_range
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    {x : α}
    (hx : x ∉ Set.range
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')) :
    mckayWormaldTSwitchingMate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' x =
      q.1 x := by
  simp only [mckayWormaldTSwitchingMate, mckayWormaldTSwitchingMateOnMap,
    dite_eq_right hx]

/-- If no selected endpoint lies in cell `u`, every multiplicity `(u, v)` is unchanged by the
switching. -/
theorem mckayWormaldTSwitching_pairingCellMultiplicity_eq_of_sourceCell_untouched
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (u v : Fin n)
    (hu : ∀ i : Fin 12,
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i).1 ≠ u) :
    pairingCellMultiplicity
          (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
            hpoints h11 h22 h33 h44 h55 h66) u v =
      pairingCellMultiplicity q u v := by
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  have hqpoint (i : Fin d) : r.1 (u, i) = q.1 (u, i) := by
    have hnotrange : (u, i) ∉ Set.range
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6') := by
      intro hrange
      rcases hrange with ⟨j, hj⟩
      apply hu j
      simpa using congrArg Prod.fst hj
    rw [mckayWormaldTSwitching_val_eq_mate q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66]
    exact mckayWormaldTSwitchingMate_eq_of_not_mem_range q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hnotrange
  let e : pairingCellFiber r u v ≃ pairingCellFiber q u v :=
    { toFun := fun x =>
        ⟨x.1, by
          rw [← hqpoint x.1]
          exact x.2⟩
      invFun := fun x =>
        ⟨x.1, by
          rw [hqpoint x.1]
          exact x.2⟩
      left_inv := by
        intro x
        rfl
      right_inv := by
        intro x
        rfl }
  change Fintype.card (pairingCellFiber r u v) =
    Fintype.card (pairingCellFiber q u v)
  exact Fintype.card_congr e

lemma mckayWormaldTSwitching_apply_points
    {α : Type*} (q : FinitePairingOn α)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (i : Fin 12) :
    (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66).1
        (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' i) =
      mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        (mckayWormaldTSwitchingNewIndex i) := by
  exact mckayWormaldTSwitchingMate_apply q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' hpoints i

set_option maxHeartbeats 1000000 in
/-- The switching removes the triple link: the multiplicity of the cell pair `(v(p1), v(p1'))` drops
by three. -/
theorem mckayWormaldTSwitching_tripleCellMultiplicity_add_three
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap q
            (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')
            hpoints
            (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
              h11 h22 h33 h44 h55 h66)) p1.1 p1'.1 + 3 =
      pairingCellMultiplicity q p1.1 p1'.1 := by
  let P := mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6'
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hcell_ne (i j : Fin 8) (hij : i ≠ j) : C i ≠ C j := by
    intro heq
    exact hij (hCinj heq)
  have hAA' : p1.1 ≠ p1'.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 1 (by decide)
  have hA4 : p1.1 ≠ p4.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 2 (by decide)
  have hA4' : p1.1 ≠ p4'.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 3 (by decide)
  have hA5 : p1.1 ≠ p5.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 4 (by decide)
  have hA5' : p1.1 ≠ p5'.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 5 (by decide)
  have hA6 : p1.1 ≠ p6.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 6 (by decide)
  have hA6' : p1.1 ≠ p6'.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 0 7 (by decide)
  have hA'4 : p1'.1 ≠ p4.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 1 2 (by decide)
  have hA'5 : p1'.1 ≠ p5.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 1 4 (by decide)
  have hA'6 : p1'.1 ≠ p6.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 1 6 (by decide)
  have hp12 : p1 ≠ p2 := by
    simpa [P, mckayWormaldTSwitchingPointMap] using
      hPinj.ne (by decide : (0 : Fin 12) ≠ 2)
  have hp13 : p1 ≠ p3 := by
    simpa [P, mckayWormaldTSwitchingPointMap] using
      hPinj.ne (by decide : (0 : Fin 12) ≠ 4)
  have hp23 : p2 ≠ p3 := by
    simpa [P, mckayWormaldTSwitchingPointMap] using
      hPinj.ne (by decide : (2 : Fin 12) ≠ 4)
  have hport12 : p1.2 ≠ p2.2 := by
    intro heq
    apply hp12
    apply Prod.ext
    · exact hA2.symm
    · exact heq
  have hport13 : p1.2 ≠ p3.2 := by
    intro heq
    apply hp13
    apply Prod.ext
    · exact hA3.symm
    · exact heq
  have hport23 : p2.2 ≠ p3.2 := by
    intro heq
    apply hp23
    apply Prod.ext
    · exact hA2.trans hA3.symm
    · exact heq
  have hp1point : (p1.1, p1.2) = p1 := by rfl
  have hp2point : (p1.1, p2.2) = p2 := by
    apply Prod.ext
    · exact hA2.symm
    · rfl
  have hp3point : (p1.1, p3.2) = p3 := by
    apply Prod.ext
    · exact hA3.symm
    · rfl
  have hval (x : Fin n × Fin d) :
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 x =
        mckayWormaldTSwitchingMateOnMap q P x := by
    exact mckayWormaldTSwitchingOnMap_apply q P hPinj hold x
  have hrpointM (i : Fin 12) : mckayWormaldTSwitchingMateOnMap q P (P i) = P
      (mckayWormaldTSwitchingNewIndex i) := by
    exact mckayWormaldTSwitchingMateOnMap_apply q P hPinj i
  have hrpoint (i : Fin 12) :
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (P i) = P
      (mckayWormaldTSwitchingNewIndex i) := by
    calc
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (P i) =
          mckayWormaldTSwitchingMateOnMap q P (P i) := hval _
      _ = P (mckayWormaldTSwitchingNewIndex i) := hrpointM i
  have hnotrange (i : Fin d) (hi1 : i ≠ p1.2) (hi2 : i ≠ p2.2)
      (hi3 : i ≠ p3.2) :
      (p1.1, i) ∉ Set.range P := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    fin_cases j
    · have hj' : p1 = (p1.1, i) := by
        change p1 = (p1.1, i) at hj
        exact hj
      exact hi1 (congrArg Prod.snd hj').symm
    · have hj' : p1' = (p1.1, i) := by
        change p1' = (p1.1, i) at hj
        exact hj
      exact hAA' (congrArg Prod.fst hj').symm
    · have hj' : p2 = (p1.1, i) := by
        change p2 = (p1.1, i) at hj
        exact hj
      exact hi2 (congrArg Prod.snd hj').symm
    · have hj' : p2' = (p1.1, i) := by
        change p2' = (p1.1, i) at hj
        exact hj
      exact hAA' ((congrArg Prod.fst hj').symm.trans hA'2)
    · have hj' : p3 = (p1.1, i) := by
        change p3 = (p1.1, i) at hj
        exact hj
      exact hi3 (congrArg Prod.snd hj').symm
    · have hj' : p3' = (p1.1, i) := by
        change p3' = (p1.1, i) at hj
        exact hj
      exact hAA' ((congrArg Prod.fst hj').symm.trans hA'3)
    · have hj' : p4 = (p1.1, i) := by
        change p4 = (p1.1, i) at hj
        exact hj
      exact hA4 (congrArg Prod.fst hj').symm
    · have hj' : p4' = (p1.1, i) := by
        change p4' = (p1.1, i) at hj
        exact hj
      exact hA4' (congrArg Prod.fst hj').symm
    · have hj' : p5 = (p1.1, i) := by
        change p5 = (p1.1, i) at hj
        exact hj
      exact hA5 (congrArg Prod.fst hj').symm
    · have hj' : p5' = (p1.1, i) := by
        change p5' = (p1.1, i) at hj
        exact hj
      exact hA5' (congrArg Prod.fst hj').symm
    · have hj' : p6 = (p1.1, i) := by
        change p6 = (p1.1, i) at hj
        exact hj
      exact hA6 (congrArg Prod.fst hj').symm
    · have hj' : p6' = (p1.1, i) := by
        change p6' = (p1.1, i) at hj
        exact hj
      exact hA6' (congrArg Prod.fst hj').symm
  have hqpointM (i : Fin d) (hi1 : i ≠ p1.2) (hi2 : i ≠ p2.2)
      (hi3 : i ≠ p3.2) :
      mckayWormaldTSwitchingMateOnMap q P (p1.1, i) = q.1 (p1.1, i) := by
    exact mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range q P
      (hnotrange i hi1 hi2 hi3)
  have hqpoint (i : Fin d) (hi1 : i ≠ p1.2) (hi2 : i ≠ p2.2)
      (hi3 : i ≠ p3.2) :
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, i) = q.1 (p1.1, i) := by
    calc
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, i) =
          mckayWormaldTSwitchingMateOnMap q P (p1.1, i) := hval _
      _ = q.1 (p1.1, i) := hqpointM i hi1 hi2 hi3
  have hr1 :
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, p1.2) = p4 := by
    calc
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, p1.2) =
          (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (P 0) := by
        congr 1
      _ = P (mckayWormaldTSwitchingNewIndex 0) := hrpoint 0
      _ = p4 := by simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex]
  have hr2 :
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, p2.2) = p5 := by
    calc
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, p2.2) =
          (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (P 2) := by
        rw [hp2point]
        simp [P, mckayWormaldTSwitchingPointMap]
      _ = P (mckayWormaldTSwitchingNewIndex 2) := hrpoint 2
      _ = p5 := by simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex]
  have hr3 :
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, p3.2) = p6 := by
    calc
      (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, p3.2) =
          (mckayWormaldTSwitchingOnMap q P hPinj hold).1 (P 4) := by
        rw [hp3point]
        simp [P, mckayWormaldTSwitchingPointMap]
      _ = P (mckayWormaldTSwitchingNewIndex 4) := hrpoint 4
      _ = p6 := by simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex]
  have hq1 : (q.1 (p1.1, p1.2)).1 = p1'.1 := by
    rw [hp1point, h11]
  have hq2 : (q.1 (p1.1, p2.2)).1 = p1'.1 := by
    rw [hp2point, h22]
    exact hA'2
  have hq3 : (q.1 (p1.1, p3.2)).1 = p1'.1 := by
    rw [hp3point, h33]
    exact hA'3
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    ((mckayWormaldTSwitchingOnMap q P hPinj hold).1 (p1.1, i)).1 = p1'.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (p1.1, i)).1 = p1'.1)
  have hsR : sR = ((sQ.erase p1.2).erase p2.2).erase p3.2 := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hi1 : i = p1.2
    · subst i
      simp [hr1, hq1, Ne.symm hA'4, hport12, hport13]
    by_cases hi2 : i = p2.2
    · subst i
      simp [hr2, hq2, Ne.symm hA'5, Ne.symm hport12, hport23]
    by_cases hi3 : i = p3.2
    · subst i
      simp [hr3, hq3, Ne.symm hport13, Ne.symm hport23, Ne.symm hA'6]
    · have hq := hqpoint i hi1 hi2 hi3
      simp [hq, hi1, hi2, hi3]
  have hp1mem : p1.2 ∈ sQ := by
    simp [sQ, hq1]
  have hp2mem : p2.2 ∈ sQ := by
    simp [sQ, hq2]
  have hp3mem : p3.2 ∈ sQ := by
    simp [sQ, hq3]
  have hp2erase : p2.2 ∈ sQ.erase p1.2 := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hport12, hp2mem⟩
  have hp3erase : p3.2 ∈ (sQ.erase p1.2).erase p2.2 := by
    rw [Finset.mem_erase]
    exact ⟨Ne.symm hport23, by
      rw [Finset.mem_erase]
      exact ⟨Ne.symm hport13, hp3mem⟩⟩
  have hcardR : pairingCellMultiplicity
      (mckayWormaldTSwitchingOnMap q P hPinj hold) p1.1 p1'.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity q p1.1 p1'.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, hcardQ]
  have hfirst : (sQ.erase p1.2).card + 1 = sQ.card :=
    Finset.card_erase_add_one hp1mem
  have hsecond : ((sQ.erase p1.2).erase p2.2).card + 1 =
      (sQ.erase p1.2).card := Finset.card_erase_add_one hp2erase
  have hthird : (((sQ.erase p1.2).erase p2.2).erase p3.2).card + 1 =
      ((sQ.erase p1.2).erase p2.2).card := Finset.card_erase_add_one hp3erase
  omega

set_option maxHeartbeats 1000000 in
/-- Under the applicability conditions of a `t`-switching (a triple link at `(v(p1), v(p1'))`,
single links at `p4, p5, p6`, eight distinct cells, and no pair of `q` between the cells of a new
pair), the triple links of the switched pairing are those of `q` without `{v(p1), v(p1')}`. -/
theorem mckayWormaldTSwitching_tripleLinkFinset_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    (hAAq : pairingCellMultiplicity q p1.1 p1'.1 = 3)
    (h44q : pairingCellMultiplicity q p4.1 p4'.1 = 1)
    (h55q : pairingCellMultiplicity q p5.1 p5'.1 = 1)
    (h66q : pairingCellMultiplicity q p6.1 p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q p1.1 p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q p1'.1 p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q p1.1 p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q p1'.1 p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q p1.1 p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q p1'.1 p6'.1 = 0) :
    mckayWormaldTripleLinkFinset
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) =
      (mckayWormaldTripleLinkFinset q).erase
        (if p1.1 < p1'.1 then (p1.1, p1'.1) else (p1'.1, p1.1)) := by
  let P := mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let O : Fin 12 → Fin 8 := ![1, 0, 1, 0, 1, 0, 3, 2, 5, 4, 7, 6]
  let N : Fin 12 → Fin 8 := ![2, 3, 4, 5, 6, 7, 0, 1, 0, 1, 0, 1]
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change mckayWormaldTripleLinkFinset r =
    (mckayWormaldTripleLinkFinset q).erase
      (if p1.1 < p1'.1 then (p1.1, p1'.1) else (p1'.1, p1.1))
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hPcell_ne (i j : Fin 12) (hij : S i ≠ S j) :
      (P i).1 ≠ (P j).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPcell i).symm.trans (heq.trans (hPcell j))
  have hPoldnew_ne (i j : Fin 12) (hij : O i ≠ N j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPnewcell j))
  have hPnewnew_ne (i j : Fin 12) (hij : N i ≠ N j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPnewcell j))
  have hPoldold_ne (i j : Fin 12) (hij : O i ≠ O j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPoldcell j))
  have hPnewold_ne (i j : Fin 12) (hij : N i ≠ O j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPoldcell j))
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hold_ne_new (i j : Fin 12) (hs : S j = S i) : O j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hs ⊢
  have hnew_ne_new (i j : Fin 12) (hs : S j = S i) (hji : j ≠ i) :
      N j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, N] at hs hji ⊢
  have hold_ne_old (i j : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11)
      (hs : S j = S i) (hji : j ≠ i) : O j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S] at hi hs hji ⊢
  have hnew_ne_old (i j : Fin 12) (hs : S j = S i) : N j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S, N, O] at hs ⊢
  have hnew_update (i : Fin 12) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 + 1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_add_one_of_new_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingNewIndex i)).1 i
    · rfl
    · rfl
    · intro j hj
      exact hPoldnew_ne j i (hold_ne_new i j (hsourceIndex i j hj))
    · intro j hj hji
      exact hPnewnew_ne j i
        (hnew_ne_new i j (hsourceIndex i j hj) hji)
  have hold_update (i : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 + 1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_sub_one_of_old_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingOldIndex i)).1 i
    · rfl
    · rfl
    · intro j hj hji
      exact hPoldold_ne j i
        (hold_ne_old i j hi (hsourceIndex i j hj) hji)
    · intro j hj
      exact hPnewold_ne j i (hnew_ne_old i j (hsourceIndex i j hj))
  have hAA_r : pairingCellMultiplicity r p1.1 p1'.1 = 0 := by
    have h' : pairingCellMultiplicity r p1.1 p1'.1 + 3 =
        pairingCellMultiplicity q p1.1 p1'.1 := by
      simpa [r, mckayWormaldTSwitching] using
        (mckayWormaldTSwitching_tripleCellMultiplicity_add_three q
          p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells)
    omega
  have hA4_r : pairingCellMultiplicity r p1.1 p4.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p4.1 =
        pairingCellMultiplicity q p1.1 p4.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex] using hnew_update 0
    omega
  have hA4prime_r : pairingCellMultiplicity r p1'.1 p4'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p4'.1 =
        pairingCellMultiplicity q p1'.1 p4'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex] using hnew_update 1
    omega
  have hA5_r : pairingCellMultiplicity r p1.1 p5.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p5.1 =
        pairingCellMultiplicity q p1.1 p5.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA2] using hnew_update 2
    omega
  have hA5prime_r : pairingCellMultiplicity r p1'.1 p5'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p5'.1 =
        pairingCellMultiplicity q p1'.1 p5'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA'2] using hnew_update 3
    omega
  have hA6_r : pairingCellMultiplicity r p1.1 p6.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p6.1 =
        pairingCellMultiplicity q p1.1 p6.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA3] using hnew_update 4
    omega
  have hA6prime_r : pairingCellMultiplicity r p1'.1 p6'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p6'.1 =
        pairingCellMultiplicity q p1'.1 p6'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA'3] using hnew_update 5
    omega
  have h44_r : pairingCellMultiplicity r p4.1 p4'.1 = 0 := by
    have h' : pairingCellMultiplicity r p4.1 p4'.1 + 1 =
        pairingCellMultiplicity q p4.1 p4'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 6 (by exact Or.inl rfl)
    omega
  have h55_r : pairingCellMultiplicity r p5.1 p5'.1 = 0 := by
    have h' : pairingCellMultiplicity r p5.1 p5'.1 + 1 =
        pairingCellMultiplicity q p5.1 p5'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 8 (by exact Or.inr (Or.inr (Or.inl rfl)))
    omega
  have h66_r : pairingCellMultiplicity r p6.1 p6'.1 = 0 := by
    have h' : pairingCellMultiplicity r p6.1 p6'.1 + 1 =
        pairingCellMultiplicity q p6.1 p6'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 10
          (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    omega
  let directed : Fin n → Fin n → Prop := fun u v =>
    ∃ i : Fin 12, (P i).1 = u ∧
      ((P (mckayWormaldTSwitchingOldIndex i)).1 = v ∨
        (P (mckayWormaldTSwitchingNewIndex i)).1 = v)
  have hbad_of_old (u v : Fin n) (j : Fin 12)
      (hj : (P j).1 = u)
      (hv : (P (mckayWormaldTSwitchingOldIndex j)).1 = v) :
      directed u v := by
    exact ⟨j, hj, Or.inl hv⟩
  have hbad_of_new (u v : Fin n) (j : Fin 12)
      (hj : (P j).1 = u)
      (hv : (P (mckayWormaldTSwitchingNewIndex j)).1 = v) :
      directed u v := by
    exact ⟨j, hj, Or.inr hv⟩
  have hcellpair_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      ∀ j : Fin 12, (P j).1 = u →
        (P (mckayWormaldTSwitchingOldIndex j)).1 ≠ v ∧
          (P (mckayWormaldTSwitchingNewIndex j)).1 ≠ v := by
    intro j hj
    constructor
    · intro hv
      exact hnot (hbad_of_old u v j hj hv)
    · intro hv
      exact hnot (hbad_of_new u v j hj hv)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    simpa [r, mckayWormaldTSwitching] using
      (mckayWormaldTSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q P hPinj hold u v
        (fun i hi => (hcellpair_of_not_bad u v hnot i hi).1)
        (fun i hi => (hcellpair_of_not_bad u v hnot i hi).2))
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hcommq (u v : Fin n) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity q v u :=
    mckayWormald_pairingCellMultiplicity_comm q u v
  have hAA_r' : pairingCellMultiplicity r p1'.1 p1.1 = 0 := by
    rw [hcommr p1'.1 p1.1]
    exact hAA_r
  have hAAq' : pairingCellMultiplicity q p1'.1 p1.1 = 3 := by
    rw [hcommq p1'.1 p1.1]
    exact hAAq
  have h4A_r : pairingCellMultiplicity r p4.1 p1.1 = 1 := by
    rw [hcommr p4.1 p1.1]
    exact hA4_r
  have h4Aq : pairingCellMultiplicity q p4.1 p1.1 = 0 := by
    rw [hcommq p4.1 p1.1]
    exact hA4q
  have h4Aprime_r : pairingCellMultiplicity r p4'.1 p1'.1 = 1 := by
    rw [hcommr p4'.1 p1'.1]
    exact hA4prime_r
  have h4Aprimeq : pairingCellMultiplicity q p4'.1 p1'.1 = 0 := by
    rw [hcommq p4'.1 p1'.1]
    exact hA4primeq
  have h5A_r : pairingCellMultiplicity r p5.1 p1.1 = 1 := by
    rw [hcommr p5.1 p1.1]
    exact hA5_r
  have h5Aq : pairingCellMultiplicity q p5.1 p1.1 = 0 := by
    rw [hcommq p5.1 p1.1]
    exact hA5q
  have h5Aprime_r : pairingCellMultiplicity r p5'.1 p1'.1 = 1 := by
    rw [hcommr p5'.1 p1'.1]
    exact hA5prime_r
  have h5Aprimeq : pairingCellMultiplicity q p5'.1 p1'.1 = 0 := by
    rw [hcommq p5'.1 p1'.1]
    exact hA5primeq
  have h6A_r : pairingCellMultiplicity r p6.1 p1.1 = 1 := by
    rw [hcommr p6.1 p1.1]
    exact hA6_r
  have h6Aq : pairingCellMultiplicity q p6.1 p1.1 = 0 := by
    rw [hcommq p6.1 p1.1]
    exact hA6q
  have h6Aprime_r : pairingCellMultiplicity r p6'.1 p1'.1 = 1 := by
    rw [hcommr p6'.1 p1'.1]
    exact hA6prime_r
  have h6Aprimeq : pairingCellMultiplicity q p6'.1 p1'.1 = 0 := by
    rw [hcommq p6'.1 p1'.1]
    exact hA6primeq
  have h44_r' : pairingCellMultiplicity r p4'.1 p4.1 = 0 := by
    rw [hcommr p4'.1 p4.1]
    exact h44_r
  have h44q' : pairingCellMultiplicity q p4'.1 p4.1 = 1 := by
    rw [hcommq p4'.1 p4.1]
    exact h44q
  have h55_r' : pairingCellMultiplicity r p5'.1 p5.1 = 0 := by
    rw [hcommr p5'.1 p5.1]
    exact h55_r
  have h55q' : pairingCellMultiplicity q p5'.1 p5.1 = 1 := by
    rw [hcommq p5'.1 p5.1]
    exact h55q
  have h66_r' : pairingCellMultiplicity r p6'.1 p6.1 = 0 := by
    rw [hcommr p6'.1 p6.1]
    exact h66_r
  have h66q' : pairingCellMultiplicity q p6'.1 p6.1 = 1 := by
    rw [hcommq p6'.1 p6.1]
    exact h66q
  have hbad_values_le_two (u v : Fin n) (h : directed u v)
      (hnotAA : (u, v) ≠ (p1.1, p1'.1))
      (hnotAA' : (u, v) ≠ (p1'.1, p1.1)) :
      pairingCellMultiplicity r u v ≤ 2 ∧
        pairingCellMultiplicity q u v ≤ 2 := by
    rcases h with ⟨i, hu, hv⟩
    fin_cases i
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        exfalso
        apply hnotAA
        apply Prod.ext
        · exact hu.symm
        · exact hv.symm
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex] at hu hv
        rw [← hu, ← hv]
        simp [hA4_r, hA4q]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        exfalso
        apply hnotAA'
        apply Prod.ext
        · exact hu.symm
        · exact hv.symm
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex] at hu hv
        rw [← hu, ← hv]
        simp [hA4prime_r, hA4primeq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex, hA2, hA'2] at hu hv
        exfalso
        apply hnotAA
        apply Prod.ext
        · exact hu.symm
        · exact hv.symm
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA2] at hu hv
        rw [← hu, ← hv]
        simp [hA5_r, hA5q]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex, hA2, hA'2] at hu hv
        exfalso
        apply hnotAA'
        apply Prod.ext
        · exact hu.symm
        · exact hv.symm
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA'2] at hu hv
        rw [← hu, ← hv]
        simp [hA5prime_r, hA5primeq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex, hA3, hA'3] at hu hv
        exfalso
        apply hnotAA
        apply Prod.ext
        · exact hu.symm
        · exact hv.symm
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA3] at hu hv
        rw [← hu, ← hv]
        simp [hA6_r, hA6q]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex, hA3, hA'3] at hu hv
        exfalso
        apply hnotAA'
        apply Prod.ext
        · exact hu.symm
        · exact hv.symm
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA'3] at hu hv
        rw [← hu, ← hv]
        simp [hA6prime_r, hA6primeq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        rw [← hu, ← hv]
        simp [h44_r, h44q]
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex] at hu hv
        rw [← hu, ← hv]
        simp [h4A_r, h4Aq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        rw [← hu, ← hv]
        simp [h44_r', h44q']
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex] at hu hv
        rw [← hu, ← hv]
        simp [h4Aprime_r, h4Aprimeq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        rw [← hu, ← hv]
        simp [h55_r, h55q]
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA2] at hu hv
        rw [← hu, ← hv]
        simp [h5A_r, h5Aq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        rw [← hu, ← hv]
        simp [h55_r', h55q']
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA'2] at hu hv
        rw [← hu, ← hv]
        simp [h5Aprime_r, h5Aprimeq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        rw [← hu, ← hv]
        simp [h66_r, h66q]
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex, hA3] at hu hv
        rw [← hu, ← hv]
        simp [h6A_r, h6Aq]
    · rcases hv with hv | hv
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingOldIndex] at hu hv
        rw [← hu, ← hv]
        simp [h66_r', h66q']
      · simp [P, mckayWormaldTSwitchingPointMap,
          mckayWormaldTSwitchingNewIndex] at hu hv
        rw [← hu, ← hv]
        simp [h6Aprime_r, h6Aprimeq, hA'3]
  have hAA_ne : p1.1 ≠ p1'.1 := by
    intro heq
    have hCeq : C 0 = C 1 := by
      simpa [C, mckayWormaldTSwitchingCellMap] using heq
    have h01 : (0 : Fin 8) = 1 := hCinj hCeq
    exact (by decide : (0 : Fin 8) ≠ 1) h01
  by_cases hlt : p1.1 < p1'.1
  · rw [ite_eq_left hlt]
    ext uv
    rcases uv with ⟨u, v⟩
    simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    by_cases huv : u < v
    · by_cases hpair : (u, v) = (p1.1, p1'.1)
      · have hu : u = p1.1 := congrArg Prod.fst hpair
        have hv : v = p1'.1 := congrArg Prod.snd hpair
        subst u
        subst v
        simp [hlt, hAA_r, hAAq]
      · have hrev : (u, v) ≠ (p1'.1, p1.1) := by
          intro hrev
          have hu : u = p1'.1 := congrArg Prod.fst hrev
          have hv : v = p1.1 := congrArg Prod.snd hrev
          rw [hu, hv] at huv
          omega
        by_cases hbad : directed u v
        · rcases hbad_values_le_two u v hbad hpair hrev with ⟨hr, hq⟩
          have hr3 : pairingCellMultiplicity r u v ≠ 3 := by omega
          have hq3 : pairingCellMultiplicity q u v ≠ 3 := by omega
          simp [huv, hr3, hq3, hpair]
        · have heq := hmult_of_not_bad u v hbad
          simp [huv, heq, hpair]
    · simp [huv]
  · have hlt' : p1'.1 < p1.1 := by
      exact lt_of_le_of_ne (le_of_not_gt hlt) hAA_ne.symm
    rw [ite_eq_right hlt]
    ext uv
    rcases uv with ⟨u, v⟩
    simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter, Finset.mem_univ,
      true_and, Finset.mem_erase]
    by_cases huv : u < v
    · by_cases hpair : (u, v) = (p1'.1, p1.1)
      · have hu : u = p1'.1 := congrArg Prod.fst hpair
        have hv : v = p1.1 := congrArg Prod.snd hpair
        subst u
        subst v
        simp [hlt', hAA_r', hAAq']
      · have hforward : (u, v) ≠ (p1.1, p1'.1) := by
          intro hforward
          have hu : u = p1.1 := congrArg Prod.fst hforward
          have hv : v = p1'.1 := congrArg Prod.snd hforward
          rw [hu, hv] at huv
          omega
        by_cases hbad : directed u v
        · rcases hbad_values_le_two u v hbad hforward hpair with ⟨hr, hq⟩
          have hr3 : pairingCellMultiplicity r u v ≠ 3 := by omega
          have hq3 : pairingCellMultiplicity q u v ≠ 3 := by omega
          simp [huv, hr3, hq3, hpair]
        · have heq := hmult_of_not_bad u v hbad
          simp [huv, heq, hpair]
    · simp [huv]

/-- A `t`-switching lowers the triple-link count by one. -/
theorem mckayWormaldTSwitching_tripleLinkCount_add_one
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    (hAAq : pairingCellMultiplicity q p1.1 p1'.1 = 3)
    (h44q : pairingCellMultiplicity q p4.1 p4'.1 = 1)
    (h55q : pairingCellMultiplicity q p5.1 p5'.1 = 1)
    (h66q : pairingCellMultiplicity q p6.1 p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q p1.1 p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q p1'.1 p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q p1.1 p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q p1'.1 p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q p1.1 p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q p1'.1 p6'.1 = 0) :
    mckayWormaldTripleLinkCount
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) + 1 =
      mckayWormaldTripleLinkCount q := by
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change mckayWormaldTripleLinkCount r + 1 = mckayWormaldTripleLinkCount q
  have hfinset : mckayWormaldTripleLinkFinset r =
      (mckayWormaldTripleLinkFinset q).erase
        (if p1.1 < p1'.1 then (p1.1, p1'.1) else (p1'.1, p1.1)) := by
    simpa [r] using
      (mckayWormaldTSwitching_tripleLinkFinset_eq q
        p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
        hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq)
  have hAA_ne : p1.1 ≠ p1'.1 := by
    intro heq
    have h01 : (0 : Fin 8) = 1 := by
      apply hcells
      simpa [mckayWormaldTSwitchingCellMap] using heq
    exact (by decide : (0 : Fin 8) ≠ 1) h01
  have hmem :
      (if p1.1 < p1'.1 then (p1.1, p1'.1) else (p1'.1, p1.1)) ∈
        mckayWormaldTripleLinkFinset q := by
    by_cases hlt : p1.1 < p1'.1
    · simp [hlt, mckayWormaldTripleLinkFinset, hAAq]
    · have hlt' : p1'.1 < p1.1 := by
        exact lt_of_le_of_ne (le_of_not_gt hlt) hAA_ne.symm
      have hAAq' : pairingCellMultiplicity q p1'.1 p1.1 = 3 := by
        rw [mckayWormald_pairingCellMultiplicity_comm q p1'.1 p1.1]
        exact hAAq
      simp [hlt, hlt', mckayWormaldTripleLinkFinset, hAAq']
  simp only [mckayWormaldTripleLinkCount]
  rw [hfinset]
  exact Finset.card_erase_add_one hmem

set_option maxHeartbeats 1000000 in
/-- A `t`-switching does not change the set of double links. -/
theorem mckayWormaldTSwitching_doubleLinkFinset_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    (hAAq : pairingCellMultiplicity q p1.1 p1'.1 = 3)
    (h44q : pairingCellMultiplicity q p4.1 p4'.1 = 1)
    (h55q : pairingCellMultiplicity q p5.1 p5'.1 = 1)
    (h66q : pairingCellMultiplicity q p6.1 p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q p1.1 p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q p1'.1 p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q p1.1 p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q p1'.1 p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q p1.1 p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q p1'.1 p6'.1 = 0) :
    mckayWormaldDoubleLinkFinset
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) =
      mckayWormaldDoubleLinkFinset q := by
  let P := mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let O : Fin 12 → Fin 8 := ![1, 0, 1, 0, 1, 0, 3, 2, 5, 4, 7, 6]
  let N : Fin 12 → Fin 8 := ![2, 3, 4, 5, 6, 7, 0, 1, 0, 1, 0, 1]
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change mckayWormaldDoubleLinkFinset r = mckayWormaldDoubleLinkFinset q
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hPcell_ne (i j : Fin 12) (hij : S i ≠ S j) :
      (P i).1 ≠ (P j).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPcell i).symm.trans (heq.trans (hPcell j))
  have hPoldnew_ne (i j : Fin 12) (hij : O i ≠ N j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPnewcell j))
  have hPnewnew_ne (i j : Fin 12) (hij : N i ≠ N j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPnewcell j))
  have hPoldold_ne (i j : Fin 12) (hij : O i ≠ O j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPoldcell j))
  have hPnewold_ne (i j : Fin 12) (hij : N i ≠ O j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPoldcell j))
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hold_ne_new (i j : Fin 12) (hs : S j = S i) : O j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hs ⊢
  have hnew_ne_new (i j : Fin 12) (hs : S j = S i) (hji : j ≠ i) :
      N j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, N] at hs hji ⊢
  have hold_ne_old (i j : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11)
      (hs : S j = S i) (hji : j ≠ i) : O j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S] at hi hs hji ⊢
  have hnew_ne_old (i j : Fin 12) (hs : S j = S i) : N j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S, N, O] at hs ⊢
  have hnew_update (i : Fin 12) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 + 1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_add_one_of_new_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingNewIndex i)).1 i
    · rfl
    · rfl
    · intro j hj
      exact hPoldnew_ne j i (hold_ne_new i j (hsourceIndex i j hj))
    · intro j hj hji
      exact hPnewnew_ne j i
        (hnew_ne_new i j (hsourceIndex i j hj) hji)
  have hold_update (i : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 + 1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_sub_one_of_old_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingOldIndex i)).1 i
    · rfl
    · rfl
    · intro j hj hji
      exact hPoldold_ne j i
        (hold_ne_old i j hi (hsourceIndex i j hj) hji)
    · intro j hj
      exact hPnewold_ne j i (hnew_ne_old i j (hsourceIndex i j hj))
  have hAA_r : pairingCellMultiplicity r p1.1 p1'.1 = 0 := by
    have h' : pairingCellMultiplicity r p1.1 p1'.1 + 3 =
        pairingCellMultiplicity q p1.1 p1'.1 := by
      simpa [r, mckayWormaldTSwitching] using
        (mckayWormaldTSwitching_tripleCellMultiplicity_add_three q
          p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells)
    omega
  have hA4_r : pairingCellMultiplicity r p1.1 p4.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p4.1 =
        pairingCellMultiplicity q p1.1 p4.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex] using hnew_update 0
    omega
  have hA4prime_r : pairingCellMultiplicity r p1'.1 p4'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p4'.1 =
        pairingCellMultiplicity q p1'.1 p4'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex] using hnew_update 1
    omega
  have hA5_r : pairingCellMultiplicity r p1.1 p5.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p5.1 =
        pairingCellMultiplicity q p1.1 p5.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA2] using hnew_update 2
    omega
  have hA5prime_r : pairingCellMultiplicity r p1'.1 p5'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p5'.1 =
        pairingCellMultiplicity q p1'.1 p5'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA'2] using hnew_update 3
    omega
  have hA6_r : pairingCellMultiplicity r p1.1 p6.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p6.1 =
        pairingCellMultiplicity q p1.1 p6.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA3] using hnew_update 4
    omega
  have hA6prime_r : pairingCellMultiplicity r p1'.1 p6'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p6'.1 =
        pairingCellMultiplicity q p1'.1 p6'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA'3] using hnew_update 5
    omega
  have h44_r : pairingCellMultiplicity r p4.1 p4'.1 = 0 := by
    have h' : pairingCellMultiplicity r p4.1 p4'.1 + 1 =
        pairingCellMultiplicity q p4.1 p4'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 6 (by exact Or.inl rfl)
    omega
  have h55_r : pairingCellMultiplicity r p5.1 p5'.1 = 0 := by
    have h' : pairingCellMultiplicity r p5.1 p5'.1 + 1 =
        pairingCellMultiplicity q p5.1 p5'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 8 (by exact Or.inr (Or.inr (Or.inl rfl)))
    omega
  have h66_r : pairingCellMultiplicity r p6.1 p6'.1 = 0 := by
    have h' : pairingCellMultiplicity r p6.1 p6'.1 + 1 =
        pairingCellMultiplicity q p6.1 p6'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 10
          (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    omega
  let directed : Fin n → Fin n → Prop := fun u v =>
    ∃ i : Fin 12, (P i).1 = u ∧
      ((P (mckayWormaldTSwitchingOldIndex i)).1 = v ∨
        (P (mckayWormaldTSwitchingNewIndex i)).1 = v)
  have hbad_of_old (u v : Fin n) (j : Fin 12)
      (hj : (P j).1 = u)
      (hv : (P (mckayWormaldTSwitchingOldIndex j)).1 = v) :
      directed u v := by
    exact ⟨j, hj, Or.inl hv⟩
  have hbad_of_new (u v : Fin n) (j : Fin 12)
      (hj : (P j).1 = u)
      (hv : (P (mckayWormaldTSwitchingNewIndex j)).1 = v) :
      directed u v := by
    exact ⟨j, hj, Or.inr hv⟩
  have hcellpair_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      ∀ j : Fin 12, (P j).1 = u →
        (P (mckayWormaldTSwitchingOldIndex j)).1 ≠ v ∧
          (P (mckayWormaldTSwitchingNewIndex j)).1 ≠ v := by
    intro j hj
    constructor
    · intro hv
      exact hnot (hbad_of_old u v j hj hv)
    · intro hv
      exact hnot (hbad_of_new u v j hj hv)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    simpa [r, mckayWormaldTSwitching] using
      (mckayWormaldTSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q P hPinj hold u v
        (fun i hi => (hcellpair_of_not_bad u v hnot i hi).1)
        (fun i hi => (hcellpair_of_not_bad u v hnot i hi).2))
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hcommq (u v : Fin n) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity q v u :=
    mckayWormald_pairingCellMultiplicity_comm q u v
  have hAA_r' : pairingCellMultiplicity r p1'.1 p1.1 = 0 := by
    rw [hcommr p1'.1 p1.1]
    exact hAA_r
  have hAAq' : pairingCellMultiplicity q p1'.1 p1.1 = 3 := by
    rw [hcommq p1'.1 p1.1]
    exact hAAq
  have h4A_r : pairingCellMultiplicity r p4.1 p1.1 = 1 := by
    rw [hcommr p4.1 p1.1]
    exact hA4_r
  have h4Aq : pairingCellMultiplicity q p4.1 p1.1 = 0 := by
    rw [hcommq p4.1 p1.1]
    exact hA4q
  have h4Aprime_r : pairingCellMultiplicity r p4'.1 p1'.1 = 1 := by
    rw [hcommr p4'.1 p1'.1]
    exact hA4prime_r
  have h4Aprimeq : pairingCellMultiplicity q p4'.1 p1'.1 = 0 := by
    rw [hcommq p4'.1 p1'.1]
    exact hA4primeq
  have h5A_r : pairingCellMultiplicity r p5.1 p1.1 = 1 := by
    rw [hcommr p5.1 p1.1]
    exact hA5_r
  have h5Aq : pairingCellMultiplicity q p5.1 p1.1 = 0 := by
    rw [hcommq p5.1 p1.1]
    exact hA5q
  have h5Aprime_r : pairingCellMultiplicity r p5'.1 p1'.1 = 1 := by
    rw [hcommr p5'.1 p1'.1]
    exact hA5prime_r
  have h5Aprimeq : pairingCellMultiplicity q p5'.1 p1'.1 = 0 := by
    rw [hcommq p5'.1 p1'.1]
    exact hA5primeq
  have h6A_r : pairingCellMultiplicity r p6.1 p1.1 = 1 := by
    rw [hcommr p6.1 p1.1]
    exact hA6_r
  have h6Aq : pairingCellMultiplicity q p6.1 p1.1 = 0 := by
    rw [hcommq p6.1 p1.1]
    exact hA6q
  have h6Aprime_r : pairingCellMultiplicity r p6'.1 p1'.1 = 1 := by
    rw [hcommr p6'.1 p1'.1]
    exact hA6prime_r
  have h6Aprimeq : pairingCellMultiplicity q p6'.1 p1'.1 = 0 := by
    rw [hcommq p6'.1 p1'.1]
    exact hA6primeq
  have h44_r' : pairingCellMultiplicity r p4'.1 p4.1 = 0 := by
    rw [hcommr p4'.1 p4.1]
    exact h44_r
  have h44q' : pairingCellMultiplicity q p4'.1 p4.1 = 1 := by
    rw [hcommq p4'.1 p4.1]
    exact h44q
  have h55_r' : pairingCellMultiplicity r p5'.1 p5.1 = 0 := by
    rw [hcommr p5'.1 p5.1]
    exact h55_r
  have h55q' : pairingCellMultiplicity q p5'.1 p5.1 = 1 := by
    rw [hcommq p5'.1 p5.1]
    exact h55q
  have h66_r' : pairingCellMultiplicity r p6'.1 p6.1 = 0 := by
    rw [hcommr p6'.1 p6.1]
    exact h66_r
  have h66q' : pairingCellMultiplicity q p6'.1 p6.1 = 1 := by
    rw [hcommq p6'.1 p6.1]
    exact h66q
  have hbad_values_ne_two (u v : Fin n) (h : directed u v) :
      pairingCellMultiplicity r u v ≠ 2 ∧
        pairingCellMultiplicity q u v ≠ 2 := by
    rcases h with ⟨i, hu, hv⟩
    fin_cases i <;>
      rcases hv with hv | hv <;>
      simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex, mckayWormaldTSwitchingNewIndex,
        hA2, hA3, hA'2, hA'3] at hu hv <;>
      subst u <;> subst v <;>
      simp [hAA_r, hAAq, hA4_r, hA4q, hA4prime_r, hA4primeq,
        hA5_r, hA5q, hA5prime_r, hA5primeq, hA6_r, hA6q,
        hA6prime_r, hA6primeq, h44_r, h44q, h55_r, h55q,
        h66_r, h66q, hAA_r', hAAq', h4A_r, h4Aq, h4Aprime_r,
        h4Aprimeq, h5A_r, h5Aq, h5Aprime_r, h5Aprimeq, h6A_r,
        h6Aq, h6Aprime_r, h6Aprimeq, h44_r', h44q', h55_r',
        h55q', h66_r', h66q']
  ext uv
  rcases uv with ⟨u, v⟩
  simp only [mckayWormaldDoubleLinkFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hbad : directed u v
  · rcases hbad_values_ne_two u v hbad with ⟨hr, hq⟩
    simp [hr, hq]
  · have heq := hmult_of_not_bad u v hbad
    rw [heq]

/-- A `t`-switching does not change the set of loops. -/
theorem mckayWormaldTSwitching_loopPairFinset_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    mckayWormaldLoopPairFinset
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) =
      mckayWormaldLoopPairFinset q := by
  let P := mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let O : Fin 12 → Fin 8 := ![1, 0, 1, 0, 1, 0, 3, 2, 5, 4, 7, 6]
  let N : Fin 12 → Fin 8 := ![2, 3, 4, 5, 6, 7, 0, 1, 0, 1, 0, 1]
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change mckayWormaldLoopPairFinset r = mckayWormaldLoopPairFinset q
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hsource_old_ne (i : Fin 12) : S i ≠ O i := by
    fin_cases i <;> simp [S, O]
  have hsource_new_ne (i : Fin 12) : S i ≠ N i := by
    fin_cases i <;> simp [S, N]
  have hselected_old_ne (i : Fin 12) :
      (P i).1 ≠ (P (mckayWormaldTSwitchingOldIndex i)).1 := by
    intro heq
    apply hsource_old_ne i
    apply hCinj
    exact (hPcell i).symm.trans (heq.trans (hPoldcell i))
  have hselected_new_ne (i : Fin 12) :
      (P i).1 ≠ (P (mckayWormaldTSwitchingNewIndex i)).1 := by
    intro heq
    apply hsource_new_ne i
    apply hCinj
    exact (hPcell i).symm.trans (heq.trans (hPnewcell i))
  have hval (x : Fin n × Fin d) : r.1 x =
      mckayWormaldTSwitchingMateOnMap q P x := by
    simpa [r, mckayWormaldTSwitching, P] using
      (mckayWormaldTSwitchingOnMap_apply q P hPinj hold x)
  have hRvalue (i : Fin 12) : r.1 (P i) =
      P (mckayWormaldTSwitchingNewIndex i) := by
    calc
      r.1 (P i) = mckayWormaldTSwitchingMateOnMap q P (P i) := hval _
      _ = P (mckayWormaldTSwitchingNewIndex i) :=
        mckayWormaldTSwitchingMateOnMap_apply q P hPinj i
  ext x
  simp only [mckayWormaldLoopPairFinset, Finset.mem_filter, Finset.mem_univ,
    true_and]
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    have hRnotloop : (r.1 (P i)).1 ≠ (P i).1 := by
      rw [hRvalue]
      exact (hselected_new_ne i).symm
    have hQnotloop : (q.1 (P i)).1 ≠ (P i).1 := by
      rw [hold i]
      exact (hselected_old_ne i).symm
    simp [hRnotloop, hQnotloop]
  · have hvalue : r.1 x = q.1 x := by
      calc
        r.1 x = mckayWormaldTSwitchingMateOnMap q P x := hval _
        _ = q.1 x :=
          mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range q P hx
    rw [hvalue]

/-- A `t`-switching keeps the loop and double-link counts and lowers the triple-link count by one.
-/
theorem mckayWormaldTSwitching_linkCounts_eq
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    (hAAq : pairingCellMultiplicity q p1.1 p1'.1 = 3)
    (h44q : pairingCellMultiplicity q p4.1 p4'.1 = 1)
    (h55q : pairingCellMultiplicity q p5.1 p5'.1 = 1)
    (h66q : pairingCellMultiplicity q p6.1 p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q p1.1 p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q p1'.1 p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q p1.1 p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q p1'.1 p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q p1.1 p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q p1'.1 p6'.1 = 0) :
    mckayWormaldLoopPairCount
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) =
      mckayWormaldLoopPairCount q ∧
    mckayWormaldDoubleLinkCount
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) =
      mckayWormaldDoubleLinkCount q ∧
    mckayWormaldTripleLinkCount
        (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66) + 1 =
      mckayWormaldTripleLinkCount q := by
  constructor
  · unfold mckayWormaldLoopPairCount
    rw [mckayWormaldTSwitching_loopPairFinset_eq q
      p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells]
  constructor
  · unfold mckayWormaldDoubleLinkCount
    rw [mckayWormaldTSwitching_doubleLinkFinset_eq q
      p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
      hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq]
  · exact mckayWormaldTSwitching_tripleLinkCount_add_one q
      p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
      hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq

set_option maxHeartbeats 1000000 in
/-- A `t`-switching of a truncated pairing (at most one loop at each cell and at most three links
between two cells) is truncated. -/
theorem mckayWormaldTSwitching_truncated
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    (hAAq : pairingCellMultiplicity q p1.1 p1'.1 = 3)
    (h44q : pairingCellMultiplicity q p4.1 p4'.1 = 1)
    (h55q : pairingCellMultiplicity q p5.1 p5'.1 = 1)
    (h66q : pairingCellMultiplicity q p6.1 p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q p1.1 p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q p1'.1 p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q p1.1 p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q p1'.1 p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q p1.1 p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q p1'.1 p6'.1 = 0) :
    mckayWormaldTruncated
      (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        hpoints h11 h22 h33 h44 h55 h66) := by
  let P := mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let O : Fin 12 → Fin 8 := ![1, 0, 1, 0, 1, 0, 3, 2, 5, 4, 7, 6]
  let N : Fin 12 → Fin 8 := ![2, 3, 4, 5, 6, 7, 0, 1, 0, 1, 0, 1]
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change mckayWormaldTruncated r
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hPoldnew_ne (i j : Fin 12) (hij : O i ≠ N j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPnewcell j))
  have hPnewnew_ne (i j : Fin 12) (hij : N i ≠ N j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPnewcell j))
  have hPoldold_ne (i j : Fin 12) (hij : O i ≠ O j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPoldcell j))
  have hPnewold_ne (i j : Fin 12) (hij : N i ≠ O j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPoldcell j))
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hsource_old_ne (i : Fin 12) : S i ≠ O i := by
    fin_cases i <;> simp [S, O]
  have hsource_new_ne (i : Fin 12) : S i ≠ N i := by
    fin_cases i <;> simp [S, N]
  have hold_ne_new (i j : Fin 12) (hs : S j = S i) : O j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hs ⊢
  have hnew_ne_new (i j : Fin 12) (hs : S j = S i) (hji : j ≠ i) :
      N j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, N] at hs hji ⊢
  have hold_ne_old (i j : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11)
      (hs : S j = S i) (hji : j ≠ i) : O j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S] at hi hs hji ⊢
  have hnew_ne_old (i j : Fin 12) (hs : S j = S i) : N j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S, N, O] at hs ⊢
  have hnew_update (i : Fin 12) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 + 1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_add_one_of_new_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingNewIndex i)).1 i
    · rfl
    · rfl
    · intro j hj
      exact hPoldnew_ne j i (hold_ne_new i j (hsourceIndex i j hj))
    · intro j hj hji
      exact hPnewnew_ne j i
        (hnew_ne_new i j (hsourceIndex i j hj) hji)
  have hold_update (i : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 + 1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_sub_one_of_old_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingOldIndex i)).1 i
    · rfl
    · rfl
    · intro j hj hji
      exact hPoldold_ne j i
        (hold_ne_old i j hi (hsourceIndex i j hj) hji)
    · intro j hj
      exact hPnewold_ne j i (hnew_ne_old i j (hsourceIndex i j hj))
  have hAA_r : pairingCellMultiplicity r p1.1 p1'.1 = 0 := by
    have h' : pairingCellMultiplicity r p1.1 p1'.1 + 3 =
        pairingCellMultiplicity q p1.1 p1'.1 := by
      simpa [r, mckayWormaldTSwitching] using
        (mckayWormaldTSwitching_tripleCellMultiplicity_add_three q
          p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells)
    omega
  have hA4_r : pairingCellMultiplicity r p1.1 p4.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p4.1 =
        pairingCellMultiplicity q p1.1 p4.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex] using hnew_update 0
    omega
  have hA4prime_r : pairingCellMultiplicity r p1'.1 p4'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p4'.1 =
        pairingCellMultiplicity q p1'.1 p4'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex] using hnew_update 1
    omega
  have hA5_r : pairingCellMultiplicity r p1.1 p5.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p5.1 =
        pairingCellMultiplicity q p1.1 p5.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA2] using hnew_update 2
    omega
  have hA5prime_r : pairingCellMultiplicity r p1'.1 p5'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p5'.1 =
        pairingCellMultiplicity q p1'.1 p5'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA'2] using hnew_update 3
    omega
  have hA6_r : pairingCellMultiplicity r p1.1 p6.1 = 1 := by
    have h' : pairingCellMultiplicity r p1.1 p6.1 =
        pairingCellMultiplicity q p1.1 p6.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA3] using hnew_update 4
    omega
  have hA6prime_r : pairingCellMultiplicity r p1'.1 p6'.1 = 1 := by
    have h' : pairingCellMultiplicity r p1'.1 p6'.1 =
        pairingCellMultiplicity q p1'.1 p6'.1 + 1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex, hA'3] using hnew_update 5
    omega
  have h44_r : pairingCellMultiplicity r p4.1 p4'.1 = 0 := by
    have h' : pairingCellMultiplicity r p4.1 p4'.1 + 1 =
        pairingCellMultiplicity q p4.1 p4'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 6 (by exact Or.inl rfl)
    omega
  have h55_r : pairingCellMultiplicity r p5.1 p5'.1 = 0 := by
    have h' : pairingCellMultiplicity r p5.1 p5'.1 + 1 =
        pairingCellMultiplicity q p5.1 p5'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 8 (by exact Or.inr (Or.inr (Or.inl rfl)))
    omega
  have h66_r : pairingCellMultiplicity r p6.1 p6'.1 = 0 := by
    have h' : pairingCellMultiplicity r p6.1 p6'.1 + 1 =
        pairingCellMultiplicity q p6.1 p6'.1 := by
      simpa [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex] using
        hold_update 10
          (by exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl)))))
    omega
  let directed : Fin n → Fin n → Prop := fun u v =>
    ∃ i : Fin 12, (P i).1 = u ∧
      ((P (mckayWormaldTSwitchingOldIndex i)).1 = v ∨
        (P (mckayWormaldTSwitchingNewIndex i)).1 = v)
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ directed u v) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity q u v := by
    simpa [r, mckayWormaldTSwitching] using
      (mckayWormaldTSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        q P hPinj hold u v
        (fun i hi => by
          intro hv
          exact hnot ⟨i, hi, Or.inl hv⟩)
        (fun i hi => by
          intro hv
          exact hnot ⟨i, hi, Or.inr hv⟩))
  have hcommr (u v : Fin n) :
      pairingCellMultiplicity r u v = pairingCellMultiplicity r v u :=
    mckayWormald_pairingCellMultiplicity_comm r u v
  have hcommq (u v : Fin n) :
      pairingCellMultiplicity q u v = pairingCellMultiplicity q v u :=
    mckayWormald_pairingCellMultiplicity_comm q u v
  have hAA_r' : pairingCellMultiplicity r p1'.1 p1.1 = 0 := by
    rw [hcommr p1'.1 p1.1]
    exact hAA_r
  have hAAq' : pairingCellMultiplicity q p1'.1 p1.1 = 3 := by
    rw [hcommq p1'.1 p1.1]
    exact hAAq
  have h4A_r : pairingCellMultiplicity r p4.1 p1.1 = 1 := by
    rw [hcommr p4.1 p1.1]
    exact hA4_r
  have h4Aq : pairingCellMultiplicity q p4.1 p1.1 = 0 := by
    rw [hcommq p4.1 p1.1]
    exact hA4q
  have h4Aprime_r : pairingCellMultiplicity r p4'.1 p1'.1 = 1 := by
    rw [hcommr p4'.1 p1'.1]
    exact hA4prime_r
  have h4Aprimeq : pairingCellMultiplicity q p4'.1 p1'.1 = 0 := by
    rw [hcommq p4'.1 p1'.1]
    exact hA4primeq
  have h5A_r : pairingCellMultiplicity r p5.1 p1.1 = 1 := by
    rw [hcommr p5.1 p1.1]
    exact hA5_r
  have h5Aq : pairingCellMultiplicity q p5.1 p1.1 = 0 := by
    rw [hcommq p5.1 p1.1]
    exact hA5q
  have h5Aprime_r : pairingCellMultiplicity r p5'.1 p1'.1 = 1 := by
    rw [hcommr p5'.1 p1'.1]
    exact hA5prime_r
  have h5Aprimeq : pairingCellMultiplicity q p5'.1 p1'.1 = 0 := by
    rw [hcommq p5'.1 p1'.1]
    exact hA5primeq
  have h6A_r : pairingCellMultiplicity r p6.1 p1.1 = 1 := by
    rw [hcommr p6.1 p1.1]
    exact hA6_r
  have h6Aq : pairingCellMultiplicity q p6.1 p1.1 = 0 := by
    rw [hcommq p6.1 p1.1]
    exact hA6q
  have h6Aprime_r : pairingCellMultiplicity r p6'.1 p1'.1 = 1 := by
    rw [hcommr p6'.1 p1'.1]
    exact hA6prime_r
  have h6Aprimeq : pairingCellMultiplicity q p6'.1 p1'.1 = 0 := by
    rw [hcommq p6'.1 p1'.1]
    exact hA6primeq
  have h44_r' : pairingCellMultiplicity r p4'.1 p4.1 = 0 := by
    rw [hcommr p4'.1 p4.1]
    exact h44_r
  have h44q' : pairingCellMultiplicity q p4'.1 p4.1 = 1 := by
    rw [hcommq p4'.1 p4.1]
    exact h44q
  have h55_r' : pairingCellMultiplicity r p5'.1 p5.1 = 0 := by
    rw [hcommr p5'.1 p5.1]
    exact h55_r
  have h55q' : pairingCellMultiplicity q p5'.1 p5.1 = 1 := by
    rw [hcommq p5'.1 p5.1]
    exact h55q
  have h66_r' : pairingCellMultiplicity r p6'.1 p6.1 = 0 := by
    rw [hcommr p6'.1 p6.1]
    exact h66_r
  have h66q' : pairingCellMultiplicity q p6'.1 p6.1 = 1 := by
    rw [hcommq p6'.1 p6.1]
    exact h66q
  have hbad_not_diag (u : Fin n) (h : directed u u) : False := by
    rcases h with ⟨i, hu, hv⟩
    rcases hv with hv | hv
    · apply hsource_old_ne i
      apply hCinj
      exact (hPcell i).symm.trans ((hu.trans hv.symm).trans (hPoldcell i))
    · apply hsource_new_ne i
      apply hCinj
      exact (hPcell i).symm.trans ((hu.trans hv.symm).trans (hPnewcell i))
  have hbad_values_le_three (u v : Fin n) (h : directed u v) :
      pairingCellMultiplicity r u v ≤ 3 ∧
        pairingCellMultiplicity q u v ≤ 3 := by
    rcases h with ⟨i, hu, hv⟩
    fin_cases i <;>
      rcases hv with hv | hv <;>
      simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex, mckayWormaldTSwitchingNewIndex,
        hA2, hA3, hA'2, hA'3] at hu hv <;>
      subst u <;> subst v <;>
      constructor <;>
      omega
  unfold mckayWormaldTruncated at hq ⊢
  constructor
  · intro u
    by_cases hbad : directed u u
    · exact False.elim (hbad_not_diag u hbad)
    · rw [hmult_of_not_bad u u hbad]
      exact hq.1 u
  · intro u v huv
    by_cases hbad : directed u v
    · exact (hbad_values_le_three u v hbad).1
    · rw [hmult_of_not_bad u v hbad]
      exact hq.2 u v huv

/-- A `t`-switching maps a truncated pairing of class `(ℓ, δ, t)` to one of class `(ℓ, δ, t - 1)`.
-/
theorem mckayWormaldTSwitching_classIndex_eq_triplePred
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (hq : mckayWormaldTruncated q)
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6')
    (hAAq : pairingCellMultiplicity q p1.1 p1'.1 = 3)
    (h44q : pairingCellMultiplicity q p4.1 p4'.1 = 1)
    (h55q : pairingCellMultiplicity q p5.1 p5'.1 = 1)
    (h66q : pairingCellMultiplicity q p6.1 p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q p1.1 p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q p1'.1 p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q p1.1 p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q p1'.1 p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q p1.1 p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q p1'.1 p6'.1 = 0) :
    mckayWormaldClassIndexOf
        (⟨mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
            hpoints h11 h22 h33 h44 h55 h66,
          mckayWormaldTSwitching_truncated q hq p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
            hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
            hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq⟩ :
          mckayWormaldTruncatedCarrier n d) =
      mckayWormaldClassIndexTriplePred
        (mckayWormaldClassIndexOf
          (⟨q, hq⟩ : mckayWormaldTruncatedCarrier n d)) := by
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  let hr := mckayWormaldTSwitching_truncated q hq p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
    hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq
  have hcounts := mckayWormaldTSwitching_linkCounts_eq
    q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' hpoints h11 h22 h33 h44 h55 h66
      hA2 hA3 hA'2 hA'3 hcells
      hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq
  change mckayWormaldClassIndexOf
      (⟨r, hr⟩ : mckayWormaldTruncatedCarrier n d) =
    mckayWormaldClassIndexTriplePred
      (mckayWormaldClassIndexOf
        (⟨q, hq⟩ : mckayWormaldTruncatedCarrier n d))
  apply Prod.ext
  · apply Fin.ext
    simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexTriplePred, r, hr]
      using hcounts.1
  · apply Prod.ext
    · apply Fin.ext
      simpa [mckayWormaldClassIndexOf, mckayWormaldClassIndexTriplePred, r, hr]
        using hcounts.2.1
    · apply Fin.ext
      change mckayWormaldTripleLinkCount r =
        mckayWormaldTripleLinkCount q - 1
      have htriple :
          mckayWormaldTripleLinkCount r + 1 =
            mckayWormaldTripleLinkCount q := by
        simpa [r] using hcounts.2.2
      omega

/-- The relabelling of the twelve positions that turns the endpoint list `(p1, p1', p2, p2', p3,
p3', p4, p4', p5, p5', p6, p6')` into `(p1, p4, p2, p5, p3, p6, p1', p4', p2', p5', p3', p6')`. It
carries the new pairs of a `t`-switching to the old pairs of the inverse switching
(`mckayWormaldTSwitchingReverseIndex_newIndex`). -/
def mckayWormaldTSwitchingReverseIndex : Fin 12 → Fin 12 :=
  ![0, 6, 2, 8, 4, 10, 1, 7, 3, 9, 5, 11]

lemma mckayWormaldTSwitchingReverseIndex_involutive :
    Function.Involutive mckayWormaldTSwitchingReverseIndex := by
  intro i
  fin_cases i <;> rfl

set_option maxHeartbeats 1000000 in
lemma mckayWormaldTSwitchingReverseIndex_newIndex :
    ∀ i, mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingNewIndex i) =
      mckayWormaldTSwitchingOldIndex
        (mckayWormaldTSwitchingReverseIndex i) := by
  native_decide

lemma mckayWormaldTSwitchingReverseIndex_newIndex_inv (i : Fin 12) :
    mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingNewIndex
          (mckayWormaldTSwitchingReverseIndex i)) =
      mckayWormaldTSwitchingOldIndex i := by
  rw [mckayWormaldTSwitchingReverseIndex_newIndex,
    mckayWormaldTSwitchingReverseIndex_involutive]

set_option maxHeartbeats 1000000 in
lemma mckayWormaldTSwitching_reorderedPointMap_apply
    {α : Type*}
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : α)
    (i : Fin 12) :
    mckayWormaldTSwitchingPointMap
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6' i =
      mckayWormaldTSwitchingPointMap
        p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        (mckayWormaldTSwitchingReverseIndex i) := by
  fin_cases i <;>
    simp [mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingReverseIndex]

lemma mckayWormaldTSwitching_reorderedPointMap_injective
    {n d : ℕ} {p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d}
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6')) :
    Function.Injective
      (mckayWormaldTSwitchingPointMap
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6') := by
  intro i j hij
  have hbase :
      mckayWormaldTSwitchingPointMap
          p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          (mckayWormaldTSwitchingReverseIndex i) =
        mckayWormaldTSwitchingPointMap
          p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
          (mckayWormaldTSwitchingReverseIndex j) := by
    rw [← mckayWormaldTSwitching_reorderedPointMap_apply,
      ← mckayWormaldTSwitching_reorderedPointMap_apply]
    exact hij
  have hindex := hpoints hbase
  have hindex' := congrArg mckayWormaldTSwitchingReverseIndex hindex
  calc
    i = mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingReverseIndex i) :=
      (mckayWormaldTSwitchingReverseIndex_involutive i).symm
    _ = mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingReverseIndex j) := hindex'
    _ = j := mckayWormaldTSwitchingReverseIndex_involutive j

/-- The inverse switching: switching the switched pairing at `R`, the same twelve points reordered
by `mckayWormaldTSwitchingReverseIndex`, restores `q`. -/
theorem mckayWormaldTSwitching_inverse
    {α : Type*}
    (q : FinitePairingOn α)
    (P R : Fin 12 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i))
    (hR : Function.Injective R)
    (hRold : ∀ i,
      (mckayWormaldTSwitchingOnMap q P hP hold).1 (R i) =
        R (mckayWormaldTSwitchingOldIndex i))
    (hRrepr : ∀ i, R i = P (mckayWormaldTSwitchingReverseIndex i)) :
    mckayWormaldTSwitchingOnMap
        (mckayWormaldTSwitchingOnMap q P hP hold) R hR hRold = q := by
  let r := mckayWormaldTSwitchingOnMap q P hP hold
  apply Subtype.ext
  funext x
  change mckayWormaldTSwitchingMateOnMap r R x = q.1 x
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    have hi : R (mckayWormaldTSwitchingReverseIndex i) = P i := by
      calc
        R (mckayWormaldTSwitchingReverseIndex i) =
            P (mckayWormaldTSwitchingReverseIndex
              (mckayWormaldTSwitchingReverseIndex i)) := hRrepr _
        _ = P i := congrArg P (mckayWormaldTSwitchingReverseIndex_involutive i)
    have hm := mckayWormaldTSwitchingMateOnMap_apply r R hR
      (mckayWormaldTSwitchingReverseIndex i)
    calc
      mckayWormaldTSwitchingMateOnMap r R (P i) =
          mckayWormaldTSwitchingMateOnMap r R
            (R (mckayWormaldTSwitchingReverseIndex i)) := by rw [hi]
      _ = R (mckayWormaldTSwitchingNewIndex
          (mckayWormaldTSwitchingReverseIndex i)) := hm
      _ = P (mckayWormaldTSwitchingReverseIndex
          (mckayWormaldTSwitchingNewIndex
            (mckayWormaldTSwitchingReverseIndex i))) := hRrepr _
      _ = P (mckayWormaldTSwitchingOldIndex i) := by
        rw [mckayWormaldTSwitchingReverseIndex_newIndex_inv]
      _ = q.1 (P i) := (hold i).symm
  · have hxR : x ∉ Set.range R := by
      intro h
      rcases h with ⟨i, hi⟩
      apply hx
      refine ⟨mckayWormaldTSwitchingReverseIndex i, ?_⟩
      calc
        P (mckayWormaldTSwitchingReverseIndex i) = R i := (hRrepr i).symm
        _ = x := hi
    calc
      mckayWormaldTSwitchingMateOnMap r R x = r.1 x :=
        mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range r R hxR
      _ = mckayWormaldTSwitchingMateOnMap q P x := rfl
      _ = q.1 x := mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range q P hx

lemma mckayWormaldTSwitchingNewIndex_reverse_eq_reverse_old (i : Fin 12) :
    mckayWormaldTSwitchingNewIndex
        (mckayWormaldTSwitchingReverseIndex i) =
      mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingOldIndex i) := by
  calc
    mckayWormaldTSwitchingNewIndex
        (mckayWormaldTSwitchingReverseIndex i) =
        mckayWormaldTSwitchingReverseIndex
          (mckayWormaldTSwitchingReverseIndex
            (mckayWormaldTSwitchingNewIndex
              (mckayWormaldTSwitchingReverseIndex i))) :=
      (mckayWormaldTSwitchingReverseIndex_involutive
        (mckayWormaldTSwitchingNewIndex
          (mckayWormaldTSwitchingReverseIndex i))).symm
    _ = mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingOldIndex i) :=
      congrArg mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingReverseIndex_newIndex_inv i)

lemma mckayWormaldTSwitching_reverseOldPairLaw
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i)) :
    ∀ i,
      (mckayWormaldTSwitchingOnMap q P hP hold).1
          (P (mckayWormaldTSwitchingReverseIndex i)) =
        P (mckayWormaldTSwitchingReverseIndex
          (mckayWormaldTSwitchingOldIndex i)) := by
  intro i
  calc
    (mckayWormaldTSwitchingOnMap q P hP hold).1
        (P (mckayWormaldTSwitchingReverseIndex i)) =
        mckayWormaldTSwitchingMateOnMap q P
          (P (mckayWormaldTSwitchingReverseIndex i)) :=
      mckayWormaldTSwitchingOnMap_apply q P hP hold _
    _ = P (mckayWormaldTSwitchingNewIndex
        (mckayWormaldTSwitchingReverseIndex i)) :=
      mckayWormaldTSwitchingMateOnMap_apply q P hP _
    _ = P (mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingOldIndex i)) :=
      congrArg P (mckayWormaldTSwitchingNewIndex_reverse_eq_reverse_old i)

lemma mckayWormaldTSwitching_reverseMap_injective
    {α : Type*} (P : Fin 12 → α) (hP : Function.Injective P) :
    Function.Injective
      (fun i => P (mckayWormaldTSwitchingReverseIndex i)) := by
  intro i j hij
  have hindex := hP hij
  have hindex' := congrArg mckayWormaldTSwitchingReverseIndex hindex
  calc
    i = mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingReverseIndex i) :=
      (mckayWormaldTSwitchingReverseIndex_involutive i).symm
    _ = mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingReverseIndex j) := hindex'
    _ = j := mckayWormaldTSwitchingReverseIndex_involutive j

/-- Switching back at the reordered point map recovers `q`. -/
theorem mckayWormaldTSwitching_reverseMap
    {α : Type*} (q : FinitePairingOn α) (P : Fin 12 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i)) :
    mckayWormaldTSwitchingOnMap
        (mckayWormaldTSwitchingOnMap q P hP hold)
        (fun i => P (mckayWormaldTSwitchingReverseIndex i))
        (mckayWormaldTSwitching_reverseMap_injective P hP)
        (mckayWormaldTSwitching_reverseOldPairLaw q P hP hold) = q := by
  apply mckayWormaldTSwitching_inverse q P
    (fun i => P (mckayWormaldTSwitchingReverseIndex i)) hP hold
    (mckayWormaldTSwitching_reverseMap_injective P hP)
    (mckayWormaldTSwitching_reverseOldPairLaw q P hP hold)
  intro i
  rfl

/-- In the switched pairing the reordered endpoints `(p1, p4, p2, p5, p3, p6, p1', …)` are paired
according to `mckayWormaldTSwitchingOldIndex`, so the inverse switching applies to them. -/
theorem mckayWormaldTSwitching_reorderedOldPairLaw
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6') :
    ∀ i,
      (mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        hpoints h11 h22 h33 h44 h55 h66).1
          (mckayWormaldTSwitchingPointMap
            p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6' i) =
        mckayWormaldTSwitchingPointMap
          p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
          (mckayWormaldTSwitchingOldIndex i) := by
  let P := mckayWormaldTSwitchingPointMap
    p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  have hforward (j : Fin 12) : r.1 (P j) =
      P (mckayWormaldTSwitchingNewIndex j) := by
    simpa [r, P] using
      (mckayWormaldTSwitching_apply_points q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        hpoints h11 h22 h33 h44 h55 h66 j)
  intro i
  calc
    r.1 (mckayWormaldTSwitchingPointMap
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6' i) =
        r.1 (P (mckayWormaldTSwitchingReverseIndex i)) := by
      rw [mckayWormaldTSwitching_reorderedPointMap_apply]
    _ = P (mckayWormaldTSwitchingNewIndex
        (mckayWormaldTSwitchingReverseIndex i)) := hforward _
    _ = P (mckayWormaldTSwitchingReverseIndex
        (mckayWormaldTSwitchingOldIndex i)) := congrArg P
      (mckayWormaldTSwitchingNewIndex_reverse_eq_reverse_old i)
    _ = mckayWormaldTSwitchingPointMap
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
        (mckayWormaldTSwitchingOldIndex i) := by
      rw [mckayWormaldTSwitching_reorderedPointMap_apply]

set_option maxHeartbeats 1000000 in
/-- Each of the six new pairs raises the multiplicity of its cell pair by one: `(v(p1), v(p4))`,
`(v(p1'), v(p4'))`, `(v(p1), v(p5))`, `(v(p1'), v(p5'))`, `(v(p1), v(p6))` and `(v(p1'), v(p6'))`.
-/
theorem mckayWormaldTSwitching_newCellMultiplicity_add_one
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66
    pairingCellMultiplicity r p1.1 p4.1 =
        pairingCellMultiplicity q p1.1 p4.1 + 1 ∧
      pairingCellMultiplicity r p1'.1 p4'.1 =
        pairingCellMultiplicity q p1'.1 p4'.1 + 1 ∧
      pairingCellMultiplicity r p1.1 p5.1 =
        pairingCellMultiplicity q p1.1 p5.1 + 1 ∧
      pairingCellMultiplicity r p1'.1 p5'.1 =
        pairingCellMultiplicity q p1'.1 p5'.1 + 1 ∧
      pairingCellMultiplicity r p1.1 p6.1 =
        pairingCellMultiplicity q p1.1 p6.1 + 1 ∧
      pairingCellMultiplicity r p1'.1 p6'.1 =
        pairingCellMultiplicity q p1'.1 p6'.1 + 1 := by
  let P := mckayWormaldTSwitchingPointMap
    p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap
    p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let O : Fin 12 → Fin 8 := ![1, 0, 1, 0, 1, 0, 3, 2, 5, 4, 7, 6]
  let N : Fin 12 → Fin 8 := ![2, 3, 4, 5, 6, 7, 0, 1, 0, 1, 0, 1]
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change pairingCellMultiplicity r p1.1 p4.1 =
      pairingCellMultiplicity q p1.1 p4.1 + 1 ∧
    pairingCellMultiplicity r p1'.1 p4'.1 =
      pairingCellMultiplicity q p1'.1 p4'.1 + 1 ∧
    pairingCellMultiplicity r p1.1 p5.1 =
      pairingCellMultiplicity q p1.1 p5.1 + 1 ∧
    pairingCellMultiplicity r p1'.1 p5'.1 =
      pairingCellMultiplicity q p1'.1 p5'.1 + 1 ∧
    pairingCellMultiplicity r p1.1 p6.1 =
      pairingCellMultiplicity q p1.1 p6.1 + 1 ∧
    pairingCellMultiplicity r p1'.1 p6'.1 =
      pairingCellMultiplicity q p1'.1 p6'.1 + 1
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hPoldnew_ne (i j : Fin 12) (hij : O i ≠ N j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPnewcell j))
  have hPnewnew_ne (i j : Fin 12) (hij : N i ≠ N j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPnewcell j))
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hold_ne_new (i j : Fin 12) (hs : S j = S i) : O j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hs ⊢
  have hnew_ne_new (i j : Fin 12) (hs : S j = S i) (hji : j ≠ i) :
      N j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, N] at hs hji ⊢
  have hnew_update (i : Fin 12) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 + 1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_add_one_of_new_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingNewIndex i)).1 i
    · rfl
    · rfl
    · intro j hj
      exact hPoldnew_ne j i (hold_ne_new i j (hsourceIndex i j hj))
    · intro j hj hji
      exact hPnewnew_ne j i
        (hnew_ne_new i j (hsourceIndex i j hj) hji)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hnew_update 0
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hnew_update 1
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex, hA2] using hnew_update 2
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex, hA'2] using hnew_update 3
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex, hA3] using hnew_update 4
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex, hA'3] using hnew_update 5

/-- The twelve labelled endpoints `p1, p1', …, p6, p6'` of a `t`-switching. The switching removes
the pairs `{p_k, p_k'}` and creates `{p1, p4}, {p2, p5}, {p3, p6}, {p1', p4'}, {p2', p5'}, {p3',
p6'}`. -/
structure mckayWormaldTSwitchingLabel (n d : ℕ) where
  p1 : Fin n × Fin d
  p1' : Fin n × Fin d
  p2 : Fin n × Fin d
  p2' : Fin n × Fin d
  p3 : Fin n × Fin d
  p3' : Fin n × Fin d
  p4 : Fin n × Fin d
  p4' : Fin n × Fin d
  p5 : Fin n × Fin d
  p5' : Fin n × Fin d
  p6 : Fin n × Fin d
  p6' : Fin n × Fin d
deriving DecidableEq

noncomputable instance mckayWormaldTSwitchingLabelFinite (n d : ℕ) :
    Finite (mckayWormaldTSwitchingLabel n d) :=
  Finite.of_injective
    (fun x => (x.p1, x.p1', x.p2, x.p2', x.p3, x.p3', x.p4, x.p4', x.p5, x.p5', x.p6, x.p6'))
    (by
      intro x y h
      cases x
      cases y
      simp_all)

noncomputable instance mckayWormaldTSwitchingLabelFintype (n d : ℕ) :
    Fintype (mckayWormaldTSwitchingLabel n d) :=
  Fintype.ofFinite _

/-- The label `x` is a valid `t`-switching of `q`: the twelve points are distinct, `q` pairs `p_k`
with `p_k'`, the points `p1, p2, p3` share a cell and so do `p1', p2', p3'`, the eight cells of
`mckayWormaldTSwitchingCellMap` are distinct, the cells of `p1` and `p1'` are joined by exactly
three pairs, each `{p_k, p_k'}` with `k = 4, 5, 6` is a single link, and `q` has no pair between the
cells of any of the six new pairs. -/
def mckayWormaldTSwitchingForwardPredicate
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d) : Prop :=
  Function.Injective
      (mckayWormaldTSwitchingPointMap
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6') ∧
  q.1 x.p1 = x.p1' ∧ q.1 x.p2 = x.p2' ∧ q.1 x.p3 = x.p3' ∧
  q.1 x.p4 = x.p4' ∧ q.1 x.p5 = x.p5' ∧ q.1 x.p6 = x.p6' ∧
  x.p2.1 = x.p1.1 ∧ x.p3.1 = x.p1.1 ∧
  x.p2'.1 = x.p1'.1 ∧ x.p3'.1 = x.p1'.1 ∧
  mckayWormaldTSwitchingEightCellsDistinct
      x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' ∧
  pairingCellMultiplicity q x.p1.1 x.p1'.1 = 3 ∧
  pairingCellMultiplicity q x.p4.1 x.p4'.1 = 1 ∧
  pairingCellMultiplicity q x.p5.1 x.p5'.1 = 1 ∧
  pairingCellMultiplicity q x.p6.1 x.p6'.1 = 1 ∧
  pairingCellMultiplicity q x.p1.1 x.p4.1 = 0 ∧
  pairingCellMultiplicity q x.p1'.1 x.p4'.1 = 0 ∧
  pairingCellMultiplicity q x.p1.1 x.p5.1 = 0 ∧
  pairingCellMultiplicity q x.p1'.1 x.p5'.1 = 0 ∧
  pairingCellMultiplicity q x.p1.1 x.p6.1 = 0 ∧
  pairingCellMultiplicity q x.p1'.1 x.p6'.1 = 0

/-- The label `x` is a valid inverse `t`-switching of `r`: the twelve points are distinct, `r`
contains the pairs `{p1, p4}, {p2, p5}, {p3, p6}, {p1', p4'}, {p2', p5'}, {p3', p6'}`, the points
`p1, p2, p3` share a cell and so do `p1', p2', p3'` (two 3-stars), the eight cells are distinct, `r`
has no pair between the cells of `p1` and `p1'` or between those of `p_k` and `p_k'` for `k = 4, 5,
6`, and each of the six pairs above is a single link. -/
def mckayWormaldTSwitchingReversePredicate
    {n d : ℕ} (r : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d) : Prop :=
  Function.Injective
      (mckayWormaldTSwitchingPointMap
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6') ∧
  r.1 x.p1 = x.p4 ∧ r.1 x.p2 = x.p5 ∧ r.1 x.p3 = x.p6 ∧
  r.1 x.p1' = x.p4' ∧ r.1 x.p2' = x.p5' ∧ r.1 x.p3' = x.p6' ∧
  x.p2.1 = x.p1.1 ∧ x.p3.1 = x.p1.1 ∧
  x.p2'.1 = x.p1'.1 ∧ x.p3'.1 = x.p1'.1 ∧
  mckayWormaldTSwitchingEightCellsDistinct
      x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' ∧
  pairingCellMultiplicity r x.p1.1 x.p1'.1 = 0 ∧
  pairingCellMultiplicity r x.p4.1 x.p4'.1 = 0 ∧
  pairingCellMultiplicity r x.p5.1 x.p5'.1 = 0 ∧
  pairingCellMultiplicity r x.p6.1 x.p6'.1 = 0 ∧
  pairingCellMultiplicity r x.p1.1 x.p4.1 = 1 ∧
  pairingCellMultiplicity r x.p1'.1 x.p4'.1 = 1 ∧
  pairingCellMultiplicity r x.p1.1 x.p5.1 = 1 ∧
  pairingCellMultiplicity r x.p1'.1 x.p5'.1 = 1 ∧
  pairingCellMultiplicity r x.p1.1 x.p6.1 = 1 ∧
  pairingCellMultiplicity r x.p1'.1 x.p6'.1 = 1

/-- The pairing obtained by applying the valid `t`-switching `x` to `q`. -/
def mckayWormaldTSwitchingForwardOutput
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingForwardPredicate q x) :
    FinitePairingOn (Fin n × Fin d) :=
  mckayWormaldTSwitching q x.p1 x.p1' x.p2 x.p2' x.p3 x.p3'
    x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
    hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1
    hx.2.2.2.2.1 hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1

/-- The pairing obtained by applying the valid inverse `t`-switching `x` to `r`: the `t`-switching
at the reordered endpoints `(p1, p4, p2, p5, p3, p6, p1', p4', p2', p5', p3', p6')`. -/
def mckayWormaldTSwitchingReverseOutput
    {n d : ℕ} (r : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingReversePredicate r x) :
    FinitePairingOn (Fin n × Fin d) :=
  mckayWormaldTSwitchingOnMap r
    (mckayWormaldTSwitchingPointMap
      x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6')
    (mckayWormaldTSwitching_reorderedPointMap_injective hx.1)
    (mckayWormaldTSwitchingOldPairLaw r
      x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
      hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1 hx.2.2.2.2.2.1
      hx.2.2.2.2.2.2.1)

set_option maxHeartbeats 1000000 in
/-- Each of the three single links `{p_k, p_k'}`, `k = 4, 5, 6`, removed by the switching lowers the
multiplicity of its cell pair by one. -/
theorem mckayWormaldTSwitching_oldCellMultiplicity_sub_one
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (h11 : q.1 p1 = p1') (h22 : q.1 p2 = p2') (h33 : q.1 p3 = p3')
    (h44 : q.1 p4 = p4') (h55 : q.1 p5 = p5') (h66 : q.1 p6 = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
      hpoints h11 h22 h33 h44 h55 h66
    pairingCellMultiplicity r p4.1 p4'.1 + 1 =
        pairingCellMultiplicity q p4.1 p4'.1 ∧
      pairingCellMultiplicity r p5.1 p5'.1 + 1 =
        pairingCellMultiplicity q p5.1 p5'.1 ∧
      pairingCellMultiplicity r p6.1 p6'.1 + 1 =
        pairingCellMultiplicity q p6.1 p6'.1 := by
  let P := mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
  let C := mckayWormaldTSwitchingCellMap p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let O : Fin 12 → Fin 8 := ![1, 0, 1, 0, 1, 0, 3, 2, 5, 4, 7, 6]
  let N : Fin 12 → Fin 8 := ![2, 3, 4, 5, 6, 7, 0, 1, 0, 1, 0, 1]
  let r := mckayWormaldTSwitching q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
    hpoints h11 h22 h33 h44 h55 h66
  change pairingCellMultiplicity r p4.1 p4'.1 + 1 =
      pairingCellMultiplicity q p4.1 p4'.1 ∧
    pairingCellMultiplicity r p5.1 p5'.1 + 1 =
      pairingCellMultiplicity q p5.1 p5'.1 ∧
    pairingCellMultiplicity r p6.1 p6'.1 + 1 =
      pairingCellMultiplicity q p6.1 p6'.1
  have hPinj : Function.Injective P := by
    simpa [P, mckayWormaldTSwitchingPointMap] using hpoints
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'
        h11 h22 h33 h44 h55 h66)
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hPoldold_ne (i j : Fin 12) (hij : O i ≠ O j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPoldcell j))
  have hPnewold_ne (i j : Fin 12) (hij : N i ≠ O j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPoldcell j))
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hold_ne_old (i j : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11)
      (hs : S j = S i) (hji : j ≠ i) : O j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S] at hi hs hji ⊢
  have hnew_ne_old (i j : Fin 12) (hs : S j = S i) : N j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hs ⊢
  have hold_update (i : Fin 12)
      (hi : i = 6 ∨ i = 7 ∨ i = 8 ∨ i = 9 ∨ i = 10 ∨ i = 11) :
      pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 + 1 =
        pairingCellMultiplicity q (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_sub_one_of_old_pair
      q P hPinj hold (P i).1 (P (mckayWormaldTSwitchingOldIndex i)).1 i
    · rfl
    · rfl
    · intro j hj hji
      exact hPoldold_ne j i
        (hold_ne_old i j hi (hsourceIndex i j hj) hji)
    · intro j hj
      exact hPnewold_ne j i (hnew_ne_old i j (hsourceIndex i j hj))
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex] using
      hold_update 6 (by simp)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex] using
      hold_update 8 (by simp)
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex] using
      hold_update 10 (by simp)

set_option maxHeartbeats 1000000 in
/-- The inverse switching creates the triple link: the multiplicity of `(v(p1), v(p1'))` goes up by
three. -/
theorem mckayWormaldTSwitching_reverseStarCellMultiplicity_add_three
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (hr14 : r.1 p1 = p4) (hr25 : r.1 p2 = p5) (hr36 : r.1 p3 = p6)
    (hr1'4' : r.1 p1' = p4') (hr2'5' : r.1 p2' = p5')
    (hr3'6' : r.1 p3' = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    pairingCellMultiplicity
        (mckayWormaldTSwitchingOnMap r
          (mckayWormaldTSwitchingPointMap
            p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
          (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
          (mckayWormaldTSwitchingOldPairLaw r
            p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
            hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1.1 p1'.1 =
      pairingCellMultiplicity r p1.1 p1'.1 + 3 := by
  let P := mckayWormaldTSwitchingPointMap
    p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
  let C := mckayWormaldTSwitchingCellMap
    p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 2, 0, 4, 0, 6, 1, 3, 1, 5, 1, 7]
  let O : Fin 12 → Fin 8 := ![2, 0, 4, 0, 6, 0, 3, 1, 5, 1, 7, 1]
  let N : Fin 12 → Fin 8 := ![1, 3, 1, 5, 1, 7, 0, 2, 0, 4, 0, 6]
  have hPinj : Function.Injective P := by
    simpa [P] using
      (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
  have hold : ∀ i, r.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw r
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
        hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')
  let s := mckayWormaldTSwitchingOnMap r P hPinj hold
  change pairingCellMultiplicity s p1.1 p1'.1 =
    pairingCellMultiplicity r p1.1 p1'.1 + 3
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hcell_ne (i j : Fin 8) (hij : i ≠ j) : C i ≠ C j := by
    intro heq
    exact hij (hCinj heq)
  have hA'4 : p1'.1 ≠ p4.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 1 2 (by decide)
  have hA'5 : p1'.1 ≠ p5.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 1 4 (by decide)
  have hA'6 : p1'.1 ≠ p6.1 := by
    simpa [C, mckayWormaldTSwitchingCellMap] using hcell_ne 1 6 (by decide)
  have hp12 : p1 ≠ p2 := by
    simpa [P, mckayWormaldTSwitchingPointMap] using
      hPinj.ne (by decide : (0 : Fin 12) ≠ 2)
  have hp13 : p1 ≠ p3 := by
    simpa [P, mckayWormaldTSwitchingPointMap] using
      hPinj.ne (by decide : (0 : Fin 12) ≠ 4)
  have hp23 : p2 ≠ p3 := by
    simpa [P, mckayWormaldTSwitchingPointMap] using
      hPinj.ne (by decide : (2 : Fin 12) ≠ 4)
  have hport12 : p1.2 ≠ p2.2 := by
    intro heq
    apply hp12
    apply Prod.ext
    · exact hA2.symm
    · exact heq
  have hport13 : p1.2 ≠ p3.2 := by
    intro heq
    apply hp13
    apply Prod.ext
    · exact hA3.symm
    · exact heq
  have hport23 : p2.2 ≠ p3.2 := by
    intro heq
    apply hp23
    apply Prod.ext
    · exact hA2.trans hA3.symm
    · exact heq
  have hp1point : (p1.1, p1.2) = p1 := by rfl
  have hp2point : (p1.1, p2.2) = p2 := by
    apply Prod.ext
    · exact hA2.symm
    · rfl
  have hp3point : (p1.1, p3.2) = p3 := by
    apply Prod.ext
    · exact hA3.symm
    · rfl
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hval (x : Fin n × Fin d) : s.1 x =
      mckayWormaldTSwitchingMateOnMap r P x := by
    exact mckayWormaldTSwitchingOnMap_apply r P hPinj hold x
  have hrpoint (i : Fin 12) : s.1 (P i) =
      P (mckayWormaldTSwitchingNewIndex i) := by
    calc
      s.1 (P i) = mckayWormaldTSwitchingMateOnMap r P (P i) := hval _
      _ = P (mckayWormaldTSwitchingNewIndex i) :=
        mckayWormaldTSwitchingMateOnMap_apply r P hPinj i
  have hnotrange (i : Fin d) (hi1 : i ≠ p1.2) (hi2 : i ≠ p2.2)
      (hi3 : i ≠ p3.2) : (p1.1, i) ∉ Set.range P := by
    intro hrange
    rcases hrange with ⟨j, hj⟩
    have hsource : (P j).1 = p1.1 := by
      simpa using congrArg Prod.fst hj
    have hs0 : S j = S 0 := by
      apply hsourceIndex 0 j
      simpa [P, mckayWormaldTSwitchingPointMap] using hsource
    have hjcases : j = 0 ∨ j = 2 ∨ j = 4 := by
      fin_cases j <;> simp [S] at hs0 ⊢
    rcases hjcases with rfl | rfl | rfl
    · have hj' : p1 = (p1.1, i) := by
        change p1 = (p1.1, i) at hj
        exact hj
      exact hi1 (congrArg Prod.snd hj').symm
    · have hj' : p2 = (p1.1, i) := by
        change p2 = (p1.1, i) at hj
        exact hj
      exact hi2 (congrArg Prod.snd hj').symm
    · have hj' : p3 = (p1.1, i) := by
        change p3 = (p1.1, i) at hj
        exact hj
      exact hi3 (congrArg Prod.snd hj').symm
  have hqpoint (i : Fin d) (hi1 : i ≠ p1.2) (hi2 : i ≠ p2.2)
      (hi3 : i ≠ p3.2) : s.1 (p1.1, i) = r.1 (p1.1, i) := by
    calc
      s.1 (p1.1, i) = mckayWormaldTSwitchingMateOnMap r P (p1.1, i) := hval _
      _ = r.1 (p1.1, i) :=
        mckayWormaldTSwitchingMateOnMap_eq_of_not_mem_range r P
          (hnotrange i hi1 hi2 hi3)
  have hr1 : s.1 (p1.1, p1.2) = p1' := by
    calc
      s.1 (p1.1, p1.2) = s.1 (P 0) := by
        congr 1
      _ = P (mckayWormaldTSwitchingNewIndex 0) := hrpoint 0
      _ = p1' := by simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex]
  have hr2 : s.1 (p1.1, p2.2) = p2' := by
    calc
      s.1 (p1.1, p2.2) = s.1 (P 2) := by
        rw [hp2point]
        simp [P, mckayWormaldTSwitchingPointMap]
      _ = P (mckayWormaldTSwitchingNewIndex 2) := hrpoint 2
      _ = p2' := by simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex]
  have hr3 : s.1 (p1.1, p3.2) = p3' := by
    calc
      s.1 (p1.1, p3.2) = s.1 (P 4) := by
        rw [hp3point]
        simp [P, mckayWormaldTSwitchingPointMap]
      _ = P (mckayWormaldTSwitchingNewIndex 4) := hrpoint 4
      _ = p3' := by simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingNewIndex]
  have hq1 : (r.1 (p1.1, p1.2)).1 ≠ p1'.1 := by
    rw [hp1point, hr14]
    exact hA'4.symm
  have hq2 : (r.1 (p1.1, p2.2)).1 ≠ p1'.1 := by
    rw [hp2point, hr25]
    exact hA'5.symm
  have hq3 : (r.1 (p1.1, p3.2)).1 ≠ p1'.1 := by
    rw [hp3point, hr36]
    exact hA'6.symm
  let sR : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (s.1 (p1.1, i)).1 = p1'.1)
  let sQ : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (r.1 (p1.1, i)).1 = p1'.1)
  have hsR : sR = insert p1.2 (insert p2.2 (insert p3.2 sQ)) := by
    ext i
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hi1 : i = p1.2
    · subst i
      simp [hr1, hq1, hport12, hport13]
    by_cases hi2 : i = p2.2
    · subst i
      simp [hr2, hq2, hA'2, Ne.symm hport12, hport23]
    by_cases hi3 : i = p3.2
    · subst i
      simp [hr3, hq3, hA'3, Ne.symm hport13, Ne.symm hport23]
    · have hq := hqpoint i hi1 hi2 hi3
      simp [hq, hi1, hi2, hi3]
  have hp1notmem : p1.2 ∉ sQ := by
    simp [sQ, hq1]
  have hp2notmem : p2.2 ∉ sQ := by
    simp [sQ, hq2]
  have hp3notmem : p3.2 ∉ sQ := by
    simp [sQ, hq3]
  have hp2notmem' : p2.2 ∉ insert p3.2 sQ := by
    simp [hp2notmem, hport23]
  have hp1notmem' : p1.2 ∉ insert p2.2 (insert p3.2 sQ) := by
    simp [hp1notmem, hport12, hport13]
  have hcardR : pairingCellMultiplicity s p1.1 p1'.1 = sR.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : pairingCellMultiplicity r p1.1 p1'.1 = sQ.card := by
    unfold pairingCellMultiplicity pairingCellFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hsR, hcardQ,
    Finset.card_insert_of_notMem hp1notmem',
    Finset.card_insert_of_notMem hp2notmem',
    Finset.card_insert_of_notMem hp3notmem]

set_option maxHeartbeats 1000000 in
/-- The inverse switching raises the multiplicity of each cell pair `(v(p_k), v(p_k'))`, `k = 4, 5,
6`, by one. -/
theorem mckayWormaldTSwitching_reverseLeafCellMultiplicity_add_one
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (hr14 : r.1 p1 = p4) (hr25 : r.1 p2 = p5) (hr36 : r.1 p3 = p6)
    (hr1'4' : r.1 p1' = p4') (hr2'5' : r.1 p2' = p5')
    (hr3'6' : r.1 p3' = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p4.1 p4'.1 =
        pairingCellMultiplicity r p4.1 p4'.1 + 1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p5.1 p5'.1 =
        pairingCellMultiplicity r p5.1 p5'.1 + 1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p6.1 p6'.1 =
        pairingCellMultiplicity r p6.1 p6'.1 + 1 := by
  let P := mckayWormaldTSwitchingPointMap
    p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
  let C := mckayWormaldTSwitchingCellMap
    p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 2, 0, 4, 0, 6, 1, 3, 1, 5, 1, 7]
  let O : Fin 12 → Fin 8 := ![2, 0, 4, 0, 6, 0, 3, 1, 5, 1, 7, 1]
  let N : Fin 12 → Fin 8 := ![1, 3, 1, 5, 1, 7, 0, 2, 0, 4, 0, 6]
  have hPinj : Function.Injective P := by
    simpa [P] using
      (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
  have hold : ∀ i, r.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw r
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
        hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')
  let s := mckayWormaldTSwitchingOnMap r P hPinj hold
  change pairingCellMultiplicity s p4.1 p4'.1 =
      pairingCellMultiplicity r p4.1 p4'.1 + 1 ∧
    pairingCellMultiplicity s p5.1 p5'.1 =
      pairingCellMultiplicity r p5.1 p5'.1 + 1 ∧
    pairingCellMultiplicity s p6.1 p6'.1 =
      pairingCellMultiplicity r p6.1 p6'.1 + 1
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hPoldnew_ne (i j : Fin 12) (hij : O i ≠ N j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPnewcell j))
  have hPnewnew_ne (i j : Fin 12) (hij : N i ≠ N j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingNewIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPnewcell j))
  have hold_ne_new_leaf (i j : Fin 12)
      (hi : i = 1 ∨ i = 3 ∨ i = 5) (hs : S j = S i) : O j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hi hs ⊢
  have hnew_ne_new_leaf (i j : Fin 12)
      (hi : i = 1 ∨ i = 3 ∨ i = 5) (hs : S j = S i) (hji : j ≠ i) :
      N j ≠ N i := by
    fin_cases i <;> fin_cases j <;> simp [S] at hi hs hji ⊢
  have hnew_update (i : Fin 12) (hi : i = 1 ∨ i = 3 ∨ i = 5) :
      pairingCellMultiplicity s (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 =
        pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingNewIndex i)).1 + 1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_add_one_of_new_pair
      r P hPinj hold (P i).1 (P (mckayWormaldTSwitchingNewIndex i)).1 i
    · rfl
    · rfl
    · intro j hj
      exact hPoldnew_ne j i
        (hold_ne_new_leaf i j hi (hsourceIndex i j hj))
    · intro j hj hji
      exact hPnewnew_ne j i
        (hnew_ne_new_leaf i j hi (hsourceIndex i j hj) hji)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hnew_update 1 (by simp)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hnew_update 3 (by simp)
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hnew_update 5 (by simp)

set_option maxHeartbeats 1000000 in
/-- The inverse switching lowers the multiplicity of each of the six cell pairs `(v(p1), v(p4))`,
`(v(p1'), v(p4'))`, …, `(v(p1'), v(p6'))` by one. -/
theorem mckayWormaldTSwitching_reverseCrossCellMultiplicity_sub_one
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6' : Fin n × Fin d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap p1 p1' p2 p2' p3 p3' p4 p4' p5 p5' p6 p6'))
    (hr14 : r.1 p1 = p4) (hr25 : r.1 p2 = p5) (hr36 : r.1 p3 = p6)
    (hr1'4' : r.1 p1' = p4') (hr2'5' : r.1 p2' = p5')
    (hr3'6' : r.1 p3' = p6')
    (hA2 : p2.1 = p1.1) (hA3 : p3.1 = p1.1)
    (hA'2 : p2'.1 = p1'.1) (hA'3 : p3'.1 = p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      p1 p1' p4 p4' p5 p5' p6 p6') :
    pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1.1 p4.1 + 1 =
        pairingCellMultiplicity r p1.1 p4.1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1'.1 p4'.1 + 1 =
        pairingCellMultiplicity r p1'.1 p4'.1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1.1 p5.1 + 1 =
        pairingCellMultiplicity r p1.1 p5.1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1'.1 p5'.1 + 1 =
        pairingCellMultiplicity r p1'.1 p5'.1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1.1 p6.1 + 1 =
        pairingCellMultiplicity r p1.1 p6.1 ∧
      pairingCellMultiplicity
          (mckayWormaldTSwitchingOnMap r
            (mckayWormaldTSwitchingPointMap
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6')
            (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
            (mckayWormaldTSwitchingOldPairLaw r
              p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
              hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) p1'.1 p6'.1 + 1 =
        pairingCellMultiplicity r p1'.1 p6'.1 := by
  let P := mckayWormaldTSwitchingPointMap
    p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
  let C := mckayWormaldTSwitchingCellMap
    p1 p1' p4 p4' p5 p5' p6 p6'
  let S : Fin 12 → Fin 8 := ![0, 2, 0, 4, 0, 6, 1, 3, 1, 5, 1, 7]
  let O : Fin 12 → Fin 8 := ![2, 0, 4, 0, 6, 0, 3, 1, 5, 1, 7, 1]
  let N : Fin 12 → Fin 8 := ![1, 3, 1, 5, 1, 7, 0, 2, 0, 4, 0, 6]
  have hPinj : Function.Injective P := by
    simpa [P] using
      (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
  have hold : ∀ i, r.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw r
        p1 p4 p2 p5 p3 p6 p1' p4' p2' p5' p3' p6'
        hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')
  let s := mckayWormaldTSwitchingOnMap r P hPinj hold
  change pairingCellMultiplicity s p1.1 p4.1 + 1 =
      pairingCellMultiplicity r p1.1 p4.1 ∧
    pairingCellMultiplicity s p1'.1 p4'.1 + 1 =
      pairingCellMultiplicity r p1'.1 p4'.1 ∧
    pairingCellMultiplicity s p1.1 p5.1 + 1 =
      pairingCellMultiplicity r p1.1 p5.1 ∧
    pairingCellMultiplicity s p1'.1 p5'.1 + 1 =
      pairingCellMultiplicity r p1'.1 p5'.1 ∧
    pairingCellMultiplicity s p1.1 p6.1 + 1 =
      pairingCellMultiplicity r p1.1 p6.1 ∧
    pairingCellMultiplicity s p1'.1 p6'.1 + 1 =
      pairingCellMultiplicity r p1'.1 p6'.1
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hPoldold_ne (i j : Fin 12) (hij : O i ≠ O j) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPoldcell i).symm.trans (heq.trans (hPoldcell j))
  have hPnewold_ne (i j : Fin 12) (hij : N i ≠ O j) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 ≠
        (P (mckayWormaldTSwitchingOldIndex j)).1 := by
    intro heq
    apply hij
    apply hCinj
    exact (hPnewcell i).symm.trans (heq.trans (hPoldcell j))
  have hold_ne_old_cross (i j : Fin 12)
      (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10)
      (hs : S j = S i) (hji : j ≠ i) : O j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S, O] at hi hs hji ⊢
  have hnew_ne_old_cross (i j : Fin 12)
      (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10)
      (hs : S j = S i) : N j ≠ O i := by
    fin_cases i <;> fin_cases j <;> simp [S, O, N] at hi hs ⊢
  have hold_update (i : Fin 12)
      (hi : i = 0 ∨ i = 2 ∨ i = 4 ∨ i = 6 ∨ i = 8 ∨ i = 10) :
      pairingCellMultiplicity s (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 + 1 =
        pairingCellMultiplicity r (P i).1
          (P (mckayWormaldTSwitchingOldIndex i)).1 := by
    apply mckayWormaldTSwitching_pairingCellMultiplicity_sub_one_of_old_pair
      r P hPinj hold (P i).1 (P (mckayWormaldTSwitchingOldIndex i)).1 i
    · rfl
    · rfl
    · intro j hj hji
      exact hPoldold_ne j i
        (hold_ne_old_cross i j hi (hsourceIndex i j hj) hji)
    · intro j hj
      exact hPnewold_ne j i
        (hnew_ne_old_cross i j hi (hsourceIndex i j hj))
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex] using hold_update 0 (by simp)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex] using hold_update 6 (by simp)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex, hA2] using hold_update 2 (by simp)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex, hA'2] using hold_update 8 (by simp)
  constructor
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex, hA3] using hold_update 4 (by simp)
  · simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingOldIndex, hA'3] using hold_update 10 (by simp)

set_option maxHeartbeats 1000000 in
/-- Unpacked form of `mckayWormaldTSwitching_reversePredicate_implies_forwardPredicate`. -/
theorem mckayWormaldTSwitching_reverseConditions_imply_forwardPredicate
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'))
    (hr14 : r.1 x.p1 = x.p4) (hr25 : r.1 x.p2 = x.p5)
    (hr36 : r.1 x.p3 = x.p6) (hr1'4' : r.1 x.p1' = x.p4')
    (hr2'5' : r.1 x.p2' = x.p5') (hr3'6' : r.1 x.p3' = x.p6')
    (hA2 : x.p2.1 = x.p1.1) (hA3 : x.p3.1 = x.p1.1)
    (hA'2 : x.p2'.1 = x.p1'.1) (hA'3 : x.p3'.1 = x.p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6')
    (hAA0 : pairingCellMultiplicity r x.p1.1 x.p1'.1 = 0)
    (h44_0 : pairingCellMultiplicity r x.p4.1 x.p4'.1 = 0)
    (h55_0 : pairingCellMultiplicity r x.p5.1 x.p5'.1 = 0)
    (h66_0 : pairingCellMultiplicity r x.p6.1 x.p6'.1 = 0)
    (hA4_1 : pairingCellMultiplicity r x.p1.1 x.p4.1 = 1)
    (hA4prime_1 : pairingCellMultiplicity r x.p1'.1 x.p4'.1 = 1)
    (hA5_1 : pairingCellMultiplicity r x.p1.1 x.p5.1 = 1)
    (hA5prime_1 : pairingCellMultiplicity r x.p1'.1 x.p5'.1 = 1)
    (hA6_1 : pairingCellMultiplicity r x.p1.1 x.p6.1 = 1)
    (hA6prime_1 : pairingCellMultiplicity r x.p1'.1 x.p6'.1 = 1) :
    mckayWormaldTSwitchingForwardPredicate
      (mckayWormaldTSwitchingOnMap r
        (mckayWormaldTSwitchingPointMap
          x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6')
        (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
        (mckayWormaldTSwitchingOldPairLaw r
          x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
          hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')) x := by
  let P := mckayWormaldTSwitchingPointMap
    x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
  have hPinj : Function.Injective P := by
    simpa [P] using
      (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
  have hold : ∀ i, r.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw r
        x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
        hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')
  let s := mckayWormaldTSwitchingOnMap r P hPinj hold
  change mckayWormaldTSwitchingForwardPredicate s x
  have hpoint (i : Fin 12) : s.1 (P i) =
      P (mckayWormaldTSwitchingNewIndex i) := by
    calc
      s.1 (P i) = mckayWormaldTSwitchingMateOnMap r P (P i) :=
        mckayWormaldTSwitchingOnMap_apply r P hPinj hold _
      _ = P (mckayWormaldTSwitchingNewIndex i) :=
        mckayWormaldTSwitchingMateOnMap_apply r P hPinj i
  have hs11 : s.1 x.p1 = x.p1' := by
    simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hpoint 0
  have hs22 : s.1 x.p2 = x.p2' := by
    simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hpoint 2
  have hs33 : s.1 x.p3 = x.p3' := by
    simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hpoint 4
  have hs44 : s.1 x.p4 = x.p4' := by
    simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hpoint 1
  have hs55 : s.1 x.p5 = x.p5' := by
    simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hpoint 3
  have hs66 : s.1 x.p6 = x.p6' := by
    simpa [P, mckayWormaldTSwitchingPointMap,
      mckayWormaldTSwitchingNewIndex] using hpoint 5
  have hcenter : pairingCellMultiplicity s x.p1.1 x.p1'.1 = 3 := by
    have h' : pairingCellMultiplicity s x.p1.1 x.p1'.1 =
        pairingCellMultiplicity r x.p1.1 x.p1'.1 + 3 := by
      simpa [s, P] using
        (mckayWormaldTSwitching_reverseStarCellMultiplicity_add_three r
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
          hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6'
          hA2 hA3 hA'2 hA'3 hcells)
    omega
  have hleaf :
      pairingCellMultiplicity s x.p4.1 x.p4'.1 = 1 ∧
        pairingCellMultiplicity s x.p5.1 x.p5'.1 = 1 ∧
        pairingCellMultiplicity s x.p6.1 x.p6'.1 = 1 := by
    have h' := mckayWormaldTSwitching_reverseLeafCellMultiplicity_add_one r
      x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
      hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6'
      hA2 hA3 hA'2 hA'3 hcells
    simpa [s, P] using And.intro
      (by omega)
      (And.intro (by omega) (by omega))
  have hcross :
      pairingCellMultiplicity s x.p1.1 x.p4.1 = 0 ∧
        pairingCellMultiplicity s x.p1'.1 x.p4'.1 = 0 ∧
        pairingCellMultiplicity s x.p1.1 x.p5.1 = 0 ∧
        pairingCellMultiplicity s x.p1'.1 x.p5'.1 = 0 ∧
        pairingCellMultiplicity s x.p1.1 x.p6.1 = 0 ∧
        pairingCellMultiplicity s x.p1'.1 x.p6'.1 = 0 := by
    have h' := mckayWormaldTSwitching_reverseCrossCellMultiplicity_sub_one r
      x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
      hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6'
      hA2 hA3 hA'2 hA'3 hcells
    simpa [s, P] using And.intro
      (by omega)
      (And.intro (by omega)
        (And.intro (by omega)
          (And.intro (by omega)
            (And.intro (by omega) (by omega)))))
  change
    Function.Injective
        (mckayWormaldTSwitchingPointMap
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6') ∧
      s.1 x.p1 = x.p1' ∧ s.1 x.p2 = x.p2' ∧ s.1 x.p3 = x.p3' ∧
      s.1 x.p4 = x.p4' ∧ s.1 x.p5 = x.p5' ∧ s.1 x.p6 = x.p6' ∧
      x.p2.1 = x.p1.1 ∧ x.p3.1 = x.p1.1 ∧
      x.p2'.1 = x.p1'.1 ∧ x.p3'.1 = x.p1'.1 ∧
      mckayWormaldTSwitchingEightCellsDistinct
        x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' ∧
      pairingCellMultiplicity s x.p1.1 x.p1'.1 = 3 ∧
      pairingCellMultiplicity s x.p4.1 x.p4'.1 = 1 ∧
      pairingCellMultiplicity s x.p5.1 x.p5'.1 = 1 ∧
      pairingCellMultiplicity s x.p6.1 x.p6'.1 = 1 ∧
      pairingCellMultiplicity s x.p1.1 x.p4.1 = 0 ∧
      pairingCellMultiplicity s x.p1'.1 x.p4'.1 = 0 ∧
      pairingCellMultiplicity s x.p1.1 x.p5.1 = 0 ∧
      pairingCellMultiplicity s x.p1'.1 x.p5'.1 = 0 ∧
      pairingCellMultiplicity s x.p1.1 x.p6.1 = 0 ∧
      pairingCellMultiplicity s x.p1'.1 x.p6'.1 = 0
  exact ⟨hpoints, hs11, hs22, hs33, hs44, hs55, hs66, hA2, hA3,
    hA'2, hA'3, hcells, hcenter, hleaf.1, hleaf.2.1, hleaf.2.2,
    hcross.1, hcross.2.1, hcross.2.2.1, hcross.2.2.2.1,
    hcross.2.2.2.2.1, hcross.2.2.2.2.2⟩

set_option maxHeartbeats 1000000 in
/-- If `x` is a valid inverse switching of `r`, then `x` is a valid `t`-switching of the resulting
pairing. -/
theorem mckayWormaldTSwitching_reversePredicate_implies_forwardPredicate
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingReversePredicate r x) :
    mckayWormaldTSwitchingForwardPredicate
      (mckayWormaldTSwitchingReverseOutput r x hx) x := by
  rcases hx with ⟨hpoints, hr14, hr25, hr36, hr1'4', hr2'5', hr3'6',
    hA2, hA3, hA'2, hA'3, hcells, hAA0, h44_0, h55_0, h66_0,
    hA4_1, hA4prime_1, hA5_1, hA5prime_1, hA6_1, hA6prime_1⟩
  simpa [mckayWormaldTSwitchingReverseOutput] using
    (mckayWormaldTSwitching_reverseConditions_imply_forwardPredicate
      r x hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6' hA2 hA3 hA'2 hA'3 hcells
      hAA0 h44_0 h55_0 h66_0 hA4_1 hA4prime_1 hA5_1 hA5prime_1 hA6_1 hA6prime_1)

set_option maxHeartbeats 1000000 in
/-- Unpacked form of `mckayWormaldTSwitching_forwardPredicate_implies_reversePredicate`. -/
theorem mckayWormaldTSwitching_forwardConditions_imply_reversePredicate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'))
    (h11 : q.1 x.p1 = x.p1') (h22 : q.1 x.p2 = x.p2') (h33 : q.1 x.p3 = x.p3')
    (h44 : q.1 x.p4 = x.p4') (h55 : q.1 x.p5 = x.p5') (h66 : q.1 x.p6 = x.p6')
    (hA2 : x.p2.1 = x.p1.1) (hA3 : x.p3.1 = x.p1.1)
    (hA'2 : x.p2'.1 = x.p1'.1) (hA'3 : x.p3'.1 = x.p1'.1)
    (hcells : mckayWormaldTSwitchingEightCellsDistinct
      x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6')
    (hAAq : pairingCellMultiplicity q x.p1.1 x.p1'.1 = 3)
    (h44q : pairingCellMultiplicity q x.p4.1 x.p4'.1 = 1)
    (h55q : pairingCellMultiplicity q x.p5.1 x.p5'.1 = 1)
    (h66q : pairingCellMultiplicity q x.p6.1 x.p6'.1 = 1)
    (hA4q : pairingCellMultiplicity q x.p1.1 x.p4.1 = 0)
    (hA4primeq : pairingCellMultiplicity q x.p1'.1 x.p4'.1 = 0)
    (hA5q : pairingCellMultiplicity q x.p1.1 x.p5.1 = 0)
    (hA5primeq : pairingCellMultiplicity q x.p1'.1 x.p5'.1 = 0)
    (hA6q : pairingCellMultiplicity q x.p1.1 x.p6.1 = 0)
    (hA6primeq : pairingCellMultiplicity q x.p1'.1 x.p6'.1 = 0) :
    mckayWormaldTSwitchingReversePredicate
      (mckayWormaldTSwitching q x.p1 x.p1' x.p2 x.p2' x.p3 x.p3'
        x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' hpoints h11 h22 h33 h44 h55 h66) x := by
  let r := mckayWormaldTSwitching q x.p1 x.p1' x.p2 x.p2' x.p3 x.p3'
    x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' hpoints h11 h22 h33 h44 h55 h66
  have hcross (i : Fin 12) :
      r.1 (mckayWormaldTSwitchingPointMap
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' i) =
        mckayWormaldTSwitchingPointMap
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
          (mckayWormaldTSwitchingNewIndex i) := by
    simpa [r] using
      (mckayWormaldTSwitching_apply_points q
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
        hpoints h11 h22 h33 h44 h55 h66 i)
  have hr14 : r.1 x.p1 = x.p4 := by
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingNewIndex] using hcross 0
  have hr25 : r.1 x.p2 = x.p5 := by
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingNewIndex] using hcross 2
  have hr36 : r.1 x.p3 = x.p6 := by
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingNewIndex] using hcross 4
  have hr1'4' : r.1 x.p1' = x.p4' := by
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingNewIndex] using hcross 1
  have hr2'5' : r.1 x.p2' = x.p5' := by
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingNewIndex] using hcross 3
  have hr3'6' : r.1 x.p3' = x.p6' := by
    simpa [mckayWormaldTSwitchingPointMap, mckayWormaldTSwitchingNewIndex] using hcross 5
  have hmult :
      pairingCellMultiplicity r x.p1.1 x.p4.1 =
          pairingCellMultiplicity q x.p1.1 x.p4.1 + 1 ∧
        pairingCellMultiplicity r x.p1'.1 x.p4'.1 =
          pairingCellMultiplicity q x.p1'.1 x.p4'.1 + 1 ∧
        pairingCellMultiplicity r x.p1.1 x.p5.1 =
          pairingCellMultiplicity q x.p1.1 x.p5.1 + 1 ∧
        pairingCellMultiplicity r x.p1'.1 x.p5'.1 =
          pairingCellMultiplicity q x.p1'.1 x.p5'.1 + 1 ∧
        pairingCellMultiplicity r x.p1.1 x.p6.1 =
          pairingCellMultiplicity q x.p1.1 x.p6.1 + 1 ∧
        pairingCellMultiplicity r x.p1'.1 x.p6'.1 =
          pairingCellMultiplicity q x.p1'.1 x.p6'.1 + 1 := by
    simpa [r] using
      (mckayWormaldTSwitching_newCellMultiplicity_add_one q
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
        hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells)
  have hcenter : pairingCellMultiplicity r x.p1.1 x.p1'.1 = 0 := by
    have h' : pairingCellMultiplicity r x.p1.1 x.p1'.1 + 3 =
        pairingCellMultiplicity q x.p1.1 x.p1'.1 := by
      simpa [r, mckayWormaldTSwitching] using
        (mckayWormaldTSwitching_tripleCellMultiplicity_add_three q
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
          hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells)
    omega
  have hleaf :
      pairingCellMultiplicity r x.p4.1 x.p4'.1 + 1 =
          pairingCellMultiplicity q x.p4.1 x.p4'.1 ∧
        pairingCellMultiplicity r x.p5.1 x.p5'.1 + 1 =
          pairingCellMultiplicity q x.p5.1 x.p5'.1 ∧
        pairingCellMultiplicity r x.p6.1 x.p6'.1 + 1 =
          pairingCellMultiplicity q x.p6.1 x.p6'.1 := by
    simpa [r] using
      (mckayWormaldTSwitching_oldCellMultiplicity_sub_one q
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
        hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells)
  have hm44 : pairingCellMultiplicity r x.p4.1 x.p4'.1 = 0 := by
    omega
  have hm55 : pairingCellMultiplicity r x.p5.1 x.p5'.1 = 0 := by
    omega
  have hm66 : pairingCellMultiplicity r x.p6.1 x.p6'.1 = 0 := by
    omega
  have hm14 : pairingCellMultiplicity r x.p1.1 x.p4.1 = 1 := by
    omega
  have hm1'4' : pairingCellMultiplicity r x.p1'.1 x.p4'.1 = 1 := by
    omega
  have hm15 : pairingCellMultiplicity r x.p1.1 x.p5.1 = 1 := by
    omega
  have hm1'5' : pairingCellMultiplicity r x.p1'.1 x.p5'.1 = 1 := by
    omega
  have hm16 : pairingCellMultiplicity r x.p1.1 x.p6.1 = 1 := by
    omega
  have hm1'6' : pairingCellMultiplicity r x.p1'.1 x.p6'.1 = 1 := by
    omega
  change
    Function.Injective
        (mckayWormaldTSwitchingPointMap
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6') ∧
      r.1 x.p1 = x.p4 ∧ r.1 x.p2 = x.p5 ∧ r.1 x.p3 = x.p6 ∧
      r.1 x.p1' = x.p4' ∧ r.1 x.p2' = x.p5' ∧ r.1 x.p3' = x.p6' ∧
      x.p2.1 = x.p1.1 ∧ x.p3.1 = x.p1.1 ∧
      x.p2'.1 = x.p1'.1 ∧ x.p3'.1 = x.p1'.1 ∧
      mckayWormaldTSwitchingEightCellsDistinct
        x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' ∧
      pairingCellMultiplicity r x.p1.1 x.p1'.1 = 0 ∧
      pairingCellMultiplicity r x.p4.1 x.p4'.1 = 0 ∧
      pairingCellMultiplicity r x.p5.1 x.p5'.1 = 0 ∧
      pairingCellMultiplicity r x.p6.1 x.p6'.1 = 0 ∧
      pairingCellMultiplicity r x.p1.1 x.p4.1 = 1 ∧
      pairingCellMultiplicity r x.p1'.1 x.p4'.1 = 1 ∧
      pairingCellMultiplicity r x.p1.1 x.p5.1 = 1 ∧
      pairingCellMultiplicity r x.p1'.1 x.p5'.1 = 1 ∧
      pairingCellMultiplicity r x.p1.1 x.p6.1 = 1 ∧
      pairingCellMultiplicity r x.p1'.1 x.p6'.1 = 1
  exact ⟨hpoints, hr14, hr25, hr36, hr1'4', hr2'5', hr3'6', hA2, hA3,
    hA'2, hA'3, hcells, hcenter, hm44, hm55, hm66, hm14, hm1'4', hm15,
    hm1'5', hm16, hm1'6'⟩

set_option maxHeartbeats 1000000 in
/-- If `x` is a valid `t`-switching of `q`, then `x` is a valid inverse switching of the switched
pairing. -/
theorem mckayWormaldTSwitching_forwardPredicate_implies_reversePredicate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingForwardPredicate q x) :
    mckayWormaldTSwitchingReversePredicate
      (mckayWormaldTSwitchingForwardOutput q x hx) x := by
  rcases hx with ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3,
    hA'2, hA'3, hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq,
    hA5q, hA5primeq, hA6q, hA6primeq⟩
  simpa [mckayWormaldTSwitchingForwardOutput] using
    (mckayWormaldTSwitching_forwardConditions_imply_reversePredicate
      q x hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
      hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq)

/-- Pairs `(q, x)` of a pairing and a valid `t`-switching of it. -/
def mckayWormaldTSwitchingForwardWitness (n d : ℕ) :=
  Σ q : FinitePairingOn (Fin n × Fin d),
    {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingForwardPredicate q x}

/-- Pairs `(r, x)` of a pairing and a valid inverse `t`-switching of it. -/
def mckayWormaldTSwitchingReverseWitness (n d : ℕ) :=
  Σ r : FinitePairingOn (Fin n × Fin d),
    {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingReversePredicate r x}

/-- Apply the switching, keeping the label: `(q, x) ↦ (switched pairing, x)`. -/
def mckayWormaldTSwitchingForwardWitnessMap {n d : ℕ} :
    mckayWormaldTSwitchingForwardWitness n d →
      mckayWormaldTSwitchingReverseWitness n d :=
  fun z =>
    ⟨mckayWormaldTSwitchingForwardOutput z.1 z.2.1 z.2.2,
      ⟨z.2.1,
        mckayWormaldTSwitching_forwardPredicate_implies_reversePredicate
          z.1 z.2.1 z.2.2⟩⟩

/-- Apply the inverse switching, keeping the label: `(r, x) ↦ (restored pairing, x)`. -/
def mckayWormaldTSwitchingReverseWitnessMap {n d : ℕ} :
    mckayWormaldTSwitchingReverseWitness n d →
      mckayWormaldTSwitchingForwardWitness n d :=
  fun z =>
    ⟨mckayWormaldTSwitchingReverseOutput z.1 z.2.1 z.2.2,
      ⟨z.2.1,
        mckayWormaldTSwitching_reversePredicate_implies_forwardPredicate
          z.1 z.2.1 z.2.2⟩⟩

set_option maxHeartbeats 1000000 in
/-- The inverse switching with the same label undoes a `t`-switching. -/
theorem mckayWormaldTSwitching_forwardOutput_reverseOutput
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingForwardPredicate q x) :
    mckayWormaldTSwitchingReverseOutput
        (mckayWormaldTSwitchingForwardOutput q x hx) x
        (mckayWormaldTSwitching_forwardPredicate_implies_reversePredicate q x hx) = q := by
  let P := mckayWormaldTSwitchingPointMap
    x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
  let R := mckayWormaldTSwitchingPointMap
    x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
  have hP : Function.Injective P := by
    simpa [P] using hx.1
  have hold : ∀ i, q.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw q
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
        hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
        hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1)
  have hR : Function.Injective R := by
    simpa [R] using (mckayWormaldTSwitching_reorderedPointMap_injective hP)
  have hRold : ∀ i,
      (mckayWormaldTSwitchingOnMap q P hP hold).1 (R i) =
        R (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P, R, mckayWormaldTSwitching] using
      (mckayWormaldTSwitching_reorderedOldPairLaw q
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
        hx.1 hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
        hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1)
  have hrepr : ∀ i, R i = P (mckayWormaldTSwitchingReverseIndex i) := by
    intro i
    simpa [P, R] using
      (mckayWormaldTSwitching_reorderedPointMap_apply
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' i)
  simpa [mckayWormaldTSwitchingForwardOutput,
    mckayWormaldTSwitchingReverseOutput, mckayWormaldTSwitching, P, R] using
    (mckayWormaldTSwitching_inverse q P R hP hold hR hRold hrepr)

set_option maxHeartbeats 1000000 in
/-- A `t`-switching with the same label undoes an inverse switching. -/
theorem mckayWormaldTSwitching_reverseOutput_forwardOutput
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingReversePredicate r x) :
    mckayWormaldTSwitchingForwardOutput
        (mckayWormaldTSwitchingReverseOutput r x hx) x
        (mckayWormaldTSwitching_reversePredicate_implies_forwardPredicate r x hx) = r := by
  let P := mckayWormaldTSwitchingPointMap
    x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
  let R := mckayWormaldTSwitchingPointMap
    x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
  have hP : Function.Injective P := by
    simpa [P] using (mckayWormaldTSwitching_reorderedPointMap_injective hx.1)
  have hold : ∀ i, r.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw r
        x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
        hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
        hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1)
  have hR : Function.Injective R := by
    simpa [R] using hx.1
  have hRold : ∀ i,
      (mckayWormaldTSwitchingOnMap r P hP hold).1 (R i) =
        R (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P, R, mckayWormaldTSwitching] using
      (mckayWormaldTSwitching_reorderedOldPairLaw r
        x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
        hP hx.2.1 hx.2.2.1 hx.2.2.2.1 hx.2.2.2.2.1
        hx.2.2.2.2.2.1 hx.2.2.2.2.2.2.1)
  have hrepr : ∀ i, R i = P (mckayWormaldTSwitchingReverseIndex i) := by
    intro i
    have h := mckayWormaldTSwitching_reorderedPointMap_apply
      x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
      i
    simpa [P, R] using h
  simpa [mckayWormaldTSwitchingForwardOutput,
    mckayWormaldTSwitchingReverseOutput, mckayWormaldTSwitching, P, R] using
    (mckayWormaldTSwitching_inverse r P R hP hold hR hRold hrepr)

/-- Valid `t`-switchings and valid inverse `t`-switchings are in bijection, keeping the label. -/
noncomputable def mckayWormaldTSwitchingForwardReverseWitnessEquiv (n d : ℕ) :
    mckayWormaldTSwitchingForwardWitness n d ≃
      mckayWormaldTSwitchingReverseWitness n d where
  toFun := mckayWormaldTSwitchingForwardWitnessMap
  invFun := mckayWormaldTSwitchingReverseWitnessMap
  left_inv := by
    rintro ⟨q, ⟨x, hx⟩⟩
    have hq := mckayWormaldTSwitching_forwardOutput_reverseOutput q x hx
    dsimp [mckayWormaldTSwitchingForwardWitnessMap,
      mckayWormaldTSwitchingReverseWitnessMap]
    apply Sigma.subtype_ext
    · exact hq
    · rfl
  right_inv := by
    rintro ⟨r, ⟨x, hx⟩⟩
    have hr := mckayWormaldTSwitching_reverseOutput_forwardOutput r x hx
    dsimp [mckayWormaldTSwitchingForwardWitnessMap,
      mckayWormaldTSwitchingReverseWitnessMap]
    apply Sigma.subtype_ext
    · exact hr
    · rfl

set_option maxHeartbeats 1000000 in
/-- The inverse switching of a truncated pairing is truncated. -/
theorem mckayWormaldTSwitching_reverse_truncated
    {n d : ℕ}
    (r : FinitePairingOn (Fin n × Fin d))
    (hr : mckayWormaldTruncated r)
    (x : mckayWormaldTSwitchingLabel n d)
    (hx : mckayWormaldTSwitchingReversePredicate r x) :
    mckayWormaldTruncated
      (mckayWormaldTSwitchingReverseOutput r x hx) := by
  rcases hx with ⟨hpoints, hr14, hr25, hr36, hr1'4', hr2'5', hr3'6',
    hA2, hA3, hA'2, hA'3, hcells, hAA0, h44_0, h55_0, h66_0,
    hA4_1, hA4prime_1, hA5_1, hA5prime_1, hA6_1, hA6prime_1⟩
  let P := mckayWormaldTSwitchingPointMap
    x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
  let C := mckayWormaldTSwitchingCellMap
    x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
  let S : Fin 12 → Fin 8 := ![0, 2, 0, 4, 0, 6, 1, 3, 1, 5, 1, 7]
  let O : Fin 12 → Fin 8 := ![2, 0, 4, 0, 6, 0, 3, 1, 5, 1, 7, 1]
  let N : Fin 12 → Fin 8 := ![1, 3, 1, 5, 1, 7, 0, 2, 0, 4, 0, 6]
  have hPinj : Function.Injective P := by
    simpa [P] using
      (mckayWormaldTSwitching_reorderedPointMap_injective hpoints)
  have hold : ∀ i, r.1 (P i) = P (mckayWormaldTSwitchingOldIndex i) := by
    simpa [P] using
      (mckayWormaldTSwitchingOldPairLaw r
        x.p1 x.p4 x.p2 x.p5 x.p3 x.p6 x.p1' x.p4' x.p2' x.p5' x.p3' x.p6'
        hr14 hr25 hr36 hr1'4' hr2'5' hr3'6')
  let s := mckayWormaldTSwitchingOnMap r P hPinj hold
  change mckayWormaldTruncated s
  have hCinj : Function.Injective C := by
    simpa [C, mckayWormaldTSwitchingCellMap,
      mckayWormaldTSwitchingEightCellsDistinct] using hcells
  have hPcell (i : Fin 12) : (P i).1 = C (S i) := by
    fin_cases i <;>
      simp [P, C, S, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingCellMap, hA2, hA3, hA'2, hA'3]
  have hSO (i : Fin 12) : S (mckayWormaldTSwitchingOldIndex i) = O i := by
    fin_cases i <;> rfl
  have hSN (i : Fin 12) : S (mckayWormaldTSwitchingNewIndex i) = N i := by
    fin_cases i <;> rfl
  have hPoldcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingOldIndex i)).1 = C (O i) := by
    rw [hPcell, hSO]
  have hPnewcell (i : Fin 12) :
      (P (mckayWormaldTSwitchingNewIndex i)).1 = C (N i) := by
    rw [hPcell, hSN]
  have hsourceIndex (i j : Fin 12) (heq : (P j).1 = (P i).1) :
      S j = S i := by
    apply hCinj
    exact (hPcell j).symm.trans (heq.trans (hPcell i))
  have hmult_of_not_bad (u v : Fin n) (hnot : ¬ ∃ i : Fin 12,
      (P i).1 = u ∧
        ((P (mckayWormaldTSwitchingOldIndex i)).1 = v ∨
          (P (mckayWormaldTSwitchingNewIndex i)).1 = v)) :
      pairingCellMultiplicity s u v = pairingCellMultiplicity r u v := by
    simpa [s] using
      (mckayWormaldTSwitching_pairingCellMultiplicity_eq_of_cell_pair_untouched
        r P hPinj hold u v
        (fun i hi => by
          intro hv
          exact hnot ⟨i, hi, Or.inl hv⟩)
        (fun i hi => by
          intro hv
          exact hnot ⟨i, hi, Or.inr hv⟩))
  have hcenter : pairingCellMultiplicity s x.p1.1 x.p1'.1 = 3 := by
    have h' : pairingCellMultiplicity s x.p1.1 x.p1'.1 =
        pairingCellMultiplicity r x.p1.1 x.p1'.1 + 3 := by
      simpa [s, P] using
        (mckayWormaldTSwitching_reverseStarCellMultiplicity_add_three r
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
          hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6'
          hA2 hA3 hA'2 hA'3 hcells)
    omega
  have hcenter' : pairingCellMultiplicity s x.p1'.1 x.p1.1 = 3 := by
    rw [mckayWormald_pairingCellMultiplicity_comm s]
    exact hcenter
  have hleaf :
      pairingCellMultiplicity s x.p4.1 x.p4'.1 = 1 ∧
        pairingCellMultiplicity s x.p5.1 x.p5'.1 = 1 ∧
        pairingCellMultiplicity s x.p6.1 x.p6'.1 = 1 := by
    have h' := mckayWormaldTSwitching_reverseLeafCellMultiplicity_add_one r
      x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
      hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6'
      hA2 hA3 hA'2 hA'3 hcells
    simpa [s, P] using And.intro
      (by omega)
      (And.intro (by omega) (by omega))
  have hleaf' :
      pairingCellMultiplicity s x.p4'.1 x.p4.1 = 1 ∧
        pairingCellMultiplicity s x.p5'.1 x.p5.1 = 1 ∧
        pairingCellMultiplicity s x.p6'.1 x.p6.1 = 1 := by
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hleaf.1
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hleaf.2.1
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hleaf.2.2
  have hcross :
      pairingCellMultiplicity s x.p1.1 x.p4.1 = 0 ∧
        pairingCellMultiplicity s x.p1'.1 x.p4'.1 = 0 ∧
        pairingCellMultiplicity s x.p1.1 x.p5.1 = 0 ∧
        pairingCellMultiplicity s x.p1'.1 x.p5'.1 = 0 ∧
        pairingCellMultiplicity s x.p1.1 x.p6.1 = 0 ∧
        pairingCellMultiplicity s x.p1'.1 x.p6'.1 = 0 := by
    have h' := mckayWormaldTSwitching_reverseCrossCellMultiplicity_sub_one r
      x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
      hpoints hr14 hr25 hr36 hr1'4' hr2'5' hr3'6'
      hA2 hA3 hA'2 hA'3 hcells
    simpa [s, P] using And.intro
      (by omega)
      (And.intro (by omega)
        (And.intro (by omega)
          (And.intro (by omega)
            (And.intro (by omega) (by omega)))))
  have hcross' :
      pairingCellMultiplicity s x.p4.1 x.p1.1 = 0 ∧
        pairingCellMultiplicity s x.p4'.1 x.p1'.1 = 0 ∧
        pairingCellMultiplicity s x.p5.1 x.p1.1 = 0 ∧
        pairingCellMultiplicity s x.p5'.1 x.p1'.1 = 0 ∧
        pairingCellMultiplicity s x.p6.1 x.p1.1 = 0 ∧
        pairingCellMultiplicity s x.p6'.1 x.p1'.1 = 0 := by
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hcross.1
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hcross.2.1
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hcross.2.2.1
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hcross.2.2.2.1
    constructor
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hcross.2.2.2.2.1
    · rw [mckayWormald_pairingCellMultiplicity_comm s]
      exact hcross.2.2.2.2.2
  have hsource_old_ne (i : Fin 12) : S i ≠ O i := by
    fin_cases i <;> simp [S, O]
  have hsource_new_ne (i : Fin 12) : S i ≠ N i := by
    fin_cases i <;> simp [S, N]
  have hbad_not_diag (u : Fin n) (h : ∃ i : Fin 12,
      (P i).1 = u ∧
        ((P (mckayWormaldTSwitchingOldIndex i)).1 = u ∨
          (P (mckayWormaldTSwitchingNewIndex i)).1 = u)) : False := by
    rcases h with ⟨i, hu, hv⟩
    rcases hv with hv | hv
    · apply hsource_old_ne i
      apply hCinj
      exact (hPcell i).symm.trans ((hu.trans hv.symm).trans (hPoldcell i))
    · apply hsource_new_ne i
      apply hCinj
      exact (hPcell i).symm.trans ((hu.trans hv.symm).trans (hPnewcell i))
  have hbad_values_le_three (u v : Fin n) (h : ∃ i : Fin 12,
      (P i).1 = u ∧
        ((P (mckayWormaldTSwitchingOldIndex i)).1 = v ∨
          (P (mckayWormaldTSwitchingNewIndex i)).1 = v)) :
      pairingCellMultiplicity s u v ≤ 3 := by
    rcases h with ⟨i, hu, hv⟩
    fin_cases i <;>
      rcases hv with hv | hv <;>
      simp [P, mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingOldIndex, mckayWormaldTSwitchingNewIndex,
        hA2, hA3, hA'2, hA'3] at hu hv <;>
      subst u <;> subst v <;>
      omega
  unfold mckayWormaldTruncated at ⊢
  constructor
  · intro u
    by_cases hbad : ∃ i : Fin 12,
        (P i).1 = u ∧
          ((P (mckayWormaldTSwitchingOldIndex i)).1 = u ∨
            (P (mckayWormaldTSwitchingNewIndex i)).1 = u)
    · exact False.elim (hbad_not_diag u hbad)
    · rw [hmult_of_not_bad u u hbad]
      exact hr.1 u
  · intro u v huv
    by_cases hbad : ∃ i : Fin 12,
        (P i).1 = u ∧
          ((P (mckayWormaldTSwitchingOldIndex i)).1 = v ∨
            (P (mckayWormaldTSwitchingNewIndex i)).1 = v)
    · exact hbad_values_le_three u v hbad
    · rw [hmult_of_not_bad u v hbad]
      exact hr.2 u v huv

/-- Pairs `(q, x)` of a truncated pairing and a valid `t`-switching of it. -/
def mckayWormaldTSwitchingTruncatedForwardWitness (n d : ℕ) :=
  Σ q : mckayWormaldTruncatedCarrier n d,
    {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingForwardPredicate q.1 x}

/-- Pairs `(r, x)` of a truncated pairing and a valid inverse `t`-switching of it. -/
def mckayWormaldTSwitchingTruncatedReverseWitness (n d : ℕ) :=
  Σ r : mckayWormaldTruncatedCarrier n d,
    {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingReversePredicate r.1 x}

/-- Apply the switching to a truncated pairing, keeping the label. -/
def mckayWormaldTSwitchingTruncatedForwardWitnessMap {n d : ℕ} :
    mckayWormaldTSwitchingTruncatedForwardWitness n d →
      mckayWormaldTSwitchingTruncatedReverseWitness n d := by
  intro z
  rcases z with ⟨q, ⟨x, hx⟩⟩
  let hq' : mckayWormaldTruncated
      (mckayWormaldTSwitchingForwardOutput q.1 x hx) := by
    rcases hx with ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3,
      hA'2, hA'3, hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq,
      hA5q, hA5primeq, hA6q, hA6primeq⟩
    exact mckayWormaldTSwitching_truncated q.1 q.2
      x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
      hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
      hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq
  exact
    ⟨⟨mckayWormaldTSwitchingForwardOutput q.1 x hx, hq'⟩,
      ⟨x, mckayWormaldTSwitching_forwardPredicate_implies_reversePredicate
        q.1 x hx⟩⟩

/-- Apply the inverse switching to a truncated pairing, keeping the label. -/
def mckayWormaldTSwitchingTruncatedReverseWitnessMap {n d : ℕ} :
    mckayWormaldTSwitchingTruncatedReverseWitness n d →
      mckayWormaldTSwitchingTruncatedForwardWitness n d := by
  intro z
  rcases z with ⟨r, ⟨x, hx⟩⟩
  let hr' : mckayWormaldTruncated
      (mckayWormaldTSwitchingReverseOutput r.1 x hx) := by
    exact mckayWormaldTSwitching_reverse_truncated r.1 r.2 x hx
  exact
    ⟨⟨mckayWormaldTSwitchingReverseOutput r.1 x hx, hr'⟩,
      ⟨x, mckayWormaldTSwitching_reversePredicate_implies_forwardPredicate
        r.1 x hx⟩⟩

/-- The bijection between forward and inverse `t`-switchings, restricted to truncated pairings. -/
noncomputable def mckayWormaldTSwitchingTruncatedForwardReverseWitnessEquiv (n d : ℕ) :
    mckayWormaldTSwitchingTruncatedForwardWitness n d ≃
      mckayWormaldTSwitchingTruncatedReverseWitness n d where
  toFun := mckayWormaldTSwitchingTruncatedForwardWitnessMap
  invFun := mckayWormaldTSwitchingTruncatedReverseWitnessMap
  left_inv := by
    rintro ⟨q, ⟨x, hx⟩⟩
    rcases hx with ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3,
      hA'2, hA'3, hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq,
      hA5q, hA5primeq, hA6q, hA6primeq⟩
    let hforward : mckayWormaldTSwitchingForwardPredicate q.1 x :=
      ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3, hA'2, hA'3,
        hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq, hA5q, hA5primeq,
        hA6q, hA6primeq⟩
    have hq := mckayWormaldTSwitching_forwardOutput_reverseOutput q.1 x hforward
    dsimp [mckayWormaldTSwitchingTruncatedForwardWitnessMap,
      mckayWormaldTSwitchingTruncatedReverseWitnessMap, hforward]
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact hq
    · rfl
  right_inv := by
    rintro ⟨r, ⟨x, hx⟩⟩
    rcases hx with ⟨hpoints, hr14, hr25, hr36, hr1'4', hr2'5', hr3'6',
      hA2, hA3, hA'2, hA'3, hcells, hAA0, h44_0, h55_0, h66_0,
      hA4_1, hA4prime_1, hA5_1, hA5prime_1, hA6_1, hA6prime_1⟩
    let hreverse : mckayWormaldTSwitchingReversePredicate r.1 x :=
      ⟨hpoints, hr14, hr25, hr36, hr1'4', hr2'5', hr3'6', hA2, hA3,
        hA'2, hA'3, hcells, hAA0, h44_0, h55_0, h66_0, hA4_1,
        hA4prime_1, hA5_1, hA5prime_1, hA6_1, hA6prime_1⟩
    have hr := mckayWormaldTSwitching_reverseOutput_forwardOutput r.1 x hreverse
    dsimp [mckayWormaldTSwitchingTruncatedForwardWitnessMap,
      mckayWormaldTSwitchingTruncatedReverseWitnessMap, hreverse]
    apply Sigma.subtype_ext
    · apply Subtype.ext
      exact hr
    · rfl

set_option maxHeartbeats 1000000 in
/-- Switching maps a pairing of class `i` to one of class `mckayWormaldClassIndexTriplePred i`. -/
theorem mckayWormaldTSwitchingTruncatedForwardWitnessMap_classIndex
    {n d : ℕ}
    (z : mckayWormaldTSwitchingTruncatedForwardWitness n d) :
    mckayWormaldClassIndexOf
        (mckayWormaldTSwitchingTruncatedForwardWitnessMap z).1 =
      mckayWormaldClassIndexTriplePred (mckayWormaldClassIndexOf z.1) := by
  rcases z with ⟨q, ⟨x, hx⟩⟩
  rcases hx with ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3,
    hA'2, hA'3, hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq,
    hA5q, hA5primeq, hA6q, hA6primeq⟩
  let hforward : mckayWormaldTSwitchingForwardPredicate q.1 x :=
    ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3, hA'2, hA'3,
      hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq, hA5q, hA5primeq,
      hA6q, hA6primeq⟩
  have hclass := mckayWormaldTSwitching_classIndex_eq_triplePred
    q.1 q.2 x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5'
    x.p6 x.p6' hpoints h11 h22 h33 h44 h55 h66 hA2 hA3 hA'2 hA'3 hcells
    hAAq h44q h55q h66q hA4q hA4primeq hA5q hA5primeq hA6q hA6primeq
  simpa [mckayWormaldTSwitchingTruncatedForwardWitnessMap,
    mckayWormaldTSwitchingForwardOutput, hforward,
    mckayWormaldClassIndexOf] using hclass

/-- The `t`-switchings `(q, x)` whose pairing `q` lies in class `i`. -/
def mckayWormaldTSwitchingTruncatedForwardClassFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :=
  {z : mckayWormaldTSwitchingTruncatedForwardWitness n d //
    mckayWormaldClassIndexOf z.1 = i}

/-- The inverse `t`-switchings `(r, x)` whose pairing `r` lies in class `i`. -/
def mckayWormaldTSwitchingTruncatedReverseClassFiber
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :=
  {z : mckayWormaldTSwitchingTruncatedReverseWitness n d //
    mckayWormaldClassIndexOf z.1 = i}

noncomputable instance mckayWormaldTSwitchingTruncatedForwardClassFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldTSwitchingTruncatedForwardClassFiber i) :=
  by
    classical
    unfold mckayWormaldTSwitchingTruncatedForwardClassFiber
    unfold mckayWormaldTSwitchingTruncatedForwardWitness
    infer_instance

noncomputable instance mckayWormaldTSwitchingTruncatedReverseClassFiberFintype
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    Fintype (mckayWormaldTSwitchingTruncatedReverseClassFiber i) :=
  by
    classical
    unfold mckayWormaldTSwitchingTruncatedReverseClassFiber
    unfold mckayWormaldTSwitchingTruncatedReverseWitness
    infer_instance

/-- Switching maps the `t`-switchings of class `i` to inverse switchings of class
`mckayWormaldClassIndexTriplePred i`. -/
def mckayWormaldTSwitchingTruncatedForwardClassFiberMap
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldTSwitchingTruncatedForwardClassFiber i →
      mckayWormaldTSwitchingTruncatedReverseClassFiber
        (mckayWormaldClassIndexTriplePred i) := by
  intro z
  exact
    ⟨mckayWormaldTSwitchingTruncatedForwardWitnessMap z.1,
      (mckayWormaldTSwitchingTruncatedForwardWitnessMap_classIndex z.1).trans
        (congrArg mckayWormaldClassIndexTriplePred z.2)⟩

set_option maxHeartbeats 1000000 in
/-- If class `i` has at least one triple link, the inverse switching maps inverse switchings of
class `mckayWormaldClassIndexTriplePred i` to pairings of class `i`. -/
theorem mckayWormaldTSwitchingTruncatedReverseWitnessMap_classIndex
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.2.1)
    (z : mckayWormaldTSwitchingTruncatedReverseClassFiber
      (mckayWormaldClassIndexTriplePred i)) :
    mckayWormaldClassIndexOf
        (mckayWormaldTSwitchingTruncatedReverseWitnessMap z.1).1 = i := by
  let y := mckayWormaldTSwitchingTruncatedReverseWitnessMap z.1
  have htriple_pos : 0 < mckayWormaldTripleLinkCount y.1.1 := by
    rcases y.2.2 with ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3,
      hA'2, hA'3, hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq,
      hA5q, hA5primeq, hA6q, hA6primeq⟩
    have hcell_ne : y.2.1.p1.1 ≠ y.2.1.p1'.1 := by
      intro heq
      apply (mckayWormaldTSwitchingEightCellsDistinct_ne hcells
        (by decide : (0 : Fin 8) ≠ 1))
      simpa [mckayWormaldTSwitchingCellMap] using heq
    rcases lt_or_gt_of_ne hcell_ne with hlt | hgt
    · have hmem : (y.2.1.p1.1, y.2.1.p1'.1) ∈
          mckayWormaldTripleLinkFinset y.1.1 := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hlt, hAAq⟩
      unfold mckayWormaldTripleLinkCount
      exact Finset.card_pos.mpr ⟨_, hmem⟩
    · have hAAq' : pairingCellMultiplicity y.1.1 y.2.1.p1'.1 y.2.1.p1.1 = 3 := by
        rw [mckayWormald_pairingCellMultiplicity_comm]
        exact hAAq
      have hmem : (y.2.1.p1'.1, y.2.1.p1.1) ∈
          mckayWormaldTripleLinkFinset y.1.1 := by
        simp only [mckayWormaldTripleLinkFinset, Finset.mem_filter,
          Finset.mem_univ, true_and]
        exact ⟨hgt, hAAq'⟩
      unfold mckayWormaldTripleLinkCount
      exact Finset.card_pos.mpr ⟨_, hmem⟩
  have hglobal :
      mckayWormaldTSwitchingTruncatedForwardWitnessMap y = z.1 := by
    exact (mckayWormaldTSwitchingTruncatedForwardReverseWitnessEquiv n d).apply_symm_apply z.1
  have hpred :
      mckayWormaldClassIndexTriplePred (mckayWormaldClassIndexOf y.1) =
        mckayWormaldClassIndexTriplePred i := by
    calc
      mckayWormaldClassIndexTriplePred (mckayWormaldClassIndexOf y.1) =
          mckayWormaldClassIndexOf
            (mckayWormaldTSwitchingTruncatedForwardWitnessMap y).1 :=
        (mckayWormaldTSwitchingTruncatedForwardWitnessMap_classIndex y).symm
      _ = mckayWormaldClassIndexOf z.1.1 := by
        exact congrArg (fun w : mckayWormaldTSwitchingTruncatedReverseWitness n d =>
          mckayWormaldClassIndexOf w.1) hglobal
      _ = mckayWormaldClassIndexTriplePred i := z.2
  change mckayWormaldClassIndexOf y.1 = i
  apply Prod.ext
  · apply Fin.ext
    have h := congrArg
      (fun k : mckayWormaldClassIndex n d => k.1.1) hpred
    simpa [mckayWormaldClassIndexTriplePred] using h
  · apply Prod.ext
    · apply Fin.ext
      have h := congrArg
        (fun k : mckayWormaldClassIndex n d => k.2.1.1) hpred
      simpa [mckayWormaldClassIndexTriplePred] using h
    · apply Fin.ext
      have h := congrArg
        (fun k : mckayWormaldClassIndex n d => k.2.2.1) hpred
      simp [mckayWormaldClassIndexTriplePred, mckayWormaldClassIndexOf] at h
      have hi' : 0 < (i.2.2.1 : ℕ) := by
        simpa using hi
      have hy' : 0 < ((mckayWormaldClassIndexOf y.1).2.2 : ℕ) := by
        simpa [mckayWormaldClassIndexOf] using htriple_pos
      have hy_eq :
          ((mckayWormaldClassIndexOf y.1).2.2 : ℕ) =
            mckayWormaldTripleLinkCount y.1.1 := by
        rfl
      omega

/-- The inverse switching as a map from inverse switchings of class
`mckayWormaldClassIndexTriplePred i` to `t`-switchings of class `i`, for `0 < t`. -/
def mckayWormaldTSwitchingTruncatedReverseClassFiberMap
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.2.1) :
    mckayWormaldTSwitchingTruncatedReverseClassFiber
        (mckayWormaldClassIndexTriplePred i) →
      mckayWormaldTSwitchingTruncatedForwardClassFiber i := by
  intro z
  exact
    ⟨mckayWormaldTSwitchingTruncatedReverseWitnessMap z.1,
      mckayWormaldTSwitchingTruncatedReverseWitnessMap_classIndex hi z⟩

/-- For `t ≥ 1`, the `t`-switchings of pairings in class `(ℓ, δ, t)` are in bijection with the
inverse `t`-switchings of pairings in class `(ℓ, δ, t - 1)`. -/
noncomputable def mckayWormaldTSwitchingTruncatedAdjacentClassFiberEquiv
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.2.1) :
    mckayWormaldTSwitchingTruncatedForwardClassFiber i ≃
      mckayWormaldTSwitchingTruncatedReverseClassFiber
        (mckayWormaldClassIndexTriplePred i) where
  toFun := mckayWormaldTSwitchingTruncatedForwardClassFiberMap i
  invFun := mckayWormaldTSwitchingTruncatedReverseClassFiberMap hi
  left_inv := by
    intro z
    apply Subtype.ext
    change
      mckayWormaldTSwitchingTruncatedReverseWitnessMap
          (mckayWormaldTSwitchingTruncatedForwardWitnessMap z.1) = z.1
    exact
      (mckayWormaldTSwitchingTruncatedForwardReverseWitnessEquiv n d).left_inv z.1
  right_inv := by
    intro z
    apply Subtype.ext
    change
      mckayWormaldTSwitchingTruncatedForwardWitnessMap
          (mckayWormaldTSwitchingTruncatedReverseWitnessMap z.1) = z.1
    exact
      (mckayWormaldTSwitchingTruncatedForwardReverseWitnessEquiv n d).right_inv z.1

/-- For `t ≥ 1`, there are as many `t`-switchings from class `(ℓ, δ, t)` as inverse switchings from
class `(ℓ, δ, t - 1)`. -/
theorem mckayWormaldTSwitchingTruncatedAdjacentClassFiber_card_eq
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.2.1) :
    Fintype.card (mckayWormaldTSwitchingTruncatedForwardClassFiber i) =
      Fintype.card (mckayWormaldTSwitchingTruncatedReverseClassFiber
        (mckayWormaldClassIndexTriplePred i)) :=
  Fintype.card_congr (mckayWormaldTSwitchingTruncatedAdjacentClassFiberEquiv hi)

/-- The `t`-switchings of class `i`, regrouped by their pairing. -/
def mckayWormaldTSwitchingTruncatedForwardClassFiberSigmaEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldTSwitchingTruncatedForwardClassFiber i ≃
      Σ p : mckayWormaldConfigurationClass i,
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate p.1.1 x} := by
  refine
    { toFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rfl
  · intro z
    rfl

/-- The inverse `t`-switchings of class `i`, regrouped by their pairing. -/
def mckayWormaldTSwitchingTruncatedReverseClassFiberSigmaEquiv
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    mckayWormaldTSwitchingTruncatedReverseClassFiber i ≃
      Σ q : mckayWormaldConfigurationClass i,
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q.1.1 x} := by
  refine
    { toFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      invFun := fun z => ⟨⟨z.1.1, z.2⟩, z.1.2⟩
      left_inv := ?_
      right_inv := ?_ }
  · intro z
    rfl
  · intro z
    rfl

/-- Double counting: for `t ≥ 1`, the number of `t`-switchings summed over `C_{ℓ,δ,t}` equals the
number of inverse `t`-switchings summed over `C_{ℓ,δ,t-1}`. -/
theorem mckayWormaldTSwitchingTruncated_classFiber_card_eq_sum
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hi : 0 < i.2.2.1) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate p.1.1 x}) =
      ∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexTriplePred i),
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} := by
  have hcard := mckayWormaldTSwitchingTruncatedAdjacentClassFiber_card_eq hi
  rw [Fintype.card_congr
        (mckayWormaldTSwitchingTruncatedForwardClassFiberSigmaEquiv i),
      Fintype.card_congr
        (mckayWormaldTSwitchingTruncatedReverseClassFiberSigmaEquiv
          (mckayWormaldClassIndexTriplePred i))] at hcard
  simpa only [Fintype.card_sigma] using hcard

/-- The choices made in labelling a triple link of `p`: an endpoint `p1` whose pair lies in a triple
link (this fixes the link and its orientation) and a bit ordering the two other points `p2, p3` of
the link at the cell of `p1`. -/
def mckayWormaldTSwitchingTripleLabellingChoice {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  mckayWormaldTripleLinkEndpoint p × Fin 2

noncomputable instance mckayWormaldTSwitchingTripleLabellingChoiceFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldTSwitchingTripleLabellingChoice p) := by
  unfold mckayWormaldTSwitchingTripleLabellingChoice
  infer_instance

/-- There are `12 t` triple labellings, where `t` is the triple-link count. -/
theorem mckayWormaldTSwitchingTripleLabellingChoice_card {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldTSwitchingTripleLabellingChoice p) =
      12 * mckayWormaldTripleLinkCount p := by
  simp only [mckayWormaldTSwitchingTripleLabellingChoice,
    Fintype.card_prod, Fintype.card_fin,
    mckayWormaldTripleLinkEndpoint_card]
  ring

lemma mckayWormaldTSwitching_exists_two_otherTriplePorts
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldTripleLinkEndpoint p) :
    ∃ b c : pairingCellFiber p a.1.1 (p.1 a.1).1,
      b ≠ ⟨a.1.2, rfl⟩ ∧
      c ≠ ⟨a.1.2, rfl⟩ ∧
      b ≠ c := by
  have hcard : Fintype.card
      (pairingCellFiber p a.1.1 (p.1 a.1).1) = 3 := by
    change pairingCellMultiplicity p a.1.1 (p.1 a.1).1 = 3
    exact a.2.2
  let s : Finset (pairingCellFiber p a.1.1 (p.1 a.1).1) := Finset.univ
  have hs_card : s.card = 3 := by
    simpa [s] using hcard
  let a0 : pairingCellFiber p a.1.1 (p.1 a.1).1 := ⟨a.1.2, rfl⟩
  have ha0 : a0 ∈ s := by
    simp [s]
  have hcard_erase : (s.erase a0).card = 2 := by
    have h := Finset.card_erase_of_mem ha0
    omega
  rcases (Finset.card_eq_two.mp hcard_erase) with ⟨b, c, hbc, hs⟩
  have hbmem : b ∈ s.erase a0 := by
    rw [hs]
    simp
  have hcmem : c ∈ s.erase a0 := by
    rw [hs]
    simp
  have hb : b ≠ a0 := (Finset.mem_erase.mp hbmem).1
  have hc : c ≠ a0 := (Finset.mem_erase.mp hcmem).1
  exact ⟨b, c, hb, hc, hbc⟩

lemma mckayWormaldTSwitching_exists_orderedTriplePorts
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldTripleLinkEndpoint p) (bit : Fin 2) :
    ∃ b c : pairingCellFiber p a.1.1 (p.1 a.1).1,
      b ≠ ⟨a.1.2, rfl⟩ ∧
      c ≠ ⟨a.1.2, rfl⟩ ∧
      b ≠ c ∧
      (if bit = 0 then b.1 < c.1 else c.1 < b.1) := by
  rcases mckayWormaldTSwitching_exists_two_otherTriplePorts a with
    ⟨b, c, hb, hc, hbc⟩
  have hport : b.1 ≠ c.1 := by
    intro h
    apply hbc
    exact Subtype.ext h
  rcases lt_or_gt_of_ne hport with hlt | hgt
  · fin_cases bit
    · exact ⟨b, c, hb, hc, hbc, by simpa using hlt⟩
    · exact ⟨c, b, hc, hb, hbc.symm, by simpa using hlt⟩
  · fin_cases bit
    · exact ⟨c, b, hc, hb, hbc.symm, by simpa using hgt⟩
    · exact ⟨b, c, hb, hc, hbc, by simpa using hgt⟩

/-- The ports of `p2` and `p3`: the two points other than `p1` in the cell of `p1` that are paired
into the cell of `p1'`, in increasing port order when `bit = 0` and decreasing order otherwise. -/
noncomputable def mckayWormaldTSwitchingTriplePorts
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldTripleLinkEndpoint p) (bit : Fin 2) :
    pairingCellFiber p a.1.1 (p.1 a.1).1 ×
      pairingCellFiber p a.1.1 (p.1 a.1).1 := by
  let h := mckayWormaldTSwitching_exists_orderedTriplePorts a bit
  exact ⟨Classical.choose h, Classical.choose (Classical.choose_spec h)⟩

lemma mckayWormaldTSwitchingTriplePorts_spec
    {n d : ℕ}
    {p : FinitePairingOn (Fin n × Fin d)}
    (a : mckayWormaldTripleLinkEndpoint p) (bit : Fin 2) :
    (mckayWormaldTSwitchingTriplePorts a bit).1 ≠ ⟨a.1.2, rfl⟩ ∧
    (mckayWormaldTSwitchingTriplePorts a bit).2 ≠ ⟨a.1.2, rfl⟩ ∧
    (mckayWormaldTSwitchingTriplePorts a bit).1 ≠
      (mckayWormaldTSwitchingTriplePorts a bit).2 ∧
    (if bit = 0 then
      (mckayWormaldTSwitchingTriplePorts a bit).1.1 <
        (mckayWormaldTSwitchingTriplePorts a bit).2.1
     else
      (mckayWormaldTSwitchingTriplePorts a bit).2.1 <
        (mckayWormaldTSwitchingTriplePorts a bit).1.1) := by
  simpa [mckayWormaldTSwitchingTriplePorts] using
    (Classical.choose_spec
      (Classical.choose_spec
        (mckayWormaldTSwitching_exists_orderedTriplePorts a bit)))

/-- The raw data of a `t`-switching of `p`: a triple labelling and three single-link endpoints `p4,
p5, p6`. There are `12 t S³` of them, where `S` is the number of single-link endpoints
(`mckayWormaldTSwitchingForwardInitialChoice_card`). -/
def mckayWormaldTSwitchingForwardInitialChoice {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :=
  mckayWormaldTSwitchingTripleLabellingChoice p ×
    (mckayWormaldSingleLinkEndpoint p ×
      (mckayWormaldSingleLinkEndpoint p × mckayWormaldSingleLinkEndpoint p))

noncomputable instance mckayWormaldTSwitchingForwardInitialChoiceFintype
    {n d : ℕ} (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldTSwitchingForwardInitialChoice p) := by
  unfold mckayWormaldTSwitchingForwardInitialChoice
  infer_instance

/-- Reverse the orientation of a triple-link endpoint: replace the point by its mate. -/
noncomputable def mckayWormaldTripleLinkEndpointReverse
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (a : mckayWormaldTripleLinkEndpoint q) :
    mckayWormaldTripleLinkEndpoint q :=
  ⟨q.1 a.1, by
    constructor
    · intro h
      apply a.2.1
      rw [q.property.1] at h
      exact h.symm
    · rw [q.property.1]
      rw [mckayWormald_pairingCellMultiplicity_comm q]
      exact a.2.2⟩

lemma mckayWormaldTripleLinkEndpointReverse_involutive
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (a : mckayWormaldTripleLinkEndpoint q) :
    mckayWormaldTripleLinkEndpointReverse q
        (mckayWormaldTripleLinkEndpointReverse q a) = a := by
  apply Subtype.ext
  exact q.property.1 a.1

/-- Replace a single-link endpoint by its mate. -/
noncomputable def mckayWormaldSingleLinkEndpointReverse
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (a : mckayWormaldSingleLinkEndpoint q) :
    mckayWormaldSingleLinkEndpoint q :=
  ⟨q.1 a.1, by
    constructor
    · intro h
      apply a.2.1
      rw [q.property.1] at h
      exact h.symm
    · rw [q.property.1]
      rw [mckayWormald_pairingCellMultiplicity_comm q]
      exact a.2.2⟩

lemma mckayWormaldSingleLinkEndpointReverse_involutive
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (a : mckayWormaldSingleLinkEndpoint q) :
    mckayWormaldSingleLinkEndpointReverse q
        (mckayWormaldSingleLinkEndpointReverse q a) = a := by
  apply Subtype.ext
  exact q.property.1 a.1

/-- Reverse the orientation of the triple link in a triple labelling, keeping the bit. -/
noncomputable def mckayWormaldTSwitchingTripleLabellingChoiceReverse
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingTripleLabellingChoice q) :
    mckayWormaldTSwitchingTripleLabellingChoice q :=
  (mckayWormaldTripleLinkEndpointReverse q z.1, z.2)

lemma mckayWormaldTSwitchingTripleLabellingChoiceReverse_involutive
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingTripleLabellingChoice q) :
    mckayWormaldTSwitchingTripleLabellingChoiceReverse q
        (mckayWormaldTSwitchingTripleLabellingChoiceReverse q z) = z := by
  apply Prod.ext
  · exact mckayWormaldTripleLinkEndpointReverse_involutive q z.1
  · rfl

/-- Reorient some of the four source links of an initial choice: the flags `rt, r4, r5, r6` say
whether to swap the endpoints of the triple link and of the single links at `p4, p5, p6`. Each such
map is an involution. -/
def mckayWormaldTSwitchingForwardInitialChoiceReorient
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (rt r4 r5 r6 : Bool)
    (z : mckayWormaldTSwitchingForwardInitialChoice q) :
    mckayWormaldTSwitchingForwardInitialChoice q :=
  (if rt then mckayWormaldTSwitchingTripleLabellingChoiceReverse q z.1 else z.1,
    (if r4 then mckayWormaldSingleLinkEndpointReverse q z.2.1 else z.2.1,
      (if r5 then mckayWormaldSingleLinkEndpointReverse q z.2.2.1 else z.2.2.1,
        if r6 then mckayWormaldSingleLinkEndpointReverse q z.2.2.2 else z.2.2.2)))

lemma mckayWormaldTSwitchingForwardInitialChoiceReorient_involutive
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (rt r4 r5 r6 : Bool) :
    Function.Involutive
      (mckayWormaldTSwitchingForwardInitialChoiceReorient q rt r4 r5 r6) := by
  intro z
  cases rt <;> cases r4 <;> cases r5 <;> cases r6 <;>
    cases z <;>
    simp [mckayWormaldTSwitchingForwardInitialChoiceReorient,
      mckayWormaldTSwitchingTripleLabellingChoiceReverse_involutive,
      mckayWormaldSingleLinkEndpointReverse_involutive] <;>
    rfl

/-- The eight cells `v(p1), v(p1'), v(p4), v(p4'), v(p5), v(p5'), v(p6), v(p6')` of an initial
choice, in the order of `mckayWormaldTSwitchingCellMap`. -/
def mckayWormaldTSwitchingInitialCellMap
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) : Fin 8 → Fin n :=
  ![z.1.1.1.1, (q.1 z.1.1.1).1,
    z.2.1.1.1, (q.1 z.2.1.1).1,
    z.2.2.1.1.1, (q.1 z.2.2.1.1).1,
    z.2.2.2.1.1, (q.1 z.2.2.2.1).1]

/-- The 24 pairs of positions among the eight cells that lie in different source links: all 28 pairs
except `(0, 1), (2, 3), (4, 5), (6, 7)`. -/
def mckayWormaldTSwitchingCrossCellPair : Fin 24 → Fin 8 × Fin 8 :=
  ![(0, 2), (0, 3), (0, 4), (0, 5), (0, 6), (0, 7),
    (1, 2), (1, 3), (1, 4), (1, 5), (1, 6), (1, 7),
    (2, 4), (2, 5), (2, 6), (2, 7),
    (3, 4), (3, 5), (3, 6), (3, 7),
    (4, 6), (4, 7), (5, 6), (5, 7)]

/-- The two cells of the `k`-th pair in `mckayWormaldTSwitchingCrossCellPair` coincide. -/
def mckayWormaldTSwitchingCrossCellCollision
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) (k : Fin 24) : Prop :=
  mckayWormaldTSwitchingInitialCellMap q z
      (mckayWormaldTSwitchingCrossCellPair k).1 =
    mckayWormaldTSwitchingInitialCellMap q z
      (mckayWormaldTSwitchingCrossCellPair k).2

/-- Two of the cells `v(p1), v(p4), v(p5), v(p6)` coincide. Every cross collision becomes one of
these after reorienting some source links (`mckayWormaldTSwitching_reorientCrossPair_source`). -/
def mckayWormaldTSwitchingSourceCellCollision
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) : Prop :=
  mckayWormaldTSwitchingInitialCellMap q z 0 =
      mckayWormaldTSwitchingInitialCellMap q z 2 ∨
    mckayWormaldTSwitchingInitialCellMap q z 0 =
      mckayWormaldTSwitchingInitialCellMap q z 4 ∨
    mckayWormaldTSwitchingInitialCellMap q z 0 =
      mckayWormaldTSwitchingInitialCellMap q z 6 ∨
    mckayWormaldTSwitchingInitialCellMap q z 2 =
      mckayWormaldTSwitchingInitialCellMap q z 4 ∨
    mckayWormaldTSwitchingInitialCellMap q z 2 =
      mckayWormaldTSwitchingInitialCellMap q z 6 ∨
    mckayWormaldTSwitchingInitialCellMap q z 4 =
      mckayWormaldTSwitchingInitialCellMap q z 6

/-- Two cells from different source links coincide. Without such a collision the eight cells are
distinct (`mckayWormaldTSwitchingInitialCellMap_injective_of_not_fullCollision`). -/
def mckayWormaldTSwitchingFullCellCollision
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) : Prop :=
  ∃ k : Fin 24, mckayWormaldTSwitchingCrossCellCollision q z k

lemma mckayWormaldTSwitchingFullCellCollision_iff
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    {z : mckayWormaldTSwitchingForwardInitialChoice q} :
    mckayWormaldTSwitchingFullCellCollision q z ↔
      mckayWormaldTSwitchingInitialCellMap q z 0 =
          mckayWormaldTSwitchingInitialCellMap q z 2 ∨
      mckayWormaldTSwitchingInitialCellMap q z 0 =
          mckayWormaldTSwitchingInitialCellMap q z 3 ∨
      mckayWormaldTSwitchingInitialCellMap q z 0 =
          mckayWormaldTSwitchingInitialCellMap q z 4 ∨
      mckayWormaldTSwitchingInitialCellMap q z 0 =
          mckayWormaldTSwitchingInitialCellMap q z 5 ∨
      mckayWormaldTSwitchingInitialCellMap q z 0 =
          mckayWormaldTSwitchingInitialCellMap q z 6 ∨
      mckayWormaldTSwitchingInitialCellMap q z 0 =
          mckayWormaldTSwitchingInitialCellMap q z 7 ∨
      mckayWormaldTSwitchingInitialCellMap q z 1 =
          mckayWormaldTSwitchingInitialCellMap q z 2 ∨
      mckayWormaldTSwitchingInitialCellMap q z 1 =
          mckayWormaldTSwitchingInitialCellMap q z 3 ∨
      mckayWormaldTSwitchingInitialCellMap q z 1 =
          mckayWormaldTSwitchingInitialCellMap q z 4 ∨
      mckayWormaldTSwitchingInitialCellMap q z 1 =
          mckayWormaldTSwitchingInitialCellMap q z 5 ∨
      mckayWormaldTSwitchingInitialCellMap q z 1 =
          mckayWormaldTSwitchingInitialCellMap q z 6 ∨
      mckayWormaldTSwitchingInitialCellMap q z 1 =
          mckayWormaldTSwitchingInitialCellMap q z 7 ∨
      mckayWormaldTSwitchingInitialCellMap q z 2 =
          mckayWormaldTSwitchingInitialCellMap q z 4 ∨
      mckayWormaldTSwitchingInitialCellMap q z 2 =
          mckayWormaldTSwitchingInitialCellMap q z 5 ∨
      mckayWormaldTSwitchingInitialCellMap q z 2 =
          mckayWormaldTSwitchingInitialCellMap q z 6 ∨
      mckayWormaldTSwitchingInitialCellMap q z 2 =
          mckayWormaldTSwitchingInitialCellMap q z 7 ∨
      mckayWormaldTSwitchingInitialCellMap q z 3 =
          mckayWormaldTSwitchingInitialCellMap q z 4 ∨
      mckayWormaldTSwitchingInitialCellMap q z 3 =
          mckayWormaldTSwitchingInitialCellMap q z 5 ∨
      mckayWormaldTSwitchingInitialCellMap q z 3 =
          mckayWormaldTSwitchingInitialCellMap q z 6 ∨
      mckayWormaldTSwitchingInitialCellMap q z 3 =
          mckayWormaldTSwitchingInitialCellMap q z 7 ∨
      mckayWormaldTSwitchingInitialCellMap q z 4 =
          mckayWormaldTSwitchingInitialCellMap q z 6 ∨
      mckayWormaldTSwitchingInitialCellMap q z 4 =
          mckayWormaldTSwitchingInitialCellMap q z 7 ∨
      mckayWormaldTSwitchingInitialCellMap q z 5 =
          mckayWormaldTSwitchingInitialCellMap q z 6 ∨
      mckayWormaldTSwitchingInitialCellMap q z 5 =
          mckayWormaldTSwitchingInitialCellMap q z 7 := by
  constructor
  · rintro ⟨k, hk⟩
    fin_cases k <;>
      simp [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] at hk ⊢ <;>
      aesop
  · intro h
    rcases h with h02 | h03 | h04 | h05 | h06 | h07 |
      h12 | h13 | h14 | h15 | h16 | h17 |
      h24 | h25 | h26 | h27 |
      h34 | h35 | h36 | h37 |
      h46 | h47 | h56 | h57
    · exact ⟨0, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h02⟩
    · exact ⟨1, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h03⟩
    · exact ⟨2, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h04⟩
    · exact ⟨3, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h05⟩
    · exact ⟨4, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h06⟩
    · exact ⟨5, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h07⟩
    · exact ⟨6, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h12⟩
    · exact ⟨7, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h13⟩
    · exact ⟨8, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h14⟩
    · exact ⟨9, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h15⟩
    · exact ⟨10, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h16⟩
    · exact ⟨11, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h17⟩
    · exact ⟨12, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h24⟩
    · exact ⟨13, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h25⟩
    · exact ⟨14, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h26⟩
    · exact ⟨15, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h27⟩
    · exact ⟨16, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h34⟩
    · exact ⟨17, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h35⟩
    · exact ⟨18, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h36⟩
    · exact ⟨19, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h37⟩
    · exact ⟨20, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h46⟩
    · exact ⟨21, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h47⟩
    · exact ⟨22, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h56⟩
    · exact ⟨23, by simpa [mckayWormaldTSwitchingCrossCellCollision,
        mckayWormaldTSwitchingCrossCellPair] using h57⟩

/-- The reorientation that moves the `k`-th cross pair of cells to the positions of `v(p1), v(p4),
v(p5), v(p6)`: it reverses each source link whose primed cell occurs in the pair. -/
noncomputable def mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (k : Fin 24)
    (z : mckayWormaldTSwitchingForwardInitialChoice q) :
    mckayWormaldTSwitchingForwardInitialChoice q :=
  mckayWormaldTSwitchingForwardInitialChoiceReorient q
    (decide ((mckayWormaldTSwitchingCrossCellPair k).1 = 1 ∨
      (mckayWormaldTSwitchingCrossCellPair k).2 = 1))
    (decide ((mckayWormaldTSwitchingCrossCellPair k).1 = 3 ∨
      (mckayWormaldTSwitchingCrossCellPair k).2 = 3))
    (decide ((mckayWormaldTSwitchingCrossCellPair k).1 = 5 ∨
      (mckayWormaldTSwitchingCrossCellPair k).2 = 5))
    (decide ((mckayWormaldTSwitchingCrossCellPair k).1 = 7 ∨
      (mckayWormaldTSwitchingCrossCellPair k).2 = 7))
    z

lemma mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair_involutive
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) (k : Fin 24) :
    Function.Involutive
      (mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q k) := by
  intro z
  unfold mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair
  exact mckayWormaldTSwitchingForwardInitialChoiceReorient_involutive _ _ _ _ _ z

lemma mckayWormaldTSwitching_reorientCrossPair_source
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    {z : mckayWormaldTSwitchingForwardInitialChoice q} {k : Fin 24}
    (hk : mckayWormaldTSwitchingCrossCellCollision q z k) :
    mckayWormaldTSwitchingSourceCellCollision q
      (mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q k z) := by
  fin_cases k <;>
    simp [mckayWormaldTSwitchingCrossCellCollision,
      mckayWormaldTSwitchingSourceCellCollision,
      mckayWormaldTSwitchingCrossCellPair,
      mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair,
      mckayWormaldTSwitchingForwardInitialChoiceReorient,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingTripleLabellingChoiceReverse,
      mckayWormaldTripleLinkEndpointReverse,
      mckayWormaldSingleLinkEndpointReverse] at hk ⊢ <;>
    aesop

/-- An injection of the initial choices with a cross cell collision into 24 copies of those with a
source cell collision: record a colliding pair `k` and reorient by it. -/
noncomputable def mckayWormaldTSwitchingFullCellCollisionMap
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (z : {z : mckayWormaldTSwitchingForwardInitialChoice q //
      mckayWormaldTSwitchingFullCellCollision q z}) :
    Σ _k : Fin 24, {z : mckayWormaldTSwitchingForwardInitialChoice q //
      mckayWormaldTSwitchingSourceCellCollision q z} := by
  let k := Classical.choose z.2
  exact ⟨k, ⟨mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q k z.1,
    mckayWormaldTSwitching_reorientCrossPair_source q (Classical.choose_spec z.2)⟩⟩

lemma mckayWormaldTSwitchingFullCellCollisionMap_injective
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective (mckayWormaldTSwitchingFullCellCollisionMap (q := q)) := by
  intro x y h
  have hk : Classical.choose x.2 = Classical.choose y.2 :=
    congrArg (fun z => z.1) h
  have hz :
      mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
          (Classical.choose x.2) x.1 =
        mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
          (Classical.choose y.2) y.1 :=
    congrArg (fun z => z.2.1) h
  have hz' :
      mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
          (Classical.choose x.2) x.1 =
        mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
          (Classical.choose x.2) y.1 := by
    simpa [hk] using hz
  apply Subtype.ext
  change x.1 = y.1
  calc
    x.1 = mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
        (Classical.choose x.2)
        (mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
          (Classical.choose x.2) x.1) :=
      (mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair_involutive
        q _ x.1).symm
    _ = mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
        (Classical.choose x.2)
        (mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair q
          (Classical.choose x.2) y.1) := by
      rw [hz']
    _ = y.1 :=
      mckayWormaldTSwitchingForwardInitialChoiceReorientCrossPair_involutive
        q _ y.1

/-- Initial choices with a cross cell collision number at most 24 times those with a source cell
collision. -/
theorem mckayWormaldTSwitching_fullCellCollision_card_le_sourceCellCollision
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          mckayWormaldTSwitchingFullCellCollision q z} ≤
      24 * Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          mckayWormaldTSwitchingSourceCellCollision q z} := by
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingFullCellCollision q z} ≤
        Fintype.card
          (Σ k : Fin 24, {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCellCollision q z}) :=
      Fintype.card_le_of_injective
        (mckayWormaldTSwitchingFullCellCollisionMap (q := q))
        mckayWormaldTSwitchingFullCellCollisionMap_injective
    _ = 24 * Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCellCollision q z} := by
      simp only [Fintype.card_sigma]
      rw [Finset.sum_const, Finset.card_univ]
      simp

/-- The six cell pairs joined by the new pairs, as positions among the eight cells: `(v(p1), v(p4)),
(v(p1'), v(p4')), (v(p1), v(p5)), (v(p1'), v(p5')), (v(p1), v(p6)), (v(p1'), v(p6'))`. -/
def mckayWormaldTSwitchingCreatedPairPair : Fin 6 → Fin 8 × Fin 8 :=
  ![(0, 2), (1, 3), (0, 4), (1, 5), (0, 6), (1, 7)]

/-- `q` already has a pair between the cells of the `k`-th new pair. -/
def mckayWormaldTSwitchingCreatedPairCollision
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) (k : Fin 6) : Prop :=
  pairingCellMultiplicity q
      (mckayWormaldTSwitchingInitialCellMap q z
        (mckayWormaldTSwitchingCreatedPairPair k).1)
      (mckayWormaldTSwitchingInitialCellMap q z
        (mckayWormaldTSwitchingCreatedPairPair k).2) ≠ 0

/-- `q` already has a pair between `v(p1)` and one of `v(p4), v(p5), v(p6)`. -/
def mckayWormaldTSwitchingSourceCreatedPairCollision
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) : Prop :=
  pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
  pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
  pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0

/-- `q` already has a pair between the cells of some new pair. -/
def mckayWormaldTSwitchingFullCreatedPairCollision
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) : Prop :=
  ∃ k : Fin 6, mckayWormaldTSwitchingCreatedPairCollision q z k

/-- The reorientation that moves the cells of the `k`-th new pair to the positions of `v(p1)` and
one of `v(p4), v(p5), v(p6)`. -/
noncomputable def mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (k : Fin 6)
    (z : mckayWormaldTSwitchingForwardInitialChoice q) :
    mckayWormaldTSwitchingForwardInitialChoice q :=
  mckayWormaldTSwitchingForwardInitialChoiceReorient q
    (decide ((mckayWormaldTSwitchingCreatedPairPair k).1 = 1 ∨
      (mckayWormaldTSwitchingCreatedPairPair k).2 = 1))
    (decide ((mckayWormaldTSwitchingCreatedPairPair k).1 = 3 ∨
      (mckayWormaldTSwitchingCreatedPairPair k).2 = 3))
    (decide ((mckayWormaldTSwitchingCreatedPairPair k).1 = 5 ∨
      (mckayWormaldTSwitchingCreatedPairPair k).2 = 5))
    (decide ((mckayWormaldTSwitchingCreatedPairPair k).1 = 7 ∨
      (mckayWormaldTSwitchingCreatedPairPair k).2 = 7))
    z

lemma mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair_involutive
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) (k : Fin 6) :
    Function.Involutive
      (mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q k) := by
  intro z
  unfold mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair
  exact mckayWormaldTSwitchingForwardInitialChoiceReorient_involutive _ _ _ _ _ z

lemma mckayWormaldTSwitching_reorientCreatedPair_source
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    {z : mckayWormaldTSwitchingForwardInitialChoice q} {k : Fin 6}
    (hk : mckayWormaldTSwitchingCreatedPairCollision q z k) :
    mckayWormaldTSwitchingSourceCreatedPairCollision q
      (mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q k z) := by
  fin_cases k <;>
    simp [mckayWormaldTSwitchingCreatedPairCollision,
      mckayWormaldTSwitchingSourceCreatedPairCollision,
      mckayWormaldTSwitchingCreatedPairPair,
      mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair,
      mckayWormaldTSwitchingForwardInitialChoiceReorient,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingTripleLabellingChoiceReverse,
      mckayWormaldTripleLinkEndpointReverse,
      mckayWormaldSingleLinkEndpointReverse] at hk ⊢ <;>
    aesop

/-- An injection of the initial choices with some existing new-pair link into 6 copies of those with
an existing link at `v(p1)`: record the offending new pair `k` and reorient by it. -/
noncomputable def mckayWormaldTSwitchingFullCreatedPairCollisionMap
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (z : {z : mckayWormaldTSwitchingForwardInitialChoice q //
      mckayWormaldTSwitchingFullCreatedPairCollision q z}) :
    Σ _k : Fin 6, {z : mckayWormaldTSwitchingForwardInitialChoice q //
      mckayWormaldTSwitchingSourceCreatedPairCollision q z} := by
  let k := Classical.choose z.2
  exact ⟨k, ⟨mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q k z.1,
    mckayWormaldTSwitching_reorientCreatedPair_source q (Classical.choose_spec z.2)⟩⟩

lemma mckayWormaldTSwitchingFullCreatedPairCollisionMap_injective
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective (mckayWormaldTSwitchingFullCreatedPairCollisionMap (q := q)) := by
  intro x y h
  have hk : Classical.choose x.2 = Classical.choose y.2 :=
    congrArg (fun z => z.1) h
  have hz :
      mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
          (Classical.choose x.2) x.1 =
        mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
          (Classical.choose y.2) y.1 :=
    congrArg (fun z => z.2.1) h
  have hz' :
      mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
          (Classical.choose x.2) x.1 =
        mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
          (Classical.choose x.2) y.1 := by
    simpa [hk] using hz
  apply Subtype.ext
  change x.1 = y.1
  calc
    x.1 = mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
        (Classical.choose x.2)
        (mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
          (Classical.choose x.2) x.1) :=
      (mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair_involutive
        q _ x.1).symm
    _ = mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
        (Classical.choose x.2)
        (mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair q
          (Classical.choose x.2) y.1) := by
      rw [hz']
    _ = y.1 :=
      mckayWormaldTSwitchingForwardInitialChoiceReorientCreatedPair_involutive
        q _ y.1

/-- Initial choices with an existing link between the cells of some new pair number at most 6 times
those with such a link at `v(p1)`. -/
theorem mckayWormaldTSwitching_fullCreatedPairCollision_card_le_sourceCreatedPairCollision
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          mckayWormaldTSwitchingFullCreatedPairCollision q z} ≤
      6 * Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          mckayWormaldTSwitchingSourceCreatedPairCollision q z} := by
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingFullCreatedPairCollision q z} ≤
        Fintype.card
          (Σ k : Fin 6, {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCreatedPairCollision q z}) :=
      Fintype.card_le_of_injective
        (mckayWormaldTSwitchingFullCreatedPairCollisionMap (q := q))
        mckayWormaldTSwitchingFullCreatedPairCollisionMap_injective
    _ = 6 * Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCreatedPairCollision q z} := by
      simp only [Fintype.card_sigma]
      rw [Finset.sum_const, Finset.card_univ]
      simp

/-- The twelve-endpoint label of an initial choice: `p1` is the chosen triple-link endpoint, `p2,
p3` are the other two points of its cell paired into the cell of `p1'` (ordered by the bit), `p4,
p5, p6` are the chosen single-link endpoints, and each primed point is the mate of the corresponding
unprimed point. -/
noncomputable def mckayWormaldTSwitchingForwardLabelOfInitialChoice
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingForwardInitialChoice q) :
    mckayWormaldTSwitchingLabel n d :=
  let bc := mckayWormaldTSwitchingTriplePorts z.1.1 z.1.2
  { p1 := z.1.1.1
    p1' := q.1 z.1.1.1
    p2 := (z.1.1.1.1, bc.1.1)
    p2' := q.1 (z.1.1.1.1, bc.1.1)
    p3 := (z.1.1.1.1, bc.2.1)
    p3' := q.1 (z.1.1.1.1, bc.2.1)
    p4 := z.2.1.1
    p4' := q.1 z.2.1.1
    p5 := z.2.2.1.1
    p5' := q.1 z.2.2.1.1
    p6 := z.2.2.2.1
    p6' := q.1 z.2.2.2.1 }

lemma mckayWormaldTSwitchingInitialCellMap_injective_of_not_fullCollision
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldTSwitchingForwardInitialChoice q)
    (hbad : ¬ mckayWormaldTSwitchingFullCellCollision q z) :
    Function.Injective (mckayWormaldTSwitchingInitialCellMap q z) := by
  have h01 : mckayWormaldTSwitchingInitialCellMap q z 0 ≠
      mckayWormaldTSwitchingInitialCellMap q z 1 := by
    simpa [mckayWormaldTSwitchingInitialCellMap] using z.1.1.2.1
  have h23 : mckayWormaldTSwitchingInitialCellMap q z 2 ≠
      mckayWormaldTSwitchingInitialCellMap q z 3 := by
    simpa [mckayWormaldTSwitchingInitialCellMap] using z.2.1.2.1
  have h45 : mckayWormaldTSwitchingInitialCellMap q z 4 ≠
      mckayWormaldTSwitchingInitialCellMap q z 5 := by
    simpa [mckayWormaldTSwitchingInitialCellMap] using z.2.2.1.2.1
  have h67 : mckayWormaldTSwitchingInitialCellMap q z 6 ≠
      mckayWormaldTSwitchingInitialCellMap q z 7 := by
    simpa [mckayWormaldTSwitchingInitialCellMap] using z.2.2.2.2.1
  intro i j heq
  fin_cases i <;> fin_cases j <;>
    first
    | rfl
    | exact False.elim (h01 heq)
    | exact False.elim (h01 heq.symm)
    | exact False.elim (h23 heq)
    | exact False.elim (h23 heq.symm)
    | exact False.elim (h45 heq)
    | exact False.elim (h45 heq.symm)
    | exact False.elim (h67 heq)
    | exact False.elim (h67 heq.symm)
    | exfalso
      apply hbad
      apply mckayWormaldTSwitchingFullCellCollision_iff.mpr
      simp_all

set_option maxHeartbeats 1000000 in
lemma mckayWormaldTSwitchingForwardPointMap_injective_of_not_fullCollision
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldTSwitchingForwardInitialChoice q)
    (hbad : ¬ mckayWormaldTSwitchingFullCellCollision q z) :
    Function.Injective
      (mckayWormaldTSwitchingPointMap
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p1
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p1'
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p2
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p2'
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p3
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p3'
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p4
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p4'
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p5
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p5'
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p6
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p6') := by
  let bc := mckayWormaldTSwitchingTriplePorts z.1.1 z.1.2
  let x := mckayWormaldTSwitchingForwardLabelOfInitialChoice q z
  let I : Fin 12 → Fin 8 :=
    ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let P := mckayWormaldTSwitchingPointMap
    x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6'
  have hcellinj :=
    mckayWormaldTSwitchingInitialCellMap_injective_of_not_fullCollision z hbad
  have hbcell := bc.1.2
  have hccell := bc.2.2
  have hpointCell (i : Fin 12) :
      (P i).1 = mckayWormaldTSwitchingInitialCellMap q z (I i) := by
    fin_cases i <;>
      simp [P, x,
        mckayWormaldTSwitchingForwardLabelOfInitialChoice, I,
        mckayWormaldTSwitchingPointMap,
        mckayWormaldTSwitchingInitialCellMap, bc, hbcell, hccell]
  have hpoint_ne_of_cell_ne {i j : Fin 12} (hij : I i ≠ I j) :
      P i ≠ P j := by
    intro heq
    apply hij
    apply hcellinj
    exact (hpointCell i).symm.trans
      (congrArg Prod.fst heq) |>.trans (hpointCell j)
  have hbc := mckayWormaldTSwitchingTriplePorts_spec z.1.1 z.1.2
  have h02 : P 0 ≠ P 2 := by
    intro heq
    apply hbc.1
    apply Subtype.ext
    simpa [P, x,
      mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingPointMap] using
      (congrArg Prod.snd heq).symm
  have h04 : P 0 ≠ P 4 := by
    intro heq
    apply hbc.2.1
    apply Subtype.ext
    simpa [P, x,
      mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingPointMap] using
      (congrArg Prod.snd heq).symm
  have h24 : P 2 ≠ P 4 := by
    intro heq
    apply hbc.2.2.1
    apply Subtype.ext
    simpa [P, x,
      mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingPointMap] using
      congrArg Prod.snd heq
  have hqinj : Function.Injective q.1 := mckayWormaldPairing_injective q
  have h13 : P 1 ≠ P 3 := by
    intro heq
    apply h02
    apply hqinj
    simpa [P, x,
      mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingPointMap] using heq
  have h15 : P 1 ≠ P 5 := by
    intro heq
    apply h04
    apply hqinj
    simpa [P, x,
      mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingPointMap] using heq
  have h35 : P 3 ≠ P 5 := by
    intro heq
    apply h24
    apply hqinj
    simpa [P, x,
      mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingPointMap] using heq
  have hPinj : Function.Injective P := by
    intro i j heq
    let i0 := i
    let j0 := j
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact False.elim (h02 heq)
      | exact False.elim (h02 heq.symm)
      | exact False.elim (h04 heq)
      | exact False.elim (h04 heq.symm)
      | exact False.elim (h24 heq)
      | exact False.elim (h24 heq.symm)
      | exact False.elim (h13 heq)
      | exact False.elim (h13 heq.symm)
      | exact False.elim (h15 heq)
      | exact False.elim (h15 heq.symm)
      | exact False.elim (h35 heq)
      | exact False.elim (h35 heq.symm)
      | exfalso
        apply hpoint_ne_of_cell_ne (i := i0) (j := j0)
        · decide
        · exact heq
  simpa [P, x] using hPinj

/-- An initial choice without cell collisions or existing new-pair links gives a valid
`t`-switching. -/
lemma mckayWormaldTSwitchingForwardPredicate_of_goodInitialChoice
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)}
    (z : mckayWormaldTSwitchingForwardInitialChoice q)
    (hcell : ¬ mckayWormaldTSwitchingFullCellCollision q z)
    (hcreated : ¬ mckayWormaldTSwitchingFullCreatedPairCollision q z) :
    mckayWormaldTSwitchingForwardPredicate q
      (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z) := by
  let bc := mckayWormaldTSwitchingTriplePorts z.1.1 z.1.2
  let x := mckayWormaldTSwitchingForwardLabelOfInitialChoice q z
  have hpoints : Function.Injective
      (mckayWormaldTSwitchingPointMap
        x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6') := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using
      (mckayWormaldTSwitchingForwardPointMap_injective_of_not_fullCollision z hcell)
  have h11 : q.1 x.p1 = x.p1' := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have h22 : q.1 x.p2 = x.p2' := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have h33 : q.1 x.p3 = x.p3' := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have h44 : q.1 x.p4 = x.p4' := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have h55 : q.1 x.p5 = x.p5' := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have h66 : q.1 x.p6 = x.p6' := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have hA2 : x.p2.1 = x.p1.1 := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have hA3 : x.p3.1 = x.p1.1 := by
    simp [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice]
  have hA'2 : x.p2'.1 = x.p1'.1 := by
    simpa [x, bc, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using bc.1.2
  have hA'3 : x.p3'.1 = x.p1'.1 := by
    simpa [x, bc, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using bc.2.2
  have hcells : mckayWormaldTSwitchingEightCellsDistinct
      x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingEightCellsDistinct,
      mckayWormaldTSwitchingCellMap, mckayWormaldTSwitchingInitialCellMap] using
      (mckayWormaldTSwitchingInitialCellMap_injective_of_not_fullCollision z hcell)
  have hAAq : pairingCellMultiplicity q x.p1.1 x.p1'.1 = 3 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using z.1.1.2.2
  have h44q : pairingCellMultiplicity q x.p4.1 x.p4'.1 = 1 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using z.2.1.2.2
  have h55q : pairingCellMultiplicity q x.p5.1 x.p5'.1 = 1 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using z.2.2.1.2.2
  have h66q : pairingCellMultiplicity q x.p6.1 x.p6'.1 = 1 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice] using z.2.2.2.2.2
  have hzero (k : Fin 6) :
      pairingCellMultiplicity q
          (mckayWormaldTSwitchingInitialCellMap q z
            (mckayWormaldTSwitchingCreatedPairPair k).1)
          (mckayWormaldTSwitchingInitialCellMap q z
            (mckayWormaldTSwitchingCreatedPairPair k).2) = 0 := by
    by_contra hk
    apply hcreated
    exact ⟨k, by simpa [mckayWormaldTSwitchingCreatedPairCollision] using hk⟩
  have hA4q : pairingCellMultiplicity q x.p1.1 x.p4.1 = 0 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingCreatedPairPair] using hzero 0
  have hA4primeq : pairingCellMultiplicity q x.p1'.1 x.p4'.1 = 0 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingCreatedPairPair] using hzero 1
  have hA5q : pairingCellMultiplicity q x.p1.1 x.p5.1 = 0 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingCreatedPairPair] using hzero 2
  have hA5primeq : pairingCellMultiplicity q x.p1'.1 x.p5'.1 = 0 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingCreatedPairPair] using hzero 3
  have hA6q : pairingCellMultiplicity q x.p1.1 x.p6.1 = 0 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingCreatedPairPair] using hzero 4
  have hA6primeq : pairingCellMultiplicity q x.p1'.1 x.p6'.1 = 0 := by
    simpa [x, mckayWormaldTSwitchingForwardLabelOfInitialChoice,
      mckayWormaldTSwitchingInitialCellMap,
      mckayWormaldTSwitchingCreatedPairPair] using hzero 5
  change
    Function.Injective
        (mckayWormaldTSwitchingPointMap
          x.p1 x.p1' x.p2 x.p2' x.p3 x.p3' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6') ∧
      q.1 x.p1 = x.p1' ∧ q.1 x.p2 = x.p2' ∧ q.1 x.p3 = x.p3' ∧
      q.1 x.p4 = x.p4' ∧ q.1 x.p5 = x.p5' ∧ q.1 x.p6 = x.p6' ∧
      x.p2.1 = x.p1.1 ∧ x.p3.1 = x.p1.1 ∧
      x.p2'.1 = x.p1'.1 ∧ x.p3'.1 = x.p1'.1 ∧
      mckayWormaldTSwitchingEightCellsDistinct
        x.p1 x.p1' x.p4 x.p4' x.p5 x.p5' x.p6 x.p6' ∧
      pairingCellMultiplicity q x.p1.1 x.p1'.1 = 3 ∧
      pairingCellMultiplicity q x.p4.1 x.p4'.1 = 1 ∧
      pairingCellMultiplicity q x.p5.1 x.p5'.1 = 1 ∧
      pairingCellMultiplicity q x.p6.1 x.p6'.1 = 1 ∧
      pairingCellMultiplicity q x.p1.1 x.p4.1 = 0 ∧
      pairingCellMultiplicity q x.p1'.1 x.p4'.1 = 0 ∧
      pairingCellMultiplicity q x.p1.1 x.p5.1 = 0 ∧
      pairingCellMultiplicity q x.p1'.1 x.p5'.1 = 0 ∧
      pairingCellMultiplicity q x.p1.1 x.p6.1 = 0 ∧
      pairingCellMultiplicity q x.p1'.1 x.p6'.1 = 0
  exact ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3, hA'2, hA'3,
    hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq, hA5q, hA5primeq,
    hA6q, hA6primeq⟩

/-- The initial choice of a valid `t`-switching: `p1` with the bit recording whether `p2 < p3`, and
the single-link endpoints `p4, p5, p6`. It is injective
(`mckayWormaldTSwitchingForwardInitialChoiceMap_injective`). -/
noncomputable def mckayWormaldTSwitchingForwardInitialChoiceMap {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (z : {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingForwardPredicate q x}) :
    mckayWormaldTSwitchingForwardInitialChoice q := by
  rcases z with ⟨x, hx⟩
  rcases hx with ⟨hpoints, h11, h22, h33, h44, h55, h66, hA2, hA3,
    hA'2, hA'3, hcells, hAAq, h44q, h55q, h66q, hA4q, hA4primeq,
    hA5q, hA5primeq, hA6q, hA6primeq⟩
  have hcenter : x.p1.1 ≠ x.p1'.1 := by
    intro heq
    apply mckayWormaldTSwitchingEightCellsDistinct_ne hcells
      (i := (0 : Fin 8)) (j := (1 : Fin 8)) (by decide)
    simpa [mckayWormaldTSwitchingCellMap] using heq
  have hleaf4 : x.p4.1 ≠ x.p4'.1 := by
    intro heq
    apply mckayWormaldTSwitchingEightCellsDistinct_ne hcells
      (i := (2 : Fin 8)) (j := (3 : Fin 8)) (by decide)
    simpa [mckayWormaldTSwitchingCellMap] using heq
  have hleaf5 : x.p5.1 ≠ x.p5'.1 := by
    intro heq
    apply mckayWormaldTSwitchingEightCellsDistinct_ne hcells
      (i := (4 : Fin 8)) (j := (5 : Fin 8)) (by decide)
    simpa [mckayWormaldTSwitchingCellMap] using heq
  have hleaf6 : x.p6.1 ≠ x.p6'.1 := by
    intro heq
    apply mckayWormaldTSwitchingEightCellsDistinct_ne hcells
      (i := (6 : Fin 8)) (j := (7 : Fin 8)) (by decide)
    simpa [mckayWormaldTSwitchingCellMap] using heq
  have hcenter' : x.p1.1 ≠ (q.1 x.p1).1 ∧
      pairingCellMultiplicity q x.p1.1 (q.1 x.p1).1 = 3 := by
    rw [h11]
    exact ⟨hcenter, hAAq⟩
  have hleaf4' : x.p4.1 ≠ (q.1 x.p4).1 ∧
      pairingCellMultiplicity q x.p4.1 (q.1 x.p4).1 = 1 := by
    rw [h44]
    exact ⟨hleaf4, h44q⟩
  have hleaf5' : x.p5.1 ≠ (q.1 x.p5).1 ∧
      pairingCellMultiplicity q x.p5.1 (q.1 x.p5).1 = 1 := by
    rw [h55]
    exact ⟨hleaf5, h55q⟩
  have hleaf6' : x.p6.1 ≠ (q.1 x.p6).1 ∧
      pairingCellMultiplicity q x.p6.1 (q.1 x.p6).1 = 1 := by
    rw [h66]
    exact ⟨hleaf6, h66q⟩
  exact
    ⟨⟨⟨x.p1, hcenter'⟩, if x.p2 < x.p3 then 0 else 1⟩,
      ⟨⟨x.p4, hleaf4'⟩,
        ⟨⟨x.p5, hleaf5'⟩, ⟨x.p6, hleaf6'⟩⟩⟩⟩

lemma mckayWormaldTSwitching_forwardLabel_eq_of_initialChoices
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    {x y : mckayWormaldTSwitchingLabel n d}
    (hx : mckayWormaldTSwitchingForwardPredicate q x)
    (hy : mckayWormaldTSwitchingForwardPredicate q y)
    (hp1 : x.p1 = y.p1)
    (hbit : (if x.p2 < x.p3 then (0 : Fin 2) else 1) =
      if y.p2 < y.p3 then 0 else 1)
    (hp4 : x.p4 = y.p4) (hp5 : x.p5 = y.p5) (hp6 : x.p6 = y.p6) :
    x = y := by
  rcases hx with ⟨hpointsX, h11X, h22X, h33X, h44X, h55X, h66X,
    hA2X, hA3X, hA'2X, hA'3X, hcellsX, hAAqX, h44qX, h55qX, h66qX,
    hA4qX, hA4primeqX, hA5qX, hA5primeqX, hA6qX, hA6primeqX⟩
  rcases hy with ⟨hpointsY, h11Y, h22Y, h33Y, h44Y, h55Y, h66Y,
    hA2Y, hA3Y, hA'2Y, hA'3Y, hcellsY, hAAqY, h44qY, h55qY, h66qY,
    hA4qY, hA4primeqY, hA5qY, hA5primeqY, hA6qY, hA6primeqY⟩
  have hp1' : x.p1' = y.p1' := by
    calc
      x.p1' = q.1 x.p1 := h11X.symm
      _ = q.1 y.p1 := congrArg q.1 hp1
      _ = y.p1' := h11Y
  have hport12X : x.p1.2 ≠ x.p2.2 := by
    intro h
    have heq : x.p1 = x.p2 := by
      apply Prod.ext
      · exact hA2X.symm
      · exact h
    exact (mckayWormaldTSwitchingPointMap_ne hpointsX
      (i := (0 : Fin 12)) (j := (2 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq)
  have hport13X : x.p1.2 ≠ x.p3.2 := by
    intro h
    have heq : x.p1 = x.p3 := by
      apply Prod.ext
      · exact hA3X.symm
      · exact h
    exact (mckayWormaldTSwitchingPointMap_ne hpointsX
      (i := (0 : Fin 12)) (j := (4 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq)
  have hport23X : x.p2.2 ≠ x.p3.2 := by
    intro h
    have heq : x.p2 = x.p3 := by
      apply Prod.ext
      · exact hA2X.trans hA3X.symm
      · exact h
    exact (mckayWormaldTSwitchingPointMap_ne hpointsX
      (i := (2 : Fin 12)) (j := (4 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq)
  have hpoint23X : x.p3 ≠ x.p2 := by
    intro heq
    exact (mckayWormaldTSwitchingPointMap_ne hpointsX
      (i := (2 : Fin 12)) (j := (4 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq.symm)
  let s : Finset (Fin d) := (Finset.univ : Finset (Fin d)).filter (fun i =>
    (q.1 (x.p1.1, i)).1 = x.p1'.1)
  have hs_card : s.card = 3 := by
    have hcard : pairingCellMultiplicity q x.p1.1 x.p1'.1 = s.card := by
      unfold pairingCellMultiplicity pairingCellFiber
      dsimp [s]
      exact Fintype.card_subtype _
    omega
  have hs_p1 : x.p1.2 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    change (q.1 x.p1).1 = x.p1'.1
    rw [h11X]
  have hs_p2 : x.p2.2 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : (x.p1.1, x.p2.2) = x.p2 := by
      apply Prod.ext
      · exact hA2X.symm
      · rfl
    rw [heq, h22X]
    exact hA'2X
  have hs_p3 : x.p3.2 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : (x.p1.1, x.p3.2) = x.p3 := by
      apply Prod.ext
      · exact hA3X.symm
      · rfl
    rw [heq, h33X]
    exact hA'3X
  let sXYZ : Finset (Fin d) := {x.p1.2, x.p2.2, x.p3.2}
  have hsXYZ_card : sXYZ.card = 3 := by
    simp [sXYZ, hport12X, hport13X, hport23X]
  have hsXYZ_subset : sXYZ ⊆ s := by
    intro i hi
    simp only [sXYZ, Finset.mem_insert, Finset.mem_singleton] at hi
    rcases hi with rfl | rfl | rfl
    · exact hs_p1
    · exact hs_p2
    · exact hs_p3
  have hs_eq : sXYZ = s := by
    apply Finset.eq_of_subset_of_card_le hsXYZ_subset
    rw [hs_card, hsXYZ_card]
  have hsY_p2 : y.p2.2 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : (x.p1.1, y.p2.2) = y.p2 := by
      apply Prod.ext
      · exact (congrArg Prod.fst hp1).trans hA2Y.symm
      · rfl
    rw [heq, h22Y]
    exact hA'2Y.trans (congrArg Prod.fst hp1').symm
  have hsY_p3 : y.p3.2 ∈ s := by
    simp only [s, Finset.mem_filter, Finset.mem_univ, true_and]
    have heq : (x.p1.1, y.p3.2) = y.p3 := by
      apply Prod.ext
      · exact (congrArg Prod.fst hp1).trans hA3Y.symm
      · rfl
    rw [heq, h33Y]
    exact hA'3Y.trans (congrArg Prod.fst hp1').symm
  have hyport2 : y.p2.2 = x.p1.2 ∨
      y.p2.2 = x.p2.2 ∨ y.p2.2 = x.p3.2 := by
    have hmem := hsY_p2
    rw [← hs_eq] at hmem
    simpa [sXYZ] using hmem
  have hyport3 : y.p3.2 = x.p1.2 ∨
      y.p3.2 = x.p2.2 ∨ y.p3.2 = x.p3.2 := by
    have hmem := hsY_p3
    rw [← hs_eq] at hmem
    simpa [sXYZ] using hmem
  have hy_p2_ne_p1 : y.p2.2 ≠ x.p1.2 := by
    intro h
    have heq : y.p2 = y.p1 := by
      apply Prod.ext
      · exact hA2Y
      · exact h.trans (congrArg Prod.snd hp1)
    exact (mckayWormaldTSwitchingPointMap_ne hpointsY
      (i := (0 : Fin 12)) (j := (2 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq.symm)
  have hy_p3_ne_p1 : y.p3.2 ≠ x.p1.2 := by
    intro h
    have heq : y.p3 = y.p1 := by
      apply Prod.ext
      · exact hA3Y
      · exact h.trans (congrArg Prod.snd hp1)
    exact (mckayWormaldTSwitchingPointMap_ne hpointsY
      (i := (0 : Fin 12)) (j := (4 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq.symm)
  have hyport2' : y.p2.2 = x.p2.2 ∨ y.p2.2 = x.p3.2 := by
    rcases hyport2 with h | h | h
    · exact False.elim (hy_p2_ne_p1 h)
    · exact Or.inl h
    · exact Or.inr h
  have hyport3' : y.p3.2 = x.p2.2 ∨ y.p3.2 = x.p3.2 := by
    rcases hyport3 with h | h | h
    · exact False.elim (hy_p3_ne_p1 h)
    · exact Or.inl h
    · exact Or.inr h
  have hyport23 : y.p2.2 ≠ y.p3.2 := by
    intro h
    have heq : y.p2 = y.p3 := by
      apply Prod.ext
      · exact hA2Y.trans hA3Y.symm
      · exact h
    exact (mckayWormaldTSwitchingPointMap_ne hpointsY
      (i := (2 : Fin 12)) (j := (4 : Fin 12)) (by decide))
      (by simpa [mckayWormaldTSwitchingPointMap] using heq)
  have hy_p2_eq_x2 (h : y.p2.2 = x.p2.2) : y.p2 = x.p2 := by
    apply Prod.ext
    · exact hA2Y.trans (congrArg Prod.fst hp1.symm) |>.trans hA2X.symm
    · exact h
  have hy_p2_eq_x3 (h : y.p2.2 = x.p3.2) : y.p2 = x.p3 := by
    apply Prod.ext
    · exact hA2Y.trans (congrArg Prod.fst hp1.symm) |>.trans hA3X.symm
    · exact h
  have hy_p3_eq_x2 (h : y.p3.2 = x.p2.2) : y.p3 = x.p2 := by
    apply Prod.ext
    · exact hA3Y.trans (congrArg Prod.fst hp1.symm) |>.trans hA2X.symm
    · exact h
  have hy_p3_eq_x3 (h : y.p3.2 = x.p3.2) : y.p3 = x.p3 := by
    apply Prod.ext
    · exact hA3Y.trans (congrArg Prod.fst hp1.symm) |>.trans hA3X.symm
    · exact h
  have hpair : (y.p2 = x.p2 ∧ y.p3 = x.p3) ∨
      (y.p2 = x.p3 ∧ y.p3 = x.p2) := by
    rcases hyport2' with h2 | h2
    · rcases hyport3' with h3 | h3
      · exact False.elim (hyport23 (h2.trans h3.symm))
      · exact Or.inl ⟨hy_p2_eq_x2 h2, hy_p3_eq_x3 h3⟩
    · rcases hyport3' with h3 | h3
      · exact Or.inr ⟨hy_p2_eq_x3 h2, hy_p3_eq_x2 h3⟩
      · exact False.elim (hyport23 (h2.trans h3.symm))
  have horder : x.p2 < x.p3 ↔ y.p2 < y.p3 := by
    by_cases hxlt : x.p2 < x.p3
    · by_cases hylt : y.p2 < y.p3
      · simp [hxlt, hylt]
      · simp [hxlt, hylt] at hbit
    · by_cases hylt : y.p2 < y.p3
      · simp [hxlt, hylt] at hbit
      · simp [hxlt, hylt]
  have hp2 : x.p2 = y.p2 := by
    rcases hpair with hsame | hswap
    · exact hsame.1.symm
    · have hxnotlt : ¬ x.p2 < x.p3 := by
        intro hlt
        have hylt : y.p2 < y.p3 := horder.mp hlt
        rw [hswap.1, hswap.2] at hylt
        exact (not_lt_of_ge (le_of_lt hlt)) hylt
      have hfirst : x.p2.1 = x.p3.1 := hA2X.trans hA3X.symm
      have hportnot : ¬ x.p2.2 < x.p3.2 := by
        intro h
        apply hxnotlt
        apply lt_of_le_of_ne
        · exact ⟨hfirst.le, h.le⟩
        · intro hab
          exact (ne_of_lt h) (congrArg Prod.snd hab)
      have hportle : x.p3.2 ≤ x.p2.2 := le_of_not_gt hportnot
      have hle : x.p3 ≤ x.p2 := by
        exact ⟨hfirst.symm.le, hportle⟩
      have hgt : x.p3 < x.p2 := lt_of_le_of_ne hle hpoint23X
      have hylt : y.p2 < y.p3 := by
        rw [hswap.1, hswap.2]
        exact hgt
      exact False.elim (hxnotlt (horder.mpr hylt))
  have hp3 : x.p3 = y.p3 := by
    rcases hpair with hsame | hswap
    · exact hsame.2.symm
    · exact False.elim (by
        have hxnotlt : ¬ x.p2 < x.p3 := by
          intro hlt
          have hylt : y.p2 < y.p3 := horder.mp hlt
          rw [hswap.1, hswap.2] at hylt
          exact (not_lt_of_ge (le_of_lt hlt)) hylt
        have hfirst : x.p2.1 = x.p3.1 := hA2X.trans hA3X.symm
        have hportnot : ¬ x.p2.2 < x.p3.2 := by
          intro h
          apply hxnotlt
          apply lt_of_le_of_ne
          · exact ⟨hfirst.le, h.le⟩
          · intro hab
            exact (ne_of_lt h) (congrArg Prod.snd hab)
        have hportle : x.p3.2 ≤ x.p2.2 := le_of_not_gt hportnot
        have hle : x.p3 ≤ x.p2 := by
          exact ⟨hfirst.symm.le, hportle⟩
        have hgt : x.p3 < x.p2 := lt_of_le_of_ne hle hpoint23X
        have hylt : y.p2 < y.p3 := by
          rw [hswap.1, hswap.2]
          exact hgt
        exact hxnotlt (horder.mpr hylt))
  have hp2' : x.p2' = y.p2' := by
    calc
      x.p2' = q.1 x.p2 := h22X.symm
      _ = q.1 y.p2 := congrArg q.1 hp2
      _ = y.p2' := h22Y
  have hp3' : x.p3' = y.p3' := by
    calc
      x.p3' = q.1 x.p3 := h33X.symm
      _ = q.1 y.p3 := congrArg q.1 hp3
      _ = y.p3' := h33Y
  have hp4' : x.p4' = y.p4' := by
    calc
      x.p4' = q.1 x.p4 := h44X.symm
      _ = q.1 y.p4 := congrArg q.1 hp4
      _ = y.p4' := h44Y
  have hp5' : x.p5' = y.p5' := by
    calc
      x.p5' = q.1 x.p5 := h55X.symm
      _ = q.1 y.p5 := congrArg q.1 hp5
      _ = y.p5' := h55Y
  have hp6' : x.p6' = y.p6' := by
    calc
      x.p6' = q.1 x.p6 := h66X.symm
      _ = q.1 y.p6 := congrArg q.1 hp6
      _ = y.p6' := h66Y
  cases x
  cases y
  simp only [mckayWormaldTSwitchingLabel.mk.injEq]
  exact ⟨hp1, hp1', hp2, hp2', hp3, hp3', hp4, hp4', hp5, hp5', hp6, hp6'⟩

lemma mckayWormaldTSwitchingForwardInitialChoiceMap_injective
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (mckayWormaldTSwitchingForwardInitialChoiceMap (q := q)) := by
  intro x y h
  rcases x with ⟨x, hx⟩
  rcases y with ⟨y, hy⟩
  rcases hx with ⟨hpointsX, h11X, h22X, h33X, h44X, h55X, h66X,
    hA2X, hA3X, hA'2X, hA'3X, hcellsX, hAAqX, h44qX, h55qX, h66qX,
    hA4qX, hA4primeqX, hA5qX, hA5primeqX, hA6qX, hA6primeqX⟩
  rcases hy with ⟨hpointsY, h11Y, h22Y, h33Y, h44Y, h55Y, h66Y,
    hA2Y, hA3Y, hA'2Y, hA'3Y, hcellsY, hAAqY, h44qY, h55qY, h66qY,
    hA4qY, hA4primeqY, hA5qY, hA5primeqY, hA6qY, hA6primeqY⟩
  have hp1 : x.p1 = y.p1 := by
    simpa [mckayWormaldTSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.1.1.1) h
  have hbit : (if x.p2 < x.p3 then (0 : Fin 2) else 1) =
      if y.p2 < y.p3 then 0 else 1 := by
    simpa [mckayWormaldTSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.1.2) h
  have hp4 : x.p4 = y.p4 := by
    simpa [mckayWormaldTSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.2.1.1) h
  have hp5 : x.p5 = y.p5 := by
    simpa [mckayWormaldTSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.2.2.1.1) h
  have hp6 : x.p6 = y.p6 := by
    simpa [mckayWormaldTSwitchingForwardInitialChoiceMap] using
      congrArg (fun z => z.2.2.2.1) h
  apply Subtype.ext
  exact mckayWormaldTSwitching_forwardLabel_eq_of_initialChoices
    (⟨hpointsX, h11X, h22X, h33X, h44X, h55X, h66X,
      hA2X, hA3X, hA'2X, hA'3X, hcellsX, hAAqX, h44qX, h55qX, h66qX,
      hA4qX, hA4primeqX, hA5qX, hA5primeqX, hA6qX, hA6primeqX⟩)
    (⟨hpointsY, h11Y, h22Y, h33Y, h44Y, h55Y, h66Y, hA2Y, hA3Y,
      hA'2Y, hA'3Y, hcellsY, hAAqY, h44qY, h55qY, h66qY, hA4qY,
      hA4primeqY, hA5qY, hA5primeqY, hA6qY, hA6primeqY⟩)
    hp1 hbit hp4 hp5 hp6

/-- Upper bound: a pairing has at most `12 t S³` valid `t`-switchings, where `t` is its triple-link
count and `S` its number of single-link endpoints. -/
theorem mckayWormaldTSwitchingForwardLabel_card_le_raw
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingForwardPredicate q x} ≤
      12 * mckayWormaldTripleLinkCount q *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 3 := by
  calc
    Fintype.card {x : mckayWormaldTSwitchingLabel n d //
        mckayWormaldTSwitchingForwardPredicate q x} ≤
        Fintype.card (mckayWormaldTSwitchingForwardInitialChoice q) :=
      Fintype.card_le_of_injective
        (mckayWormaldTSwitchingForwardInitialChoiceMap (q := q))
        mckayWormaldTSwitchingForwardInitialChoiceMap_injective
    _ = 12 * mckayWormaldTripleLinkCount q *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 3 := by
      simp only [mckayWormaldTSwitchingForwardInitialChoice,
        Fintype.card_prod, mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

/-- There are `12 t S³` initial choices. -/
theorem mckayWormaldTSwitchingForwardInitialChoice_card {n d : ℕ}
    (p : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card (mckayWormaldTSwitchingForwardInitialChoice p) =
      12 * mckayWormaldTripleLinkCount p *
        (Fintype.card (mckayWormaldSingleLinkEndpoint p)) ^ 3 := by
  simp only [mckayWormaldTSwitchingForwardInitialChoice,
    Fintype.card_prod, mckayWormaldTSwitchingTripleLabellingChoice_card]
  ring

/-- For a truncated pairing with counts `(ℓ, δ, t)` there are `12 t (nd - 2ℓ - 4δ - 6t)³` initial
choices. -/
theorem mckayWormaldTSwitchingForwardInitialChoice_card_of_truncated
    {n d : ℕ} {p : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated p) :
    Fintype.card (mckayWormaldTSwitchingForwardInitialChoice p) =
      12 * mckayWormaldTripleLinkCount p *
        (Fintype.card (Fin n × Fin d) -
          2 * mckayWormaldLoopPairCount p -
          4 * mckayWormaldDoubleLinkCount p -
          6 * mckayWormaldTripleLinkCount p) ^ 3 := by
  rw [mckayWormaldTSwitchingForwardInitialChoice_card,
    mckayWormaldSingleLinkEndpoint_card ht]

/-- Initial choices with `v(p1) = v(p4)` number at most `12 t d S²`: then `p4` is fixed by a port of
the cell of `p1`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_p1Cell_eq_p4Cell_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.1.1.1} ≤
      12 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.1.1.1} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (Fin d ×
          (mckayWormaldSingleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q)) :=
    fun z => (z.1.1, (z.1.2.1.1.2, (z.1.2.2.1, z.1.2.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.1) h
    have hport : x.1.2.1.1.2 = y.1.2.1.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.1) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.2.1) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.2.2) h
    have hp4 : x.1.2.1 = y.1.2.1 := by
      apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.1.1.1 = x.1.1.1.1.1 := x.2.symm
          _ = y.1.1.1.1.1 :=
            congrArg (fun w : mckayWormaldTSwitchingTripleLabellingChoice q =>
              w.1.1.1) htriple
          _ = y.1.2.1.1.1 := y.2
      · exact hport
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.1.1.1.1 = z.2.1.1.1} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_p1Cell_eq_p5Cell_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.2.1.1.1} ≤
      12 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.2.1.1.1} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (Fin d ×
          (mckayWormaldSingleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q)) :=
    fun z => (z.1.1, (z.1.2.2.1.1.2, (z.1.2.1, z.1.2.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.1) h
    have hport : x.1.2.2.1.1.2 = y.1.2.2.1.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.2.1) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.2.2) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 := by
      apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.2.1.1.1 = x.1.1.1.1.1 := x.2.symm
          _ = y.1.1.1.1.1 :=
            congrArg (fun w : mckayWormaldTSwitchingTripleLabellingChoice q =>
              w.1.1.1) htriple
          _ = y.1.2.2.1.1.1 := y.2
      · exact hport
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.1.1.1.1 = z.2.2.1.1.1} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_p1Cell_eq_p6Cell_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.2.2.1.1} ≤
      12 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.2.2.1.1} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (Fin d ×
          (mckayWormaldSingleLinkEndpoint q ×
            mckayWormaldSingleLinkEndpoint q)) :=
    fun z => (z.1.1, (z.1.2.2.2.1.2, (z.1.2.1, z.1.2.2.1)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.1) h
    have hport : x.1.2.2.2.1.2 = y.1.2.2.2.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.2.1) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q)) => w.2.2.2) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 := by
      apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.2.2.1.1 = x.1.1.1.1.1 := x.2.symm
          _ = y.1.1.1.1.1 :=
            congrArg (fun w : mckayWormaldTSwitchingTripleLabellingChoice q =>
              w.1.1.1) htriple
          _ = y.1.2.2.2.1.1 := y.2
      · exact hport
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.1.1.1.1 = z.2.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_p4Cell_eq_p5Cell_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.2.1.1.1 = z.2.2.1.1.1} ≤
      12 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.2.1.1.1 = z.2.2.1.1.1} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (mckayWormaldSingleLinkEndpoint q ×
          (Fin d × mckayWormaldSingleLinkEndpoint q)) :=
    fun z => (z.1.1, (z.1.2.1, (z.1.2.2.1.1.2, z.1.2.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) => w.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) => w.2.1) h
    have hport : x.1.2.2.1.1.2 = y.1.2.2.1.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) => w.2.2.1) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (Fin d × mckayWormaldSingleLinkEndpoint q)) => w.2.2.2) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 := by
      apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.2.1.1.1 = x.1.2.1.1.1 := x.2.symm
          _ = y.1.2.1.1.1 :=
            congrArg (fun w : mckayWormaldSingleLinkEndpoint q => w.1.1) hp4
          _ = y.1.2.2.1.1.1 := y.2
      · exact hport
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.2.1.1.1 = z.2.2.1.1.1} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (mckayWormaldSingleLinkEndpoint q ×
              (Fin d × mckayWormaldSingleLinkEndpoint q))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_p4Cell_eq_p6Cell_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.2.1.1.1 = z.2.2.2.1.1} ≤
      12 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.2.1.1.1 = z.2.2.2.1.1} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (mckayWormaldSingleLinkEndpoint q ×
          (mckayWormaldSingleLinkEndpoint q × Fin d)) :=
    fun z => (z.1.1, (z.1.2.1, (z.1.2.2.1, z.1.2.2.2.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.2.1) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.2.2.1) h
    have hport : x.1.2.2.2.1.2 = y.1.2.2.2.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.2.2.2) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 := by
      apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.2.2.1.1 = x.1.2.1.1.1 := x.2.symm
          _ = y.1.2.1.1.1 :=
            congrArg (fun w : mckayWormaldSingleLinkEndpoint q => w.1.1) hp4
          _ = y.1.2.2.2.1.1 := y.2
      · exact hport
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.2.1.1.1 = z.2.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (mckayWormaldSingleLinkEndpoint q ×
              (mckayWormaldSingleLinkEndpoint q × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_p5Cell_eq_p6Cell_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.2.2.1.1.1 = z.2.2.2.1.1} ≤
      12 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.2.2.1.1.1 = z.2.2.2.1.1} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (mckayWormaldSingleLinkEndpoint q ×
          (mckayWormaldSingleLinkEndpoint q × Fin d)) :=
    fun z => (z.1.1, (z.1.2.1, (z.1.2.2.1, z.1.2.2.2.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.2.1) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.2.2.1) h
    have hport : x.1.2.2.2.1.2 = y.1.2.2.2.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (mckayWormaldSingleLinkEndpoint q ×
            (mckayWormaldSingleLinkEndpoint q × Fin d)) => w.2.2.2) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 := by
      apply Subtype.ext
      apply Prod.ext
      · calc
          x.1.2.2.2.1.1 = x.1.2.2.1.1.1 := x.2.symm
          _ = y.1.2.2.1.1.1 :=
            congrArg (fun w : mckayWormaldSingleLinkEndpoint q => w.1.1) hp5
          _ = y.1.2.2.2.1.1 := y.2
      · exact hport
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.2.2.1.1.1 = z.2.2.2.1.1} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (mckayWormaldSingleLinkEndpoint q ×
              (mckayWormaldSingleLinkEndpoint q × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

/-- Initial choices where `q` already has a pair between `v(p1)` and `v(p4)` number at most `12 t d²
S²`: then `p4` is fixed by a port of `v(p1)` paired into `v(p4)` and a port of `v(p4)`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_newAB_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0} ≤
      12 * mckayWormaldTripleLinkCount q * d ^ 2 *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber q z.1.1.1.1.1 z.1.2.1.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0},
        pairingCellFiber q z.1.1.1.1.1 z.1.2.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (Fin d ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q))) :=
    fun z => (z.1.1,
      ((choose z).1, (z.1.2.1.1.2, (z.1.2.2.1, z.1.2.2.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.1) h
    have hp4port : x.1.2.1.1.2 = y.1.2.1.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.1) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.2.1) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.2.2) h
    have hp4 : x.1.2.1 = y.1.2.1 := by
      apply Subtype.ext
      apply Prod.ext
      · have hpair :
            (x.1.1.1.1.1, (choose x).1) =
              (y.1.1.1.1.1, (choose y).1) := by
          apply Prod.ext
          · exact congrArg
              (fun w : mckayWormaldTSwitchingTripleLabellingChoice q =>
                w.1.1.1) htriple
          · exact hchoose
        calc
          x.1.2.1.1.1 =
              (q.1 (x.1.1.1.1.1, (choose x).1)).1 := (choose x).2.symm
          _ = (q.1 (y.1.1.1.1.1, (choose y).1)).1 :=
            congrArg (fun a : Fin n × Fin d => (q.1 a).1) hpair
          _ = y.1.2.1.1.1 := (choose y).2
      · exact hp4port
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (Fin d ×
              (Fin d ×
                (mckayWormaldSingleLinkEndpoint q ×
                  mckayWormaldSingleLinkEndpoint q)))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_newAC_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0} ≤
      12 * mckayWormaldTripleLinkCount q * d ^ 2 *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber q z.1.1.1.1.1 z.1.2.2.1.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0},
        pairingCellFiber q z.1.1.1.1.1 z.1.2.2.1.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (Fin d ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q))) :=
    fun z => (z.1.1,
      ((choose z).1, (z.1.2.2.1.1.2, (z.1.2.1, z.1.2.2.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.1) h
    have hp5port : x.1.2.2.1.1.2 = y.1.2.2.1.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.2.1) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.2.2) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 := by
      apply Subtype.ext
      apply Prod.ext
      · have hpair :
            (x.1.1.1.1.1, (choose x).1) =
              (y.1.1.1.1.1, (choose y).1) := by
          apply Prod.ext
          · exact congrArg
              (fun w : mckayWormaldTSwitchingTripleLabellingChoice q =>
                w.1.1.1) htriple
          · exact hchoose
        calc
          x.1.2.2.1.1.1 =
              (q.1 (x.1.1.1.1.1, (choose x).1)).1 := (choose x).2.symm
          _ = (q.1 (y.1.1.1.1.1, (choose y).1)).1 :=
            congrArg (fun a : Fin n × Fin d => (q.1 a).1) hpair
          _ = y.1.2.2.1.1.1 := (choose y).2
      · exact hp5port
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (Fin d ×
              (Fin d ×
                (mckayWormaldSingleLinkEndpoint q ×
                  mckayWormaldSingleLinkEndpoint q)))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

theorem mckayWormaldTSwitching_forwardBadChoice_card_newAD_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} ≤
      12 * mckayWormaldTripleLinkCount q * d ^ 2 *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0},
        Nonempty
          (pairingCellFiber q z.1.1.1.1.1 z.1.2.2.2.1.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0},
        pairingCellFiber q z.1.1.1.1.1 z.1.2.2.2.1.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} →
      mckayWormaldTSwitchingTripleLabellingChoice q ×
        (Fin d ×
          (Fin d ×
            (mckayWormaldSingleLinkEndpoint q ×
              mckayWormaldSingleLinkEndpoint q))) :=
    fun z => (z.1.1,
      ((choose z).1, (z.1.2.2.2.1.2, (z.1.2.1, z.1.2.2.1))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have htriple : x.1.1 = y.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.1) h
    have hp6port : x.1.2.2.2.1.2 = y.1.2.2.2.1.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.1) h
    have hp4 : x.1.2.1 = y.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.2.1) h
    have hp5 : x.1.2.2.1 = y.1.2.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingTripleLabellingChoice q ×
          (Fin d ×
            (Fin d ×
              (mckayWormaldSingleLinkEndpoint q ×
                mckayWormaldSingleLinkEndpoint q))) => w.2.2.2.2) h
    have hp6 : x.1.2.2.2 = y.1.2.2.2 := by
      apply Subtype.ext
      apply Prod.ext
      · have hpair :
            (x.1.1.1.1.1, (choose x).1) =
              (y.1.1.1.1.1, (choose y).1) := by
          apply Prod.ext
          · exact congrArg
              (fun w : mckayWormaldTSwitchingTripleLabellingChoice q =>
                w.1.1.1) htriple
          · exact hchoose
        calc
          x.1.2.2.2.1.1 =
              (q.1 (x.1.1.1.1.1, (choose x).1)).1 := (choose x).2.symm
          _ = (q.1 (y.1.1.1.1.1, (choose y).1)).1 :=
            congrArg (fun a : Fin n × Fin d => (q.1 a).1) hpair
          _ = y.1.2.2.2.1.1 := (choose y).2
      · exact hp6port
    apply Subtype.ext
    apply Prod.ext
    · exact htriple
    · apply Prod.ext
      · exact hp4
      · apply Prod.ext
        · exact hp5
        · exact hp6
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} ≤
        Fintype.card
          (mckayWormaldTSwitchingTripleLabellingChoice q ×
            (Fin d ×
              (Fin d ×
                (mckayWormaldSingleLinkEndpoint q ×
                  mckayWormaldSingleLinkEndpoint q)))) :=
      Fintype.card_le_of_injective f hf
    _ = 12 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      simp only [Fintype.card_prod, Fintype.card_fin,
        mckayWormaldTSwitchingTripleLabellingChoice_card]
      ring

/-- Initial choices with an existing pair between `v(p1)` and one of `v(p4), v(p5), v(p6)` number at
most `36 t d² S²`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_newEdgeOverlapAll_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} ≤
      36 * mckayWormaldTripleLinkCount q * d ^ 2 *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0} +
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0} +
          (Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0} +
            Fintype.card
              {z : mckayWormaldTSwitchingForwardInitialChoice q //
                pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ 12 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 +
        (12 * mckayWormaldTripleLinkCount q * d ^ 2 *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 +
          12 * mckayWormaldTripleLinkCount q * d ^ 2 *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) := by
      exact Nat.add_le_add
        (mckayWormaldTSwitching_forwardBadChoice_card_newAB_le q)
        (Nat.add_le_add
          (mckayWormaldTSwitching_forwardBadChoice_card_newAC_le q)
          (mckayWormaldTSwitching_forwardBadChoice_card_newAD_le q))
    _ = 36 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      ring

/-- Initial choices with an existing pair between the cells of some new pair number at most `6 · 36
t d² S²`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_fullCreatedPairOverlapAll_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        mckayWormaldTSwitchingFullCreatedPairCollision q z} ≤
      6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) := by
  let e :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        mckayWormaldTSwitchingSourceCreatedPairCollision q z} ≃
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
        pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} := by
    refine
      { toFun := fun z => ⟨z.1, ?_⟩
        invFun := fun z => ⟨z.1, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · simpa [mckayWormaldTSwitchingSourceCreatedPairCollision] using z.2
    · simpa [mckayWormaldTSwitchingSourceCreatedPairCollision] using z.2
    · intro z
      rfl
    · intro z
      rfl
  have hsource :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCreatedPairCollision q z} ≤
        36 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCreatedPairCollision q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} :=
        Fintype.card_congr e
      _ ≤ 36 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 :=
        mckayWormaldTSwitching_forwardBadChoice_card_newEdgeOverlapAll_le q
  exact
    (mckayWormaldTSwitching_fullCreatedPairCollision_card_le_sourceCreatedPairCollision
      (q := q)).trans
      (Nat.mul_le_mul_left 6 hsource)

/-- Initial choices in which two of `v(p1), v(p4), v(p5), v(p6)` coincide number at most `72 t d
S²`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_crossCellOverlapAll_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.1.1.1 ∨
        z.1.1.1.1 = z.2.2.1.1.1 ∨
        z.1.1.1.1 = z.2.2.2.1.1 ∨
        z.2.1.1.1 = z.2.2.1.1.1 ∨
        z.2.1.1.1 = z.2.2.2.1.1 ∨
        z.2.2.1.1.1 = z.2.2.2.1.1} ≤
      72 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  let T : ℕ :=
    12 * mckayWormaldTripleLinkCount q * d *
      (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2
  have hA :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            z.1.1.1.1 = z.2.1.1.1} ≤ T := by
    simpa [T] using
      (mckayWormaldTSwitching_forwardBadChoice_card_p1Cell_eq_p4Cell_le q)
  have hB :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            z.1.1.1.1 = z.2.2.1.1.1} ≤ T := by
    simpa [T] using
      (mckayWormaldTSwitching_forwardBadChoice_card_p1Cell_eq_p5Cell_le q)
  have hC :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            z.1.1.1.1 = z.2.2.2.1.1} ≤ T := by
    simpa [T] using
      (mckayWormaldTSwitching_forwardBadChoice_card_p1Cell_eq_p6Cell_le q)
  have hD :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            z.2.1.1.1 = z.2.2.1.1.1} ≤ T := by
    simpa [T] using
      (mckayWormaldTSwitching_forwardBadChoice_card_p4Cell_eq_p5Cell_le q)
  have hE :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            z.2.1.1.1 = z.2.2.2.1.1} ≤ T := by
    simpa [T] using
      (mckayWormaldTSwitching_forwardBadChoice_card_p4Cell_eq_p6Cell_le q)
  have hF :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            z.2.2.1.1.1 = z.2.2.2.1.1} ≤ T := by
    simpa [T] using
      (mckayWormaldTSwitching_forwardBadChoice_card_p5Cell_eq_p6Cell_le q)
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          z.1.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1.1 = z.2.2.1.1.1 ∨
          z.1.1.1.1 = z.2.2.2.1.1 ∨
          z.2.1.1.1 = z.2.2.1.1.1 ∨
          z.2.1.1.1 = z.2.2.2.1.1 ∨
          z.2.2.1.1.1 = z.2.2.2.1.1} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1} +
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.2.1.1.1 ∨
              z.1.1.1.1 = z.2.2.2.1.1 ∨
              z.2.1.1.1 = z.2.2.1.1.1 ∨
              z.2.1.1.1 = z.2.2.2.1.1 ∨
              z.2.2.1.1.1 = z.2.2.2.1.1} :=
      Fintype.card_subtype_or _ _
    _ ≤ Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1} +
          (Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.2.1.1.1} +
            Fintype.card
              {z : mckayWormaldTSwitchingForwardInitialChoice q //
                z.1.1.1.1 = z.2.2.2.1.1 ∨
                z.2.1.1.1 = z.2.2.1.1.1 ∨
                z.2.1.1.1 = z.2.2.2.1.1 ∨
                z.2.2.1.1.1 = z.2.2.2.1.1}) := by
      exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
    _ ≤ Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1} +
          (Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.2.1.1.1} +
            (Fintype.card
              {z : mckayWormaldTSwitchingForwardInitialChoice q //
                z.1.1.1.1 = z.2.2.2.1.1} +
              Fintype.card
                {z : mckayWormaldTSwitchingForwardInitialChoice q //
                  z.2.1.1.1 = z.2.2.1.1.1 ∨
                  z.2.1.1.1 = z.2.2.2.1.1 ∨
                  z.2.2.1.1.1 = z.2.2.2.1.1})) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1} +
          (Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.2.1.1.1} +
            (Fintype.card
              {z : mckayWormaldTSwitchingForwardInitialChoice q //
                z.1.1.1.1 = z.2.2.2.1.1} +
              (Fintype.card
                {z : mckayWormaldTSwitchingForwardInitialChoice q //
                  z.2.1.1.1 = z.2.2.1.1.1} +
                Fintype.card
                  {z : mckayWormaldTSwitchingForwardInitialChoice q //
                    z.2.1.1.1 = z.2.2.2.1.1 ∨
                    z.2.2.1.1.1 = z.2.2.2.1.1})) ) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _
    _ ≤ Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1} +
          (Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.2.1.1.1} +
            (Fintype.card
              {z : mckayWormaldTSwitchingForwardInitialChoice q //
                z.1.1.1.1 = z.2.2.2.1.1} +
              (Fintype.card
                {z : mckayWormaldTSwitchingForwardInitialChoice q //
                  z.2.1.1.1 = z.2.2.1.1.1} +
                (Fintype.card
                  {z : mckayWormaldTSwitchingForwardInitialChoice q //
                    z.2.1.1.1 = z.2.2.2.1.1} +
                  Fintype.card
                    {z : mckayWormaldTSwitchingForwardInitialChoice q //
                      z.2.2.1.1.1 = z.2.2.2.1.1})))) := by
      exact Nat.add_le_add_left
        (Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _
    _ ≤ T + (T + (T + (T + (T + T)))) := by
      exact Nat.add_le_add hA
        (Nat.add_le_add hB
          (Nat.add_le_add hC
            (Nat.add_le_add hD
              (Nat.add_le_add hE hF))))
    _ = 72 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      dsimp [T]
      ring

/-- Initial choices with two equal cells from different source links number at most `24 · 72 t d
S²`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_fullCellOverlapAll_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        mckayWormaldTSwitchingFullCellCollision q z} ≤
      24 * (72 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) := by
  let e :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        mckayWormaldTSwitchingSourceCellCollision q z} ≃
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        z.1.1.1.1 = z.2.1.1.1 ∨
        z.1.1.1.1 = z.2.2.1.1.1 ∨
        z.1.1.1.1 = z.2.2.2.1.1 ∨
        z.2.1.1.1 = z.2.2.1.1.1 ∨
        z.2.1.1.1 = z.2.2.2.1.1 ∨
        z.2.2.1.1.1 = z.2.2.2.1.1} := by
    refine
      { toFun := fun z => ⟨z.1, ?_⟩
        invFun := fun z => ⟨z.1, ?_⟩
        left_inv := ?_
        right_inv := ?_ }
    · simpa [mckayWormaldTSwitchingSourceCellCollision,
        mckayWormaldTSwitchingInitialCellMap] using z.2
    · simpa [mckayWormaldTSwitchingSourceCellCollision,
        mckayWormaldTSwitchingInitialCellMap] using z.2
    · intro z
      rfl
    · intro z
      rfl
  have hsource :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCellCollision q z} ≤
        72 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            mckayWormaldTSwitchingSourceCellCollision q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1 ∨
              z.1.1.1.1 = z.2.2.1.1.1 ∨
              z.1.1.1.1 = z.2.2.2.1.1 ∨
              z.2.1.1.1 = z.2.2.1.1.1 ∨
              z.2.1.1.1 = z.2.2.2.1.1 ∨
              z.2.2.1.1.1 = z.2.2.2.1.1} :=
        Fintype.card_congr e
      _ ≤ 72 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 :=
        mckayWormaldTSwitching_forwardBadChoice_card_crossCellOverlapAll_le q
  exact
      (mckayWormaldTSwitching_fullCellCollision_card_le_sourceCellCollision
      (q := q)).trans
      (Nat.mul_le_mul_left 24 hsource)

/-- All excluded initial choices (a cell collision or an existing new-pair link) number at most `24
· 72 t d S² + 6 · 36 t d² S²`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_fullExclusions_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        mckayWormaldTSwitchingFullCellCollision q z ∨
        mckayWormaldTSwitchingFullCreatedPairCollision q z} ≤
      24 * (72 * mckayWormaldTripleLinkCount q * d *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
      6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
        (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) := by
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          mckayWormaldTSwitchingFullCellCollision q z ∨
          mckayWormaldTSwitchingFullCreatedPairCollision q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              mckayWormaldTSwitchingFullCellCollision q z} +
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              mckayWormaldTSwitchingFullCreatedPairCollision q z} :=
      Fintype.card_subtype_or _ _
    _ ≤ 24 * (72 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
        6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) := by
      exact Nat.add_le_add
        (mckayWormaldTSwitching_forwardBadChoice_card_fullCellOverlapAll_le q)
        (mckayWormaldTSwitching_forwardBadChoice_card_fullCreatedPairOverlapAll_le q)

/-- Lower bound on the good initial choices: all `12 t S³` choices minus the excluded ones. -/
theorem mckayWormaldTSwitching_goodInitialChoice_card_ge
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          ¬ mckayWormaldTSwitchingFullCellCollision q z ∧
          ¬ mckayWormaldTSwitchingFullCreatedPairCollision q z} ≥
      Fintype.card (mckayWormaldTSwitchingForwardInitialChoice q) -
        (24 * (72 * mckayWormaldTripleLinkCount q * d *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
          6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2)) := by
  let bad : mckayWormaldTSwitchingForwardInitialChoice q → Prop := fun z =>
    mckayWormaldTSwitchingFullCellCollision q z ∨
      mckayWormaldTSwitchingFullCreatedPairCollision q z
  have hcard :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q // ¬ bad z} =
        Fintype.card (mckayWormaldTSwitchingForwardInitialChoice q) -
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q // bad z} := by
    simpa only [bad, not_or] using
      (Fintype.card_subtype_compl bad)
  have hbad :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q // bad z} ≤
        24 * (72 * mckayWormaldTripleLinkCount q * d *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
          6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) := by
    simpa [bad] using mckayWormaldTSwitching_forwardBadChoice_card_fullExclusions_le q
  have hineq :
      Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q // ¬ bad z} ≥
        Fintype.card (mckayWormaldTSwitchingForwardInitialChoice q) -
          (24 * (72 * mckayWormaldTripleLinkCount q * d *
              (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
            6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
              (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2)) := by
    rw [hcard]
    exact Nat.sub_le_sub_left hbad _
  simpa only [bad, not_or] using hineq

set_option maxHeartbeats 1000000 in
/-- The label map is injective on good initial choices. -/
theorem mckayWormaldTSwitchingForwardLabelOfInitialChoice_injective_on_good
    {n d : ℕ} {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (fun z :
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            ¬ mckayWormaldTSwitchingFullCellCollision q z ∧
            ¬ mckayWormaldTSwitchingFullCreatedPairCollision q z} =>
        mckayWormaldTSwitchingForwardLabelOfInitialChoice q z.1) := by
  have hbit_formula (z : mckayWormaldTSwitchingForwardInitialChoice q) :
      z.1.2 =
        if (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p2 <
            (mckayWormaldTSwitchingForwardLabelOfInitialChoice q z).p3 then
          (0 : Fin 2) else 1 := by
    generalize hbit : z.1.2 = bit
    fin_cases bit
    · have hs := mckayWormaldTSwitchingTriplePorts_spec z.1.1 0
      simp [hbit, mckayWormaldTSwitchingForwardLabelOfInitialChoice] at hs ⊢
      exact hs.2.2.2
    · have hs := mckayWormaldTSwitchingTriplePorts_spec z.1.1 1
      simp [hbit, mckayWormaldTSwitchingForwardLabelOfInitialChoice] at hs ⊢
      exact le_of_lt hs.2.2.2
  intro u v huv
  have hlabels :
      mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1 =
        mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1 := by
    simpa using huv
  have hp1 :
      (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p1 =
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p1 :=
    congrArg (fun x => x.p1) hlabels
  have hp4 :
      (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p4 =
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p4 :=
    congrArg (fun x => x.p4) hlabels
  have hp5 :
      (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p5 =
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p5 :=
    congrArg (fun x => x.p5) hlabels
  have hp6 :
      (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p6 =
        (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p6 :=
    congrArg (fun x => x.p6) hlabels
  have hbit :
      (if (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p2 <
          (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p3 then
        (0 : Fin 2) else 1) =
      if (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p2 <
          (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p3 then
        0 else 1 := by
    rw [hlabels]
  have hinitbit : u.1.1.2 = v.1.1.2 := by
    calc
      u.1.1.2 =
          if (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p2 <
              (mckayWormaldTSwitchingForwardLabelOfInitialChoice q u.1).p3 then
            (0 : Fin 2) else 1 := hbit_formula u.1
      _ =
          if (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p2 <
              (mckayWormaldTSwitchingForwardLabelOfInitialChoice q v.1).p3 then
            0 else 1 := hbit
      _ = v.1.1.2 := (hbit_formula v.1).symm
  have hlabel :=
    mckayWormaldTSwitching_forwardLabel_eq_of_initialChoices
      (mckayWormaldTSwitchingForwardPredicate_of_goodInitialChoice
        u.1 u.2.1 u.2.2)
      (mckayWormaldTSwitchingForwardPredicate_of_goodInitialChoice
        v.1 v.2.1 v.2.2)
      hp1 hbit hp4 hp5 hp6
  apply Subtype.ext
  apply Prod.ext
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun x => x.p1) hlabel
    · exact hinitbit
  · apply Prod.ext
    · apply Subtype.ext
      exact congrArg (fun x => x.p4) hlabel
    · apply Prod.ext
      · apply Subtype.ext
        exact congrArg (fun x => x.p5) hlabel
      · apply Subtype.ext
        exact congrArg (fun x => x.p6) hlabel

/-- There are at least as many valid `t`-switchings as good initial choices. -/
theorem mckayWormaldTSwitchingForwardLabel_card_ge_goodInitialChoice
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate q x} ≥
      Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          ¬ mckayWormaldTSwitchingFullCellCollision q z ∧
          ¬ mckayWormaldTSwitchingFullCreatedPairCollision q z} := by
  let f :
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        ¬ mckayWormaldTSwitchingFullCellCollision q z ∧
        ¬ mckayWormaldTSwitchingFullCreatedPairCollision q z} →
      {x : mckayWormaldTSwitchingLabel n d //
        mckayWormaldTSwitchingForwardPredicate q x} :=
    fun z => ⟨mckayWormaldTSwitchingForwardLabelOfInitialChoice q z.1,
      mckayWormaldTSwitchingForwardPredicate_of_goodInitialChoice
        z.1 z.2.1 z.2.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply mckayWormaldTSwitchingForwardLabelOfInitialChoice_injective_on_good
    simpa [f] using congrArg Subtype.val h
  exact Fintype.card_le_of_injective f hf

/-- Lower bound: a pairing has at least `12 t S³ - (24 · 72 t d S² + 6 · 36 t d² S²)` valid
`t`-switchings (natural-number subtraction). This is the exact count behind the paper's estimate of
`N` in the proof of Lemma 4.1. -/
theorem mckayWormaldTSwitchingForwardLabel_card_ge
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate q x} ≥
      12 * mckayWormaldTripleLinkCount q *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 3 -
        (24 * (72 * mckayWormaldTripleLinkCount q * d *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
          6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2)) := by
  calc
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate q x} ≥
        Fintype.card
          {z : mckayWormaldTSwitchingForwardInitialChoice q //
            ¬ mckayWormaldTSwitchingFullCellCollision q z ∧
            ¬ mckayWormaldTSwitchingFullCreatedPairCollision q z} :=
      mckayWormaldTSwitchingForwardLabel_card_ge_goodInitialChoice q
    _ ≥ Fintype.card (mckayWormaldTSwitchingForwardInitialChoice q) -
          (24 * (72 * mckayWormaldTripleLinkCount q * d *
              (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
            6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
              (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2)) :=
      mckayWormaldTSwitching_goodInitialChoice_card_ge q
    _ = 12 * mckayWormaldTripleLinkCount q *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 3 -
        (24 * (72 * mckayWormaldTripleLinkCount q * d *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2) +
          6 * (36 * mckayWormaldTripleLinkCount q * d ^ 2 *
            (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2)) := by
      rw [mckayWormaldTSwitchingForwardInitialChoice_card]

/-- The lower bound for a pairing in class `(ℓ, δ, t)`, where `S = nd - 2ℓ - 4δ - 6t`. -/
theorem mckayWormaldTSwitching_forwardValidLabel_card_ge_class_sub_badBound
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (p : mckayWormaldConfigurationClass i) :
    12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
        (24 * (72 * i.2.2.1 * d *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
          6 * (36 * i.2.2.1 * d ^ 2 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) ≤
      Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate p.1.1 x} := by
  have htripleCount := mckayWormaldConfigurationClass_tripleLinkCount_eq i p
  have hloopCount := mckayWormaldConfigurationClass_loopCount_eq i p
  have hdoubleCount := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
  have hsingle :
      Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1) =
        n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1 := by
    simpa [hloopCount, hdoubleCount, htripleCount, Fintype.card_prod] using
      (mckayWormaldSingleLinkEndpoint_card p.1.2)
  have hbound := mckayWormaldTSwitchingForwardLabel_card_ge p.1.1
  rw [htripleCount, hsingle] at hbound
  exact hbound

/-- Summed over the class: `|C_{ℓ,δ,t}|` times the lower bound is at most the number of
`t`-switchings from `C_{ℓ,δ,t}`. -/
theorem mckayWormaldTSwitching_forwardClassFiber_card_ge_validLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
          (24 * (72 * i.2.2.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
            6 * (36 * i.2.2.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) ≤
      ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingForwardPredicate p.1.1 x} := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
          (24 * (72 * i.2.2.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
            6 * (36 * i.2.2.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) ≤
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingForwardPredicate p.1.1 x} := by
    intro p
    exact mckayWormaldTSwitching_forwardValidLabel_card_ge_class_sub_badBound i p
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) =
        ∑ _p : mckayWormaldConfigurationClass i,
          (12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) := by
      simp
    _ ≤ ∑ p : mckayWormaldConfigurationClass i,
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingForwardPredicate p.1.1 x} := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p

/-- Summed over the class: the number of `t`-switchings from `C_{ℓ,δ,t}` is at most `|C_{ℓ,δ,t}| ·
12 t S³`. -/
theorem mckayWormaldTSwitching_forwardClassFiber_card_le_initialChoices
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate p.1.1 x}) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3) := by
  have hterm : ∀ p : mckayWormaldConfigurationClass i,
      Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingForwardPredicate p.1.1 x} ≤
        12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 := by
    intro p
    have htriple := mckayWormaldConfigurationClass_tripleLinkCount_eq i p
    have hloop := mckayWormaldConfigurationClass_loopCount_eq i p
    have hdouble := mckayWormaldConfigurationClass_doubleLinkCount_eq i p
    have hsingle :
        Fintype.card (mckayWormaldSingleLinkEndpoint p.1.1) =
          n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1 := by
      simpa [hloop, hdouble, htriple, Fintype.card_prod] using
        (mckayWormaldSingleLinkEndpoint_card p.1.2)
    have hbound := mckayWormaldTSwitchingForwardLabel_card_le_raw p.1.1
    rw [htriple, hsingle] at hbound
    exact hbound
  calc
    (∑ p : mckayWormaldConfigurationClass i,
      Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingForwardPredicate p.1.1 x}) ≤
        ∑ _p : mckayWormaldConfigurationClass i,
          12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 := by
      apply Finset.sum_le_sum
      intro p hp
      exact hterm p
    _ = Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3) := by
      simp

/-- For `t ≥ 1`, `|C_{ℓ,δ,t}|` times the forward lower bound is at most the number of inverse
switchings from `C_{ℓ,δ,t-1}`. -/
theorem mckayWormaldTSwitching_forwardIncidence_card_ge_reverseValidLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
          (24 * (72 * i.2.2.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
            6 * (36 * i.2.2.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i),
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} := by
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) ≤
        ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldTSwitchingLabel n d //
              mckayWormaldTSwitchingForwardPredicate p.1.1 x} :=
      mckayWormaldTSwitching_forwardClassFiber_card_ge_validLabels i
    _ = ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i),
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} :=
      mckayWormaldTSwitchingTruncated_classFiber_card_eq_sum hi

/-- Ordered triples of distinct ports in `Fin d`. -/
def mckayWormaldTSwitchingOrderedPortTriple (d : ℕ) :=
  {ijk : Fin d × Fin d × Fin d //
    ijk.1 ≠ ijk.2.1 ∧ ijk.1 ≠ ijk.2.2 ∧ ijk.2.1 ≠ ijk.2.2}

noncomputable instance mckayWormaldTSwitchingOrderedPortTripleFintype (d : ℕ) :
    Fintype (mckayWormaldTSwitchingOrderedPortTriple d) := by
  unfold mckayWormaldTSwitchingOrderedPortTriple
  infer_instance

/-- An ordered triple of distinct ports as a dependent triple, for counting. -/
noncomputable def mckayWormaldTSwitchingOrderedPortTripleEquiv (d : ℕ) :
    mckayWormaldTSwitchingOrderedPortTriple d ≃
      Σ i : Fin d, Σ j : {j : Fin d // j ≠ i},
        {k : Fin d // k ≠ i ∧ k ≠ j.1} where
  toFun z :=
    ⟨z.1.1,
      ⟨⟨z.1.2.1, Ne.symm z.2.1⟩,
        ⟨z.1.2.2, Ne.symm z.2.2.1, Ne.symm z.2.2.2⟩⟩⟩
  invFun z :=
    ⟨(z.1, z.2.1.1, z.2.2.1),
      ⟨Ne.symm z.2.1.2, Ne.symm z.2.2.2.1, Ne.symm z.2.2.2.2⟩⟩
  left_inv z := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rfl

theorem mckayWormaldTSwitchingOrderedPortTriple_inner_card
    (d : ℕ) (i : Fin d) (j : Fin d) (hij : j ≠ i) :
    Fintype.card {k : Fin d // k ≠ i ∧ k ≠ j} = d - 2 := by
  have hcomp := Fintype.card_subtype_compl (fun k : Fin d => k = i ∨ k = j)
  have heq : Fintype.card {k : Fin d // k = i ∨ k = j} = 2 :=
    Fintype.card_subtype_eq_or_eq_of_ne (Ne.symm hij)
  rw [heq] at hcomp
  simpa [not_or] using hcomp

/-- There are `d (d - 1) (d - 2)` ordered triples of distinct ports. -/
theorem mckayWormaldTSwitchingOrderedPortTriple_card (d : ℕ) :
    Fintype.card (mckayWormaldTSwitchingOrderedPortTriple d) =
      d * (d - 1) * (d - 2) := by
  rw [Fintype.card_congr (mckayWormaldTSwitchingOrderedPortTripleEquiv d),
    Fintype.card_sigma]
  simp only [Fintype.card_sigma]
  have hinner : ∀ (i : Fin d) (j : {j : Fin d // j ≠ i}),
      Fintype.card {k : Fin d // k ≠ i ∧ k ≠ j.1} = d - 2 := by
    intro i j
    exact mckayWormaldTSwitchingOrderedPortTriple_inner_card d i j.1 j.2
  simp_rw [hinner]
  simp
  ring

/-- A labelled 3-star: a cell together with an ordered triple of distinct ports at it. -/
def mckayWormaldTSwitchingReverseThreeStar (n d : ℕ) :=
  Fin n × mckayWormaldTSwitchingOrderedPortTriple d

noncomputable instance mckayWormaldTSwitchingReverseThreeStarFintype (n d : ℕ) :
    Fintype (mckayWormaldTSwitchingReverseThreeStar n d) := by
  unfold mckayWormaldTSwitchingReverseThreeStar
  infer_instance

/-- There are `M₃ = n d (d - 1) (d - 2)` labelled 3-stars. -/
theorem mckayWormaldTSwitchingReverseThreeStar_card (n d : ℕ) :
    Fintype.card (mckayWormaldTSwitchingReverseThreeStar n d) =
      n * d * (d - 1) * (d - 2) := by
  simp only [mckayWormaldTSwitchingReverseThreeStar, Fintype.card_prod,
    Fintype.card_fin]
  rw [mckayWormaldTSwitchingOrderedPortTriple_card]
  ring

/-- The raw data of an inverse `t`-switching: two labelled 3-stars, the first giving `p1, p2, p3`
and the second `p1', p2', p3'`. -/
def mckayWormaldTSwitchingReverseInitialChoice (n d : ℕ) :=
  mckayWormaldTSwitchingReverseThreeStar n d ×
    mckayWormaldTSwitchingReverseThreeStar n d

noncomputable instance mckayWormaldTSwitchingReverseInitialChoiceFintype (n d : ℕ) :
    Fintype (mckayWormaldTSwitchingReverseInitialChoice n d) := by
  unfold mckayWormaldTSwitchingReverseInitialChoice
  infer_instance

/-- There are `M₃²` pairs of labelled 3-stars. -/
theorem mckayWormaldTSwitchingReverseInitialChoice_card (n d : ℕ) :
    Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) =
      (n * d * (d - 1) * (d - 2)) ^ 2 := by
  simp only [mckayWormaldTSwitchingReverseInitialChoice, Fintype.card_prod]
  rw [mckayWormaldTSwitchingReverseThreeStar_card]
  simp [pow_two]

/-- The pair of 3-stars of a valid inverse switching: the cells of `p1` and `p1'` with the ports of
`p1, p2, p3` and of `p1', p2', p3'`. It is injective
(`mckayWormaldTSwitchingReverseInitialChoiceMap_injective`). -/
noncomputable def mckayWormaldTSwitchingReverseInitialChoiceMap
    {n d : ℕ}
    {r : FinitePairingOn (Fin n × Fin d)}
    (z : {x : mckayWormaldTSwitchingLabel n d //
      mckayWormaldTSwitchingReversePredicate r x}) :
    mckayWormaldTSwitchingReverseInitialChoice n d := by
  have hpoints := z.2.1
  have hA2 : z.1.p2.1 = z.1.p1.1 := by
    exact z.2.2.2.2.2.2.2.2.1
  have hA3 : z.1.p3.1 = z.1.p1.1 := by
    exact z.2.2.2.2.2.2.2.2.2.1
  have hA'2 : z.1.p2'.1 = z.1.p1'.1 := by
    exact z.2.2.2.2.2.2.2.2.2.2.1
  have hA'3 : z.1.p3'.1 = z.1.p1'.1 := by
    exact z.2.2.2.2.2.2.2.2.2.2.2.1
  have hp12 : z.1.p1 ≠ z.1.p2 := by
    intro h
    apply mckayWormaldTSwitchingPointMap_ne hpoints
      (i := (0 : Fin 12)) (j := (2 : Fin 12)) (by decide)
    simpa [mckayWormaldTSwitchingPointMap] using h
  have hp13 : z.1.p1 ≠ z.1.p3 := by
    intro h
    apply mckayWormaldTSwitchingPointMap_ne hpoints
      (i := (0 : Fin 12)) (j := (4 : Fin 12)) (by decide)
    simpa [mckayWormaldTSwitchingPointMap] using h
  have hp23 : z.1.p2 ≠ z.1.p3 := by
    intro h
    apply mckayWormaldTSwitchingPointMap_ne hpoints
      (i := (2 : Fin 12)) (j := (4 : Fin 12)) (by decide)
    simpa [mckayWormaldTSwitchingPointMap] using h
  have hp1'2' : z.1.p1' ≠ z.1.p2' := by
    intro h
    apply mckayWormaldTSwitchingPointMap_ne hpoints
      (i := (1 : Fin 12)) (j := (3 : Fin 12)) (by decide)
    simpa [mckayWormaldTSwitchingPointMap] using h
  have hp1'3' : z.1.p1' ≠ z.1.p3' := by
    intro h
    apply mckayWormaldTSwitchingPointMap_ne hpoints
      (i := (1 : Fin 12)) (j := (5 : Fin 12)) (by decide)
    simpa [mckayWormaldTSwitchingPointMap] using h
  have hp2'3' : z.1.p2' ≠ z.1.p3' := by
    intro h
    apply mckayWormaldTSwitchingPointMap_ne hpoints
      (i := (3 : Fin 12)) (j := (5 : Fin 12)) (by decide)
    simpa [mckayWormaldTSwitchingPointMap] using h
  refine
    ⟨⟨z.1.p1.1,
        ⟨(z.1.p1.2, z.1.p2.2, z.1.p3.2), ?_⟩⟩,
      ⟨z.1.p1'.1,
        ⟨(z.1.p1'.2, z.1.p2'.2, z.1.p3'.2), ?_⟩⟩⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hp12
      apply Prod.ext
      · exact hA2.symm
      · exact h
    · intro h
      apply hp13
      apply Prod.ext
      · exact hA3.symm
      · exact h
    · intro h
      apply hp23
      apply Prod.ext
      · exact hA2.trans hA3.symm
      · exact h
  · refine ⟨?_, ?_, ?_⟩
    · intro h
      apply hp1'2'
      apply Prod.ext
      · exact hA'2.symm
      · exact h
    · intro h
      apply hp1'3'
      apply Prod.ext
      · exact hA'3.symm
      · exact h
    · intro h
      apply hp2'3'
      apply Prod.ext
      · exact hA'2.trans hA'3.symm
      · exact h

lemma mckayWormaldTSwitchingReverseInitialChoiceMap_injective
    {n d : ℕ} {r : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (@mckayWormaldTSwitchingReverseInitialChoiceMap n d r) := by
  intro x y h
  rcases x.2 with ⟨hxpoints, hx14, hx25, hx36, hx1'4', hx2'5', hx3'6',
    hxA2, hxA3, hxA'2, hxA'3, hxcells, hxAA0, hx44_0, hx55_0, hx66_0,
    hxA4_1, hxA4prime_1, hxA5_1, hxA5prime_1, hxA6_1, hxA6prime_1⟩
  rcases y.2 with ⟨hypoints, hy14, hy25, hy36, hy1'4', hy2'5', hy3'6',
    hyA2, hyA3, hyA'2, hyA'3, hycells, hyAA0, hy44_0, hy55_0, hy66_0,
    hyA4_1, hyA4prime_1, hyA5_1, hyA5prime_1, hyA6_1, hyA6prime_1⟩
  have hp1cell : x.1.p1.1 = y.1.p1.1 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d => z.1.1) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp1port : x.1.p1.2 = y.1.p1.2 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d =>
        z.1.2.1.1) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp2port : x.1.p2.2 = y.1.p2.2 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d =>
        z.1.2.1.2.1) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp3port : x.1.p3.2 = y.1.p3.2 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d =>
        z.1.2.1.2.2) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp1'cell : x.1.p1'.1 = y.1.p1'.1 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d => z.2.1) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp1'port : x.1.p1'.2 = y.1.p1'.2 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d =>
        z.2.2.1.1) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp2'port : x.1.p2'.2 = y.1.p2'.2 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d =>
        z.2.2.1.2.1) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp3'port : x.1.p3'.2 = y.1.p3'.2 := by
    have h' := congrArg
      (fun z : mckayWormaldTSwitchingReverseInitialChoice n d =>
        z.2.2.1.2.2) h
    simpa [mckayWormaldTSwitchingReverseInitialChoiceMap] using h'
  have hp1 : x.1.p1 = y.1.p1 := by
    exact Prod.ext hp1cell hp1port
  have hp2 : x.1.p2 = y.1.p2 := by
    apply Prod.ext
    · calc
        x.1.p2.1 = x.1.p1.1 := hxA2
        _ = y.1.p1.1 := hp1cell
        _ = y.1.p2.1 := hyA2.symm
    · exact hp2port
  have hp3 : x.1.p3 = y.1.p3 := by
    apply Prod.ext
    · calc
        x.1.p3.1 = x.1.p1.1 := hxA3
        _ = y.1.p1.1 := hp1cell
        _ = y.1.p3.1 := hyA3.symm
    · exact hp3port
  have hp1' : x.1.p1' = y.1.p1' := by
    exact Prod.ext hp1'cell hp1'port
  have hp2' : x.1.p2' = y.1.p2' := by
    apply Prod.ext
    · calc
        x.1.p2'.1 = x.1.p1'.1 := hxA'2
        _ = y.1.p1'.1 := hp1'cell
        _ = y.1.p2'.1 := hyA'2.symm
    · exact hp2'port
  have hp3' : x.1.p3' = y.1.p3' := by
    apply Prod.ext
    · calc
        x.1.p3'.1 = x.1.p1'.1 := hxA'3
        _ = y.1.p1'.1 := hp1'cell
        _ = y.1.p3'.1 := hyA'3.symm
    · exact hp3'port
  have hp4 : x.1.p4 = y.1.p4 := by
    calc
      x.1.p4 = r.1 x.1.p1 := hx14.symm
      _ = r.1 y.1.p1 := congrArg r.1 hp1
      _ = y.1.p4 := hy14
  have hp5 : x.1.p5 = y.1.p5 := by
    calc
      x.1.p5 = r.1 x.1.p2 := hx25.symm
      _ = r.1 y.1.p2 := congrArg r.1 hp2
      _ = y.1.p5 := hy25
  have hp6 : x.1.p6 = y.1.p6 := by
    calc
      x.1.p6 = r.1 x.1.p3 := hx36.symm
      _ = r.1 y.1.p3 := congrArg r.1 hp3
      _ = y.1.p6 := hy36
  have hp4' : x.1.p4' = y.1.p4' := by
    calc
      x.1.p4' = r.1 x.1.p1' := hx1'4'.symm
      _ = r.1 y.1.p1' := congrArg r.1 hp1'
      _ = y.1.p4' := hy1'4'
  have hp5' : x.1.p5' = y.1.p5' := by
    calc
      x.1.p5' = r.1 x.1.p2' := hx2'5'.symm
      _ = r.1 y.1.p2' := congrArg r.1 hp2'
      _ = y.1.p5' := hy2'5'
  have hp6' : x.1.p6' = y.1.p6' := by
    calc
      x.1.p6' = r.1 x.1.p3' := hx3'6'.symm
      _ = r.1 y.1.p3' := congrArg r.1 hp3'
      _ = y.1.p6' := hy3'6'
  cases x with
  | mk xv hx =>
    cases y with
    | mk yv hy =>
      cases xv with
      | mk xp1 xp1' xp2 xp2' xp3 xp3' xp4 xp4' xp5 xp5' xp6 xp6' =>
        cases yv with
        | mk yp1 yp1' yp2 yp2' yp3 yp3' yp4 yp4' yp5 yp5' yp6 yp6' =>
          simp_all

/-- A pairing has at most as many inverse switchings as pairs of labelled 3-stars. -/
theorem mckayWormaldTSwitching_reverseLabelFiber_card_le_initialChoices
    {n d : ℕ} {r : FinitePairingOn (Fin n × Fin d)} :
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate r x} ≤
      Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) :=
  Fintype.card_le_of_injective
    (mckayWormaldTSwitchingReverseInitialChoiceMap (r := r))
    (mckayWormaldTSwitchingReverseInitialChoiceMap_injective (r := r))

/-- Upper bound: a pairing has at most `M₃²` valid inverse `t`-switchings. -/
theorem mckayWormaldTSwitching_reverseLabelFiber_card_le_starSquare
    {n d : ℕ} (r : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate r x} ≤
      (n * d * (d - 1) * (d - 2)) ^ 2 := by
  calc
    Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate r x} ≤
        Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) :=
      mckayWormaldTSwitching_reverseLabelFiber_card_le_initialChoices
    _ = (n * d * (d - 1) * (d - 2)) ^ 2 :=
      mckayWormaldTSwitchingReverseInitialChoice_card n d

/-- Summed over the class: the number of inverse switchings from `C_{ℓ,δ,t-1}` is at most
`|C_{ℓ,δ,t-1}| · M₃²`. -/
theorem mckayWormaldTSwitching_reverseClassFiber_card_le_starSquare
    {n d : ℕ} (i : mckayWormaldClassIndex n d) :
    (∑ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexTriplePred i),
      Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q.1.1 x}) ≤
      Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        (n * d * (d - 1) * (d - 2)) ^ 2 := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
      (mckayWormaldClassIndexTriplePred i),
      Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} ≤
        (n * d * (d - 1) * (d - 2)) ^ 2 := by
    intro q
    exact mckayWormaldTSwitching_reverseLabelFiber_card_le_starSquare q.1.1
  calc
    (∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i),
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x}) ≤
        ∑ _q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i),
          (n * d * (d - 1) * (d - 2)) ^ 2 := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q
    _ = Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        (n * d * (d - 1) * (d - 2)) ^ 2 := by
      simp

/-- Upper double-counting inequality in the proof of Lemma 4.1 of McKay--Wormald: for `t ≥ 1`,
`|C_{ℓ,δ,t}|` times the forward lower bound `12 t S³ - (24 · 72 t d S² + 6 · 36 t d² S²)` is at most
`|C_{ℓ,δ,t-1}| · M₃²`, where `S = nd - 2ℓ - 4δ - 6t` and `M₃ = n d (d - 1) (d - 2)`. -/
theorem mckayWormaldTSwitching_adjacentClass_incidence_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1) :
    Fintype.card (mckayWormaldConfigurationClass i) *
        (12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
          (24 * (72 * i.2.2.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
            6 * (36 * i.2.2.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) ≤
      Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        (n * d * (d - 1) * (d - 2)) ^ 2 := by
  calc
    Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) ≤
        ∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i),
          Fintype.card
            {x : mckayWormaldTSwitchingLabel n d //
              mckayWormaldTSwitchingReversePredicate q.1.1 x} :=
      mckayWormaldTSwitching_forwardIncidence_card_ge_reverseValidLabels i hi
    _ ≤ Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        (n * d * (d - 1) * (d - 2)) ^ 2 :=
      mckayWormaldTSwitching_reverseClassFiber_card_le_starSquare i

/-- The forward lower bound `12 t S³ - (24 · 72 t d S² + 6 · 36 t d² S²)` is positive when `t ≥ 1`
and `S > 144 d + 18 d²`. -/
theorem mckayWormaldTSwitching_forwardBound_pos_of_residual_large
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1)
    (hres : 144 * d + 18 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) :
    0 <
      (12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
        (24 * (72 * i.2.2.1 * d *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
          6 * (36 * i.2.2.1 * d ^ 2 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) : ℕ) := by
  let R : ℕ := n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1
  change 144 * d + 18 * d ^ 2 < R at hres
  have hR : 0 < R := lt_of_le_of_lt (Nat.zero_le _) hres
  have hmul : R * (144 * d + 18 * d ^ 2) < R * R :=
    Nat.mul_lt_mul_of_pos_left hres hR
  have hfactor : 0 < 12 * i.2.2.1 * R := by
    exact Nat.mul_pos (Nat.mul_pos (by norm_num) hi) hR
  have hmul' :
      (12 * i.2.2.1 * R) * (R * (144 * d + 18 * d ^ 2)) <
        (12 * i.2.2.1 * R) * (R * R) :=
    Nat.mul_lt_mul_of_pos_left hmul hfactor
  have herror :
      24 * (72 * i.2.2.1 * d * R ^ 2) +
          6 * (36 * i.2.2.1 * d ^ 2 * R ^ 2) <
        12 * i.2.2.1 * R ^ 3 := by
    calc
      24 * (72 * i.2.2.1 * d * R ^ 2) +
            6 * (36 * i.2.2.1 * d ^ 2 * R ^ 2) =
          (12 * i.2.2.1 * R) * (R * (144 * d + 18 * d ^ 2)) := by ring
      _ < (12 * i.2.2.1 * R) * (R * R) := hmul'
      _ = 12 * i.2.2.1 * R ^ 3 := by ring
  dsimp [R] at herror ⊢
  exact Nat.sub_pos_of_lt herror

/-- Upper bound on the class ratio in Lemma 4.1 of McKay--Wormald: if `t ≥ 1`, `C_{ℓ,δ,t}` is
nonempty and `S = nd - 2ℓ - 4δ - 6t > 144 d + 18 d²`, then `|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}| ≤ M₃² / (12
t S³ - (24 · 72 t d S² + 6 · 36 t d² S²))`. -/
theorem mckayWormaldTSwitching_adjacentClass_ratio_le
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1)
    (hcard : 0 < Fintype.card (mckayWormaldConfigurationClass i))
    (hres : 144 * d + 18 * d ^ 2 <
      n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) :
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass (mckayWormaldClassIndexTriplePred i)) : ℝ) ≤
      (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) /
        ((12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
          (24 * (72 * i.2.2.1 * d *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
            6 * (36 * i.2.2.1 * d ^ 2 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) : ℕ) : ℝ) := by
  have hforward :=
    mckayWormaldTSwitching_forwardBound_pos_of_residual_large i hi hres
  have hinc :=
    mckayWormaldTSwitching_adjacentClass_incidence_le i hi
  have hleft :
      0 < Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2))) :=
    Nat.mul_pos hcard hforward
  have hright :
      0 < Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) *
          (n * d * (d - 1) * (d - 2)) ^ 2 :=
    lt_of_lt_of_le hleft hinc
  have hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i)) := by
    by_contra h
    have hpred0 :
        Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) = 0 :=
      Nat.eq_zero_of_not_pos h
    simp [hpred0] at hright
  have hincR :
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) : ℕ) : ℝ) ≤
        (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) *
          ((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) := by
    exact_mod_cast hinc
  have hpredR : (0 : ℝ) <
      (Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardR : (0 : ℝ) <
      ((12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
        (24 * (72 * i.2.2.1 * d *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
          6 * (36 * i.2.2.1 * d ^ 2 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) : ℕ) : ℝ) := by
    exact_mod_cast hforward
  apply (div_le_div_iff₀ hpredR hforwardR).2
  calc
    (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((12 * i.2.2.1 *
              (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 -
            (24 * (72 * i.2.2.1 * d *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2) +
              6 * (36 * i.2.2.1 * d ^ 2 *
                (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 2)) : ℕ) : ℝ) ≤
        (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) *
          ((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) := hincR
    _ = ((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) *
          (Fintype.card
            (mckayWormaldConfigurationClass
              (mckayWormaldClassIndexTriplePred i)) : ℝ) := by ring

/-- The eight cells of a pair of 3-stars in `q`, in the order of `mckayWormaldTSwitchingCellMap`:
the two centres `v(p1), v(p1')`, then the cells of the mates `p4, p4'`, `p5, p5'`, `p6, p6'` of the
points at the first, second and third ports of the two stars. -/
def mckayWormaldTSwitchingReverseInitialCellMap
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Fin 8 → Fin n :=
  ![z.1.1, z.2.1,
    (q.1 (z.1.1, z.1.2.1.1)).1,
    (q.1 (z.2.1, z.2.2.1.1)).1,
    (q.1 (z.1.1, z.1.2.1.2.1)).1,
    (q.1 (z.2.1, z.2.2.1.2.1)).1,
    (q.1 (z.1.1, z.1.2.1.2.2)).1,
    (q.1 (z.2.1, z.2.2.1.2.2)).1]

/-- A pair of 3-stars gives a valid inverse switching of `q`: the eight cells are distinct, `q` has
no pair between the two centres or between `v(p_k)` and `v(p_k')` for `k = 4, 5, 6`, and each of the
six pairs from a star point to its mate is a single link. -/
def mckayWormaldTSwitchingReverseGoodChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  Function.Injective (mckayWormaldTSwitchingReverseInitialCellMap q z) ∧
  pairingCellMultiplicity q z.1.1 z.2.1 = 0 ∧
  pairingCellMultiplicity q
      (q.1 (z.1.1, z.1.2.1.1)).1
      (q.1 (z.2.1, z.2.2.1.1)).1 = 0 ∧
  pairingCellMultiplicity q
      (q.1 (z.1.1, z.1.2.1.2.1)).1
      (q.1 (z.2.1, z.2.2.1.2.1)).1 = 0 ∧
  pairingCellMultiplicity q
      (q.1 (z.1.1, z.1.2.1.2.2)).1
      (q.1 (z.2.1, z.2.2.1.2.2)).1 = 0 ∧
  pairingCellMultiplicity q z.1.1
      (q.1 (z.1.1, z.1.2.1.1)).1 = 1 ∧
  pairingCellMultiplicity q z.2.1
      (q.1 (z.2.1, z.2.2.1.1)).1 = 1 ∧
  pairingCellMultiplicity q z.1.1
      (q.1 (z.1.1, z.1.2.1.2.1)).1 = 1 ∧
  pairingCellMultiplicity q z.2.1
      (q.1 (z.2.1, z.2.2.1.2.1)).1 = 1 ∧
  pairingCellMultiplicity q z.1.1
      (q.1 (z.1.1, z.1.2.1.2.2)).1 = 1 ∧
  pairingCellMultiplicity q z.2.1
      (q.1 (z.2.1, z.2.2.1.2.2)).1 = 1

/-- The twelve-endpoint label of a pair of 3-stars: `p1, p2, p3` are the points of the first star,
`p1', p2', p3'` those of the second, and `p4, p5, p6, p4', p5', p6'` are their mates in `q`. -/
noncomputable def mckayWormaldTSwitchingReverseLabelOfInitialChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingLabel n d :=
  { p1 := (z.1.1, z.1.2.1.1)
    p1' := (z.2.1, z.2.2.1.1)
    p2 := (z.1.1, z.1.2.1.2.1)
    p2' := (z.2.1, z.2.2.1.2.1)
    p3 := (z.1.1, z.1.2.1.2.2)
    p3' := (z.2.1, z.2.2.1.2.2)
    p4 := q.1 (z.1.1, z.1.2.1.1)
    p4' := q.1 (z.2.1, z.2.2.1.1)
    p5 := q.1 (z.1.1, z.1.2.1.2.1)
    p5' := q.1 (z.2.1, z.2.2.1.2.1)
    p6 := q.1 (z.1.1, z.1.2.1.2.2)
    p6' := q.1 (z.2.1, z.2.2.1.2.2) }

set_option maxHeartbeats 1000000 in
/-- A good pair of 3-stars gives a valid inverse switching. -/
theorem mckayWormaldTSwitchingReversePredicate_of_goodInitialChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (hz : mckayWormaldTSwitchingReverseGoodChoice q z) :
    mckayWormaldTSwitchingReversePredicate q
      (mckayWormaldTSwitchingReverseLabelOfInitialChoice q z) := by
  rcases hz with ⟨hcell, hcenter, h44_0, h55_0, h66_0, h41, h4'1', h51,
    h5'1', h61, h6'1'⟩
  have hp12 :
      (z.1.1, z.1.2.1.1) ≠ (z.1.1, z.1.2.1.2.1) := by
    intro h
    exact z.1.2.2.1 (congrArg Prod.snd h)
  have hp13 :
      (z.1.1, z.1.2.1.1) ≠ (z.1.1, z.1.2.1.2.2) := by
    intro h
    exact z.1.2.2.2.1 (congrArg Prod.snd h)
  have hp23 :
      (z.1.1, z.1.2.1.2.1) ≠ (z.1.1, z.1.2.1.2.2) := by
    intro h
    exact z.1.2.2.2.2 (congrArg Prod.snd h)
  have hp1'2' :
      (z.2.1, z.2.2.1.1) ≠ (z.2.1, z.2.2.1.2.1) := by
    intro h
    exact z.2.2.2.1 (congrArg Prod.snd h)
  have hp1'3' :
      (z.2.1, z.2.2.1.1) ≠ (z.2.1, z.2.2.1.2.2) := by
    intro h
    exact z.2.2.2.2.1 (congrArg Prod.snd h)
  have hp2'3' :
      (z.2.1, z.2.2.1.2.1) ≠ (z.2.1, z.2.2.1.2.2) := by
    intro h
    exact z.2.2.2.2.2 (congrArg Prod.snd h)
  let I : Fin 12 → Fin 8 := ![0, 1, 0, 1, 0, 1, 2, 3, 4, 5, 6, 7]
  let P := mckayWormaldTSwitchingPointMap
    (z.1.1, z.1.2.1.1) (z.2.1, z.2.2.1.1)
    (z.1.1, z.1.2.1.2.1) (z.2.1, z.2.2.1.2.1)
    (z.1.1, z.1.2.1.2.2) (z.2.1, z.2.2.1.2.2)
    (q.1 (z.1.1, z.1.2.1.1)) (q.1 (z.2.1, z.2.2.1.1))
    (q.1 (z.1.1, z.1.2.1.2.1)) (q.1 (z.2.1, z.2.2.1.2.1))
    (q.1 (z.1.1, z.1.2.1.2.2)) (q.1 (z.2.1, z.2.2.1.2.2))
  have hpointCell (i : Fin 12) :
      (P i).1 = mckayWormaldTSwitchingReverseInitialCellMap q z (I i) := by
    fin_cases i <;>
      simp [P, I, mckayWormaldTSwitchingReverseInitialCellMap,
        mckayWormaldTSwitchingPointMap]
  have hpoint_ne_of_cell_ne {i j : Fin 12} (hij : I i ≠ I j) :
      P i ≠ P j := by
    intro heq
    apply hij
    apply hcell
    exact (hpointCell i).symm.trans
      ((congrArg Prod.fst heq).trans (hpointCell j))
  have hpoints : Function.Injective
      P := by
    intro i j hij
    let i0 := i
    let j0 := j
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact False.elim (hp12 hij)
      | exact False.elim (hp12 hij.symm)
      | exact False.elim (hp13 hij)
      | exact False.elim (hp13 hij.symm)
      | exact False.elim (hp23 hij)
      | exact False.elim (hp23 hij.symm)
      | exact False.elim (hp1'2' hij)
      | exact False.elim (hp1'2' hij.symm)
      | exact False.elim (hp1'3' hij)
      | exact False.elim (hp1'3' hij.symm)
      | exact False.elim (hp2'3' hij)
      | exact False.elim (hp2'3' hij.symm)
      | exfalso
        apply hpoint_ne_of_cell_ne (i := i0) (j := j0)
        · decide
        · exact hij
  have hcell' :
      mckayWormaldTSwitchingEightCellsDistinct
        (z.1.1, z.1.2.1.1) (z.2.1, z.2.2.1.1)
        (q.1 (z.1.1, z.1.2.1.1)) (q.1 (z.2.1, z.2.2.1.1))
        (q.1 (z.1.1, z.1.2.1.2.1)) (q.1 (z.2.1, z.2.2.1.2.1))
        (q.1 (z.1.1, z.1.2.1.2.2)) (q.1 (z.2.1, z.2.2.1.2.2)) := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap,
      mckayWormaldTSwitchingEightCellsDistinct,
      mckayWormaldTSwitchingCellMap] using hcell
  unfold mckayWormaldTSwitchingReversePredicate
  dsimp [mckayWormaldTSwitchingReverseLabelOfInitialChoice]
  exact ⟨by simpa [P] using hpoints, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, hcell', hcenter, h44_0, h55_0, h66_0,
    h41, h4'1', h51, h5'1', h61, h6'1'⟩

/-- The label map from good pairs of 3-stars to valid inverse switchings. -/
noncomputable def mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseGoodChoice q z} →
      {x : mckayWormaldTSwitchingLabel n d //
        mckayWormaldTSwitchingReversePredicate q x} := by
  intro z
  exact ⟨mckayWormaldTSwitchingReverseLabelOfInitialChoice q z.1,
    mckayWormaldTSwitchingReversePredicate_of_goodInitialChoice q z.1 z.2⟩

lemma mckayWormaldTSwitchingReverseLabelOfInitialChoice_injective
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Function.Injective
      (mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap q) := by
  intro x y hxy
  apply Subtype.ext
  change x.1 = y.1
  have hp1 : x.1.1.1 = y.1.1.1 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p1.1) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp1port : x.1.1.2.1.1 = y.1.1.2.1.1 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p1.2) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp2port : x.1.1.2.1.2.1 = y.1.1.2.1.2.1 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p2.2) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp3port : x.1.1.2.1.2.2 = y.1.1.2.1.2.2 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p3.2) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp1' : x.1.2.1 = y.1.2.1 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p1'.1) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp1'port : x.1.2.2.1.1 = y.1.2.2.1.1 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p1'.2) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp2'port : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p2'.2) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hp3'port : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 := by
    have h := congrArg
      (fun z : {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} => z.1.p3'.2) hxy
    simpa [mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap,
      mckayWormaldTSwitchingReverseLabelOfInitialChoice] using h
  have hstar : x.1.1 = y.1.1 := by
    apply Prod.ext
    · exact hp1
    · apply Subtype.ext
      apply Prod.ext
      · exact hp1port
      · apply Prod.ext
        · exact hp2port
        · exact hp3port
  have hstar' : x.1.2 = y.1.2 := by
    apply Prod.ext
    · exact hp1'
    · apply Subtype.ext
      apply Prod.ext
      · exact hp1'port
      · apply Prod.ext
        · exact hp2'port
        · exact hp3'port
  exact Prod.ext hstar hstar'

/-- The two 3-stars have the same centre. -/
def mckayWormaldTSwitchingReverseCenterCellBadChoice
    {n d : ℕ}
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  z.1.1 = z.2.1

/-- Pairs of 3-stars with equal centres number at most `M₃ · d (d - 1) (d - 2)`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_centerCell_le
    (n d : ℕ) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterCellBadChoice z} ≤
      (n * d * (d - 1) * (d - 2)) * (d * (d - 1) * (d - 2)) := by
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterCellBadChoice z} →
      mckayWormaldTSwitchingReverseThreeStar n d ×
        mckayWormaldTSwitchingOrderedPortTriple d :=
    fun z => (z.1.1, z.1.2.2)
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hstar : x.1.1 = y.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            mckayWormaldTSwitchingOrderedPortTriple d => w.1) h
    have htriple : x.1.2.2 = y.1.2.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            mckayWormaldTSwitchingOrderedPortTriple d => w.2) h
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · apply Prod.ext
      · calc
          x.1.2.1 = x.1.1.1 := x.2.symm
          _ = y.1.1.1 := congrArg Prod.fst hstar
          _ = y.1.2.1 := y.2
      · exact htriple
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterCellBadChoice z} ≤
        Fintype.card
          (mckayWormaldTSwitchingReverseThreeStar n d ×
            mckayWormaldTSwitchingOrderedPortTriple d) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldTSwitchingReverseThreeStar n d) *
        Fintype.card (mckayWormaldTSwitchingOrderedPortTriple d) := by
      simp
    _ = (n * d * (d - 1) * (d - 2)) * (d * (d - 1) * (d - 2)) := by
      rw [mckayWormaldTSwitchingReverseThreeStar_card,
        mckayWormaldTSwitchingOrderedPortTriple_card]

/-- `q` already has a pair between the two centres. -/
def mckayWormaldTSwitchingReverseCenterPairBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0

/-- Pairs of 3-stars with a pair of `q` between their centres number at most `M₃ d⁴`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_centerPair_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterPairBadChoice q z} ≤
      (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterPairBadChoice q z},
        Nonempty (pairingCellFiber q z.1.1.1 z.1.2.1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [mckayWormaldTSwitchingReverseCenterPairBadChoice,
        pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterPairBadChoice q z},
        pairingCellFiber q z.1.1.1 z.1.2.1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterPairBadChoice q z} →
      mckayWormaldTSwitchingReverseThreeStar n d ×
        (Fin d × (Fin d × (Fin d × Fin d))) :=
    fun z =>
      (z.1.1,
        ((choose z).1,
          (z.1.2.2.1.1,
            (z.1.2.2.1.2.1, z.1.2.2.1.2.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hstar : x.1.1 = y.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.1) h
    have hport1 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.2.1) h
    have hport2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.2.2.1) h
    have hport3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.2.2.2) h
    have hcenter : x.1.2.1 = y.1.2.1 := by
      calc
        x.1.2.1 = (q.1 (x.1.1.1, (choose x).1)).1 :=
          (choose x).property.symm
        _ = (q.1 (y.1.1.1, (choose y).1)).1 := by
          exact congrArg (fun p : Fin n × Fin d => (q.1 p).1)
            (Prod.ext
              (congrArg
                (fun w : mckayWormaldTSwitchingReverseThreeStar n d => w.1)
                hstar)
              hchoose)
        _ = y.1.2.1 := (choose y).property
    have htriple : x.1.2.2.1 = y.1.2.2.1 := by
      apply Prod.ext
      · exact hport1
      · apply Prod.ext
        · exact hport2
        · exact hport3
    have hstar' : x.1.2 = y.1.2 := by
      apply Prod.ext
      · exact hcenter
      · apply Subtype.ext
        exact htriple
    apply Subtype.ext
    exact Prod.ext hstar hstar'
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterPairBadChoice q z} ≤
        Fintype.card
          (mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldTSwitchingReverseThreeStar n d) *
        Fintype.card (Fin d × (Fin d × (Fin d × Fin d))) := by
      simp
    _ = (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
      rw [mckayWormaldTSwitchingReverseThreeStar_card]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The first centre is the cell of the mate of `p1'`. -/
def mckayWormaldTSwitchingReverseCenterMateCellBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  z.1.1 = (q.1 (z.2.1, z.2.2.1.1)).1

/-- Pairs of 3-stars whose first centre is the cell of the mate of `p1'` number at most `M₃ d³`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_centerMateCell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterMateCellBadChoice q z} ≤
      (n * d * (d - 1) * (d - 2)) * d ^ 3 := by
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterMateCellBadChoice q z} →
      mckayWormaldTSwitchingReverseThreeStar n d ×
        (Fin d × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1,
        ((q.1 (z.1.2.1, z.1.2.2.1.1)).2,
          (z.1.2.2.1.2.1, z.1.2.2.1.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hstar : x.1.1 = y.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.1) h
    have hport1 : (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
        (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.2.1) h
    have hport2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.2.2.1) h
    have hport3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.2.2.2) h
    have hqcell :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 = x.1.1.1 := x.2.symm
        _ = y.1.1.1 := congrArg
          (fun p : mckayWormaldTSwitchingReverseThreeStar n d => p.1) hstar
        _ = (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := y.2
    have hqpoint :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) := by
      exact Prod.ext hqcell hport1
    have hp1' :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hqpoint
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hcenter : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hp1'
    have hportFirst : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hp1'
    have hstar' : x.1.2 = y.1.2 := by
      apply Prod.ext
      · exact hcenter
      · apply Subtype.ext
        apply Prod.ext
        · exact hportFirst
        · apply Prod.ext
          · exact hport2
          · exact hport3
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hstar'
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterMateCellBadChoice q z} ≤
        Fintype.card
          (mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldTSwitchingReverseThreeStar n d) *
        Fintype.card (Fin d × (Fin d × Fin d)) := by
      simp
    _ = (n * d * (d - 1) * (d - 2)) * d ^ 3 := by
      rw [mckayWormaldTSwitchingReverseThreeStar_card]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- The first centre is the cell of the mate of `p2'`. -/
def mckayWormaldTSwitchingReverseCenterMateSecondCellBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  z.1.1 = (q.1 (z.2.1, z.2.2.1.2.1)).1

/-- Pairs of 3-stars whose first centre is the cell of the mate of `p2'` number at most `M₃ d³`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_centerMateSecondCell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterMateSecondCellBadChoice q z} ≤
      (n * d * (d - 1) * (d - 2)) * d ^ 3 := by
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseCenterMateSecondCellBadChoice q z} →
      mckayWormaldTSwitchingReverseThreeStar n d ×
        (Fin d × (Fin d × Fin d)) :=
    fun z =>
      (z.1.1,
        ((q.1 (z.1.2.1, z.1.2.2.1.2.1)).2,
          (z.1.2.2.1.1, z.1.2.2.1.2.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hstar : x.1.1 = y.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.1) h
    have hportSelected :
        (q.1 (x.1.2.1, x.1.2.2.1.2.1)).2 =
          (q.1 (y.1.2.1, y.1.2.2.1.2.1)).2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.2.1) h
    have hportFirst : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.2.2.1) h
    have hportThird : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d)) => w.2.2.2) h
    have hqcell :
        (q.1 (x.1.2.1, x.1.2.2.1.2.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.2.1)).1 = x.1.1.1 := x.2.symm
        _ = y.1.1.1 := congrArg
          (fun p : mckayWormaldTSwitchingReverseThreeStar n d => p.1) hstar
        _ = (q.1 (y.1.2.1, y.1.2.2.1.2.1)).1 := y.2
    have hqpoint :
        q.1 (x.1.2.1, x.1.2.2.1.2.1) =
          q.1 (y.1.2.1, y.1.2.2.1.2.1) := by
      exact Prod.ext hqcell hportSelected
    have hp2' :
        (x.1.2.1, x.1.2.2.1.2.1) =
          (y.1.2.1, y.1.2.2.1.2.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.2.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2.1)) :=
          congrArg q.1 hqpoint
        _ = (y.1.2.1, y.1.2.2.1.2.1) :=
          q.property.1 _
    have hcenter : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hp2'
    have hportSecond : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hp2'
    have hstar' : x.1.2 = y.1.2 := by
      apply Prod.ext
      · exact hcenter
      · apply Subtype.ext
        apply Prod.ext
        · exact hportFirst
        · apply Prod.ext
          · exact hportSecond
          · exact hportThird
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hstar'
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterMateSecondCellBadChoice q z} ≤
        Fintype.card
          (mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × Fin d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldTSwitchingReverseThreeStar n d) *
        Fintype.card (Fin d × (Fin d × Fin d)) := by
      simp
    _ = (n * d * (d - 1) * (d - 2)) * d ^ 3 := by
      rw [mckayWormaldTSwitchingReverseThreeStar_card]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- `q` already has a pair between `v(p4)` and `v(p4')`, the cells of the mates of `p1` and `p1'`.
-/
def mckayWormaldTSwitchingReverseExistingMatePairBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q
      (q.1 (z.1.1, z.1.2.1.1)).1
      (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0

/-- Pairs of 3-stars with a pair of `q` between `v(p4)` and `v(p4')` number at most `M₃ d⁴`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_existingMatePair_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} ≤
      (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
  have hfiber :
      ∀ z :
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z},
        Nonempty
          (pairingCellFiber q
            (q.1 (z.1.1.1, z.1.1.2.1.1)).1
            (q.1 (z.1.2.1, z.1.2.2.1.1)).1) := by
    intro z
    rw [← Fintype.card_pos_iff]
    exact Nat.pos_of_ne_zero (by
      simpa [mckayWormaldTSwitchingReverseExistingMatePairBadChoice,
        pairingCellMultiplicity] using z.2)
  let choose :
      ∀ z :
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z},
        pairingCellFiber q
          (q.1 (z.1.1.1, z.1.1.2.1.1)).1
          (q.1 (z.1.2.1, z.1.2.2.1.1)).1 :=
    fun z => Classical.choice (hfiber z)
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} →
      mckayWormaldTSwitchingReverseThreeStar n d ×
        (Fin d × (Fin d × (Fin d × Fin d))) :=
    fun z =>
      (z.1.1,
        ((choose z).1,
          ((q.1 (z.1.2.1, z.1.2.2.1.1)).2,
            (z.1.2.2.1.2.1, z.1.2.2.1.2.2))))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hstar : x.1.1 = y.1.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.1) h
    have hchoose : (choose x).1 = (choose y).1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.1) h
    have hqport : (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
        (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.2.1) h
    have hp2port : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.2.2.1) h
    have hp3port : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d))) => w.2.2.2.2) h
    have hB :
        (q.1 (x.1.1.1, x.1.1.2.1.1)).1 =
          (q.1 (y.1.1.1, y.1.1.2.1.1)).1 := by
      exact congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d =>
          (q.1 (w.1, w.2.1.1)).1) hstar
    have hBprime :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      calc
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
            (q.1 ((q.1 (x.1.1.1, x.1.1.2.1.1)).1, (choose x).1)).1 :=
          (choose x).property.symm
        _ = (q.1 ((q.1 (y.1.1.1, y.1.1.2.1.1)).1, (choose y).1)).1 := by
          exact congrArg (fun p : Fin n × Fin d => p.1)
            (congrArg q.1 (Prod.ext hB hchoose))
        _ = (q.1 (y.1.2.1, y.1.2.2.1.1)).1 :=
          (choose y).property
    have hqpoint :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) := by
      exact Prod.ext hBprime hqport
    have hp1' :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hqpoint
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hcenter : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hp1'
    have hportFirst : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hp1'
    have hstar' : x.1.2 = y.1.2 := by
      apply Prod.ext
      · exact hcenter
      · apply Subtype.ext
        apply Prod.ext
        · exact hportFirst
        · apply Prod.ext
          · exact hp2port
          · exact hp3port
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hstar'
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} ≤
        Fintype.card
          (mckayWormaldTSwitchingReverseThreeStar n d ×
            (Fin d × (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldTSwitchingReverseThreeStar n d) *
        Fintype.card (Fin d × (Fin d × (Fin d × Fin d))) := by
      simp
    _ = (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
      rw [mckayWormaldTSwitchingReverseThreeStar_card]
      simp only [Fintype.card_prod, Fintype.card_fin]
      ring

/-- `q` already has a pair between `v(p5)` and `v(p5')`. -/
def mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q
      (q.1 (z.1.1, z.1.2.1.2.1)).1
      (q.1 (z.2.1, z.2.2.1.2.1)).1 ≠ 0

/-- `q` already has a pair between `v(p6)` and `v(p6')`. -/
def mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  pairingCellMultiplicity q
      (q.1 (z.1.1, z.1.2.1.2.2)).1
      (q.1 (z.2.1, z.2.2.1.2.2)).1 ≠ 0

/-- Swap the first two ports of an ordered port triple. -/
def mckayWormaldTSwitchingReversePortSwap12 {d : ℕ}
    (t : mckayWormaldTSwitchingOrderedPortTriple d) :
    mckayWormaldTSwitchingOrderedPortTriple d :=
  ⟨(t.1.2.1, t.1.1, t.1.2.2),
    ⟨Ne.symm t.2.1, t.2.2.2, t.2.2.1⟩⟩

/-- Swap the first and third ports of an ordered port triple. -/
def mckayWormaldTSwitchingReversePortSwap13 {d : ℕ}
    (t : mckayWormaldTSwitchingOrderedPortTriple d) :
    mckayWormaldTSwitchingOrderedPortTriple d :=
  ⟨(t.1.2.2, t.1.2.1, t.1.1),
    ⟨Ne.symm t.2.2.2, Ne.symm t.2.2.1, Ne.symm t.2.1⟩⟩

lemma mckayWormaldTSwitchingReversePortSwap12_involutive {d : ℕ}
    (t : mckayWormaldTSwitchingOrderedPortTriple d) :
    mckayWormaldTSwitchingReversePortSwap12
        (mckayWormaldTSwitchingReversePortSwap12 t) = t := by
  apply Subtype.ext
  rfl

lemma mckayWormaldTSwitchingReversePortSwap13_involutive {d : ℕ}
    (t : mckayWormaldTSwitchingOrderedPortTriple d) :
    mckayWormaldTSwitchingReversePortSwap13
        (mckayWormaldTSwitchingReversePortSwap13 t) = t := by
  apply Subtype.ext
  rfl

/-- Swap the first two ports of both stars, exchanging the roles of `p1, p2` and of `p1', p2'`. -/
def mckayWormaldTSwitchingReverseInitialChoicePortSwap12 {n d : ℕ}
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoice n d :=
  ((z.1.1, mckayWormaldTSwitchingReversePortSwap12 z.1.2),
    (z.2.1, mckayWormaldTSwitchingReversePortSwap12 z.2.2))

/-- Swap the first and third ports of both stars, exchanging the roles of `p1, p3` and of `p1',
p3'`. -/
def mckayWormaldTSwitchingReverseInitialChoicePortSwap13 {n d : ℕ}
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoice n d :=
  ((z.1.1, mckayWormaldTSwitchingReversePortSwap13 z.1.2),
    (z.2.1, mckayWormaldTSwitchingReversePortSwap13 z.2.2))

/-- Exchange the two stars, and so the roles of each `p_k` and `p_k'`. -/
def mckayWormaldTSwitchingReverseInitialChoiceStarSwap {n d : ℕ}
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoice n d :=
  (z.2, z.1)

/-- Exchange the two stars and swap the first two ports of each. -/
def mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star {n d : ℕ}
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoice n d :=
  ((z.2.1, mckayWormaldTSwitchingReversePortSwap12 z.2.2),
    (z.1.1, mckayWormaldTSwitchingReversePortSwap12 z.1.2))

/-- Exchange the two stars and swap the first and third ports of each. -/
def mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star {n d : ℕ}
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoice n d :=
  ((z.2.1, mckayWormaldTSwitchingReversePortSwap13 z.2.2),
    (z.1.1, mckayWormaldTSwitchingReversePortSwap13 z.1.2))

lemma mckayWormaldTSwitchingReverseInitialChoicePortSwap12_involutive
    {n d : ℕ} (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoicePortSwap12
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap12 z) = z := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap12_involutive _
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap12_involutive _

lemma mckayWormaldTSwitchingReverseInitialChoicePortSwap13_involutive
    {n d : ℕ} (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoicePortSwap13
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap13 z) = z := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap13_involutive _
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap13_involutive _

lemma mckayWormaldTSwitchingReverseInitialChoiceStarSwap_involutive
    {n d : ℕ} (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoiceStarSwap
        (mckayWormaldTSwitchingReverseInitialChoiceStarSwap z) = z := by
  rfl

lemma mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star_involutive
    {n d : ℕ} (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star z) = z := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap12_involutive _
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap12_involutive _

lemma mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star_involutive
    {n d : ℕ} (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star z) = z := by
  apply Prod.ext
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap13_involutive _
  · apply Prod.ext
    · rfl
    · exact mckayWormaldTSwitchingReversePortSwap13_involutive _

/-- The positions of the first-star cells `v(p1), v(p4), v(p5), v(p6)` in
`mckayWormaldTSwitchingReverseInitialCellMap`. -/
def mckayWormaldTSwitchingReverseCrossStarCellFirstIndex : Fin 4 → Fin 8 :=
  ![0, 2, 4, 6]

/-- The positions of the second-star cells `v(p1'), v(p4'), v(p5'), v(p6')` in
`mckayWormaldTSwitchingReverseInitialCellMap`. -/
def mckayWormaldTSwitchingReverseCrossStarCellSecondIndex : Fin 4 → Fin 8 :=
  ![1, 3, 5, 7]

/-- The four cells of the first star: its centre `v(p1)` and the cells `v(p4), v(p5), v(p6)` of the
mates of its points. -/
def mckayWormaldTSwitchingReverseFirstStarCell
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (i : Fin 4) : Fin n :=
  ![z.1.1,
    (q.1 (z.1.1, z.1.2.1.1)).1,
    (q.1 (z.1.1, z.1.2.1.2.1)).1,
    (q.1 (z.1.1, z.1.2.1.2.2)).1] i

/-- The four cells of the second star: its centre `v(p1')` and the cells `v(p4'), v(p5'), v(p6')` of
the mates of its points. -/
def mckayWormaldTSwitchingReverseSecondStarCell
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (j : Fin 4) : Fin n :=
  ![z.2.1,
    (q.1 (z.2.1, z.2.2.1.1)).1,
    (q.1 (z.2.1, z.2.2.1.2.1)).1,
    (q.1 (z.2.1, z.2.2.1.2.2)).1] j

/-- The `i`-th cell of the first star equals the `j`-th cell of the second star. -/
def mckayWormaldTSwitchingReverseCrossStarCellCollision
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (ij : Fin 4 × Fin 4) : Prop :=
  mckayWormaldTSwitchingReverseFirstStarCell q z ij.1 =
    mckayWormaldTSwitchingReverseSecondStarCell q z ij.2

/-- Some cell of the first star equals some cell of the second star. -/
def mckayWormaldTSwitchingReverseFullCrossStarCellCollision
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  ∃ ij : Fin 4 × Fin 4,
    mckayWormaldTSwitchingReverseCrossStarCellCollision q z ij

/-- Data that recovers the second star once its `j`-th cell is known: for `j = 0` its three ports;
for `j = k ≥ 1`, the port of the mate of its `k`-th point together with its other two ports. -/
def mckayWormaldTSwitchingReverseSecondStarCellCarrier
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    Fin 4 → Fin d × (Fin d × Fin d) :=
  ![(z.2.2.1.1, (z.2.2.1.2.1, z.2.2.1.2.2)),
    ((q.1 (z.2.1, z.2.2.1.1)).2,
      (z.2.2.1.2.1, z.2.2.1.2.2)),
    ((q.1 (z.2.1, z.2.2.1.2.1)).2,
      (z.2.2.1.1, z.2.2.1.2.2)),
    ((q.1 (z.2.1, z.2.2.1.2.2)).2,
      (z.2.2.1.1, z.2.2.1.2.1))]

/-- The first star together with `mckayWormaldTSwitchingReverseSecondStarCellCarrier`. On the pairs
of 3-stars whose `i`-th first-star cell equals the `j`-th second-star cell it is injective
(`mckayWormaldTSwitchingReverseCrossStarCellCarrier_injective`). -/
def mckayWormaldTSwitchingReverseCrossStarCellCarrier
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (j : Fin 4) :
    mckayWormaldTSwitchingReverseThreeStar n d ×
      (Fin d × (Fin d × Fin d)) :=
  (z.1, mckayWormaldTSwitchingReverseSecondStarCellCarrier q z j)

lemma mckayWormaldTSwitchingReverseInitialCellMap_firstStarCell
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (i : Fin 4) :
    mckayWormaldTSwitchingReverseInitialCellMap q z
        (mckayWormaldTSwitchingReverseCrossStarCellFirstIndex i) =
      mckayWormaldTSwitchingReverseFirstStarCell q z i := by
  fin_cases i <;>
    rfl

lemma mckayWormaldTSwitchingReverseInitialCellMap_secondStarCell
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (j : Fin 4) :
    mckayWormaldTSwitchingReverseInitialCellMap q z
        (mckayWormaldTSwitchingReverseCrossStarCellSecondIndex j) =
      mckayWormaldTSwitchingReverseSecondStarCell q z j := by
  fin_cases j <;>
    rfl

lemma mckayWormaldTSwitchingReverseCrossStarCellCarrier_injective
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (i j : Fin 4) :
    Function.Injective
      (fun z :
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCrossStarCellCollision q z (i, j)} =>
        mckayWormaldTSwitchingReverseCrossStarCellCarrier q z.1 j) := by
  intro x y h
  have hstar : x.1.1 = y.1.1 :=
    congrArg
      (fun w :
        mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.1) h
  have hfirstCell :
      mckayWormaldTSwitchingReverseFirstStarCell q x.1 i =
        mckayWormaldTSwitchingReverseFirstStarCell q y.1 i := by
    exact congrArg
      (fun s : mckayWormaldTSwitchingReverseThreeStar n d =>
        mckayWormaldTSwitchingReverseFirstStarCell q (s, x.1.2) i) hstar
  have hsecondCell :
      mckayWormaldTSwitchingReverseSecondStarCell q x.1 j =
        mckayWormaldTSwitchingReverseSecondStarCell q y.1 j := by
    calc
      mckayWormaldTSwitchingReverseSecondStarCell q x.1 j =
          mckayWormaldTSwitchingReverseFirstStarCell q x.1 i := x.2.symm
      _ = mckayWormaldTSwitchingReverseFirstStarCell q y.1 i := hfirstCell
      _ = mckayWormaldTSwitchingReverseSecondStarCell q y.1 j := y.2
  have hfinish :
      ∀ (hc : x.1.2.1 = y.1.2.1)
        (hp1 : x.1.2.2.1.1 = y.1.2.2.1.1)
        (hp2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1)
        (hp3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2),
        x.1.2 = y.1.2 := by
    intro hc hp1 hp2 hp3
    apply Prod.ext
    · exact hc
    · apply Subtype.ext
      apply Prod.ext
      · exact hp1
      · apply Prod.ext
        · exact hp2
        · exact hp3
  fin_cases j
  ·
    have hp1 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.1) h
    have hp2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.1) h
    have hp3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.2) h
    have hc : x.1.2.1 = y.1.2.1 := by
      simpa [mckayWormaldTSwitchingReverseSecondStarCell] using hsecondCell
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hfinish hc hp1 hp2 hp3
  ·
    have hqport : (q.1 (x.1.2.1, x.1.2.2.1.1)).2 =
        (q.1 (y.1.2.1, y.1.2.2.1.1)).2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.1) h
    have hp2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.1) h
    have hp3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.2) h
    have hqcell :
        (q.1 (x.1.2.1, x.1.2.2.1.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.1)).1 := by
      simpa [mckayWormaldTSwitchingReverseSecondStarCell] using hsecondCell
    have hqpoint :
        q.1 (x.1.2.1, x.1.2.2.1.1) =
          q.1 (y.1.2.1, y.1.2.2.1.1) :=
      Prod.ext hqcell hqport
    have hp1' :
        (x.1.2.1, x.1.2.2.1.1) =
          (y.1.2.1, y.1.2.2.1.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.1)) :=
          congrArg q.1 hqpoint
        _ = (y.1.2.1, y.1.2.2.1.1) :=
          q.property.1 _
    have hc : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hp1'
    have hp1 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hp1'
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hfinish hc hp1 hp2 hp3
  ·
    have hqport : (q.1 (x.1.2.1, x.1.2.2.1.2.1)).2 =
        (q.1 (y.1.2.1, y.1.2.2.1.2.1)).2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.1) h
    have hp1 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.1) h
    have hp3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.2) h
    have hqcell :
        (q.1 (x.1.2.1, x.1.2.2.1.2.1)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2.1)).1 := by
      simpa [mckayWormaldTSwitchingReverseSecondStarCell] using hsecondCell
    have hqpoint :
        q.1 (x.1.2.1, x.1.2.2.1.2.1) =
          q.1 (y.1.2.1, y.1.2.2.1.2.1) :=
      Prod.ext hqcell hqport
    have hp2' :
        (x.1.2.1, x.1.2.2.1.2.1) =
          (y.1.2.1, y.1.2.2.1.2.1) := by
      calc
        (x.1.2.1, x.1.2.2.1.2.1) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2.1)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2.1)) :=
          congrArg q.1 hqpoint
        _ = (y.1.2.1, y.1.2.2.1.2.1) :=
          q.property.1 _
    have hc : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hp2'
    have hp2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.2) hp2'
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hfinish hc hp1 hp2 hp3
  ·
    have hqport : (q.1 (x.1.2.1, x.1.2.2.1.2.2)).2 =
        (q.1 (y.1.2.1, y.1.2.2.1.2.2)).2 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.1) h
    have hp1 : x.1.2.2.1.1 = y.1.2.2.1.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.1) h
    have hp2 : x.1.2.2.1.2.1 = y.1.2.2.1.2.1 :=
      congrArg
        (fun w : mckayWormaldTSwitchingReverseThreeStar n d ×
          (Fin d × (Fin d × Fin d)) => w.2.2.2) h
    have hqcell :
        (q.1 (x.1.2.1, x.1.2.2.1.2.2)).1 =
          (q.1 (y.1.2.1, y.1.2.2.1.2.2)).1 := by
      simpa [mckayWormaldTSwitchingReverseSecondStarCell] using hsecondCell
    have hqpoint :
        q.1 (x.1.2.1, x.1.2.2.1.2.2) =
          q.1 (y.1.2.1, y.1.2.2.1.2.2) :=
      Prod.ext hqcell hqport
    have hp3' :
        (x.1.2.1, x.1.2.2.1.2.2) =
          (y.1.2.1, y.1.2.2.1.2.2) := by
      calc
        (x.1.2.1, x.1.2.2.1.2.2) =
            q.1 (q.1 (x.1.2.1, x.1.2.2.1.2.2)) :=
          (q.property.1 _).symm
        _ = q.1 (q.1 (y.1.2.1, y.1.2.2.1.2.2)) :=
          congrArg q.1 hqpoint
        _ = (y.1.2.1, y.1.2.2.1.2.2) :=
          q.property.1 _
    have hc : x.1.2.1 = y.1.2.1 :=
      congrArg (fun p : Fin n × Fin d => p.1) hp3'
    have hp3 : x.1.2.2.1.2.2 = y.1.2.2.1.2.2 :=
      congrArg (fun p : Fin n × Fin d => p.2) hp3'
    apply Subtype.ext
    apply Prod.ext
    · exact hstar
    · exact hfinish hc hp1 hp2 hp3

noncomputable instance mckayWormaldTSwitchingReverseFullCrossStarCellCollisionFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} := by
  unfold mckayWormaldTSwitchingReverseFullCrossStarCellCollision
  infer_instance

/-- An injection of the pairs of 3-stars sharing a cell into `(Fin 4 × Fin 4) × 3-stars × Fin d³`:
record a shared cell and the carrier data. -/
noncomputable def mckayWormaldTSwitchingReverseFullCrossStarCellCollisionMap
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (z : {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z}) :
    (Fin 4 × Fin 4) ×
      (mckayWormaldTSwitchingReverseThreeStar n d ×
        (Fin d × (Fin d × Fin d))) := by
  let ij := Classical.choose z.2
  exact ⟨ij, mckayWormaldTSwitchingReverseCrossStarCellCarrier q z.1 ij.2⟩

lemma mckayWormaldTSwitchingReverseFullCrossStarCellCollisionMap_injective
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)} :
    Function.Injective
      (mckayWormaldTSwitchingReverseFullCrossStarCellCollisionMap (q := q)) := by
  intro x y h
  have hij : Classical.choose x.2 = Classical.choose y.2 :=
    congrArg (fun w => w.1) h
  have hcarrier :
      mckayWormaldTSwitchingReverseCrossStarCellCarrier q x.1
          (Classical.choose x.2).2 =
        mckayWormaldTSwitchingReverseCrossStarCellCarrier q y.1
          (Classical.choose y.2).2 :=
    congrArg (fun w => w.2) h
  have hcarrier' :
      mckayWormaldTSwitchingReverseCrossStarCellCarrier q x.1
          (Classical.choose x.2).2 =
        mckayWormaldTSwitchingReverseCrossStarCellCarrier q y.1
          (Classical.choose x.2).2 := by
    simpa [hij] using hcarrier
  have hycollision :
      mckayWormaldTSwitchingReverseCrossStarCellCollision q y.1
        (Classical.choose x.2) := by
    simpa [hij] using Classical.choose_spec y.2
  have hsub :
      (⟨x.1, Classical.choose_spec x.2⟩ :
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseCrossStarCellCollision q z
            (Classical.choose x.2)}) =
        ⟨y.1, hycollision⟩ := by
    exact mckayWormaldTSwitchingReverseCrossStarCellCarrier_injective q
      (Classical.choose x.2).1 (Classical.choose x.2).2 hcarrier'
  exact Subtype.ext (congrArg
    (fun z : {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseCrossStarCellCollision q z
        (Classical.choose x.2)} => z.1) hsub)

/-- Pairs of 3-stars sharing a cell number at most `16 M₃ d³`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_crossStarCell_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} ≤
      16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 := by
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} ≤
        Fintype.card
          ((Fin 4 × Fin 4) ×
            (mckayWormaldTSwitchingReverseThreeStar n d ×
              (Fin d × (Fin d × Fin d)))) :=
      Fintype.card_le_of_injective
        (mckayWormaldTSwitchingReverseFullCrossStarCellCollisionMap (q := q))
        mckayWormaldTSwitchingReverseFullCrossStarCellCollisionMap_injective
    _ = 16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 := by
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [mckayWormaldTSwitchingReverseThreeStar_card]
      ring

lemma mckayWormaldTSwitchingReverseExistingMatePair_firstAfterPortSwap12_iff_second
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseExistingMatePairBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap12 z) ↔
      mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z := by
  rfl

lemma mckayWormaldTSwitchingReverseExistingMatePair_firstAfterPortSwap13_iff_third
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseExistingMatePairBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap13 z) ↔
      mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z := by
  rfl

/-- Swapping the first two ports identifies the pairs of 3-stars with an existing pair between
`v(p5), v(p5')` with those with an existing pair between `v(p4), v(p4')`. -/
noncomputable def mckayWormaldTSwitchingReverseExistingSecondMatePairEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap12
      invFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap12
      left_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap12_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap12_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact
    mckayWormaldTSwitchingReverseExistingMatePair_firstAfterPortSwap12_iff_second
      q z

/-- Swapping the first and third ports identifies the pairs of 3-stars with an existing pair between
`v(p6), v(p6')` with those with an existing pair between `v(p4), v(p4')`. -/
noncomputable def mckayWormaldTSwitchingReverseExistingThirdMatePairEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap13
      invFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap13
      left_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap13_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap13_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact
    mckayWormaldTSwitchingReverseExistingMatePair_firstAfterPortSwap13_iff_third
      q z

noncomputable instance mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice
  infer_instance

noncomputable instance mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice
  infer_instance

/-- `q` already has a pair between `v(p_k)` and `v(p_k')` for some `k = 4, 5, 6`. -/
def mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z ∨
    mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z ∨
      mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z

noncomputable instance mckayWormaldTSwitchingReverseExistingMatePairAllBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice
  infer_instance

/-- Pairs of 3-stars with an existing pair between `v(p_k)` and `v(p_k')` for some `k` number at
most `3 M₃ d⁴`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_existingMatePairAll_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} ≤
      3 * (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
  let B : ℕ := (n * d * (d - 1) * (d - 2)) * d ^ 4
  have hfirst :
      Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} ≤ B := by
    simpa [B] using
      (mckayWormaldTSwitching_reverseBadChoice_card_existingMatePair_le q)
  have hsecond :
      Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} :=
        Fintype.card_congr
          (mckayWormaldTSwitchingReverseExistingSecondMatePairEquiv q)
      _ ≤ B := hfirst
  have hthird :
      Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} :=
        Fintype.card_congr
          (mckayWormaldTSwitchingReverseExistingThirdMatePairEquiv q)
      _ ≤ B := hfirst
  have hsumCard :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} +
            Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z}) := by
    unfold mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice
    calc
      Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z ∨
                mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z ∨
                  mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z} ≤
          Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} +
            Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z ∨
                  mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z} :=
        Fintype.card_subtype_or _ _
      _ ≤
          Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} +
              Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z}) := by
        exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
  have hsum :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} +
            Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z}) ≤
        B + (B + B) := by
    omega
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseExistingMatePairBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice q z} +
            Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice q z}) :=
      hsumCard
    _ ≤ B + (B + B) := hsum
    _ = 3 * (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
      simp only [B]
      ring

/-- The points of `q` whose pair is a loop or lies in a link of multiplicity other than one. -/
def mckayWormaldTSwitchingNonSingleLinkEndpoint
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :=
  {b : Fin n × Fin d //
    (q.1 b).1 = b.1 ∨
      pairingCellMultiplicity q b.1 (q.1 b).1 ≠ 1}

noncomputable instance mckayWormaldTSwitchingNonSingleLinkEndpointFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype (mckayWormaldTSwitchingNonSingleLinkEndpoint q) := by
  unfold mckayWormaldTSwitchingNonSingleLinkEndpoint
  infer_instance

/-- A truncated pairing has `2ℓ + 4δ + 6t` points that are not single-link endpoints. -/
theorem mckayWormaldTSwitchingNonSingleLinkEndpoint_card
    {n d : ℕ}
    {q : FinitePairingOn (Fin n × Fin d)}
    (ht : mckayWormaldTruncated q) :
    Fintype.card (mckayWormaldTSwitchingNonSingleLinkEndpoint q) =
      2 * mckayWormaldLoopPairCount q +
        4 * mckayWormaldDoubleLinkCount q +
        6 * mckayWormaldTripleLinkCount q := by
  let loop : (Fin n × Fin d) → Prop := fun x =>
    (q.1 x).1 = x.1
  let double : (Fin n × Fin d) → Prop := fun x =>
    x.1 ≠ (q.1 x).1 ∧
      pairingCellMultiplicity q x.1 (q.1 x).1 = 2
  let triple : (Fin n × Fin d) → Prop := fun x =>
    x.1 ≠ (q.1 x).1 ∧
      pairingCellMultiplicity q x.1 (q.1 x).1 = 3
  let bad : (Fin n × Fin d) → Prop := fun x =>
    loop x ∨
      pairingCellMultiplicity q x.1 (q.1 x).1 ≠ 1
  have hbad : ∀ x : Fin n × Fin d,
      bad x ↔ loop x ∨ double x ∨ triple x := by
    intro x
    constructor
    · intro hb
      rcases hb with hloop | hne
      · exact Or.inl hloop
      · by_cases hloop : loop x
        · exact Or.inl hloop
        · have hcell : x.1 ≠ (q.1 x).1 := by
            intro heq
            exact hloop heq.symm
          have hpos : 0 < pairingCellMultiplicity q x.1 (q.1 x).1 := by
            change 0 < Fintype.card
              (pairingCellFiber q x.1 (q.1 x).1)
            exact Fintype.card_pos_iff.mpr ⟨⟨x.2, rfl⟩⟩
          have hupper : pairingCellMultiplicity q x.1 (q.1 x).1 ≤ 3 := by
            rcases lt_or_gt_of_ne hcell with huv | hvu
            · exact ht.2 x.1 (q.1 x).1 huv
            · rw [mckayWormald_pairingCellMultiplicity_comm q x.1 (q.1 x).1]
              exact ht.2 (q.1 x).1 x.1 hvu
          have hcases : pairingCellMultiplicity q x.1 (q.1 x).1 = 2 ∨
              pairingCellMultiplicity q x.1 (q.1 x).1 = 3 := by
            omega
          rcases hcases with htwo | hthree
          · exact Or.inr (Or.inl ⟨hcell, htwo⟩)
          · exact Or.inr (Or.inr ⟨hcell, hthree⟩)
    · intro hu
      rcases hu with hloop | hdouble | htriple
      · exact Or.inl hloop
      · exact Or.inr (by omega)
      · exact Or.inr (by omega)
  have hequiv :
      {x : Fin n × Fin d // bad x} ≃
        {x : Fin n × Fin d // loop x ∨ double x ∨ triple x} := by
    apply Equiv.subtypeEquiv (Equiv.refl _)
    intro x
    exact hbad x
  have hld :
      Disjoint loop (fun x : Fin n × Fin d => double x ∨ triple x) := by
    rw [disjoint_iff]
    apply le_antisymm
    · intro x hx
      rcases hx with ⟨hloop, hrest⟩
      rcases hrest with hdouble | htriple
      · exact hdouble.1 hloop.symm
      · exact htriple.1 hloop.symm
    · exact bot_le
  have hdt :
      Disjoint double triple := by
    rw [disjoint_iff]
    apply le_antisymm
    · intro x hx
      rcases hx with ⟨hdouble, htriple⟩
      omega
    · exact bot_le
  change Fintype.card {x : Fin n × Fin d // bad x} =
    2 * mckayWormaldLoopPairCount q +
      4 * mckayWormaldDoubleLinkCount q +
      6 * mckayWormaldTripleLinkCount q
  calc
    Fintype.card {x : Fin n × Fin d // bad x} =
        Fintype.card
          {x : Fin n × Fin d // loop x ∨ double x ∨ triple x} :=
      Fintype.card_congr hequiv
    _ = Fintype.card {x : Fin n × Fin d // loop x} +
          Fintype.card
            {x : Fin n × Fin d // double x ∨ triple x} :=
      Fintype.card_subtype_or_disjoint _ _ hld
    _ = Fintype.card {x : Fin n × Fin d // loop x} +
          (Fintype.card {x : Fin n × Fin d // double x} +
            Fintype.card {x : Fin n × Fin d // triple x}) := by
      rw [Fintype.card_subtype_or_disjoint _ _ hdt]
    _ = Fintype.card (mckayWormaldLoopEndpointAll q) +
          (Fintype.card (mckayWormaldDoubleLinkEndpoint q) +
            Fintype.card (mckayWormaldTripleLinkEndpoint q)) := by
      simp only [loop, double, triple,
        mckayWormaldLoopEndpointAll, mckayWormaldDoubleLinkEndpoint,
        mckayWormaldTripleLinkEndpoint]
    _ = 2 * mckayWormaldLoopPairCount q +
          4 * mckayWormaldDoubleLinkCount q +
          6 * mckayWormaldTripleLinkCount q := by
      rw [mckayWormaldLoopEndpointAll_card,
        mckayWormaldDoubleLinkEndpoint_card,
        mckayWormaldTripleLinkEndpoint_card]
      ring

/-- The pair `{p1, p4}` of `q` at the first point of the first star is a loop or not a single link.
-/
def mckayWormaldTSwitchingReverseNonSingleLinkBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  (q.1 (z.1.1, z.1.2.1.1)).1 = z.1.1 ∨
    pairingCellMultiplicity q z.1.1
      (q.1 (z.1.1, z.1.2.1.1)).1 ≠ 1

noncomputable instance mckayWormaldTSwitchingReverseNonSingleLinkBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleLinkBadChoice
  infer_instance

/-- Pairs of 3-stars whose pair `{p1, p4}` is a loop or not single number at most `(2ℓ + 4δ + 6t) d²
M₃`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_nonSingleFirstEdge_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q) :
    Fintype.card
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} ≤
      (2 * mckayWormaldLoopPairCount q +
        4 * mckayWormaldDoubleLinkCount q +
        6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
        (n * d * (d - 1) * (d - 2)) := by
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} →
      mckayWormaldTSwitchingNonSingleLinkEndpoint q ×
        (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d)) :=
    fun z =>
      (⟨(z.1.1.1, z.1.1.2.1.1), by
        simpa [mckayWormaldTSwitchingReverseNonSingleLinkBadChoice,
          mckayWormaldTSwitchingNonSingleLinkEndpoint] using z.2⟩,
        (z.1.1.2.1.2.1, (z.1.1.2.1.2.2, z.1.2)))
  have hf : Function.Injective f := by
    intro x y h
    dsimp [f] at h
    have hendpoint :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingNonSingleLinkEndpoint q ×
            (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d)) =>
          w.1) h
    have hp1 : (x.1.1.1, x.1.1.2.1.1) =
        (y.1.1.1, y.1.1.2.1.1) :=
      congrArg
        (fun e : mckayWormaldTSwitchingNonSingleLinkEndpoint q => e.1)
        hendpoint
    have hp2 : x.1.1.2.1.2.1 = y.1.1.2.1.2.1 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingNonSingleLinkEndpoint q ×
            (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d)) =>
          w.2.1) h
    have hp3 : x.1.1.2.1.2.2 = y.1.1.2.1.2.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingNonSingleLinkEndpoint q ×
            (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d)) =>
          w.2.2.1) h
    have hstar2 : x.1.2 = y.1.2 :=
      congrArg
        (fun w :
          mckayWormaldTSwitchingNonSingleLinkEndpoint q ×
            (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d)) =>
          w.2.2.2) h
    have hstar1 : x.1.1 = y.1.1 := by
      apply Prod.ext
      · exact congrArg (fun p : Fin n × Fin d => p.1) hp1
      · apply Subtype.ext
        apply Prod.ext
        · exact congrArg (fun p : Fin n × Fin d => p.2) hp1
        · apply Prod.ext
          · exact hp2
          · exact hp3
    apply Subtype.ext
    apply Prod.ext
    · exact hstar1
    · exact hstar2
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} ≤
        Fintype.card
          (mckayWormaldTSwitchingNonSingleLinkEndpoint q ×
            (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d))) :=
      Fintype.card_le_of_injective f hf
    _ = Fintype.card (mckayWormaldTSwitchingNonSingleLinkEndpoint q) *
        Fintype.card
          (Fin d × (Fin d × mckayWormaldTSwitchingReverseThreeStar n d)) := by
      simp
    _ = (2 * mckayWormaldLoopPairCount q +
          4 * mckayWormaldDoubleLinkCount q +
          6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
        (n * d * (d - 1) * (d - 2)) := by
      rw [mckayWormaldTSwitchingNonSingleLinkEndpoint_card ht]
      simp only [Fintype.card_prod, Fintype.card_fin]
      rw [mckayWormaldTSwitchingReverseThreeStar_card]
      ring

/-- The pair `{p1', p4'}` at the first point of the second star is a loop or not a single link. -/
def mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  (q.1 (z.2.1, z.2.2.1.1)).1 = z.2.1 ∨
    pairingCellMultiplicity q z.2.1
      (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 1

/-- The pair `{p2, p5}` at the second point of the first star is a loop or not a single link. -/
def mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  (q.1 (z.1.1, z.1.2.1.2.1)).1 = z.1.1 ∨
    pairingCellMultiplicity q z.1.1
      (q.1 (z.1.1, z.1.2.1.2.1)).1 ≠ 1

/-- The pair `{p2', p5'}` at the second point of the second star is a loop or not a single link. -/
def mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  (q.1 (z.2.1, z.2.2.1.2.1)).1 = z.2.1 ∨
    pairingCellMultiplicity q z.2.1
      (q.1 (z.2.1, z.2.2.1.2.1)).1 ≠ 1

/-- The pair `{p3, p6}` at the third point of the first star is a loop or not a single link. -/
def mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  (q.1 (z.1.1, z.1.2.1.2.2)).1 = z.1.1 ∨
    pairingCellMultiplicity q z.1.1
      (q.1 (z.1.1, z.1.2.1.2.2)).1 ≠ 1

/-- The pair `{p3', p6'}` at the third point of the second star is a loop or not a single link. -/
def mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  (q.1 (z.2.1, z.2.2.1.2.2)).1 = z.2.1 ∨
    pairingCellMultiplicity q z.2.1
      (q.1 (z.2.1, z.2.2.1.2.2)).1 ≠ 1

lemma mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap12_iff_second
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap12 z) ↔
      mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z := by
  rfl

lemma mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap13_iff_third
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap13 z) ↔
      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z := by
  rfl

lemma mckayWormaldTSwitchingReverseNonSingle_firstAfterStarSwap_iff_firstMate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoiceStarSwap z) ↔
      mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z := by
  rfl

lemma mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap12Star_iff_secondMate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star z) ↔
      mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z := by
  rfl

lemma mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap13Star_iff_thirdMate
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) :
    mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q
        (mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star z) ↔
      mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z := by
  rfl

/-- Swapping the first two ports identifies the choices bad at `{p2, p5}` with those bad at `{p1,
p4}`. -/
noncomputable def mckayWormaldTSwitchingReverseNonSingleSecondEdgeEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap12
      invFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap12
      left_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap12_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap12_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact (mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap12_iff_second q z).symm

/-- Swapping the first and third ports identifies the choices bad at `{p3, p6}` with those bad at
`{p1, p4}`. -/
noncomputable def mckayWormaldTSwitchingReverseNonSingleThirdEdgeEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap13
      invFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap13
      left_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap13_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap13_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact (mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap13_iff_third q z).symm

/-- Exchanging the stars identifies the choices bad at `{p1', p4'}` with those bad at `{p1, p4}`. -/
noncomputable def mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoiceStarSwap
      invFun := mckayWormaldTSwitchingReverseInitialChoiceStarSwap
      left_inv := mckayWormaldTSwitchingReverseInitialChoiceStarSwap_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoiceStarSwap_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact (mckayWormaldTSwitchingReverseNonSingle_firstAfterStarSwap_iff_firstMate q z).symm

/-- Exchanging the stars and swapping the first two ports identifies the choices bad at `{p2', p5'}`
with those bad at `{p1, p4}`. -/
noncomputable def mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star
      invFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star
      left_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap12Star_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact
    (mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap12Star_iff_secondMate q z).symm

/-- Exchanging the stars and swapping the first and third ports identifies the choices bad at `{p3',
p6'}` with those bad at `{p1, p4}`. -/
noncomputable def mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeEquiv
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
      mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z} ≃
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} := by
  let e : mckayWormaldTSwitchingReverseInitialChoice n d ≃
      mckayWormaldTSwitchingReverseInitialChoice n d :=
    { toFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star
      invFun := mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star
      left_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star_involutive
      right_inv := mckayWormaldTSwitchingReverseInitialChoicePortSwap13Star_involutive }
  apply Equiv.subtypeEquiv e
  intro z
  exact
    (mckayWormaldTSwitchingReverseNonSingle_firstAfterPortSwap13Star_iff_thirdMate q z).symm

noncomputable instance mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice
  infer_instance

noncomputable instance mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice
  infer_instance

noncomputable instance mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice
  infer_instance

noncomputable instance mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice
  infer_instance

noncomputable instance mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice
  infer_instance

/-- One of the six pairs of `q` at the points of the two stars is a loop or not a single link. -/
def mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z ∨
    mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z ∨
      mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z ∨
        mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z ∨
          mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z ∨
            mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z

noncomputable instance mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice
  infer_instance

/-- Pairs of 3-stars with a loop or a non-single pair at one of their six points number at most `6
(2ℓ + 4δ + 6t) d² M₃`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_nonSingleAllEdges_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q) :
    Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} ≤
      6 *
        (2 * mckayWormaldLoopPairCount q +
          4 * mckayWormaldDoubleLinkCount q +
          6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
        (n * d * (d - 1) * (d - 2)) := by
  let B : ℕ :=
    (2 * mckayWormaldLoopPairCount q +
      4 * mckayWormaldDoubleLinkCount q +
      6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
      (n * d * (d - 1) * (d - 2))
  have hfirst :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} ≤ B := by
    simpa [B] using
      (mckayWormaldTSwitching_reverseBadChoice_card_nonSingleFirstEdge_le q ht)
  have hfirstMate :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} :=
        Fintype.card_congr (mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeEquiv q)
      _ ≤ B := hfirst
  have hsecond :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} :=
        Fintype.card_congr (mckayWormaldTSwitchingReverseNonSingleSecondEdgeEquiv q)
      _ ≤ B := hfirst
  have hsecondMate :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} :=
        Fintype.card_congr
          (mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeEquiv q)
      _ ≤ B := hfirst
  have hthird :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} :=
        Fintype.card_congr (mckayWormaldTSwitchingReverseNonSingleThirdEdgeEquiv q)
      _ ≤ B := hfirst
  have hthirdMate :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z} ≤ B := by
    calc
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z} =
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} :=
        Fintype.card_congr
          (mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeEquiv q)
      _ ≤ B := hfirst
  have hsumCard :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} +
                (Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} +
                  Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z})))) := by
    unfold mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice
    calc
      Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} ≤
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
            Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                (mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z ∨
                  mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z ∨
                    mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z ∨
                      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z ∨
                        mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z)} :=
        Fintype.card_subtype_or _ _
      _ ≤
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
              Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  (mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z ∨
                    mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z ∨
                      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z ∨
                        mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z)}) := by
        exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
      _ ≤
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} +
                Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    (mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z ∨
                      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z ∨
                        mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z)})) := by
        exact Nat.add_le_add_left
          (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
      _ ≤
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} +
                (Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} +
                  Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      (mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z ∨
                        mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z)}))) := by
        exact Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _
      _ ≤
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} +
                (Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} +
                  (Fintype.card
                      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                        mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} +
                    Fintype.card
                      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                        mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z})))) := by
        exact Nat.add_le_add_left
          (Nat.add_le_add_left
            (Nat.add_le_add_left
              (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _) _) _
  have hsum :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} +
                (Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} +
                  Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z})))) ≤
        B + (B + (B + (B + (B + B)))) := by
    omega
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleLinkBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice q z} +
                (Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice q z} +
                  Fintype.card
                    {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                      mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice q z})))) :=
      hsumCard
    _ ≤ B + (B + (B + (B + (B + B)))) := hsum
    _ = 6 * B := by omega
    _ = 6 *
        (2 * mckayWormaldLoopPairCount q +
          4 * mckayWormaldDoubleLinkCount q +
          6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
        (n * d * (d - 1) * (d - 2)) := by
      simp only [B]
      ring

/-- The excluded pairs of 3-stars: a loop or non-single pair at a star point, a cell shared by the
two stars, a pair of `q` between the two centres, or a pair between `v(p_k)` and `v(p_k')` for some
`k = 4, 5, 6`. -/
def mckayWormaldTSwitchingReverseAllBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d) : Prop :=
  mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z ∨
    mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z ∨
      mckayWormaldTSwitchingReverseCenterPairBadChoice q z ∨
        mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z

noncomputable instance mckayWormaldTSwitchingReverseAllBadChoiceFintype
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseAllBadChoice q z} := by
  unfold mckayWormaldTSwitchingReverseAllBadChoice
  infer_instance

/-- The excluded pairs of 3-stars in a truncated pairing number at most `6 (2ℓ + 4δ + 6t) d² M₃ + 16
M₃ d³ + 4 M₃ d⁴`. -/
theorem mckayWormaldTSwitching_reverseBadChoice_card_all_le
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q) :
    Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseAllBadChoice q z} ≤
      6 *
          (2 * mckayWormaldLoopPairCount q +
            4 * mckayWormaldDoubleLinkCount q +
            6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
          (n * d * (d - 1) * (d - 2)) +
        16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
        4 * (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
  let B : ℕ :=
    (2 * mckayWormaldLoopPairCount q +
      4 * mckayWormaldDoubleLinkCount q +
      6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
      (n * d * (d - 1) * (d - 2))
  have hnon :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} ≤
        6 * B := by
    calc
      Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} ≤
          6 *
              (2 * mckayWormaldLoopPairCount q +
                4 * mckayWormaldDoubleLinkCount q +
                6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) :=
        mckayWormaldTSwitching_reverseBadChoice_card_nonSingleAllEdges_le q ht
      _ = 6 * B := by
        simp only [B]
        ring
  have hcross :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} ≤
        16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 :=
    mckayWormaldTSwitching_reverseBadChoice_card_crossStarCell_le q
  have hcenter :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseCenterPairBadChoice q z} ≤
        (n * d * (d - 1) * (d - 2)) * d ^ 4 :=
    mckayWormaldTSwitching_reverseBadChoice_card_centerPair_le q
  have hexisting :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} ≤
        3 * (n * d * (d - 1) * (d - 2)) * d ^ 4 :=
    mckayWormaldTSwitching_reverseBadChoice_card_existingMatePairAll_le q
  have hsumCard :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseAllBadChoice q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseCenterPairBadChoice q z} +
              Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z})) := by
    unfold mckayWormaldTSwitchingReverseAllBadChoice
    calc
      Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z ∨
                mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z ∨
                  mckayWormaldTSwitchingReverseCenterPairBadChoice q z ∨
                    mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} ≤
          Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} +
            Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z ∨
                  mckayWormaldTSwitchingReverseCenterPairBadChoice q z ∨
                    mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z} :=
        Fintype.card_subtype_or _ _
      _ ≤
          Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} +
              Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseCenterPairBadChoice q z ∨
                    mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z}) := by
        exact Nat.add_le_add_left (Fintype.card_subtype_or _ _) _
      _ ≤
          Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} +
              (Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseCenterPairBadChoice q z} +
                Fintype.card
                  {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                    mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z})) := by
        exact Nat.add_le_add_left
          (Nat.add_le_add_left (Fintype.card_subtype_or _ _) _) _
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseAllBadChoice q z} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d //
              mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice q z} +
          (Fintype.card
              {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                mckayWormaldTSwitchingReverseFullCrossStarCellCollision q z} +
            (Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseCenterPairBadChoice q z} +
              Fintype.card
                {z : mckayWormaldTSwitchingReverseInitialChoice n d //
                  mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice q z})) :=
      hsumCard
    _ ≤ 6 * B +
          (16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            ((n * d * (d - 1) * (d - 2)) * d ^ 4 +
              3 * (n * d * (d - 1) * (d - 2)) * d ^ 4)) := by
      omega
    _ = 6 * B +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
      ring
    _ = 6 *
          (2 * mckayWormaldLoopPairCount q +
            4 * mckayWormaldDoubleLinkCount q +
            6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
          (n * d * (d - 1) * (d - 2)) +
        16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
        4 * (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
      simp only [B]
      ring

set_option maxHeartbeats 1000000 in
/-- A pair of 3-stars outside all excluded cases is good. -/
theorem mckayWormaldTSwitchingReverseGoodChoice_of_not_allBadChoice
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (z : mckayWormaldTSwitchingReverseInitialChoice n d)
    (hnot : ¬ mckayWormaldTSwitchingReverseAllBadChoice q z) :
    mckayWormaldTSwitchingReverseGoodChoice q z := by
  have hbad := hnot
  simp only [mckayWormaldTSwitchingReverseAllBadChoice, not_or] at hbad
  rcases hbad with ⟨hnon, hcross, hcenter, hexisting⟩
  have hnon' := hnon
  simp only [mckayWormaldTSwitchingReverseNonSingleAllEdgesBadChoice, not_or] at hnon'
  rcases hnon' with ⟨hlink, hfirstMate, hsecond, hsecondMate, hthird, hthirdMate⟩
  have hgoodNonSingle :
      ∀ {u : Fin n} {i : Fin d},
        ¬ ((q.1 (u, i)).1 = u ∨
          pairingCellMultiplicity q u (q.1 (u, i)).1 ≠ 1) →
        ((q.1 (u, i)).1 ≠ u ∧
          pairingCellMultiplicity q u (q.1 (u, i)).1 = 1) := by
    intro u i h
    have h' : ¬ ((q.1 (u, i)).1 = u) ∧
        ¬ (pairingCellMultiplicity q u (q.1 (u, i)).1 ≠ 1) := by
      simpa only [not_or] using h
    refine ⟨h'.1, ?_⟩
    by_contra hcard
    exact h'.2 hcard
  have hA :
      ((q.1 (z.1.1, z.1.2.1.1)).1 ≠ z.1.1 ∧
        pairingCellMultiplicity q z.1.1
          (q.1 (z.1.1, z.1.2.1.1)).1 = 1) := by
    apply hgoodNonSingle
    simpa only [mckayWormaldTSwitchingReverseNonSingleLinkBadChoice] using hlink
  have hB :
      ((q.1 (z.2.1, z.2.2.1.1)).1 ≠ z.2.1 ∧
        pairingCellMultiplicity q z.2.1
          (q.1 (z.2.1, z.2.2.1.1)).1 = 1) := by
    apply hgoodNonSingle
    simpa only [mckayWormaldTSwitchingReverseNonSingleFirstMateEdgeBadChoice] using
      hfirstMate
  have hA2 :
      ((q.1 (z.1.1, z.1.2.1.2.1)).1 ≠ z.1.1 ∧
        pairingCellMultiplicity q z.1.1
          (q.1 (z.1.1, z.1.2.1.2.1)).1 = 1) := by
    apply hgoodNonSingle
    simpa only [mckayWormaldTSwitchingReverseNonSingleSecondEdgeBadChoice] using hsecond
  have hB2 :
      ((q.1 (z.2.1, z.2.2.1.2.1)).1 ≠ z.2.1 ∧
        pairingCellMultiplicity q z.2.1
          (q.1 (z.2.1, z.2.2.1.2.1)).1 = 1) := by
    apply hgoodNonSingle
    simpa only [mckayWormaldTSwitchingReverseNonSingleSecondMateEdgeBadChoice] using
      hsecondMate
  have hA3 :
      ((q.1 (z.1.1, z.1.2.1.2.2)).1 ≠ z.1.1 ∧
        pairingCellMultiplicity q z.1.1
          (q.1 (z.1.1, z.1.2.1.2.2)).1 = 1) := by
    apply hgoodNonSingle
    simpa only [mckayWormaldTSwitchingReverseNonSingleThirdEdgeBadChoice] using hthird
  have hB3 :
      ((q.1 (z.2.1, z.2.2.1.2.2)).1 ≠ z.2.1 ∧
        pairingCellMultiplicity q z.2.1
          (q.1 (z.2.1, z.2.2.1.2.2)).1 = 1) := by
    apply hgoodNonSingle
    simpa only [mckayWormaldTSwitchingReverseNonSingleThirdMateEdgeBadChoice] using
      hthirdMate
  have hmateCell_ne_of_card_one :
      ∀ {u : Fin n} {i j : Fin d},
        i ≠ j →
        pairingCellMultiplicity q u (q.1 (u, i)).1 = 1 →
        (q.1 (u, i)).1 ≠ (q.1 (u, j)).1 := by
    intro u i j hij hcard hcells
    apply hij
    have hle : Fintype.card (pairingCellFiber q u (q.1 (u, i)).1) ≤ 1 := by
      simpa [pairingCellMultiplicity] using hcard.le
    have heq := (Fintype.card_le_one_iff.mp hle)
      (⟨i, rfl⟩ : pairingCellFiber q u (q.1 (u, i)).1)
      (⟨j, hcells.symm⟩ : pairingCellFiber q u (q.1 (u, i)).1)
    exact congrArg Subtype.val heq
  have hcrossMap :
      ∀ i j : Fin 4,
        mckayWormaldTSwitchingReverseInitialCellMap q z
            (mckayWormaldTSwitchingReverseCrossStarCellFirstIndex i) ≠
          mckayWormaldTSwitchingReverseInitialCellMap q z
            (mckayWormaldTSwitchingReverseCrossStarCellSecondIndex j) := by
    intro i j heq
    apply hcross
    refine ⟨(i, j), ?_⟩
    calc
      mckayWormaldTSwitchingReverseFirstStarCell q z i =
          mckayWormaldTSwitchingReverseInitialCellMap q z
            (mckayWormaldTSwitchingReverseCrossStarCellFirstIndex i) :=
        (mckayWormaldTSwitchingReverseInitialCellMap_firstStarCell q z i).symm
      _ = mckayWormaldTSwitchingReverseInitialCellMap q z
            (mckayWormaldTSwitchingReverseCrossStarCellSecondIndex j) := heq
      _ = mckayWormaldTSwitchingReverseSecondStarCell q z j :=
        mckayWormaldTSwitchingReverseInitialCellMap_secondStarCell q z j
  have h02 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 0 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 2 := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap] using hA.1.symm
  have h04 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 0 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 4 := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap] using hA2.1.symm
  have h06 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 0 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 6 := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap] using hA3.1.symm
  have h24 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 2 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 4 := by
    intro heq
    exact (hmateCell_ne_of_card_one z.1.2.2.1 hA.2) (by
      simpa [mckayWormaldTSwitchingReverseInitialCellMap] using heq)
  have h26 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 2 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 6 := by
    intro heq
    exact (hmateCell_ne_of_card_one z.1.2.2.2.1 hA.2) (by
      simpa [mckayWormaldTSwitchingReverseInitialCellMap] using heq)
  have h46 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 4 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 6 := by
    intro heq
    exact (hmateCell_ne_of_card_one z.1.2.2.2.2 hA2.2) (by
      simpa [mckayWormaldTSwitchingReverseInitialCellMap] using heq)
  have h13 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 1 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 3 := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap] using hB.1.symm
  have h15 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 1 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 5 := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap] using hB2.1.symm
  have h17 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 1 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 7 := by
    simpa [mckayWormaldTSwitchingReverseInitialCellMap] using hB3.1.symm
  have h35 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 3 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 5 := by
    intro heq
    exact (hmateCell_ne_of_card_one z.2.2.2.1 hB.2) (by
      simpa [mckayWormaldTSwitchingReverseInitialCellMap] using heq)
  have h37 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 3 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 7 := by
    intro heq
    exact (hmateCell_ne_of_card_one z.2.2.2.2.1 hB.2) (by
      simpa [mckayWormaldTSwitchingReverseInitialCellMap] using heq)
  have h57 :
      mckayWormaldTSwitchingReverseInitialCellMap q z 5 ≠
        mckayWormaldTSwitchingReverseInitialCellMap q z 7 := by
    intro heq
    exact (hmateCell_ne_of_card_one z.2.2.2.2.2 hB2.2) (by
      simpa [mckayWormaldTSwitchingReverseInitialCellMap] using heq)
  have hcellinj :
      Function.Injective (mckayWormaldTSwitchingReverseInitialCellMap q z) := by
    intro i j heq
    fin_cases i <;> fin_cases j <;>
      first
      | rfl
      | exact False.elim (h02 heq)
      | exact False.elim (h02 heq.symm)
      | exact False.elim (h04 heq)
      | exact False.elim (h04 heq.symm)
      | exact False.elim (h06 heq)
      | exact False.elim (h06 heq.symm)
      | exact False.elim (h24 heq)
      | exact False.elim (h24 heq.symm)
      | exact False.elim (h26 heq)
      | exact False.elim (h26 heq.symm)
      | exact False.elim (h46 heq)
      | exact False.elim (h46 heq.symm)
      | exact False.elim (h13 heq)
      | exact False.elim (h13 heq.symm)
      | exact False.elim (h15 heq)
      | exact False.elim (h15 heq.symm)
      | exact False.elim (h17 heq)
      | exact False.elim (h17 heq.symm)
      | exact False.elim (h35 heq)
      | exact False.elim (h35 heq.symm)
      | exact False.elim (h37 heq)
      | exact False.elim (h37 heq.symm)
      | exact False.elim (h57 heq)
      | exact False.elim (h57 heq.symm)
      | exact False.elim ((hcrossMap 0 0) heq)
      | exact False.elim ((hcrossMap 0 0) heq.symm)
      | exact False.elim ((hcrossMap 0 1) heq)
      | exact False.elim ((hcrossMap 0 1) heq.symm)
      | exact False.elim ((hcrossMap 0 2) heq)
      | exact False.elim ((hcrossMap 0 2) heq.symm)
      | exact False.elim ((hcrossMap 0 3) heq)
      | exact False.elim ((hcrossMap 0 3) heq.symm)
      | exact False.elim ((hcrossMap 1 0) heq)
      | exact False.elim ((hcrossMap 1 0) heq.symm)
      | exact False.elim ((hcrossMap 1 1) heq)
      | exact False.elim ((hcrossMap 1 1) heq.symm)
      | exact False.elim ((hcrossMap 1 2) heq)
      | exact False.elim ((hcrossMap 1 2) heq.symm)
      | exact False.elim ((hcrossMap 1 3) heq)
      | exact False.elim ((hcrossMap 1 3) heq.symm)
      | exact False.elim ((hcrossMap 2 0) heq)
      | exact False.elim ((hcrossMap 2 0) heq.symm)
      | exact False.elim ((hcrossMap 2 1) heq)
      | exact False.elim ((hcrossMap 2 1) heq.symm)
      | exact False.elim ((hcrossMap 2 2) heq)
      | exact False.elim ((hcrossMap 2 2) heq.symm)
      | exact False.elim ((hcrossMap 2 3) heq)
      | exact False.elim ((hcrossMap 2 3) heq.symm)
      | exact False.elim ((hcrossMap 3 0) heq)
      | exact False.elim ((hcrossMap 3 0) heq.symm)
      | exact False.elim ((hcrossMap 3 1) heq)
      | exact False.elim ((hcrossMap 3 1) heq.symm)
      | exact False.elim ((hcrossMap 3 2) heq)
      | exact False.elim ((hcrossMap 3 2) heq.symm)
      | exact False.elim ((hcrossMap 3 3) heq)
      | exact False.elim ((hcrossMap 3 3) heq.symm)
  have hcenter0 : pairingCellMultiplicity q z.1.1 z.2.1 = 0 := by
    have h' : ¬ (pairingCellMultiplicity q z.1.1 z.2.1 ≠ 0) := by
      simpa only [mckayWormaldTSwitchingReverseCenterPairBadChoice] using hcenter
    by_contra hzero
    exact h' hzero
  have hexisting' := hexisting
  simp only [mckayWormaldTSwitchingReverseExistingMatePairAllBadChoice, not_or] at hexisting'
  rcases hexisting' with ⟨hfirstExisting, hsecondExisting, hthirdExisting⟩
  have hfirstMate0 :
      pairingCellMultiplicity q
          (q.1 (z.1.1, z.1.2.1.1)).1
          (q.1 (z.2.1, z.2.2.1.1)).1 = 0 := by
    have h' : ¬ (pairingCellMultiplicity q
        (q.1 (z.1.1, z.1.2.1.1)).1
        (q.1 (z.2.1, z.2.2.1.1)).1 ≠ 0) := by
      simpa only [mckayWormaldTSwitchingReverseExistingMatePairBadChoice] using
        hfirstExisting
    by_contra hzero
    exact h' hzero
  have hsecondMate0 :
      pairingCellMultiplicity q
          (q.1 (z.1.1, z.1.2.1.2.1)).1
          (q.1 (z.2.1, z.2.2.1.2.1)).1 = 0 := by
    have h' : ¬ (pairingCellMultiplicity q
        (q.1 (z.1.1, z.1.2.1.2.1)).1
        (q.1 (z.2.1, z.2.2.1.2.1)).1 ≠ 0) := by
      simpa only [mckayWormaldTSwitchingReverseExistingSecondMatePairBadChoice] using
        hsecondExisting
    by_contra hzero
    exact h' hzero
  have hthirdMate0 :
      pairingCellMultiplicity q
          (q.1 (z.1.1, z.1.2.1.2.2)).1
          (q.1 (z.2.1, z.2.2.1.2.2)).1 = 0 := by
    have h' : ¬ (pairingCellMultiplicity q
        (q.1 (z.1.1, z.1.2.1.2.2)).1
        (q.1 (z.2.1, z.2.2.1.2.2)).1 ≠ 0) := by
      simpa only [mckayWormaldTSwitchingReverseExistingThirdMatePairBadChoice] using
        hthirdExisting
    by_contra hzero
    exact h' hzero
  unfold mckayWormaldTSwitchingReverseGoodChoice
  exact ⟨hcellinj, hcenter0, hfirstMate0, hsecondMate0, hthirdMate0,
    hA.2, hB.2, hA2.2, hB2.2, hA3.2, hB3.2⟩

/-- There are at least as many valid inverse switchings as good pairs of 3-stars. -/
theorem mckayWormaldTSwitchingReverseLabel_card_ge_goodInitialChoice
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} ≥
      Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseGoodChoice q z} := by
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseGoodChoice q z} →
      {x : mckayWormaldTSwitchingLabel n d //
        mckayWormaldTSwitchingReversePredicate q x} :=
    fun z => ⟨mckayWormaldTSwitchingReverseLabelOfInitialChoice q z.1,
      mckayWormaldTSwitchingReversePredicate_of_goodInitialChoice q z.1 z.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply mckayWormaldTSwitchingReverseLabelOfInitialChoice_injective q
    simpa [f, mckayWormaldTSwitchingReverseLabelOfInitialChoiceMap] using h
  exact Fintype.card_le_of_injective f hf

/-- Lower bound on the good pairs of 3-stars: all `M₃²` pairs minus the excluded ones. -/
theorem mckayWormaldTSwitching_reverseGoodChoice_card_ge
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q) :
    Fintype.card
        {z : mckayWormaldTSwitchingReverseInitialChoice n d //
          mckayWormaldTSwitchingReverseGoodChoice q z} ≥
      Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) -
        (6 *
            (2 * mckayWormaldLoopPairCount q +
              4 * mckayWormaldDoubleLinkCount q +
              6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) := by
  let bad : mckayWormaldTSwitchingReverseInitialChoice n d → Prop := fun z =>
    mckayWormaldTSwitchingReverseAllBadChoice q z
  have hcard :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d // ¬ bad z} =
        Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) -
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d // bad z} := by
    simpa only [bad] using Fintype.card_subtype_compl bad
  have hbad :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d // bad z} ≤
        6 *
            (2 * mckayWormaldLoopPairCount q +
              4 * mckayWormaldDoubleLinkCount q +
              6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4 := by
    simpa [bad] using mckayWormaldTSwitching_reverseBadChoice_card_all_le q ht
  let f :
      {z : mckayWormaldTSwitchingReverseInitialChoice n d // ¬ bad z} →
      {z : mckayWormaldTSwitchingReverseInitialChoice n d //
        mckayWormaldTSwitchingReverseGoodChoice q z} :=
    fun z => ⟨z.1, mckayWormaldTSwitchingReverseGoodChoice_of_not_allBadChoice
      q z.1 z.2⟩
  have hf : Function.Injective f := by
    intro x y h
    apply Subtype.ext
    simpa [f] using congrArg Subtype.val h
  have hgood :
      Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d // ¬ bad z} ≤
        Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseGoodChoice q z} :=
    Fintype.card_le_of_injective f hf
  calc
    Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseGoodChoice q z} ≥
        Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d // ¬ bad z} := hgood
    _ = Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) -
          Fintype.card
            {z : mckayWormaldTSwitchingReverseInitialChoice n d // bad z} := hcard
    _ ≥ Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) -
          (6 *
              (2 * mckayWormaldLoopPairCount q +
                4 * mckayWormaldDoubleLinkCount q +
                6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) :=
      Nat.sub_le_sub_left hbad _

/-- Lower bound: a truncated pairing with counts `(ℓ, δ, t)` has at least `M₃² - (6 (2ℓ + 4δ + 6t)
d² M₃ + 16 M₃ d³ + 4 M₃ d⁴)` valid inverse `t`-switchings (natural-number subtraction). This is the
exact count behind the paper's estimate of `N'` in the proof of Lemma 4.1. -/
theorem mckayWormaldTSwitching_reverseLabel_card_ge
    {n d : ℕ}
    (q : FinitePairingOn (Fin n × Fin d))
    (ht : mckayWormaldTruncated q) :
    Fintype.card
        {x : mckayWormaldTSwitchingLabel n d //
          mckayWormaldTSwitchingReversePredicate q x} ≥
      (n * d * (d - 1) * (d - 2)) ^ 2 -
        (6 *
            (2 * mckayWormaldLoopPairCount q +
              4 * mckayWormaldDoubleLinkCount q +
              6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) := by
  calc
    Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q x} ≥
        Fintype.card
          {z : mckayWormaldTSwitchingReverseInitialChoice n d //
            mckayWormaldTSwitchingReverseGoodChoice q z} :=
      mckayWormaldTSwitchingReverseLabel_card_ge_goodInitialChoice q
    _ ≥ Fintype.card (mckayWormaldTSwitchingReverseInitialChoice n d) -
          (6 *
              (2 * mckayWormaldLoopPairCount q +
                4 * mckayWormaldDoubleLinkCount q +
                6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) :=
      mckayWormaldTSwitching_reverseGoodChoice_card_ge q ht
    _ = (n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * mckayWormaldLoopPairCount q +
                4 * mckayWormaldDoubleLinkCount q +
                6 * mckayWormaldTripleLinkCount q) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) := by
      rw [mckayWormaldTSwitchingReverseInitialChoice_card]

/-- Summed over `C_{ℓ,δ,t-1}`: its size times the inverse lower bound (with `t - 1` triple links) is
at most the number of inverse switchings from the class. -/
theorem mckayWormaldTSwitching_reverseClassFiber_card_ge_validLabels
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d) :
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        ((n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4)) ≤
      ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i),
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} := by
  have hterm : ∀ q : mckayWormaldConfigurationClass
        (mckayWormaldClassIndexTriplePred i),
      (n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) ≤
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} := by
    intro q
    have hloop :=
      mckayWormaldConfigurationClass_loopCount_eq
        (mckayWormaldClassIndexTriplePred i) q
    have hdouble :=
      mckayWormaldConfigurationClass_doubleLinkCount_eq
        (mckayWormaldClassIndexTriplePred i) q
    have htriple :=
      mckayWormaldConfigurationClass_tripleLinkCount_eq
        (mckayWormaldClassIndexTriplePred i) q
    have hbound := mckayWormaldTSwitching_reverseLabel_card_ge q.1.1 q.1.2
    rw [hloop, hdouble, htriple] at hbound
    simpa [mckayWormaldClassIndexTriplePred] using hbound
  calc
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        ((n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4)) =
        ∑ _q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i),
          ((n * d * (d - 1) * (d - 2)) ^ 2 -
            (6 *
                (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
                (n * d * (d - 1) * (d - 2)) +
              16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
              4 * (n * d * (d - 1) * (d - 2)) * d ^ 4)) := by
      simp
    _ ≤ ∑ q : mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i),
        Fintype.card
          {x : mckayWormaldTSwitchingLabel n d //
            mckayWormaldTSwitchingReversePredicate q.1.1 x} := by
      apply Finset.sum_le_sum
      intro q hq
      exact hterm q

/-- Lower double-counting inequality in the proof of Lemma 4.1 of McKay--Wormald: for `t ≥ 1`,
`|C_{ℓ,δ,t-1}|` times `M₃² - (6 (2ℓ + 4δ + 6(t - 1)) d² M₃ + 16 M₃ d³ + 4 M₃ d⁴)` is at most
`|C_{ℓ,δ,t}| · 12 t S³`, where `S = nd - 2ℓ - 4δ - 6t`. -/
theorem mckayWormaldTSwitching_adjacentClass_incidence_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1) :
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        ((n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4)) ≤
      Fintype.card (mckayWormaldConfigurationClass i) *
        (12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3) := by
  calc
    Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) *
        ((n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4)) ≤
        ∑ q : mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i),
          Fintype.card
            {x : mckayWormaldTSwitchingLabel n d //
              mckayWormaldTSwitchingReversePredicate q.1.1 x} :=
      mckayWormaldTSwitching_reverseClassFiber_card_ge_validLabels i
    _ = ∑ p : mckayWormaldConfigurationClass i,
          Fintype.card
            {x : mckayWormaldTSwitchingLabel n d //
              mckayWormaldTSwitchingForwardPredicate p.1.1 x} :=
      (mckayWormaldTSwitchingTruncated_classFiber_card_eq_sum hi).symm
    _ ≤ Fintype.card (mckayWormaldConfigurationClass i) *
          (12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3) :=
      mckayWormaldTSwitching_forwardClassFiber_card_le_initialChoices i

/-- Lower bound on the class ratio in Lemma 4.1 of McKay--Wormald: if `t ≥ 1`, `C_{ℓ,δ,t-1}` is
nonempty and `12 t S³ > 0`, then `(M₃² - (6 (2ℓ + 4δ + 6(t - 1)) d² M₃ + 16 M₃ d³ + 4 M₃ d⁴)) / (12
t S³)` is at most `|C_{ℓ,δ,t}| / |C_{ℓ,δ,t-1}|`. -/
theorem mckayWormaldTSwitching_adjacentClass_ratio_ge
    {n d : ℕ}
    (i : mckayWormaldClassIndex n d)
    (hi : 0 < i.2.2.1)
    (hpred :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldClassIndexTriplePred i)))
    (hforward :
      0 < 12 * i.2.2.1 *
        (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3) :
    (((n * d * (d - 1) * (d - 2)) ^ 2 -
        (6 *
            (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) : ℕ) : ℝ) /
        ((12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 : ℕ) : ℝ) ≤
      (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) /
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) := by
  have hinc := mckayWormaldTSwitching_adjacentClass_incidence_ge i hi
  have hincR :
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) *
          (((n * d * (d - 1) * (d - 2)) ^ 2 -
            (6 *
                (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
                (n * d * (d - 1) * (d - 2)) +
              16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
              4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) : ℕ) : ℝ) ≤
        (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hinc
  have hpredR :
      (0 : ℝ) <
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) := by
    exact_mod_cast hpred
  have hforwardR :
      (0 : ℝ) <
        ((12 * i.2.2.1 *
          (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 : ℕ) : ℝ) := by
    exact_mod_cast hforward
  apply (div_le_div_iff₀ hforwardR hpredR).2
  calc
    (((n * d * (d - 1) * (d - 2)) ^ 2 -
        (6 *
            (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) : ℕ) : ℝ) *
        (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) =
      (Fintype.card
          (mckayWormaldConfigurationClass
            (mckayWormaldClassIndexTriplePred i)) : ℝ) *
        (((n * d * (d - 1) * (d - 2)) ^ 2 -
          (6 *
              (2 * i.1.1 + 4 * i.2.1.1 + 6 * (i.2.2.1 - 1)) * d ^ 2 *
              (n * d * (d - 1) * (d - 2)) +
            16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
            4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) : ℕ) : ℝ) := by
      ring
    _ ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((12 * i.2.2.1 *
            (n * d - 2 * i.1.1 - 4 * i.2.1.1 - 6 * i.2.2.1) ^ 3 : ℕ) : ℝ) := hincR

/-- Initial choices with two equal cells among `v(p1), v(p4), v(p5), v(p6)` or an existing pair
between `v(p1)` and one of `v(p4), v(p5), v(p6)` number at most `72 t d S² + 36 t d² S²`. -/
theorem mckayWormaldTSwitching_forwardBadChoice_card_allExclusions_le
    {n d : ℕ} (q : FinitePairingOn (Fin n × Fin d)) :
    Fintype.card
      {z : mckayWormaldTSwitchingForwardInitialChoice q //
        (z.1.1.1.1 = z.2.1.1.1 ∨
          z.1.1.1.1 = z.2.2.1.1.1 ∨
          z.1.1.1.1 = z.2.2.2.1.1 ∨
          z.2.1.1.1 = z.2.2.1.1.1 ∨
          z.2.1.1.1 = z.2.2.2.1.1 ∨
          z.2.2.1.1.1 = z.2.2.2.1.1) ∨
        (pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
          pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0)} ≤
      72 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 +
        36 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
  calc
    Fintype.card
        {z : mckayWormaldTSwitchingForwardInitialChoice q //
          (z.1.1.1.1 = z.2.1.1.1 ∨
            z.1.1.1.1 = z.2.2.1.1.1 ∨
            z.1.1.1.1 = z.2.2.2.1.1 ∨
            z.2.1.1.1 = z.2.2.1.1.1 ∨
            z.2.1.1.1 = z.2.2.2.1.1 ∨
            z.2.2.1.1.1 = z.2.2.2.1.1) ∨
          (pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
            pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
            pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0)} ≤
        Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              z.1.1.1.1 = z.2.1.1.1 ∨
              z.1.1.1.1 = z.2.2.1.1.1 ∨
              z.1.1.1.1 = z.2.2.2.1.1 ∨
              z.2.1.1.1 = z.2.2.1.1.1 ∨
              z.2.1.1.1 = z.2.2.2.1.1 ∨
              z.2.2.1.1.1 = z.2.2.2.1.1} +
          Fintype.card
            {z : mckayWormaldTSwitchingForwardInitialChoice q //
              pairingCellMultiplicity q z.1.1.1.1 z.2.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.1.1.1 ≠ 0 ∨
              pairingCellMultiplicity q z.1.1.1.1 z.2.2.2.1.1 ≠ 0} :=
      Fintype.card_subtype_or _ _
    _ ≤ 72 * mckayWormaldTripleLinkCount q * d *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 +
        36 * mckayWormaldTripleLinkCount q * d ^ 2 *
          (Fintype.card (mckayWormaldSingleLinkEndpoint q)) ^ 2 := by
      exact Nat.add_le_add
        (mckayWormaldTSwitching_forwardBadChoice_card_crossCellOverlapAll_le q)
        (mckayWormaldTSwitching_forwardBadChoice_card_newEdgeOverlapAll_le q)

end
end
end Games.FeigeKilian
