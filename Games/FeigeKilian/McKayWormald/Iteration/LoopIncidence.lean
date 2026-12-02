import Games.FeigeKilian.McKayWormald.GraphClass

/-!
# McKay--Wormald: loop incidence normalization

This file proves McKay's bounds for adding one loop at a vertex `i` (the case `i = j` of
Lemmas 3.4 and 3.5 of McKay, *Asymptotics for symmetric 0-1 matrices with prescribed row sums*)
and combines them into the one-loop lower bound of Theorem 3.6.

A close switching takes a pairing `P₁ ∈ C(L, H)` and two distinct residual ports `x, x'` in the
cell of `i`, with mates `y, y'`, and replaces the pairs `{x, y}`, `{x', y'}` by the loop pair
`{x, x'}` and the pair `{y, y'}`. The source set `mckayWormaldLoopCloseSwitchingSourcePair` of
`GraphClass` stores `(x, x')` as an ordered pair. McKay's count identifies the two orders, so
the unordered source set used here keeps one representative from each orbit of the swap; it is
exactly half as large, which turns the ordered count into the binomial `choose (g_i - h_i) 2`.

## Main results

* `mckayWormaldLoopCloseSwitchingIncidenceUnordered_card_ge_lemma35_loop`: Lemma 3.5 for a loop.
  At most a fraction `Δ / (2 (e(G) - e(H) - Δ'))` of the unordered source choices is unsafe (the
  two outside mate cells are adjacent in `L`, or already joined by an edge of `P₁`), and every
  safe choice is an incidence.
* `mckayWormaldLoopCloseSwitchingIncidenceUnordered_card_le`: Lemma 3.4 for a loop.
* `mckayWormaldGraphClass_add_singleLoop_normalized_ratio_ge_lemma35`: the resulting lower bound
  on `|C(L, H + ii)| / |C(L, H)|`.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The unordered source pairs at `i` for the pairing `p`: one representative of each orbit of
the swap `(x, x') ↦ (x', x)` on ordered pairs of distinct residual ports in the cell of `i`. -/
def mckayWormaldLoopCloseSwitchingSourcePairUnordered {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :=
  mckayWormaldLowerOrbit
    (fun xy : {xy : mckayWormaldResidualCellPortFiber p i ×
        mckayWormaldResidualCellPortFiber p i // xy.1 ≠ xy.2} =>
      ⟨(xy.1.2, xy.1.1), Ne.symm xy.2⟩)

noncomputable instance mckayWormaldLoopCloseSwitchingSourcePairUnorderedFintype
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingSourcePairUnordered p i) := by
  unfold mckayWormaldLoopCloseSwitchingSourcePairUnordered
  infer_instance

/-- Swapping the two distinct source ports is a fixed-point-free involution, so the ordered source
pairs are twice as many as the unordered ones. -/
theorem mckayWormaldLoopCloseSwitchingSourcePairUnordered_card_mul_two
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :
    2 * Fintype.card
        (mckayWormaldLoopCloseSwitchingSourcePairUnordered p i) =
      Fintype.card (mckayWormaldLoopCloseSwitchingSourcePair p i) := by
  let R := mckayWormaldResidualCellPortFiber p i
  let α := {xy : R × R // xy.1 ≠ xy.2}
  let f : α → α := fun xy => ⟨(xy.1.2, xy.1.1), Ne.symm xy.2⟩
  have hinv : Function.Involutive f := by
    intro xy
    apply Subtype.ext
    rfl
  have hfree : ∀ xy, f xy ≠ xy := by
    intro xy hxy
    apply xy.2
    exact (congrArg (fun z : R × R => z.1)
      (congrArg Subtype.val hxy)).symm
  have horbit := mckayWormaldLowerOrbit_card_mul_two f hinv hfree
  change 2 * Fintype.card (mckayWormaldLowerOrbit f) = _
  rw [horbit]
  rfl

/-- The ordered source pairs at `i` are exactly twice as many as the unordered ones. -/
theorem mckayWormaldLoopCloseSwitchingSourcePair_card_eq_two_mul_unordered
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :
    Fintype.card (mckayWormaldLoopCloseSwitchingSourcePair p i) =
      2 * Fintype.card
        (mckayWormaldLoopCloseSwitchingSourcePairUnordered p i) := by
  have h := mckayWormaldLoopCloseSwitchingSourcePairUnordered_card_mul_two
    p i
  omega

/-- Unordered loop source choices at `i`: a pairing `p ∈ C(L, H)` together with an unordered
source pair for `p`. -/
def mckayWormaldLoopCloseSwitchingSourceChoiceUnordered {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :=
  Σ p : mckayWormaldGraphClass L H k,
    mckayWormaldLoopCloseSwitchingSourcePairUnordered p i

noncomputable instance mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedFintype
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) := by
  unfold mckayWormaldLoopCloseSwitchingSourceChoiceUnordered
  infer_instance

/-- Summed over the graph class, the ordered loop source choices are twice the unordered ones. -/
theorem mckayWormaldLoopCloseSwitchingSourceChoice_card_eq_two_mul_unordered
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype.card (mckayWormaldLoopCloseSwitchingSourceChoice L H k i) =
      2 * Fintype.card
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) := by
  unfold mckayWormaldLoopCloseSwitchingSourceChoice
  unfold mckayWormaldLoopCloseSwitchingSourceChoiceUnordered
  rw [Fintype.card_sigma]
  calc
    (∑ p : mckayWormaldGraphClass L H k,
        Fintype.card (mckayWormaldLoopCloseSwitchingSourcePair p i)) =
        ∑ p : mckayWormaldGraphClass L H k,
          2 * Fintype.card
            (mckayWormaldLoopCloseSwitchingSourcePairUnordered p i) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact mckayWormaldLoopCloseSwitchingSourcePair_card_eq_two_mul_unordered
        p i
    _ = 2 * (∑ p : mckayWormaldGraphClass L H k,
        Fintype.card
          (mckayWormaldLoopCloseSwitchingSourcePairUnordered p i)) := by
      rw [Finset.mul_sum]
    _ = 2 * Fintype.card
        (Σ p : mckayWormaldGraphClass L H k,
          mckayWormaldLoopCloseSwitchingSourcePairUnordered p i) := by
      rw [Fintype.card_sigma]

/-- The number of unordered loop source choices is `|C(L, H)| · choose (k i - h i) 2`, McKay's
binomial source count. -/
theorem mckayWormaldLoopCloseSwitchingSourceChoiceUnordered_card
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) =
      Fintype.card (mckayWormaldGraphClass L H k) *
        Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 := by
  let c := Fintype.card (mckayWormaldGraphClass L H k)
  let r := k i - mckayWormaldMultigraphDegree H i
  have hswap := mckayWormaldLoopCloseSwitchingSourceChoice_card_eq_two_mul_unordered
    L H k i
  have hcard := mckayWormaldLoopCloseSwitchingSourceChoice_card L H k i hHsupport
  have hparity : 2 ∣ r * (r - 1) := by
    rcases Nat.mod_two_eq_zero_or_one r with hr | hr
    · exact dvd_mul_of_dvd_left ((Nat.dvd_iff_mod_eq_zero).2 hr) (r - 1)
    · apply dvd_mul_of_dvd_right
      apply (Nat.dvd_iff_mod_eq_zero).2
      omega
  rw [Nat.choose_two_right]
  change Fintype.card
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) =
    c * (r * (r - 1) / 2)
  have hswap' : 2 * Fintype.card
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) =
      c * r * (r - 1) := by
    rw [← hswap, hcard]
  calc
    Fintype.card
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) =
        (2 * Fintype.card
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i)) / 2 := by
      symm
      exact Nat.mul_div_right _ (by norm_num)
    _ = (c * r * (r - 1)) / 2 := by rw [hswap']
    _ = c * (r * (r - 1) / 2) := by
      simpa [mul_assoc] using (Nat.mul_div_assoc c hparity)

/-- For every loop source choice the four points `x, y, x', y'` are distinct ports. The only
collision not excluded directly by the pairing being an involution or by `x ≠ x'` would put the
residual mate of a source port in the support loop at `i`. -/
theorem mckayWormaldLoopCloseSwitchingSourcePointMap_injective
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (p : mckayWormaldGraphClass L H k)
    (xy : mckayWormaldLoopCloseSwitchingSourcePair p i) :
    Function.Injective
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)) := by
  let x : mckayWormaldResidualCellPortFiber p i := xy.1.1
  let y : mckayWormaldResidualCellPortFiber p i := xy.1.2
  have hxy : x.1.1 ≠ y.1.1 := by
    intro h
    apply xy.2
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hxf : x.1.1 ≠ p.1.1 x.1.1 := by
    intro h
    exact p.1.property.2 x.1.1 h.symm
  have hyf : y.1.1 ≠ p.1.1 y.1.1 := by
    intro h
    exact p.1.property.2 y.1.1 h.symm
  have hxm : x.1.1 ≠ p.1.1 y.1.1 := by
    intro h
    have hcell : (p.1.1 y.1.1).1 = i := by
      calc
        (p.1.1 y.1.1).1 = x.1.1.1 :=
          congrArg (fun z : mckayWormaldPort k => z.1) h.symm
        _ = i := x.1.2
    have hnot := mckayWormaldResidualCellPortFiber_not_adj p i y
    apply hnot
    rw [hcell]
    exact L.loop i
  have hfx_y : p.1.1 x.1.1 ≠ y.1.1 := by
    intro h
    apply hxm
    calc
      x.1.1 = p.1.1 (p.1.1 x.1.1) := (p.1.property.1 x.1.1).symm
      _ = p.1.1 y.1.1 := congrArg p.1.1 h
  have hfxfy : p.1.1 x.1.1 ≠ p.1.1 y.1.1 := by
    intro h
    apply hxy
    calc
      x.1.1 = p.1.1 (p.1.1 x.1.1) := (p.1.property.1 x.1.1).symm
      _ = p.1.1 (p.1.1 y.1.1) := congrArg p.1.1 h
      _ = y.1.1 := p.1.property.1 y.1.1
  have h10 : p.1.1 x.1.1 ≠ x.1.1 := hxf.symm
  have h12 : p.1.1 x.1.1 ≠ y.1.1 := hfx_y
  have h13 : p.1.1 x.1.1 ≠ p.1.1 y.1.1 := hfxfy
  have h20 : y.1.1 ≠ x.1.1 := hxy.symm
  have h21 : y.1.1 ≠ p.1.1 x.1.1 := fun h => h12 h.symm
  have h23 : y.1.1 ≠ p.1.1 y.1.1 := hyf
  have h30 : p.1.1 y.1.1 ≠ x.1.1 := hxm.symm
  have h31 : p.1.1 y.1.1 ≠ p.1.1 x.1.1 := hfxfy.symm
  have h32 : p.1.1 y.1.1 ≠ y.1.1 := hyf.symm
  intro a b hab
  fin_cases a <;> fin_cases b
  · rfl
  · apply False.elim (hxf ?_)
    change x.1.1 = p.1.1 x.1.1 at hab
    exact hab
  · apply False.elim (hxy ?_)
    change x.1.1 = y.1.1 at hab
    exact hab
  · apply False.elim (hxm ?_)
    change x.1.1 = p.1.1 y.1.1 at hab
    exact hab
  · apply False.elim (h10 ?_)
    change p.1.1 x.1.1 = x.1.1 at hab
    exact hab
  · rfl
  · apply False.elim (h12 ?_)
    change p.1.1 x.1.1 = y.1.1 at hab
    exact hab
  · apply False.elim (h13 ?_)
    change p.1.1 x.1.1 = p.1.1 y.1.1 at hab
    exact hab
  · apply False.elim (h20 ?_)
    change y.1.1 = x.1.1 at hab
    exact hab
  · apply False.elim (h21 ?_)
    change y.1.1 = p.1.1 x.1.1 at hab
    exact hab
  · rfl
  · apply False.elim (h23 ?_)
    change y.1.1 = p.1.1 y.1.1 at hab
    exact hab
  · apply False.elim (h30 ?_)
    change p.1.1 y.1.1 = x.1.1 at hab
    exact hab
  · apply False.elim (h31 ?_)
    change p.1.1 y.1.1 = p.1.1 x.1.1 at hab
    exact hab
  · apply False.elim (h32 ?_)
    change p.1.1 y.1.1 = y.1.1 at hab
    exact hab
  · rfl

/-- The two outside mate cells of a loop source pair are distinct. If they were equal, the
residual source ports would give two occurrences in a cell pair outside the support, contradicting
the simplicity condition of the graph class. -/
theorem mckayWormaldLoopCloseSwitchingSourceOutsideCell_ne
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (p : mckayWormaldGraphClass L H k)
    (xy : mckayWormaldLoopCloseSwitchingSourcePair p i) :
    (p.1.1 xy.1.1.1.1).1 ≠ (p.1.1 xy.1.2.1.1).1 := by
  have hxy : xy.1.1.1.1 ≠ xy.1.2.1.1 := by
    intro h
    apply xy.2
    apply Subtype.ext
    apply Subtype.ext
    exact h
  intro hcell
  have hnot :
      ¬ L.Adj i (p.1.1 xy.1.1.1.1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj p i xy.1.1
  have hnot' : ¬ L.Adj i (p.1.1 xy.1.2.1.1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj p i xy.1.2
  have hcell' : (p.1.1 xy.1.2.1.1).1 = (p.1.1 xy.1.1.1.1).1 := hcell.symm
  have hnot'' : ¬ L.Adj i (p.1.1 xy.1.1.1.1).1 := by
    rw [hcell'] at hnot'
    exact hnot'
  let f : Fin 2 → mckayWormaldCellPairFiber k p.1 i
      (p.1.1 xy.1.1.1.1).1 := ![
    ⟨xy.1.1.1.1, ⟨xy.1.1.1.2, rfl⟩⟩,
    ⟨xy.1.2.1.1, ⟨xy.1.2.1.2, by simp [hcell]⟩⟩]
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exfalso
      apply hxy
      simpa [f] using
        congrArg (fun z : mckayWormaldCellPairFiber k p.1 i
          (p.1.1 xy.1.1.1.1).1 => z.1) hab
    · exfalso
      apply hxy
      simpa [f] using
        (congrArg (fun z : mckayWormaldCellPairFiber k p.1 i
          (p.1.1 xy.1.1.1.1).1 => z.1) hab).symm
    · rfl
  have hc := Fintype.card_le_of_injective f hf
  have hcard : 2 ≤ mckayWormaldCellMultiplicity k p.1
      i (p.1.1 xy.1.1.1.1).1 := by
    simpa [mckayWormaldCellMultiplicity] using hc
  have hle := p.2.2 i (p.1.1 xy.1.1.1.1).1 hnot''
  omega

/-- A loop source whose outside mate cells are `y` and `y'` lies in the two-edge conditioned class
with the edges `iy` and `iy'` added to `H`. This is the loop case of the corresponding step for
support collisions; the support-adjacency condition itself is used only in the reindexing
below. -/
theorem mckayWormaldLoopCloseSwitchingSourceTwoEdge_targetClass_mem {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i y y' : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)
    (hy1 : (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1 = y)
    (hy3 : (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1 = y') :
    ∃ q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y')
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
        (closeSwitchingSingleEdge i y')) k,
      q.1 = z.1.1 := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z
  let K := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
    (closeSwitchingSingleEdge i y')
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y'
  have hP0 : (P 0).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using z.2.1.1.1.2
  have hP2 : (P 2).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using z.2.1.2.1.2
  have hnot01 : ¬ L.Adj i y := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1.1
    change ¬ L.Adj i (P 1).1 at hnot
    rw [hy1] at hnot
    exact hnot
  have hnot23 : ¬ L.Adj i y' := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1.2
    change ¬ L.Adj i (P 3).1 at hnot
    rw [hy3] at hnot
    exact hnot
  have hiy : i ≠ y := by
    intro h
    apply hnot01
    simpa [h] using L.loop i
  have hiy' : i ≠ y' := by
    intro h
    apply hnot23
    simpa [h] using L.loop i
  have hyy' : y ≠ y' := by
    have hcell := mckayWormaldLoopCloseSwitchingSourceOutsideCell_ne z.1 z.2
    have hleft : (z.1.1.1 z.2.1.1.1.1).1 = y := by
      change (P 1).1 = y
      exact hy1
    have hright : (z.1.1.1 z.2.1.2.1.1).1 = y' := by
      change (P 3).1 = y'
      exact hy3
    intro h
    apply hcell
    calc
      (z.1.1.1 z.2.1.1.1.1).1 = y := hleft
      _ = y' := h
      _ = (z.1.1.1 z.2.1.2.1.1).1 := hright.symm
  have hHiy : H.multiplicity i y = 0 := by
    by_contra h
    exact hnot01 (hHsupport h)
  have hHiy' : H.multiplicity i y' = 0 := by
    by_contra h
    exact hnot23 (hHsupport h)
  have hposI : 0 < mckayWormaldCellMultiplicity k z.1.1 i y := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 0, hP0, ?_⟩⟩
    simpa [P, hy1]
  have hposJ : 0 < mckayWormaldCellMultiplicity k z.1.1 i y' := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 2, hP2, ?_⟩⟩
    simpa [P, hy3]
  have hleI : mckayWormaldCellMultiplicity k z.1.1 i y ≤ 1 :=
    z.1.2.2 i y hnot01
  have hleJ : mckayWormaldCellMultiplicity k z.1.1 i y' ≤ 1 :=
    z.1.2.2 i y' hnot23
  have hcellI :
      mckayWormaldCellMultiplicity k z.1.1 i y =
        mckayWormaldRequiredCellMultiplicity K i y := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 i y = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 i y = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K i y := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hiy', hyy',
          hHiy]
  have hcellJ :
      mckayWormaldCellMultiplicity k z.1.1 i y' =
        mckayWormaldRequiredCellMultiplicity K i y' := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 i y' = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 i y' = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K i y' := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hiy',
          hHiy', hyy'.symm]
  have hcellIrev :
      mckayWormaldCellMultiplicity k z.1.1 y i =
        mckayWormaldRequiredCellMultiplicity K y i := by
    calc
      mckayWormaldCellMultiplicity k z.1.1 y i =
          mckayWormaldCellMultiplicity k z.1.1 i y :=
        mckayWormaldCellMultiplicity_comm k z.1.1 y i
      _ = mckayWormaldRequiredCellMultiplicity K i y := hcellI
      _ = mckayWormaldRequiredCellMultiplicity K y i := by
        simp [mckayWormaldRequiredCellMultiplicity, hiy, hiy.symm,
          K.multiplicity_comm]
  have hcellJrev :
      mckayWormaldCellMultiplicity k z.1.1 y' i =
        mckayWormaldRequiredCellMultiplicity K y' i := by
    calc
      mckayWormaldCellMultiplicity k z.1.1 y' i =
          mckayWormaldCellMultiplicity k z.1.1 i y' :=
        mckayWormaldCellMultiplicity_comm k z.1.1 y' i
      _ = mckayWormaldRequiredCellMultiplicity K i y' := hcellJ
      _ = mckayWormaldRequiredCellMultiplicity K y' i := by
        simp [mckayWormaldRequiredCellMultiplicity, hiy', hiy'.symm,
          K.multiplicity_comm]
  refine ⟨⟨z.1.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = i ∧ v = y') ∨ (u = y' ∧ v = i)) at huv
    rcases huv with hL | hI | hJ
    · have hKI : K.multiplicity u v = H.multiplicity u v := by
        by_cases hI' : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
        · rcases hI' with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact False.elim (hnot01 (by simpa [hu, hv] using hL))
          · exact False.elim (hnot01
              ((L.adj_comm i y).mpr (by simpa [hu, hv] using hL)))
        · by_cases hJ' : (u = i ∧ v = y') ∨ (u = y' ∧ v = i)
          · rcases hJ' with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact False.elim (hnot23 (by simpa [hu, hv] using hL))
            · exact False.elim (hnot23
                ((L.adj_comm i y').mpr (by simpa [hu, hv] using hL)))
          · simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              hI', hJ']
      have hreq :
          mckayWormaldRequiredCellMultiplicity H u v =
            mckayWormaldRequiredCellMultiplicity K u v := by
        simp [mckayWormaldRequiredCellMultiplicity, hKI]
      calc
        mckayWormaldCellMultiplicity k z.1.1 u v =
            mckayWormaldRequiredCellMultiplicity H u v :=
          z.1.2.1 u v hL
        _ = mckayWormaldRequiredCellMultiplicity K u v := hreq
    · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact hcellI
      · subst u
        subst v
        exact hcellIrev
    · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact hcellJ
      · subst u
        subst v
        exact hcellJrev
  · intro u v huv
    by_cases hV : V.Adj u v
    · change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i)) at hV
      rcases hV with hL | hI | hJ
      · exact False.elim (huv (Or.inl hL))
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqI : mckayWormaldRequiredCellMultiplicity K i y = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hiy',
              hyy', hHiy]
          exact (hcellI.trans hreqI).le
        · subst u
          subst v
          have hreqI : mckayWormaldRequiredCellMultiplicity K i y = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hiy',
              hyy', hHiy]
          have hreqIrev : mckayWormaldRequiredCellMultiplicity K y i = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity, hiy, hiy.symm,
              K.multiplicity_comm] using hreqI
          exact (hcellIrev.trans hreqIrev).le
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqJ : mckayWormaldRequiredCellMultiplicity K i y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hiy',
              hyy'.symm, hHiy']
          exact (hcellJ.trans hreqJ).le
        · subst u
          subst v
          have hreqJ : mckayWormaldRequiredCellMultiplicity K i y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hiy',
              hyy'.symm, hHiy']
          have hreqJrev : mckayWormaldRequiredCellMultiplicity K y' i = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity, hiy', hiy'.symm,
              K.multiplicity_comm] using hreqJ
          exact (hcellJrev.trans hreqJrev).le
    · apply z.1.2.2 u v
      intro hL
      exact hV (Or.inl hL)

/-- The support collision of a loop source choice: the cells of the two mates `y` and `y'` are
adjacent in the support graph `L`. -/
def mckayWormaldLoopCloseSwitchingSourceSupportCollision {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) : Prop :=
  L.Adj (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
    (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1

/-- Reindexes the loop source choices with a support collision by their two distinct outside
mate cells `y, y'` (not adjacent to `i` in `L`, with `y'` an `L`-neighbour of `y`), each fibre
injecting into the corresponding two-edge conditioned class. -/
theorem mckayWormaldLoopCloseSwitchingSourceSupportCollision_card_le_restrictedConditionedClasses
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision z} ≤
      Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj i y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1)
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                (closeSwitchingSingleEdge i y'.1)) k) := by
  let S := {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
    mckayWormaldLoopCloseSwitchingSourceSupportCollision z}
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj i y'}
  let yOf : S → Y := fun z =>
    ⟨(mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1).1,
      mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1.1⟩
  let y'Of : (z : S) → Y' (yOf z) := fun z =>
    ⟨(mckayWormaldLoopCloseSwitchingSourcePointMap z.1 3).1, by
      constructor
      · simpa [yOf, mckayWormaldLoopCloseSwitchingSourceSupportCollision] using z.2
      · constructor
        · have hcell :=
            mckayWormaldLoopCloseSwitchingSourceOutsideCell_ne z.1.1 z.1.2
          simpa [yOf, mckayWormaldLoopCloseSwitchingSourcePointMap] using hcell.symm
        · exact mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1.2⟩
  have hmem (z : S) :
      ∃ q : mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingTwoEdgeSupport L i (yOf z).1 i (y'Of z).1)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i (yOf z).1))
            (closeSwitchingSingleEdge i (y'Of z).1)) k,
        q.1 = z.1.1.1 := by
    apply mckayWormaldLoopCloseSwitchingSourceTwoEdge_targetClass_mem
      hHsupport z.1
    · rfl
    · rfl
  let f : S →
      (Σ y : Y,
        Σ y' : Y' y,
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
              (closeSwitchingSingleEdge i y'.1)) k) :=
    fun z => ⟨yOf z, y'Of z, Classical.choose (hmem z)⟩
  have hfval (z : S) :
      (f z).2.2.1 = z.1.1.1 := by
    dsimp [f]
    exact Classical.choose_spec (hmem z)
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨pz, xz⟩, hz⟩ ⟨⟨pw, xw⟩, hw⟩ hzw
  have hfst :
      (f ⟨⟨pz, xz⟩, hz⟩).1.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).1.1 :=
    congrArg (fun t => (t.1 : Fin n)) hzw
  have hthird :
      (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).2.1.1 :=
    congrArg (fun t => (t.2.1 : Fin n)) hzw
  have hp : pz.1 = pw.1 := by
    calc
      pz.1 = (f ⟨⟨pz, xz⟩, hz⟩).2.2.1 :=
        (hfval ⟨⟨pz, xz⟩, hz⟩).symm
      _ = (f ⟨⟨pw, xw⟩, hw⟩).2.2.1 :=
        congrArg (fun t => t.2.2.1) hzw
      _ = pw.1 := hfval ⟨⟨pw, xw⟩, hw⟩
  have hpgraph : pz = pw := Subtype.ext hp
  cases hpgraph
  have hnotI : ¬ L.Adj i
      (mckayWormaldLoopCloseSwitchingSourcePointMap ⟨pz, xz⟩ 1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1.1
  have hnotJ : ¬ L.Adj i
      (mckayWormaldLoopCloseSwitchingSourcePointMap ⟨pz, xz⟩ 3).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1.2
  have hcellI :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf] using hnotI
  have hcellJ :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf, y'Of] using hnotJ
  let hxI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xz.1.1.1.1, ⟨xz.1.1.1.2, by
      rfl⟩⟩
  let hyI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xw.1.1.1.1, ⟨xw.1.1.1.2, by
      simpa [f, yOf, mckayWormaldLoopCloseSwitchingSourcePointMap] using hfst.symm⟩⟩
  let hxJ :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xz.1.2.1.1, ⟨xz.1.2.1.2, by
      rfl⟩⟩
  let hyJ :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xw.1.2.1.1, ⟨xw.1.2.1.2, by
      simpa [f, y'Of, mckayWormaldLoopCloseSwitchingSourcePointMap] using hthird.symm⟩⟩
  have hxyI : hxI = hyI :=
    (Fintype.card_le_one_iff.mp hcellI) hxI hyI
  have hxyJ : hxJ = hyJ :=
    (Fintype.card_le_one_iff.mp hcellJ) hxJ hyJ
  have hportI : (xz.1.1.1).1 = (xw.1.1.1).1 := by
    calc
      (xz.1.1.1).1 = hxI.1 := rfl
      _ = hyI.1 := congrArg (fun x => x.1) hxyI
      _ = (xw.1.1.1).1 := rfl
  have hportJ : (xz.1.2.1).1 = (xw.1.2.1).1 := by
    calc
      (xz.1.2.1).1 = hxJ.1 := rfl
      _ = hyJ.1 := congrArg (fun x => x.1) hxyJ
      _ = (xw.1.2.1).1 := rfl
  apply Subtype.ext
  apply congrArg (fun r : mckayWormaldLoopCloseSwitchingSourcePair pz i =>
    (⟨pz, r⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i))
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact hportI
  · apply Subtype.ext
    apply Subtype.ext
    exact hportJ

/-- A pairing in the conditioned class with only `iy` added to `H`, over the enlarged support of
the support-collision case, already lies in the original class `C(L, H)` when `iy` and `iy'` are
not support edges. -/
theorem mckayWormaldLoopCloseSwitchingSupportConditionedBaseClass_mem {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i y y' : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hiy : ¬ L.Adj i y) (hiy' : ¬ L.Adj i y')
    (q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y')
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) :
    ∃ p : mckayWormaldGraphClass L H k, p.1 = q.1 := by
  have hiy_ne : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hiy'_ne : i ≠ y' := by
    intro h
    apply hiy'
    simpa [h] using L.loop i
  have hzeroI : H.multiplicity i y = 0 := by
    by_contra hne
    exact hiy (hHsupport hne)
  have hzeroI' : H.multiplicity i y' = 0 := by
    by_contra hne
    exact hiy' (hHsupport hne)
  let B := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y'
  refine ⟨⟨q.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    have hq := q.2.1 u v (by
      change L.Adj u v ∨
        ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
        ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
      exact Or.inl huv)
    have hB : B.multiplicity u v = H.multiplicity u v := by
      by_cases hI : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact False.elim (hiy (by simpa [hu, hv] using huv))
        · exact False.elim
            (hiy ((L.adj_comm i y).mpr (by simpa [hu, hv] using huv)))
      · simp [B, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hI]
    have hreq :
        mckayWormaldRequiredCellMultiplicity H u v =
          mckayWormaldRequiredCellMultiplicity B u v := by
      simp [mckayWormaldRequiredCellMultiplicity, hB]
    calc
      mckayWormaldCellMultiplicity k q.1 u v =
          mckayWormaldRequiredCellMultiplicity B u v := hq
      _ = mckayWormaldRequiredCellMultiplicity H u v := hreq.symm
  · intro u v huv
    by_cases hV : V.Adj u v
    · change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i)) at hV
      rcases hV with hL | hI | hJ
      · exact False.elim (huv hL)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 i y (by
            change L.Adj i y ∨
              ((i = i ∧ y = y) ∨ (i = y ∧ y = i)) ∨
              ((i = i ∧ y = y') ∨ (i = y' ∧ y = i))
            exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroI,
            hiy_ne] at hq'
          omega
        · subst u
          subst v
          have hzero : H.multiplicity y i = 0 := by
            rw [H.multiplicity_comm]
            exact hzeroI
          have hq' := q.2.1 y i (by
            change L.Adj y i ∨
              ((y = i ∧ i = y) ∨ (y = y ∧ i = i)) ∨
              ((y = i ∧ i = y') ∨ (y = y' ∧ i = i))
            exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
            hiy_ne, hiy_ne.symm] at hq'
          omega
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 i y' (by
            change L.Adj i y' ∨
              ((i = i ∧ y' = y) ∨ (i = y ∧ y' = i)) ∨
              ((i = i ∧ y' = y') ∨ (i = y' ∧ y' = i))
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          by_cases hyy : y' = y
          · subst y'
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroI,
              hiy_ne] at hq'
            omega
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroI',
              hiy_ne, hiy'_ne, hyy] at hq'
            omega
        · subst u
          subst v
          have hzero : H.multiplicity y' i = 0 := by
            rw [H.multiplicity_comm]
            exact hzeroI'
          have hq' := q.2.1 y' i (by
            change L.Adj y' i ∨
              ((y' = i ∧ i = y) ∨ (y' = y ∧ i = i)) ∨
              ((y' = i ∧ i = y') ∨ (y' = y' ∧ i = i))
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          by_cases hyy : y' = y
          · subst y'
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              hiy_ne, hiy_ne.symm] at hq'
            omega
          · simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
              hiy_ne, hiy'_ne.symm, hyy] at hq'
            omega
    · exact q.2.2 u v hV

/-- The conditioned base classes of the support-collision case number at most `l_max - 2` times
the pairs (pairing in `C(L, H)`, residual port at `i`): charge each to a source residual port at
`i` and an `L`-neighbour `y' ≠ y` of `y`. The `- 2` removes `y` itself, whose loop counts twice
in the support degree `mckayWormaldSupportDegree`. -/
theorem mckayWormaldLoopCloseSwitchingSupportConditionedBaseClasses_card_le_sourceResidual_i_mul_supportNeighbors
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj i y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1)
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k) ≤
      (mckayWormaldSupportDegreeMaximum L - 2) *
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj i y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k
  let A := Σ y : Y, Σ y' : Y' y, B y y'
  have hchoice (y : Y) (y' : Y' y) (q : B y y') :
      ∃ p : mckayWormaldGraphClass L H k,
        ∃ x : mckayWormaldResidualCellPortFiber p i,
          p.1 = q.1 ∧ (p.1.1 x.1.1).1 = y.1 := by
    obtain ⟨p, hp⟩ :=
      mckayWormaldLoopCloseSwitchingSupportConditionedBaseClass_mem
        hHsupport y.2 y'.2.2.2 (by simpa [B] using q)
    have hiy : i ≠ y.1 := by
      intro h
      apply y.2
      simpa [h] using L.loop i
    have hzero : H.multiplicity i y.1 = 0 := by
      by_contra hne
      exact y.2 (hHsupport hne)
    have hsupportI :
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1).Adj i y.1 := by
      simp [mckayWormaldCloseSwitchingTwoEdgeSupport]
    have hqI := q.2.1 i y.1 (by
      simpa [B] using hsupportI)
    have hcell : mckayWormaldCellMultiplicity k q.1 i y.1 = 1 := by
      simpa [B, mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
        hiy, hiy.symm, y'.2.2.1] using hqI
    have hpos : 0 < mckayWormaldCellMultiplicity k q.1 i y.1 := by
      omega
    obtain ⟨xq⟩ := Fintype.card_pos_iff.mp hpos
    have hxqcell : (q.1.1 xq.1).1 = y.1 := xq.2.2
    have hxqres : H.multiplicity i (q.1.1 xq.1).1 = 0 := by
      rw [hxqcell]
      exact hzero
    let r0 : mckayWormaldCellPortFiber k i := ⟨xq.1, xq.2.1⟩
    have hres : H.multiplicity i (p.1.1 r0.1).1 = 0 := by
      rw [hp]
      exact hxqres
    let x : mckayWormaldResidualCellPortFiber p i := ⟨r0, hres⟩
    refine ⟨p, x, hp, ?_⟩
    change (p.1.1 r0.1).1 = y.1
    rw [hp]
    exact hxqcell
  let pOf (z : A) : mckayWormaldGraphClass L H k :=
    Classical.choose (hchoice z.1 z.2.1 z.2.2)
  let xOf (z : A) : mckayWormaldResidualCellPortFiber (pOf z) i :=
    Classical.choose (Classical.choose_spec (hchoice z.1 z.2.1 z.2.2))
  have hpOf (z : A) : (pOf z).1 = z.2.2.1 := by
    dsimp [pOf]
    exact (Classical.choose_spec
      (Classical.choose_spec (hchoice z.1 z.2.1 z.2.2))).1
  have hxOf (z : A) :
      ((pOf z).1.1 (xOf z).1.1).1 = z.1.1 := by
    dsimp [xOf]
    exact (Classical.choose_spec
      (Classical.choose_spec (hchoice z.1 z.2.1 z.2.2))).2
  let R : Type :=
    Σ p : mckayWormaldGraphClass L H k,
      Σ x : mckayWormaldResidualCellPortFiber p i,
        {u : {v : Fin n // L.Adj (p.1.1 x.1.1).1 v} //
          u ≠ ⟨(p.1.1 x.1.1).1, L.loop (p.1.1 x.1.1).1⟩}
  let f : A → R := fun z =>
    ⟨pOf z,
      ⟨xOf z,
        ⟨⟨z.2.1.1, by
            rw [hxOf z]
            exact z.2.1.2.1⟩, by
          intro h
          apply z.2.1.2.2.1
          exact (congrArg Subtype.val h).trans (hxOf z)⟩⟩⟩
  have hsource_ext :
      ∀ (z w : A),
        z.1.1 = w.1.1 →
          z.2.1.1 = w.2.1.1 →
            (z.2.2).1 = (w.2.2).1 → z = w := by
    intro z w hy hy' hq
    rcases z with ⟨z, z'⟩
    rcases w with ⟨w, w'⟩
    have hY : z = w := Subtype.ext hy
    cases hY
    rcases z' with ⟨z', zq⟩
    rcases w' with ⟨w', wq⟩
    have hY' : z' = w' := Subtype.ext hy'
    cases hY'
    rcases zq with ⟨zq, hzq⟩
    rcases wq with ⟨wq, hwq⟩
    cases hq
    rfl
  have hf : Function.Injective f := by
    intro z w hzw
    have hp : pOf z = pOf w := congrArg (fun t : R => t.1) hzw
    have hx : (xOf z).1.1 = (xOf w).1.1 :=
      congrArg (fun t : R => (t.2.1).1.1) hzw
    have hy : z.1.1 = w.1.1 := by
      have hpair : (pOf z).1 = (pOf w).1 :=
        congrArg Subtype.val hp
      have hpairApply :
          (pOf z).1.1 (xOf z).1.1 = (pOf w).1.1 (xOf z).1.1 :=
        congrArg (fun p => p.1 (xOf z).1.1) hpair
      have hxApply :
          (pOf w).1.1 (xOf z).1.1 = (pOf w).1.1 (xOf w).1.1 :=
        congrArg (fun r => (pOf w).1.1 r) hx
      have hmate :
          ((pOf z).1.1 (xOf z).1.1).1 =
            ((pOf w).1.1 (xOf w).1.1).1 := by
        calc
          ((pOf z).1.1 (xOf z).1.1).1 =
              ((pOf w).1.1 (xOf z).1.1).1 := congrArg (fun r => r.1) hpairApply
          _ = ((pOf w).1.1 (xOf w).1.1).1 := congrArg (fun r => r.1) hxApply
      calc
        z.1.1 = ((pOf z).1.1 (xOf z).1.1).1 := (hxOf z).symm
        _ = ((pOf w).1.1 (xOf w).1.1).1 := hmate
        _ = w.1.1 := hxOf w
    have hy' : z.2.1.1 = w.2.1.1 :=
      congrArg (fun t : R => ((t.2.2).1).1) hzw
    have hq : (z.2.2).1 = (w.2.2).1 := by
      calc
        (z.2.2).1 = (pOf z).1 := (hpOf z).symm
        _ = (pOf w).1 := congrArg Subtype.val hp
        _ = (w.2.2).1 := hpOf w
    exact hsource_ext z w hy hy' hq
  have hcard : Fintype.card A ≤ Fintype.card R :=
    Fintype.card_le_of_injective f hf
  have hR : Fintype.card R ≤
      (mckayWormaldSupportDegreeMaximum L - 2) *
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
    dsimp [R]
    rw [Fintype.card_sigma]
    calc
      (∑ p : mckayWormaldGraphClass L H k,
          Fintype.card
            (Σ x : mckayWormaldResidualCellPortFiber p i,
              {u : {v : Fin n // L.Adj (p.1.1 x.1.1).1 v} //
                u ≠ ⟨(p.1.1 x.1.1).1, L.loop (p.1.1 x.1.1).1⟩})) =
          ∑ p : mckayWormaldGraphClass L H k,
            ∑ x : mckayWormaldResidualCellPortFiber p i,
              Fintype.card
                {u : {v : Fin n // L.Adj (p.1.1 x.1.1).1 v} //
                  u ≠ ⟨(p.1.1 x.1.1).1, L.loop (p.1.1 x.1.1).1⟩} := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Fintype.card_sigma]
      _ ≤ ∑ p : mckayWormaldGraphClass L H k,
          ∑ x : mckayWormaldResidualCellPortFiber p i,
            (mckayWormaldSupportDegreeMaximum L - 2) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro x hx
        exact mckayWormaldSupportNeighbor_card_le_sub_two L
          ((p.1.1 x.1.1).1)
      _ = (mckayWormaldSupportDegreeMaximum L - 2) *
          Fintype.card
            (Σ p : mckayWormaldGraphClass L H k,
              mckayWormaldResidualCellPortFiber p i) := by
        rw [Fintype.card_sigma]
        simp [Finset.mul_sum, mul_comm]
  simpa [A, B, Y, Y', R] using hcard.trans hR

/-- The conditioned one-edge ratio in the support-collision case: adding the edge `iy'` to the
class in which `iy` is already prescribed multiplies its size by at most
`g_max (k i - h i - 1) / (2 (M - e(H) - Δ'))`. The residual factor at `i` is `k i - h i - 1`
because `iy` already uses one port at `i`. -/
theorem mckayWormaldLoopCloseSwitchingTwoEdge_card_le_source_bound {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i y y' : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hiy' : ¬ L.Adj i y') :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y')
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge i y')) k) : ℝ) ≤
      (((mckayWormaldDegreeMaximum k *
          (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
      (Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y')
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) := by
  have hiy_ne : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hiy'_ne : i ≠ y' := by
    intro h
    apply hiy'
    simpa [h] using L.loop i
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y'
  let B := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge i y')
  have hBsupport : mckayWormaldMultigraphSupportedBy B V := by
    intro u v huv
    change H.multiplicity u v +
      (closeSwitchingSingleEdge i y).multiplicity u v ≠ 0 at huv
    by_cases hH : H.multiplicity u v = 0
    · have hI : (closeSwitchingSingleEdge i y).multiplicity u v ≠ 0 := by
        intro hI
        apply huv
        simp [hH, hI]
      exact mckayWormaldCloseSwitchingTwoEdgeSupport_left_edge_supported
        L i y i y' hI
    · exact Or.inl (hHsupport hH)
  have hKsupport : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingTwoEdgeSupport_twoEdge_profile_supported
        L H i y i y' hHsupport)
  have hsingle_i :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge i y) i = 1 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hiy_ne, hiy_ne.symm]
  have hdegBi :
      mckayWormaldMultigraphDegree B i =
        mckayWormaldMultigraphDegree H i + 1 := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add, hsingle_i]
  have hsafe_lower :=
    mckayWormaldCloseSwitchingTwoEdgeSafeChoiceCount_ge_global_denominator
      L H k M i y i y' hiy_ne hiy'_ne hport hg hglobal
  have hDpos :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hedge_comm (a b : Fin n) :
      closeSwitchingSingleEdge a b = closeSwitchingSingleEdge b a := by
    have hmult (u v : Fin n) :
        (closeSwitchingSingleEdge a b).multiplicity u v =
          (closeSwitchingSingleEdge b a).multiplicity u v := by
      simp [closeSwitchingSingleEdge, or_comm]
    cases hA : closeSwitchingSingleEdge a b with
    | mk m hm =>
      cases hB : closeSwitchingSingleEdge b a with
      | mk m' hm' =>
        simp only [hA, hB] at hmult ⊢
        have hm_eq : m = m' := by
          funext u v
          exact hmult u v
        subst m'
        rfl
  have hsafe_pos :
      0 < mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' := by
    have hsafe_lower' :
        2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k) ≤
          mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' := by
      simpa [V, B] using hsafe_lower
    omega
  let coeff : ℝ :=
    ((((k i - mckayWormaldMultigraphDegree H i - 1) *
        mckayWormaldDegreeMaximum k : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)))
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp [coeff]
    apply div_nonneg
    · exact_mod_cast (Nat.zero_le _)
    · have hDposR : (0 : ℝ) <
          2 * (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        have hDposR' : (0 : ℝ) <
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
          exact_mod_cast hDpos
        positivity
      exact le_of_lt hDposR
  by_cases hK : 0 < Fintype.card (mckayWormaldGraphClass V K k)
  · have hK' : 0 < Fintype.card
        (mckayWormaldGraphClass V
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge i y')) k) := by
      simpa [K] using hK
    have hB : 0 < Fintype.card (mckayWormaldGraphClass V B k) := by
      rcases lt_or_gt_of_ne hiy'_ne with hilt | hy'lt
      · exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hilt hBsupport hKsupport hsafe_pos hK'
      · have hsafe_pos' : 0 <
            mckayWormaldCloseSwitchingSafeChoiceCount V B k y' i := by
          unfold mckayWormaldCloseSwitchingSafeChoiceCount
          rw [hedge_comm y' i]
          exact hsafe_pos
        have hKsupport' :
            mckayWormaldMultigraphSupportedBy
              (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' i)) V := by
          rw [hedge_comm y' i]
          exact hKsupport
        have hK'' : 0 < Fintype.card
            (mckayWormaldGraphClass V
              (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' i)) k) := by
          rw [hedge_comm y' i]
          exact hK'
        exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hy'lt hBsupport hKsupport' hsafe_pos' hK''
    obtain ⟨qB⟩ := Fintype.card_pos_iff.mp hB
    have hdegreeBy' := mckayWormaldGraphClass_degree_le hBsupport qB y'
    have hresY' : k y' - mckayWormaldMultigraphDegree B y' ≤
        mckayWormaldDegreeMaximum k := by
      have hky' := mckayWormaldDegree_le_maximum k y'
      omega
    have hresI :
        k i - mckayWormaldMultigraphDegree B i =
          k i - mckayWormaldMultigraphDegree H i - 1 := by
      rw [hdegBi]
      omega
    have hnum :
        (k i - mckayWormaldMultigraphDegree B i) *
            (k y' - mckayWormaldMultigraphDegree B y') ≤
          (k i - mckayWormaldMultigraphDegree H i - 1) *
            mckayWormaldDegreeMaximum k := by
      rw [hresI]
      exact Nat.mul_le_mul_left _ hresY'
    have hratio :=
      mckayWormaldCloseSwitchingTwoEdgeRatio_le
        (L := L) (H := H) (k := k) hHsupport M hport hg hglobal hiy hiy' (by
          simpa [V, B] using hB)
    have hcardBR : (0 : ℝ) <
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast hB
    have hsafeR :
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ) := by
      simpa [V, B] using (show
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          (mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y')
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            k i y' : ℝ) by
        exact_mod_cast hsafe_lower)
    have hsafeRpos : 0 <
        (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ) := by
      exact lt_of_lt_of_le (by positivity) hsafeR
    have hfactorR :
        (1 : ℝ) ≤ ((B.multiplicity i y' + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ B.multiplicity i y' + 1 by omega)
    have hdenR : 0 <
        ((B.multiplicity i y' + 1 : ℕ) : ℝ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ) := by
      positivity
    have hden_ge :
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          ((B.multiplicity i y' + 1 : ℕ) : ℝ) *
            (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ) := by
      calc
        _ ≤ (1 : ℝ) *
            (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ) := by
          simpa using hsafeR
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactorR (le_of_lt hsafeRpos)
    have hnumR' :
        (((k i - mckayWormaldMultigraphDegree B i) *
            (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) ≤
          (((k i - mckayWormaldMultigraphDegree H i - 1) *
            mckayWormaldDegreeMaximum k : ℕ) : ℝ) := by
      exact_mod_cast hnum
    have hnumBound_nonneg : 0 ≤
        (((k i - mckayWormaldMultigraphDegree H i - 1) *
          mckayWormaldDegreeMaximum k : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hDposR : 0 < (2 : ℝ) *
        (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
      have hDposR' : (0 : ℝ) <
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        exact_mod_cast hDpos
      positivity
    have hratio' :
        (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
          (((k i - mckayWormaldMultigraphDegree H i - 1) *
            mckayWormaldDegreeMaximum k : ℕ) : ℝ) /
            ((2 : ℝ) *
              (M - mckayWormaldMultigraphEdgeCount H -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) := by
      have hratioV :
          (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
            (((k i - mckayWormaldMultigraphDegree B i) *
              (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
              (((B.multiplicity i y' + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ)) := by
        simpa only [V, B, K] using hratio
      calc
        _ ≤ (((k i - mckayWormaldMultigraphDegree B i) *
            (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
              (((B.multiplicity i y' + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ)) := hratioV
        _ ≤ (((k i - mckayWormaldMultigraphDegree H i - 1) *
            mckayWormaldDegreeMaximum k : ℕ) : ℝ) /
              (((B.multiplicity i y' + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k i y' : ℝ)) := by
          apply (div_le_div_iff₀ hdenR hdenR).2
          exact mul_le_mul_of_nonneg_right hnumR' (le_of_lt hdenR)
        _ ≤ _ := div_le_div_of_nonneg_left hnumBound_nonneg hDposR hden_ge
    have hfinal := (div_le_iff₀ hcardBR).mp hratio'
    simpa only [V, B, K, coeff, mul_assoc, mul_comm, mul_left_comm] using hfinal
  · have hKzero : Fintype.card (mckayWormaldGraphClass V K k) = 0 := by
      omega
    rw [hKzero]
    have hcard_nonneg : 0 ≤
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hnonneg : 0 ≤
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) * coeff :=
      mul_nonneg hcard_nonneg hcoeff_nonneg
    have hfinal : (0 : ℝ) ≤
        (((mckayWormaldDegreeMaximum k *
            (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
          (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      calc
        (0 : ℝ) ≤
            (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) * coeff := hnonneg
        _ = _ := by
          dsimp [coeff]
          rw [Nat.mul_comm]
          ring
    simpa [V, B, K] using hfinal

/-- The ordered loop source choices with a support collision number at most
`g_max (k i - h i - 1) / (2 (M - e(H) - Δ')) · (l_max - 2) · |C(L, H)| · (k i - h i)`, obtained
by summing the conditioned ratio over the reindexing by outside mate cells. -/
theorem mckayWormaldLoopCloseSwitchingSourceSupportCollision_card_le_supportRow {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
        mckayWormaldLoopCloseSwitchingSourceSupportCollision z} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k *
          (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (((mckayWormaldSupportDegreeMaximum L - 2 : ℕ) : ℝ) *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ))) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj i y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k
  let K : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 i y'.1)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge i y'.1)) k
  have hcollNat :
      Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision z} ≤
        Fintype.card (Σ y : Y, Σ y' : Y' y, K y y') := by
    simpa only [Y, Y', K] using
      (mckayWormaldLoopCloseSwitchingSourceSupportCollision_card_le_restrictedConditionedClasses
        hHsupport)
  have hcollNat' :
      Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision z} ≤
        ∑ y : Y, ∑ y' : Y' y, Fintype.card (K y y') := by
    simpa only [Fintype.card_sigma] using hcollNat
  let coeff : ℝ :=
    (((mckayWormaldDegreeMaximum k *
        (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)))
  have hfixed (y : Y) (y' : Y' y) :
      (Fintype.card (K y y') : ℝ) ≤ coeff * (Fintype.card (B y y') : ℝ) := by
    simpa only [B, K, coeff] using
      (mckayWormaldLoopCloseSwitchingTwoEdge_card_le_source_bound
        (y := y.1) (y' := y'.1) hHsupport M hport hg hglobal y.2 y'.2.2.2)
  have hsumK :
      (∑ y : Y, ∑ y' : Y' y, (Fintype.card (K y y') : ℝ)) ≤
        coeff * (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) := by
    calc
      (∑ y : Y, ∑ y' : Y' y, (Fintype.card (K y y') : ℝ)) ≤
          ∑ y : Y, ∑ y' : Y' y, coeff * (Fintype.card (B y y') : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        apply Finset.sum_le_sum
        intro y' hy'
        exact hfixed y y'
      _ = coeff * (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mul_sum]
  have hbaseNat :
      Fintype.card (Σ y : Y, Σ y' : Y' y, B y y') ≤
        (mckayWormaldSupportDegreeMaximum L - 2) *
          Fintype.card
            (Σ p : mckayWormaldGraphClass L H k,
              mckayWormaldResidualCellPortFiber p i) := by
    simpa only [Y, Y', B] using
      (mckayWormaldLoopCloseSwitchingSupportConditionedBaseClasses_card_le_sourceResidual_i_mul_supportNeighbors
        hHsupport)
  have hbaseNat' :
      (∑ y : Y, ∑ y' : Y' y, Fintype.card (B y y')) ≤
        (mckayWormaldSupportDegreeMaximum L - 2) *
          (Fintype.card (mckayWormaldGraphClass L H k) *
            (k i - mckayWormaldMultigraphDegree H i)) := by
    calc
      (∑ y : Y, ∑ y' : Y' y, Fintype.card (B y y')) =
          Fintype.card (Σ y : Y, Σ y' : Y' y, B y y') := by
        simp only [Fintype.card_sigma]
      _ ≤
          (mckayWormaldSupportDegreeMaximum L - 2) *
            Fintype.card
              (Σ p : mckayWormaldGraphClass L H k,
                mckayWormaldResidualCellPortFiber p i) := hbaseNat
      _ = (mckayWormaldSupportDegreeMaximum L - 2) *
          (∑ p : mckayWormaldGraphClass L H k,
            Fintype.card (mckayWormaldResidualCellPortFiber p i)) := by
        rw [Fintype.card_sigma]
      _ = (mckayWormaldSupportDegreeMaximum L - 2) *
          (∑ p : mckayWormaldGraphClass L H k,
            (k i - mckayWormaldMultigraphDegree H i)) := by
        apply congrArg (fun t => (mckayWormaldSupportDegreeMaximum L - 2) * t)
        apply Finset.sum_congr rfl
        intro p hp
        exact mckayWormaldResidualCellPortFiber_card p hHsupport i
      _ = (mckayWormaldSupportDegreeMaximum L - 2) *
          (Fintype.card (mckayWormaldGraphClass L H k) *
            (k i - mckayWormaldMultigraphDegree H i)) := by
        simp
  have hbaseR :
      (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) ≤
        ((mckayWormaldSupportDegreeMaximum L - 2 : ℕ) : ℝ) *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ)) := by
    exact_mod_cast hbaseNat'
  have hDpos :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp [coeff]
    apply div_nonneg
    · exact_mod_cast (Nat.zero_le _)
    · have hDposR : (0 : ℝ) <
          2 * (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        have hDposR' : (0 : ℝ) <
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
          exact_mod_cast hDpos
        positivity
      exact le_of_lt hDposR
  have hmain :
      (Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision z} : ℝ) ≤
        coeff *
          (((mckayWormaldSupportDegreeMaximum L - 2 : ℕ) : ℝ) *
            ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
              ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ))) := by
    calc
      _ ≤ (∑ y : Y, ∑ y' : Y' y, (Fintype.card (K y y') : ℝ)) := by
        exact_mod_cast hcollNat'
      _ ≤ coeff * (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) := hsumK
      _ ≤ coeff *
          (((mckayWormaldSupportDegreeMaximum L - 2 : ℕ) : ℝ) *
            ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
              ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hbaseR hcoeff_nonneg
  simpa only [coeff] using hmain

/-- The source choice with the two source ports exchanged; its point map is the original one
reindexed by `closeSwitchingNewIndex`, so it produces the same switching. -/
def mckayWormaldLoopCloseSwitchingSourceChoiceSwap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :
    mckayWormaldLoopCloseSwitchingSourceChoice L H k i :=
  ⟨z.1, ⟨(z.2.1.2, z.2.1.1), Ne.symm z.2.2⟩⟩

theorem mckayWormaldLoopCloseSwitchingSourcePointMap_swap_eq_newIndex
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :
    mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) =
      mckayWormaldLoopCloseSwitchingSourcePointMap z ∘ closeSwitchingNewIndex := by
  funext t
  fin_cases t <;>
    rfl

theorem mckayWormaldLoopCloseSwitchingSourceSupportCollision_swap_iff
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :
    mckayWormaldLoopCloseSwitchingSourceSupportCollision
        (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) ↔
      mckayWormaldLoopCloseSwitchingSourceSupportCollision z := by
  have hswap := mckayWormaldLoopCloseSwitchingSourcePointMap_swap_eq_newIndex z
  change L.Adj
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 1).1
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 3).1 ↔
    L.Adj
      (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
      (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1
  rw [hswap]
  simp only [Function.comp_apply]
  rw [show closeSwitchingNewIndex 1 = 3 by rfl,
    show closeSwitchingNewIndex 3 = 1 by rfl]
  exact L.adj_comm _ _

theorem closeSwitchingOnMap_reparam_newIndex
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P)
    (hold : ∀ t, q.1 (P t) = P (closeSwitchingOldIndex t))
    (hP' : Function.Injective (P ∘ closeSwitchingNewIndex))
    (hold' : ∀ t, q.1 ((P ∘ closeSwitchingNewIndex) t) =
      (P ∘ closeSwitchingNewIndex) (closeSwitchingOldIndex t)) :
    (closeSwitchingOnMap q (P ∘ closeSwitchingNewIndex) hP' hold').1 =
      (closeSwitchingOnMap q P hP hold).1 := by
  apply funext
  intro x
  have hrange : ∀ x, x ∈ Set.range (P ∘ closeSwitchingNewIndex) ↔
      x ∈ Set.range P := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨closeSwitchingNewIndex j, ?_⟩
      rfl
    · rintro ⟨j, rfl⟩
      refine ⟨closeSwitchingNewIndex j, ?_⟩
      change P (closeSwitchingNewIndex (closeSwitchingNewIndex j)) = P j
      exact congrArg P (closeSwitchingNewIndex_involutive j)
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨j, rfl⟩
    have hinput :
        (P ∘ closeSwitchingNewIndex) (closeSwitchingNewIndex j) = P j := by
      change P (closeSwitchingNewIndex (closeSwitchingNewIndex j)) = P j
      exact congrArg P (closeSwitchingNewIndex_involutive j)
    calc
      (closeSwitchingOnMap q (P ∘ closeSwitchingNewIndex) hP' hold').1 (P j) =
          (closeSwitchingOnMap q (P ∘ closeSwitchingNewIndex) hP' hold').1
            ((P ∘ closeSwitchingNewIndex) (closeSwitchingNewIndex j)) := by
        rw [hinput]
      _ = closeSwitchingMateOnMap q (P ∘ closeSwitchingNewIndex)
            ((P ∘ closeSwitchingNewIndex) (closeSwitchingNewIndex j)) :=
        closeSwitchingOnMap_apply q (P ∘ closeSwitchingNewIndex) hP' hold'
          ((P ∘ closeSwitchingNewIndex) (closeSwitchingNewIndex j))
      _ = (P ∘ closeSwitchingNewIndex)
            (closeSwitchingNewIndex (closeSwitchingNewIndex j)) :=
        closeSwitchingMateOnMap_apply q (P ∘ closeSwitchingNewIndex) hP'
          (closeSwitchingNewIndex j)
      _ = (P ∘ closeSwitchingNewIndex) j := by
        exact congrArg (P ∘ closeSwitchingNewIndex)
          (closeSwitchingNewIndex_involutive j)
      _ = P (closeSwitchingNewIndex j) := by
        rfl
      _ = closeSwitchingMateOnMap q P (P j) :=
        (closeSwitchingMateOnMap_apply q P hP j).symm
      _ = (closeSwitchingOnMap q P hP hold).1 (P j) :=
        (closeSwitchingOnMap_apply q P hP hold (P j)).symm
  · have hx' : x ∉ Set.range (P ∘ closeSwitchingNewIndex) := by
      intro hx'
      exact hx ((hrange x).mp hx')
    rw [closeSwitchingOnMap_apply q (P ∘ closeSwitchingNewIndex) hP' hold' x,
      closeSwitchingMateOnMap_eq_of_not_mem_range q (P ∘ closeSwitchingNewIndex) hx',
      closeSwitchingOnMap_apply q P hP hold x,
      closeSwitchingMateOnMap_eq_of_not_mem_range q P hx]

theorem closeSwitchingOnMap_reparam_oldIndex
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P)
    (hold : ∀ t, q.1 (P t) = P (closeSwitchingOldIndex t))
    (hP' : Function.Injective (P ∘ closeSwitchingOldIndex))
    (hold' : ∀ t, q.1 ((P ∘ closeSwitchingOldIndex) t) =
      (P ∘ closeSwitchingOldIndex) (closeSwitchingOldIndex t)) :
    (closeSwitchingOnMap q (P ∘ closeSwitchingOldIndex) hP' hold').1 =
      (closeSwitchingOnMap q P hP hold).1 := by
  apply funext
  intro x
  have hrange : ∀ x, x ∈ Set.range (P ∘ closeSwitchingOldIndex) ↔
      x ∈ Set.range P := by
    intro x
    constructor
    · rintro ⟨j, rfl⟩
      refine ⟨closeSwitchingOldIndex j, ?_⟩
      change (P ∘ closeSwitchingOldIndex) j = P (closeSwitchingOldIndex j)
      rfl
    · rintro ⟨j, rfl⟩
      refine ⟨closeSwitchingOldIndex j, ?_⟩
      change P (closeSwitchingOldIndex (closeSwitchingOldIndex j)) = P j
      exact congrArg P (closeSwitchingOldIndex_involutive j)
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨j, rfl⟩
    have hinput :
        (P ∘ closeSwitchingOldIndex) (closeSwitchingOldIndex j) = P j := by
      change P (closeSwitchingOldIndex (closeSwitchingOldIndex j)) = P j
      exact congrArg P (closeSwitchingOldIndex_involutive j)
    calc
      (closeSwitchingOnMap q (P ∘ closeSwitchingOldIndex) hP' hold').1 (P j) =
          (closeSwitchingOnMap q (P ∘ closeSwitchingOldIndex) hP' hold').1
            ((P ∘ closeSwitchingOldIndex) (closeSwitchingOldIndex j)) := by
        rw [hinput]
      _ = closeSwitchingMateOnMap q (P ∘ closeSwitchingOldIndex)
            ((P ∘ closeSwitchingOldIndex) (closeSwitchingOldIndex j)) :=
        closeSwitchingOnMap_apply q (P ∘ closeSwitchingOldIndex) hP' hold'
          ((P ∘ closeSwitchingOldIndex) (closeSwitchingOldIndex j))
      _ = (P ∘ closeSwitchingOldIndex)
            (closeSwitchingNewIndex (closeSwitchingOldIndex j)) :=
        closeSwitchingMateOnMap_apply q (P ∘ closeSwitchingOldIndex) hP'
          (closeSwitchingOldIndex j)
      _ = P (closeSwitchingNewIndex j) := by
        change P (closeSwitchingOldIndex
          (closeSwitchingNewIndex (closeSwitchingOldIndex j))) =
            P (closeSwitchingNewIndex j)
        fin_cases j <;> rfl
      _ = closeSwitchingMateOnMap q P (P j) :=
        (closeSwitchingMateOnMap_apply q P hP j).symm
      _ = (closeSwitchingOnMap q P hP hold).1 (P j) :=
        (closeSwitchingOnMap_apply q P hP hold (P j)).symm
  · have hx' : x ∉ Set.range (P ∘ closeSwitchingOldIndex) := by
      intro hx'
      exact hx ((hrange x).mp hx')
    rw [closeSwitchingOnMap_apply q (P ∘ closeSwitchingOldIndex) hP' hold' x,
      closeSwitchingMateOnMap_eq_of_not_mem_range q (P ∘ closeSwitchingOldIndex) hx',
      closeSwitchingOnMap_apply q P hP hold x,
      closeSwitchingMateOnMap_eq_of_not_mem_range q P hx]

theorem mckayWormaldLoopCloseSwitchingSourceChoiceSwap_closeSwitchingOnMap
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)
    (hP : Function.Injective (mckayWormaldLoopCloseSwitchingSourcePointMap z))
    (hold : ∀ t, z.1.1.1 (mckayWormaldLoopCloseSwitchingSourcePointMap z t) =
      mckayWormaldLoopCloseSwitchingSourcePointMap z (closeSwitchingOldIndex t))
    (hP' : Function.Injective
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z)))
    (hold' : ∀ t,
      z.1.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) t) =
        mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z)
            (closeSwitchingOldIndex t)) :
    (closeSwitchingOnMap z.1.1
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z)) hP' hold').1 =
    (closeSwitchingOnMap z.1.1
        (mckayWormaldLoopCloseSwitchingSourcePointMap z) hP hold).1 := by
  have hswap := mckayWormaldLoopCloseSwitchingSourcePointMap_swap_eq_newIndex z
  have hmap := closeSwitchingOnMap_reparam_newIndex
    (q := z.1.1)
    (P := mckayWormaldLoopCloseSwitchingSourcePointMap z)
    hP hold
    (by
      rw [← hswap]
      exact hP')
    (by
      rw [← hswap]
      exact hold')
  simpa [hswap] using hmap

/-- The ordered source choice underlying an unordered one, via the chosen orbit representative. -/
def mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) :
    mckayWormaldLoopCloseSwitchingSourceChoice L H k i :=
  ⟨z.1, z.2.1⟩

/-- The support-collision condition is invariant under exchanging the source ports, so the
ordered source pairs with a support collision are twice the unordered ones. -/
theorem mckayWormaldLoopCloseSwitchingSourcePairSupportCollision_card_eq_two_mul_unordered
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :
    Fintype.card
        {xy : mckayWormaldLoopCloseSwitchingSourcePair p i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision
            (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)} =
      2 * Fintype.card
        {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision
            (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)} := by
  let R := mckayWormaldLoopCloseSwitchingSourcePair p i
  let f : R → R := fun xy => ⟨(xy.1.2, xy.1.1), Ne.symm xy.2⟩
  let P : R → Prop := fun xy =>
    mckayWormaldLoopCloseSwitchingSourceSupportCollision
      (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)
  have hinv : Function.Involutive f := by
    intro xy
    apply Subtype.ext
    rfl
  have hfree : ∀ xy, f xy ≠ xy := by
    intro xy hxy
    apply xy.2
    have hxy' : (f xy).1 = xy.1 := congrArg (fun z : R => z.1) hxy
    exact (congrArg Prod.fst hxy').symm
  have hPinv (xy : R) : P (f xy) ↔ P xy := by
    simpa [P, f, mckayWormaldLoopCloseSwitchingSourceChoiceSwap] using
      (mckayWormaldLoopCloseSwitchingSourceSupportCollision_swap_iff
        (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i))
  let V : Type := {xy : R // P xy}
  let U : Type := {xy : mckayWormaldLowerOrbit f // P xy.1}
  let toF : V → U ⊕ U := fun x =>
    if h : Fintype.equivFin R x.1 < Fintype.equivFin R (f x.1) then
      Sum.inl (⟨⟨x.1, h⟩, x.2⟩ : U)
    else
      Sum.inr (⟨⟨f x.1,
        (lt_or_gt_of_ne (mckayWormaldOrbit_order_ne f hfree x.1)).resolve_left h⟩,
        (hPinv x.1).mpr x.2⟩ : U)
  let invF : U ⊕ U → V := fun x =>
    match x with
    | Sum.inl x => ⟨x.1.1, x.2⟩
    | Sum.inr x => ⟨f x.1.1, (hPinv x.1.1).mpr x.2⟩
  have hleft : Function.LeftInverse invF toF := by
    intro x
    by_cases h : Fintype.equivFin R x.1 < Fintype.equivFin R (f x.1)
    · apply Subtype.ext
      simp [toF, invF, h]
    · apply Subtype.ext
      simpa [toF, invF, h] using hinv x.1
  have hright : Function.RightInverse invF toF := by
    rintro (x | x)
    · rcases x with ⟨x, hx⟩
      simp only [toF, invF, dite_eq_left x.2]
      congr 1
    · rcases x with ⟨x, hx⟩
      have hnot : ¬ Fintype.equivFin R (f x.1) <
          Fintype.equivFin R (f (f x.1)) := by
        intro h
        have h' : Fintype.equivFin R (f x.1) < Fintype.equivFin R x.1 := by
          simpa only [hinv x.1] using h
        exact (not_lt_of_ge (le_of_lt x.2)) h'
      simp only [toF, invF, dite_eq_right hnot]
      congr 1
  let e : V ≃ U ⊕ U :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum] at hcard
  have hcard' : Fintype.card V = 2 * Fintype.card U := by
    omega
  change Fintype.card V = 2 * Fintype.card U
  exact hcard'

theorem mckayWormaldLoopCloseSwitchingSourceSupportCollision_card_eq_two_mul_unordered
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n} :
    Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision z} =
      2 * Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} := by
  let eOrdered :
      {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision z} ≃
        (Σ p : mckayWormaldGraphClass L H k,
          {xy : mckayWormaldLoopCloseSwitchingSourcePair p i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision
              (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)}) :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  let eUnordered :
      {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} ≃
        (Σ p : mckayWormaldGraphClass L H k,
          {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision
              (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)}) :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  have hOrdered := Fintype.card_congr eOrdered
  have hUnordered := Fintype.card_congr eUnordered
  rw [Fintype.card_sigma] at hOrdered hUnordered
  calc
    Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision z} =
        ∑ p : mckayWormaldGraphClass L H k,
          Fintype.card
            {xy : mckayWormaldLoopCloseSwitchingSourcePair p i //
              mckayWormaldLoopCloseSwitchingSourceSupportCollision
                (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)} :=
      hOrdered
    _ = ∑ p : mckayWormaldGraphClass L H k,
          2 * Fintype.card
            {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
              mckayWormaldLoopCloseSwitchingSourceSupportCollision
                (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)} := by
      apply Finset.sum_congr rfl
      intro p hp
      exact mckayWormaldLoopCloseSwitchingSourcePairSupportCollision_card_eq_two_mul_unordered
        p i
    _ = 2 * (∑ p : mckayWormaldGraphClass L H k,
          Fintype.card
            {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
              mckayWormaldLoopCloseSwitchingSourceSupportCollision
                (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)}) := by
      rw [Finset.mul_sum]
    _ = 2 * Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} := by
      rw [hUnordered]

/-- Lemma 3.5 of McKay's paper, support-collision case for a loop: the unordered source choices with
a support collision number at most
`g_max (l_max - 2) / (2 (M - e(H) - Δ')) · |C(L, H)| · choose (k i - h i) 2`. -/
theorem mckayWormaldLoopCloseSwitchingSourceSupportCollisionUnordered_card_le_supportRow
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
        mckayWormaldLoopCloseSwitchingSourceSupportCollision
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 2) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) := by
  have hordered :=
    mckayWormaldLoopCloseSwitchingSourceSupportCollision_card_le_supportRow
      (L := L) (H := H) (k := k) (i := i)
      hHsupport M hport hg hglobal
  have hnorm :=
    mckayWormaldLoopCloseSwitchingSourceSupportCollision_card_eq_two_mul_unordered
      (L := L) (H := H) (k := k) (i := i)
  have hnormR :
      (Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision z} : ℝ) =
        2 * (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} : ℝ) := by
    exact_mod_cast hnorm
  let orderedRhs : ℝ :=
    (((mckayWormaldDegreeMaximum k *
        (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
      (((mckayWormaldSupportDegreeMaximum L - 2 : ℕ) : ℝ) *
        ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
          ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ)))
  have htwice :
      2 * (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} : ℝ) ≤
        orderedRhs := by
    calc
      _ = (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision z} : ℝ) :=
        hnormR.symm
      _ ≤ orderedRhs := by
        exact hordered
  have hhalf :
      (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
            mckayWormaldLoopCloseSwitchingSourceSupportCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} : ℝ) ≤
        orderedRhs / 2 := by
    linarith
  calc
    (Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourceSupportCollision
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)} : ℝ) ≤
        orderedRhs / 2 := hhalf
    _ = (((mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 2) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) := by
      dsimp [orderedRhs]
      by_cases hr : 0 < k i - mckayWormaldMultigraphDegree H i
      · have hsub :
            ((k i - mckayWormaldMultigraphDegree H i - 1 : ℕ) : ℝ) =
              (k i - mckayWormaldMultigraphDegree H i : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        have hdiff :
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) =
              (k i : ℝ) - (mckayWormaldMultigraphDegree H i : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [Nat.cast_choose_two]
        push_cast
        rw [hsub, hdiff]
        ring
      · have hr0 : k i - mckayWormaldMultigraphDegree H i = 0 :=
          Nat.eq_zero_of_not_pos hr
        simp [hr0]

/-- The pre-existing-edge collision of a loop source choice: the pairing already has an edge
between the cells of the two mates `y` and `y'`. The support case is counted separately (the
off-support condition is added where the two families are combined), so the two collision
families are added without double counting. -/
def mckayWormaldLoopCloseSwitchingSourcePreexistingCollision {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) : Prop :=
  mckayWormaldCellMultiplicity k z.1.1
      (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
      (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1 ≠ 0

theorem mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupport_swap_iff
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :
    (mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
        (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 3).1) ↔
      (mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1) := by
  have hswap := mckayWormaldLoopCloseSwitchingSourcePointMap_swap_eq_newIndex z
  change
    (mckayWormaldCellMultiplicity k z.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 1).1
          (mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 3).1 ≠ 0 ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceSwap z) 3).1) ↔
      (mckayWormaldCellMultiplicity k z.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
          (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1 ≠ 0 ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1)
  rw [hswap]
  simp only [Function.comp_apply]
  rw [show closeSwitchingNewIndex 1 = 3 by rfl,
    show closeSwitchingNewIndex 3 = 1 by rfl]
  constructor
  · rintro ⟨hpre, hnot⟩
    constructor
    · rw [mckayWormaldCellMultiplicity_comm] at hpre
      exact hpre
    · intro hadj
      exact hnot ((L.adj_comm _ _).mp hadj)
  · rintro ⟨hpre, hnot⟩
    constructor
    · rw [mckayWormaldCellMultiplicity_comm]
      exact hpre
    · intro hadj
      exact hnot ((L.adj_comm _ _).mp hadj)

/-- The off-support pre-existing-edge condition is invariant under exchanging the source ports,
so on each pairing the ordered source pairs satisfying it are twice the unordered ones. -/
theorem mckayWormaldLoopCloseSwitchingSourcePairPreexistingCollisionOffSupport_card_eq_two_mul_unordered
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :
    Fintype.card
        {xy : mckayWormaldLoopCloseSwitchingSourcePair p i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
              (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1} =
      2 * Fintype.card
        {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
              (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1} := by
  let R := mckayWormaldLoopCloseSwitchingSourcePair p i
  let f : R → R := fun xy => ⟨(xy.1.2, xy.1.1), Ne.symm xy.2⟩
  let P : R → Prop := fun xy =>
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
        (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1
  have hinv : Function.Involutive f := by
    intro xy
    apply Subtype.ext
    rfl
  have hfree : ∀ xy, f xy ≠ xy := by
    intro xy hxy
    apply xy.2
    have hxy' : (f xy).1 = xy.1 := congrArg (fun z : R => z.1) hxy
    exact (congrArg Prod.fst hxy').symm
  have hPinv (xy : R) : P (f xy) ↔ P xy := by
    simpa [P, f, mckayWormaldLoopCloseSwitchingSourceChoiceSwap] using
      (mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupport_swap_iff
        (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i))
  let V : Type := {xy : R // P xy}
  let U : Type := {xy : mckayWormaldLowerOrbit f // P xy.1}
  let toF : V → U ⊕ U := fun x =>
    if h : Fintype.equivFin R x.1 < Fintype.equivFin R (f x.1) then
      Sum.inl (⟨⟨x.1, h⟩, x.2⟩ : U)
    else
      Sum.inr (⟨⟨f x.1,
        (lt_or_gt_of_ne (mckayWormaldOrbit_order_ne f hfree x.1)).resolve_left h⟩,
        (hPinv x.1).mpr x.2⟩ : U)
  let invF : U ⊕ U → V := fun x =>
    match x with
    | Sum.inl x => ⟨x.1.1, x.2⟩
    | Sum.inr x => ⟨f x.1.1, (hPinv x.1.1).mpr x.2⟩
  have hleft : Function.LeftInverse invF toF := by
    intro x
    by_cases h : Fintype.equivFin R x.1 < Fintype.equivFin R (f x.1)
    · apply Subtype.ext
      simp [toF, invF, h]
    · apply Subtype.ext
      simpa [toF, invF, h] using hinv x.1
  have hright : Function.RightInverse invF toF := by
    rintro (x | x)
    · rcases x with ⟨x, hx⟩
      simp only [toF, invF, dite_eq_left x.2]
      congr 1
    · rcases x with ⟨x, hx⟩
      have hnot : ¬ Fintype.equivFin R (f x.1) <
          Fintype.equivFin R (f (f x.1)) := by
        intro h
        have h' : Fintype.equivFin R (f x.1) < Fintype.equivFin R x.1 := by
          simpa only [hinv x.1] using h
        exact (not_lt_of_ge (le_of_lt x.2)) h'
      simp only [toF, invF, dite_eq_right hnot]
      congr 1
  let e : V ≃ U ⊕ U :=
    { toFun := toF
      invFun := invF
      left_inv := hleft
      right_inv := hright }
  have hcard := Fintype.card_congr e
  rw [Fintype.card_sum] at hcard
  have hcard' : Fintype.card V = 2 * Fintype.card U := by
    omega
  change Fintype.card V = 2 * Fintype.card U
  exact hcard'

/-- A loop source with an off-support pre-existing edge `yy'` between its outside mate cells lies in
the three-edge conditioned class with `iy`, `yy'` and `iy'` added to `H`. -/
theorem mckayWormaldLoopCloseSwitchingSourcePreexistingCollision_targetClass_mem
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i y y' : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i)
    (hy1 : (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1 = y)
    (hy3 : (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1 = y')
    (hpre : mckayWormaldCellMultiplicity k z.1.1 y y' ≠ 0)
    (hnot : ¬ L.Adj y y') :
    ∃ q : mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' i)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge y y'))
          (closeSwitchingSingleEdge i y')) k,
      q.1 = z.1.1 := by
  have hiy : ¬ L.Adj i y := by
    have h := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1.1
    change ¬ L.Adj i
      (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1 at h
    simpa [hy1] using h
  have hiy' : ¬ L.Adj i y' := by
    have h := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1.2
    change ¬ L.Adj i
      (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1 at h
    simpa [hy3] using h
  have hyy' : y ≠ y' := by
    have hcell := mckayWormaldLoopCloseSwitchingSourceOutsideCell_ne z.1 z.2
    have hcell' :
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1 ≠
          (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1 := by
      simpa [mckayWormaldLoopCloseSwitchingSourcePointMap] using hcell
    simpa [hy1, hy3] using hcell'
  obtain ⟨q, hq⟩ := mckayWormaldLoopCloseSwitchingSourceTwoEdge_targetClass_mem
    hHsupport z hy1 hy3
  have hHyy' : H.multiplicity y y' = 0 := by
    by_contra hzero
    exact hnot (hHsupport hzero)
  have hVtwo_not : ¬
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y').Adj y y' := by
    intro hV
    have hV' : L.Adj y y' ∨
        ((y = i ∧ y' = y) ∨ (y = y ∧ y' = i)) ∨
        ((y = i ∧ y' = y') ∨ (y = y' ∧ y' = i)) := by
      simpa [mckayWormaldCloseSwitchingTwoEdgeSupport] using hV
    rcases hV' with hL | hI | hJ
    · exact hnot hL
    · rcases hI with ⟨hyi, hy'y⟩ | ⟨hyy, hy'i⟩
      · exact hyy' hy'y.symm
      · exact hiy' (by simpa [hy'i] using L.loop i)
    · rcases hJ with ⟨hyi, hy'y⟩ | ⟨hyy, hy'i⟩
      · exact hiy (by simpa [hyi] using L.loop i)
      · exact hyy' hyy
  have hnotMiddle (u v : Fin n)
      (hV : (mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y').Adj u v) :
      ¬ ((u = y ∧ v = y') ∨ (u = y' ∧ v = y)) := by
    intro hM
    rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst u
      subst v
      exact hVtwo_not hV
    · subst u
      subst v
      exact hVtwo_not
        (((mckayWormaldCloseSwitchingTwoEdgeSupport L i y i y').adj_comm y y').mpr hV)
  have hle : mckayWormaldCellMultiplicity k q.1 y y' ≤ 1 :=
    q.2.2 y y' hVtwo_not
  have hpre' : mckayWormaldCellMultiplicity k q.1 y y' ≠ 0 := by
    rw [hq]
    exact hpre
  have hcell : mckayWormaldCellMultiplicity k q.1 y y' = 1 := by
    omega
  refine ⟨⟨q.1, ?_⟩, hq⟩
  constructor
  · intro u v huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = y ∧ v = y') ∨ (u = y' ∧ v = y)) ∨
      ((u = i ∧ v = y') ∨ (u = y' ∧ v = i)) at huv
    rcases huv with hL | hI | hM | hJ
    · have hq' := q.2.1 u v (by
        change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
        exact Or.inl hL)
      have hnotM := hnotMiddle u v (by
        change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
        exact Or.inl hL)
      simpa [mckayWormaldCloseSwitchingPreexistingSupport,
        mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        closeSwitchingSingleEdge, hnotM] using hq'
    · have hq' := q.2.1 u v (by
        change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
        exact Or.inr (Or.inl hI))
      have hnotM := hnotMiddle u v (by
        change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
        exact Or.inr (Or.inl hI))
      simpa [mckayWormaldCloseSwitchingPreexistingSupport,
        mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        closeSwitchingSingleEdge, hnotM] using hq'
    · rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        calc
          mckayWormaldCellMultiplicity k q.1 y y' = 1 := hcell
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd
                  (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
                  (closeSwitchingSingleEdge y y'))
                (closeSwitchingSingleEdge i y')) y y' := by
            have hiy_ne : i ≠ y := by
              intro h
              exact hiy (by simpa [h] using L.loop i)
            have hiy'_ne : i ≠ y' := by
              intro h
              exact hiy' (by simpa [h] using L.loop i)
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              hHyy', hyy', hyy'.symm, hiy_ne.symm, hiy'_ne.symm]
      · subst u
        subst v
        calc
          mckayWormaldCellMultiplicity k q.1 y' y =
              mckayWormaldCellMultiplicity k q.1 y y' :=
            mckayWormaldCellMultiplicity_comm k q.1 y' y
          _ = 1 := hcell
          _ = mckayWormaldRequiredCellMultiplicity
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd
                  (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
                  (closeSwitchingSingleEdge y y'))
                (closeSwitchingSingleEdge i y')) y' y := by
            have hiy_ne : i ≠ y := by
              intro h
              exact hiy (by simpa [h] using L.loop i)
            have hiy'_ne : i ≠ y' := by
              intro h
              exact hiy' (by simpa [h] using L.loop i)
            have hHyy'_symm : H.multiplicity y' y = 0 := by
              rw [H.multiplicity_comm]
              exact hHyy'
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
              hHyy'_symm, hyy', hyy'.symm, hiy_ne.symm, hiy'_ne.symm]
    · have hq' := q.2.1 u v (by
        change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
        exact Or.inr (Or.inr hJ))
      have hnotM := hnotMiddle u v (by
        change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
        exact Or.inr (Or.inr hJ))
      simpa [mckayWormaldCloseSwitchingPreexistingSupport,
        mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
        closeSwitchingSingleEdge, hnotM] using hq'
  · intro u v huv
    apply q.2.2 u v
    intro hVtwo
    apply huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = y ∧ v = y') ∨ (u = y' ∧ v = y)) ∨
      ((u = i ∧ v = y') ∨ (u = y' ∧ v = i))
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = i ∧ v = y') ∨ (u = y' ∧ v = i)) at hVtwo
    rcases hVtwo with hL | hI | hJ
    · exact Or.inl hL
    · exact Or.inr (Or.inl hI)
    · exact Or.inr (Or.inr (Or.inr hJ))

/-- A pairing in the pre-existing-edge conditioned class with `iy` and `yy'` added already lies
in the original class `C(L, H)`. -/
theorem mckayWormaldLoopCloseSwitchingPreexistingConditionedBaseClass_exists
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (y : {y : Fin n // ¬ L.Adj i y})
    (y' : {y' : Fin n //
      y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj i y'})
    (q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge y.1 y'.1)) k) :
    ∃ p : mckayWormaldGraphClass L H k, p.1 = q.1 := by
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i
  let B := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
    (closeSwitchingSingleEdge y.1 y'.1)
  change mckayWormaldGraphClass V B k at q
  have hiy : i ≠ y.1 := by
    intro h
    apply y.2
    simpa [h] using L.loop i
  have hyy' : y.1 ≠ y'.1 := Ne.symm y'.2.1
  have hiy' : i ≠ y'.1 := by
    intro h
    apply y'.2.2.2
    simpa [h] using L.loop i
  have hHiy : H.multiplicity i y.1 = 0 := by
    by_contra hne
    exact y.2 (hHsupport hne)
  have hHyy' : H.multiplicity y.1 y'.1 = 0 := by
    by_contra hne
    exact y'.2.2.1 (hHsupport hne)
  have hHiy' : H.multiplicity i y'.1 = 0 := by
    by_contra hne
    exact y'.2.2.2 (hHsupport hne)
  have hsupportI : V.Adj i y.1 := by
    change L.Adj i y.1 ∨
      ((i = i ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = i)) ∨
      ((i = y.1 ∧ y.1 = y'.1) ∨ (i = y'.1 ∧ y.1 = y.1)) ∨
      ((i = i ∧ y.1 = y'.1) ∨ (i = y'.1 ∧ y.1 = i))
    exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
  have hqI := q.2.1 i y.1 hsupportI
  have hcellI : mckayWormaldCellMultiplicity k q.1 i y.1 = 1 := by
    simpa [B, mckayWormaldRequiredCellMultiplicity,
      mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy, hiy,
      hiy', hiy'.symm] using hqI
  have hsupportM : V.Adj y.1 y'.1 := by
    change L.Adj y.1 y'.1 ∨
      ((y.1 = i ∧ y'.1 = y.1) ∨ (y.1 = y.1 ∧ y'.1 = i)) ∨
      ((y.1 = y.1 ∧ y'.1 = y'.1) ∨ (y.1 = y'.1 ∧ y'.1 = y.1)) ∨
      ((y.1 = i ∧ y'.1 = y'.1) ∨ (y.1 = y'.1 ∧ y'.1 = i))
    exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
  have hqM := q.2.1 y.1 y'.1 hsupportM
  have hcellM : mckayWormaldCellMultiplicity k q.1 y.1 y'.1 = 1 := by
    simpa [B, mckayWormaldRequiredCellMultiplicity,
      mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHyy', hyy',
      hiy, hiy.symm, hiy', hiy'.symm] using hqM
  have hsupportJ : V.Adj i y'.1 := by
    change L.Adj i y'.1 ∨
      ((i = i ∧ y'.1 = y.1) ∨ (i = y.1 ∧ y'.1 = i)) ∨
      ((i = y.1 ∧ y'.1 = y'.1) ∨ (i = y'.1 ∧ y'.1 = y.1)) ∨
      ((i = i ∧ y'.1 = y'.1) ∨ (i = y'.1 ∧ y'.1 = i))
    exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
  have hqJ := q.2.1 i y'.1 hsupportJ
  have hcellJ : mckayWormaldCellMultiplicity k q.1 i y'.1 = 0 := by
    simpa [B, mckayWormaldRequiredCellMultiplicity,
      mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy', hiy',
      hiy, hiy.symm, hyy', hyy'.symm] using hqJ
  have hcellIrev : mckayWormaldCellMultiplicity k q.1 y.1 i = 1 := by
    calc
      mckayWormaldCellMultiplicity k q.1 y.1 i =
          mckayWormaldCellMultiplicity k q.1 i y.1 :=
        mckayWormaldCellMultiplicity_comm k q.1 y.1 i
      _ = 1 := hcellI
  have hcellMrev : mckayWormaldCellMultiplicity k q.1 y'.1 y.1 = 1 := by
    calc
      mckayWormaldCellMultiplicity k q.1 y'.1 y.1 =
          mckayWormaldCellMultiplicity k q.1 y.1 y'.1 :=
        mckayWormaldCellMultiplicity_comm k q.1 y'.1 y.1
      _ = 1 := hcellM
  have hcellJrev : mckayWormaldCellMultiplicity k q.1 y'.1 i = 0 := by
    calc
      mckayWormaldCellMultiplicity k q.1 y'.1 i =
          mckayWormaldCellMultiplicity k q.1 i y'.1 :=
        mckayWormaldCellMultiplicity_comm k q.1 y'.1 i
      _ = 0 := hcellJ
  refine ⟨⟨q.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    have hq := q.2.1 u v (by
      change L.Adj u v ∨
        ((u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)) ∨
        ((u = y.1 ∧ v = y'.1) ∨ (u = y'.1 ∧ v = y.1)) ∨
        ((u = i ∧ v = y'.1) ∨ (u = y'.1 ∧ v = i))
      exact Or.inl huv)
    have hKB : B.multiplicity u v = H.multiplicity u v := by
      by_cases hI : (u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact False.elim (y.2 (by simpa [hu, hv] using huv))
        · exact False.elim (y.2
            ((L.adj_comm i y.1).mpr (by simpa [hu, hv] using huv)))
      · by_cases hM : (u = y.1 ∧ v = y'.1) ∨ (u = y'.1 ∧ v = y.1)
        · rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact False.elim (y'.2.2.1 (by simpa [hu, hv] using huv))
          · exact False.elim (y'.2.2.1
              ((L.adj_comm y.1 y'.1).mpr (by simpa [hu, hv] using huv)))
        · simp [B, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hI, hM]
    calc
      mckayWormaldCellMultiplicity k q.1 u v =
          mckayWormaldRequiredCellMultiplicity B u v := hq
      _ = mckayWormaldRequiredCellMultiplicity H u v := by
        simp [mckayWormaldRequiredCellMultiplicity, hKB]
  · intro u v huv
    by_cases hV : V.Adj u v
    · change L.Adj u v ∨
        ((u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)) ∨
        ((u = y.1 ∧ v = y'.1) ∨ (u = y'.1 ∧ v = y.1)) ∨
        ((u = i ∧ v = y'.1) ∨ (u = y'.1 ∧ v = i)) at hV
      rcases hV with hL | hI | hM | hJ
      · exact False.elim (huv hL)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          exact Nat.le_of_eq hcellI
        · subst u
          subst v
          exact Nat.le_of_eq hcellIrev
      · rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          exact Nat.le_of_eq hcellM
        · subst u
          subst v
          exact Nat.le_of_eq hcellMrev
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          omega
        · subst u
          subst v
          omega
    · exact q.2.2 u v hV

/-- The conditioned base classes of the pre-existing-edge case number at most `g_max - 1` times the
pairs (pairing in `C(L, H)`, residual port at `i`): charge each to a residual port at `i` and a
different port in the cell containing its mate. -/
theorem mckayWormaldLoopCloseSwitchingPreexistingConditionedBaseClasses_card_le_sourceResidual_i_mul_offSupportNeighbors
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj i y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                (closeSwitchingSingleEdge y.1 y'.1)) k) ≤
      (mckayWormaldDegreeMaximum k - 1) *
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj i y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge y.1 y'.1)) k
  let A := Σ y : Y, Σ y' : Y' y, B y y'
  have hchoice (y : Y) (y' : Y' y) (q : B y y') :
      ∃ p : mckayWormaldGraphClass L H k,
        ∃ x : mckayWormaldResidualCellPortFiber p i,
          ∃ w : mckayWormaldPort k,
            p.1 = q.1 ∧
              (p.1.1 x.1.1).1 = y.1 ∧
              w.1 = (p.1.1 x.1.1).1 ∧
              (p.1.1 w).1 = y'.1 ∧
              w ≠ p.1.1 x.1.1 := by
    obtain ⟨p, hp⟩ :=
      mckayWormaldLoopCloseSwitchingPreexistingConditionedBaseClass_exists
        hHsupport y y' (by simpa [B] using q)
    have hiy : i ≠ y.1 := by
      intro h
      apply y.2
      simpa [h] using L.loop i
    have hyy' : y.1 ≠ y'.1 := Ne.symm y'.2.1
    have hiy' : i ≠ y'.1 := by
      intro h
      apply y'.2.2.2
      simpa [h] using L.loop i
    have hHiy : H.multiplicity i y.1 = 0 := by
      by_contra hne
      exact y.2 (hHsupport hne)
    have hHyy' : H.multiplicity y.1 y'.1 = 0 := by
      by_contra hne
      exact y'.2.2.1 (hHsupport hne)
    have hsupportI :
        (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i).Adj i y.1 := by
      change L.Adj i y.1 ∨
        ((i = i ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = i)) ∨
        ((i = y.1 ∧ y.1 = y'.1) ∨ (i = y'.1 ∧ y.1 = y.1)) ∨
        ((i = i ∧ y.1 = y'.1) ∨ (i = y'.1 ∧ y.1 = i))
      exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))
    have hqI := q.2.1 i y.1 (by simpa [B] using hsupportI)
    have hcellI : mckayWormaldCellMultiplicity k q.1 i y.1 = 1 := by
      simpa [B, mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy, hiy,
        hiy', hiy'.symm] using hqI
    have hposI : 0 < mckayWormaldCellMultiplicity k q.1 i y.1 := by
      omega
    obtain ⟨xq⟩ := Fintype.card_pos_iff.mp hposI
    have hxqcell : (q.1.1 xq.1).1 = y.1 := xq.2.2
    have hsupportM :
        (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i).Adj
          y.1 y'.1 := by
      change L.Adj y.1 y'.1 ∨
        ((y.1 = i ∧ y'.1 = y.1) ∨ (y.1 = y.1 ∧ y'.1 = i)) ∨
        ((y.1 = y.1 ∧ y'.1 = y'.1) ∨ (y.1 = y'.1 ∧ y'.1 = y.1)) ∨
        ((y.1 = i ∧ y'.1 = y'.1) ∨ (y.1 = y'.1 ∧ y'.1 = i))
      exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    have hqM := q.2.1 y.1 y'.1 (by simpa [B] using hsupportM)
    have hcellM : mckayWormaldCellMultiplicity k q.1 y.1 y'.1 = 1 := by
      simpa [B, mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHyy', hyy',
        hiy, hiy.symm, hiy', hiy'.symm] using hqM
    have hposM : 0 < mckayWormaldCellMultiplicity k q.1 y.1 y'.1 := by
      omega
    obtain ⟨wq⟩ := Fintype.card_pos_iff.mp hposM
    have hwne : wq.1 ≠ q.1.1 xq.1 := by
      intro h
      have hy'i : y'.1 = i := by
        calc
          y'.1 = (q.1.1 wq.1).1 := wq.2.2.symm
          _ = (q.1.1 (q.1.1 xq.1)).1 :=
            congrArg (fun r : mckayWormaldPort k => (q.1.1 r).1) h
          _ = i := by
            calc
              (q.1.1 (q.1.1 xq.1)).1 = xq.1.1 := by
                simpa using congrArg (fun r : mckayWormaldPort k => r.1)
                  (q.1.property.1 xq.1)
              _ = i := xq.2.1
      exact hiy' hy'i.symm
    let r0 : mckayWormaldCellPortFiber k i := ⟨xq.1, xq.2.1⟩
    have hpairR0raw :
        p.1.1 r0.1 = q.1.1 r0.1 := by
      exact congrArg (fun r : FinitePairingOn (mckayWormaldPort k) =>
        r.1 r0.1) hp
    have hpairR0 :
        (p.1.1 r0.1).1 = (q.1.1 r0.1).1 :=
      congrArg (fun r : mckayWormaldPort k => r.1) hpairR0raw
    have hmateP : (p.1.1 r0.1).1 = y.1 := by
      calc
        (p.1.1 r0.1).1 = (q.1.1 r0.1).1 := hpairR0
        _ = (q.1.1 xq.1).1 := by rfl
        _ = y.1 := hxqcell
    have hres : H.multiplicity i (p.1.1 r0.1).1 = 0 := by
      rw [hmateP]
      exact hHiy
    let x : mckayWormaldResidualCellPortFiber p i := ⟨r0, hres⟩
    have hpairXraw :
        p.1.1 x.1.1 = q.1.1 xq.1 := by
      calc
        p.1.1 x.1.1 = p.1.1 r0.1 := by rfl
        _ = q.1.1 r0.1 := hpairR0raw
        _ = q.1.1 xq.1 := by rfl
    have hpairX :
        (p.1.1 x.1.1).1 = (q.1.1 xq.1).1 :=
      congrArg (fun r : mckayWormaldPort k => r.1) hpairXraw
    have hxcell : (p.1.1 x.1.1).1 = y.1 := hpairX.trans hxqcell
    have hwcell : wq.1.1 = (p.1.1 x.1.1).1 := by
      exact wq.2.1.trans hxcell.symm
    have hwmate : (p.1.1 wq.1).1 = y'.1 := by
      calc
        (p.1.1 wq.1).1 = (q.1.1 wq.1).1 := by
          exact congrArg (fun r : FinitePairingOn (mckayWormaldPort k) =>
            (r.1 wq.1).1) hp
        _ = y'.1 := wq.2.2
    have hwne' : wq.1 ≠ p.1.1 x.1.1 := by
      intro h
      exact hwne (h.trans hpairXraw)
    exact ⟨p, x, wq.1, hp, hxcell, hwcell, hwmate, hwne'⟩
  let pOf (z : A) : mckayWormaldGraphClass L H k :=
    Classical.choose (hchoice z.1 z.2.1 z.2.2)
  let xOf (z : A) : mckayWormaldResidualCellPortFiber (pOf z) i :=
    Classical.choose (Classical.choose_spec (hchoice z.1 z.2.1 z.2.2))
  let wOf (z : A) : mckayWormaldPort k :=
    Classical.choose (Classical.choose_spec
      (Classical.choose_spec (hchoice z.1 z.2.1 z.2.2)))
  have hspec (z : A) :
      (pOf z).1 = z.2.2.1 ∧
        ((pOf z).1.1 (xOf z).1.1).1 = z.1.1 ∧
        (wOf z).1 = ((pOf z).1.1 (xOf z).1.1).1 ∧
        ((pOf z).1.1 (wOf z)).1 = z.2.1.1 ∧
        wOf z ≠ (pOf z).1.1 (xOf z).1.1 := by
    dsimp [pOf, xOf, wOf]
    exact Classical.choose_spec
      (Classical.choose_spec
        (Classical.choose_spec (hchoice z.1 z.2.1 z.2.2)))
  let R : Type :=
    Σ p : mckayWormaldGraphClass L H k,
      Σ x : mckayWormaldResidualCellPortFiber p i,
        {w : mckayWormaldPort k //
          w.1 = (p.1.1 x.1.1).1 ∧ w ≠ p.1.1 x.1.1}
  let f : A → R := fun z =>
    ⟨pOf z, ⟨xOf z,
      ⟨wOf z, (hspec z).2.2.1, (hspec z).2.2.2.2⟩⟩⟩
  have hsource_ext :
      ∀ (z w : A),
        z.1.1 = w.1.1 →
          z.2.1.1 = w.2.1.1 →
            z.2.2.1 = w.2.2.1 → z = w := by
    intro z w hy hy' hq
    rcases z with ⟨z, z'⟩
    rcases w with ⟨w, w'⟩
    have hY : z = w := Subtype.ext hy
    cases hY
    rcases z' with ⟨z', zq⟩
    rcases w' with ⟨w', wq⟩
    have hY' : z' = w' := Subtype.ext hy'
    cases hY'
    rcases zq with ⟨zq, hzq⟩
    rcases wq with ⟨wq, hwq⟩
    cases hq
    rfl
  have hf : Function.Injective f := by
    intro z w hzw
    have hp : pOf z = pOf w := congrArg (fun t : R => t.1) hzw
    have hx : (xOf z).1.1 = (xOf w).1.1 :=
      congrArg (fun t : R => (t.2.1).1.1) hzw
    have hw : wOf z = wOf w :=
      congrArg (fun t : R => (t.2.2).1) hzw
    have hpair : (pOf z).1 = (pOf w).1 := congrArg Subtype.val hp
    have hy : z.1.1 = w.1.1 := by
      have hpairApply :
          (pOf z).1.1 (xOf z).1.1 = (pOf w).1.1 (xOf z).1.1 :=
        congrArg (fun p => p.1 (xOf z).1.1) hpair
      have hxApply :
          (pOf w).1.1 (xOf z).1.1 = (pOf w).1.1 (xOf w).1.1 :=
        congrArg (fun r => (pOf w).1.1 r) hx
      have hmate :
          ((pOf z).1.1 (xOf z).1.1).1 =
            ((pOf w).1.1 (xOf w).1.1).1 := by
        calc
          ((pOf z).1.1 (xOf z).1.1).1 =
              ((pOf w).1.1 (xOf z).1.1).1 := congrArg (fun r => r.1) hpairApply
          _ = ((pOf w).1.1 (xOf w).1.1).1 := congrArg (fun r => r.1) hxApply
      calc
        z.1.1 = ((pOf z).1.1 (xOf z).1.1).1 := (hspec z).2.1.symm
        _ = ((pOf w).1.1 (xOf w).1.1).1 := hmate
        _ = w.1.1 := (hspec w).2.1
    have hwPairApply :
        (pOf z).1.1 (wOf z) = (pOf w).1.1 (wOf z) :=
      congrArg (fun p => p.1 (wOf z)) hpair
    have hwApply :
        (pOf w).1.1 (wOf z) = (pOf w).1.1 (wOf w) :=
      congrArg (fun r => (pOf w).1.1 r) hw
    have hy' : z.2.1.1 = w.2.1.1 := by
      have hmate :
          ((pOf z).1.1 (wOf z)).1 = ((pOf w).1.1 (wOf w)).1 := by
        calc
          ((pOf z).1.1 (wOf z)).1 = ((pOf w).1.1 (wOf z)).1 :=
            congrArg (fun r => r.1) hwPairApply
          _ = ((pOf w).1.1 (wOf w)).1 := congrArg (fun r => r.1) hwApply
      calc
        z.2.1.1 = ((pOf z).1.1 (wOf z)).1 := (hspec z).2.2.2.1.symm
        _ = ((pOf w).1.1 (wOf w)).1 := hmate
        _ = w.2.1.1 := (hspec w).2.2.2.1
    have hq : z.2.2.1 = w.2.2.1 := by
      calc
        z.2.2.1 = (pOf z).1 := (hspec z).1.symm
        _ = (pOf w).1 := congrArg Subtype.val hp
        _ = w.2.2.1 := (hspec w).1
    exact hsource_ext z w hy hy' hq
  have hcard : Fintype.card A ≤ Fintype.card R :=
    Fintype.card_le_of_injective f hf
  have hR : Fintype.card R ≤
      (mckayWormaldDegreeMaximum k - 1) *
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
    dsimp [R]
    rw [Fintype.card_sigma]
    calc
      (∑ p : mckayWormaldGraphClass L H k,
          Fintype.card
            (Σ x : mckayWormaldResidualCellPortFiber p i,
              {w : mckayWormaldPort k //
                w.1 = (p.1.1 x.1.1).1 ∧ w ≠ p.1.1 x.1.1})) =
          ∑ p : mckayWormaldGraphClass L H k,
            ∑ x : mckayWormaldResidualCellPortFiber p i,
              Fintype.card
                {w : mckayWormaldPort k //
                  w.1 = (p.1.1 x.1.1).1 ∧ w ≠ p.1.1 x.1.1} := by
        apply Finset.sum_congr rfl
        intro p hp
        rw [Fintype.card_sigma]
      _ ≤ ∑ p : mckayWormaldGraphClass L H k,
          ∑ x : mckayWormaldResidualCellPortFiber p i,
            (mckayWormaldDegreeMaximum k - 1) := by
        apply Finset.sum_le_sum
        intro p hp
        apply Finset.sum_le_sum
        intro x hx
        rw [mckayWormaldPortCell_card_ne k (p.1.1 x.1.1).1
          (p.1.1 x.1.1) rfl]
        exact Nat.sub_le_sub_right
          (mckayWormaldDegree_le_maximum k (p.1.1 x.1.1).1) 1
      _ = (mckayWormaldDegreeMaximum k - 1) *
          Fintype.card
            (Σ p : mckayWormaldGraphClass L H k,
              mckayWormaldResidualCellPortFiber p i) := by
        rw [Fintype.card_sigma]
        simp [Finset.mul_sum, mul_comm]
  simpa [A, B, Y, Y'] using hcard.trans hR

/-- Adding the three cells of the pre-existing-edge case to the support raises every support
degree by at most two. -/
lemma mckayWormaldLoopCloseSwitchingPreexistingSupport_degree_le
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' v : Fin n)
    (hiy : i ≠ y) (hyy' : y ≠ y') (hiy' : i ≠ y') :
    mckayWormaldSupportDegree
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' i) v ≤
      mckayWormaldSupportDegree L v + 2 := by
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y y' i
  let old : Finset (Fin n) := Finset.univ.filter (fun w => L.Adj v w)
  let first : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = i ∧ w = y) ∨ (v = y ∧ w = i))
  let middle : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = y ∧ w = y') ∨ (v = y' ∧ w = y))
  let last : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = i ∧ w = y') ∨ (v = y' ∧ w = i))
  have hnew :
      Fintype.card {w : Fin n // V.Adj v w} =
        (old ∪ first ∪ middle ∪ last).card := by
    let e :
        {w : Fin n // V.Adj v w} ≃
          (↑(Finset.univ.filter
        (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = y ∧ w = y') ∨ (v = y' ∧ w = y)) ∨
              ((v = i ∧ w = y') ∨ (v = y' ∧ w = i)))) : Type) :=
      { toFun := fun x =>
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            have hx := x.2
            change L.Adj v x.1 ∨
              ((v = i ∧ x.1 = y) ∨ (v = y ∧ x.1 = i)) ∨
              ((v = y ∧ x.1 = y') ∨ (v = y' ∧ x.1 = y)) ∨
              ((v = i ∧ x.1 = y') ∨ (v = y' ∧ x.1 = i)) at hx
            exact hx⟩⟩
        invFun := fun x =>
          ⟨x.1, by
            have hx := (Finset.mem_filter.mp x.2).2
            change L.Adj v x.1 ∨
              ((v = i ∧ x.1 = y) ∨ (v = y ∧ x.1 = i)) ∨
              ((v = y ∧ x.1 = y') ∨ (v = y' ∧ x.1 = y)) ∨
              ((v = i ∧ x.1 = y') ∨ (v = y' ∧ x.1 = i)) at hx
            exact hx⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun w => Subtype.ext rfl }
    have hfilter :
        Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = y ∧ w = y') ∨ (v = y' ∧ w = y)) ∨
              ((v = i ∧ w = y') ∨ (v = y' ∧ w = i))) =
          old ∪ first ∪ middle ∪ last := by
      ext w
      simp [old, first, middle, last, Finset.mem_union]
    rw [Fintype.card_congr e, Fintype.card_coe, hfilter]
  have hfirst : first.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    simp only [first, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases hu with ⟨hvi, huy⟩ | ⟨hvy, hui⟩ <;>
      rcases hw with ⟨hwi, hwy⟩ | ⟨hwy, hwi⟩ <;>
      omega
  have hmiddle : middle.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    simp only [middle, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases hu with ⟨hvy, huy'⟩ | ⟨hvy', huy⟩ <;>
      rcases hw with ⟨hwy, hwy'⟩ | ⟨hwy', hwy⟩ <;>
      omega
  have hlast : last.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    simp only [last, Finset.mem_filter, Finset.mem_univ, true_and] at hu hw
    rcases hu with ⟨hvi, huy'⟩ | ⟨hvy', huy⟩ <;>
      rcases hw with ⟨hwi, hwy'⟩ | ⟨hwy', hwi⟩ <;>
      omega
  have hunion_general :
      (old ∪ first ∪ middle ∪ last).card ≤
        old.card + first.card + middle.card + last.card := by
    calc
      (old ∪ first ∪ middle ∪ last).card ≤
          (old ∪ first ∪ middle).card + last.card :=
        Finset.card_union_le _ _
      _ ≤ ((old ∪ first).card + middle.card) + last.card := by
        gcongr
        exact Finset.card_union_le _ _
      _ ≤ ((old.card + first.card) + middle.card) + last.card := by
        gcongr
        exact Finset.card_union_le _ _
  have hunion : (old ∪ first ∪ middle ∪ last).card ≤ old.card + 2 := by
    by_cases hvi : v = i
    · have hmiddle0 : middle = ∅ := by
        ext w
        simp [middle, hvi, hiy, hiy']
      have h : (old ∪ first ∪ middle ∪ last).card ≤
          old.card + first.card + last.card := by
        simpa [hmiddle0] using hunion_general
      omega
    · by_cases hvy : v = y
      · have hlast0 : last = ∅ := by
          ext w
          simp [last, hvy, hiy.symm, hyy']
        have h : (old ∪ first ∪ middle ∪ last).card ≤
            old.card + first.card + middle.card := by
          simpa [hlast0] using hunion_general
        omega
      · by_cases hvy' : v = y'
        · have hfirst0 : first = ∅ := by
            ext w
            simp [first, hvy', hiy'.symm, hyy'.symm]
          have h : (old ∪ first ∪ middle ∪ last).card ≤
              old.card + middle.card + last.card := by
            simpa [hfirst0] using hunion_general
          omega
        · have hfirst0 : first = ∅ := by
            ext w
            simp [first, hvi, hvy]
          have hmiddle0 : middle = ∅ := by
            ext w
            simp [middle, hvy, hvy']
          have hlast0 : last = ∅ := by
            ext w
            simp [last, hvi, hvy']
          have h : (old ∪ first ∪ middle ∪ last).card ≤ old.card := by
            simp [hfirst0, hmiddle0, hlast0] at hunion_general ⊢
          omega
  have hold : Fintype.card {w : Fin n // L.Adj v w} = old.card := by
    let e :
        {w : Fin n // L.Adj v w} ≃
          (↑(Finset.univ.filter (fun w => L.Adj v w)) : Type) :=
      { toFun := fun x =>
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, x.2⟩⟩
        invFun := fun x =>
          ⟨x.1, by
            have hx := x.2
            change x.1 ∈ Finset.univ.filter (fun w => L.Adj v w) at hx
            exact (Finset.mem_filter.mp hx).2⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun w => Subtype.ext rfl }
    rw [Fintype.card_congr e, Fintype.card_coe]
  unfold mckayWormaldSupportDegree
  rw [hnew, hold]
  omega

lemma mckayWormaldLoopCloseSwitchingPreexistingSupport_degreeMaximum_le
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' : Fin n)
    (hiy : i ≠ y) (hyy' : y ≠ y') (hiy' : i ≠ y') :
    mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' i) ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
  refine Finset.sup_le ?_
  intro v hv
  exact (mckayWormaldLoopCloseSwitchingPreexistingSupport_degree_le
    L i y y' v hiy hyy' hiy').trans
      (Nat.add_le_add_right (mckayWormaldSupportDegree_le_maximum L v) 2)

set_option maxHeartbeats 1000000 in
/-- The conditioned one-edge ratio for the final edge `iy'` in the pre-existing-edge case,
applied to the class in which `iy` and `yy'` are already prescribed. -/
theorem mckayWormaldLoopCloseSwitchingPreexistingRatio_le
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i y y' : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hiyy' : ¬ L.Adj y y') (hiy' : ¬ L.Adj i y')
    (hcardB : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' i)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge y y')) k)) :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' i)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge y y'))
          (closeSwitchingSingleEdge i y')) k) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingPreexistingSupport L i y y' i)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
              (closeSwitchingSingleEdge y y')) k) : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1) *
          (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
        ((2 : ℝ) *
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) := by
  have hiy_ne : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hyy'_ne : y ≠ y' := by
    intro h
    apply hiyy'
    simpa [h] using L.loop y
  have hiy'_ne : i ≠ y' := by
    intro h
    apply hiy'
    simpa [h] using L.loop i
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y y' i
  let B := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
    (closeSwitchingSingleEdge y y')
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge i y')
  have hBsupport : mckayWormaldMultigraphSupportedBy B V := by
    intro u v huv
    change H.multiplicity u v +
      (closeSwitchingSingleEdge i y).multiplicity u v +
      (closeSwitchingSingleEdge y y').multiplicity u v ≠ 0 at huv
    by_cases hH : H.multiplicity u v = 0
    · by_cases hI : (closeSwitchingSingleEdge i y).multiplicity u v = 0
      · have hY : (closeSwitchingSingleEdge y y').multiplicity u v ≠ 0 := by
          intro hY
          apply huv
          simp [hH, hI, hY]
        exact mckayWormaldCloseSwitchingPreexistingSupport_middle_edge_supported
          L i y y' i hY
      · exact mckayWormaldCloseSwitchingPreexistingSupport_first_edge_supported
          L i y y' i hI
    · exact Or.inl (hHsupport hH)
  have hKsupportV : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_threeEdge_profile_supported
        L H i y y' i hHsupport)
  have hsingle_edge_count (a b : Fin n) (hab : a ≠ b) :
      mckayWormaldMultigraphEdgeCount (closeSwitchingSingleEdge a b) = 1 := by
    by_cases hlt : a < b
    · exact mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hlt
    · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
      have hsym : closeSwitchingSingleEdge a b = closeSwitchingSingleEdge b a := by
        have hmult (u v : Fin n) :
            (closeSwitchingSingleEdge a b).multiplicity u v =
              (closeSwitchingSingleEdge b a).multiplicity u v := by
          simp [closeSwitchingSingleEdge, or_comm]
        cases hA : closeSwitchingSingleEdge a b with
        | mk m hm =>
          cases hB : closeSwitchingSingleEdge b a with
          | mk m' hm' =>
            simp only [hA, hB] at hmult ⊢
            have hm_eq : m = m' := by
              funext u v
              exact hmult u v
            subst m'
            rfl
      rw [hsym]
      exact mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hba
  have hsingleI := hsingle_edge_count i y hiy_ne
  have hsingleY := hsingle_edge_count y y' hyy'_ne
  have hBedge : mckayWormaldMultigraphEdgeCount B =
      mckayWormaldMultigraphEdgeCount H + 2 := by
    dsimp [B]
    rw [mckayWormaldMultigraphEdgeCount_add,
      mckayWormaldMultigraphEdgeCount_add, hsingleI, hsingleY]
  have hVmax : mckayWormaldSupportDegreeMaximum V ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
    simpa [V] using
      (mckayWormaldLoopCloseSwitchingPreexistingSupport_degreeMaximum_le
        L i y y' hiy_ne hyy'_ne hiy'_ne)
  have hVlower : 3 ≤ mckayWormaldSupportDegreeMaximum V := by
    simpa [V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_ge_three
        L i y y' i hiy_ne)
  have hprod : mckayWormaldDegreeMaximum k *
        (mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum V - 3) ≤
      mckayWormaldDegreeMaximum k *
        (mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L - 1) := by
    apply Nat.mul_le_mul_left
    omega
  have hbound : mckayWormaldMultigraphEdgeCount B +
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum V - 3) + 1 ≤ M := by
    unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
    rw [hBedge]
    omega
  have hcardB' : 0 < Fintype.card
      (mckayWormaldGraphClass V B k) := by
    simpa [V, B] using hcardB
  have hratio :
      (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
          (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
        (((k i - mckayWormaldMultigraphDegree B i) *
            (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
          (((B.multiplicity i y' + 1 : ℕ) : ℝ) *
            ((2 * (M - mckayWormaldMultigraphEdgeCount B -
              mckayWormaldDegreeMaximum k *
                (mckayWormaldDegreeMaximum k +
                  mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ)) := by
    have hedge_comm (a b : Fin n) :
        closeSwitchingSingleEdge a b = closeSwitchingSingleEdge b a := by
      have hmult (u v : Fin n) :
          (closeSwitchingSingleEdge a b).multiplicity u v =
            (closeSwitchingSingleEdge b a).multiplicity u v := by
        simp [closeSwitchingSingleEdge, or_comm]
      cases hA : closeSwitchingSingleEdge a b with
      | mk m hm =>
        cases hB : closeSwitchingSingleEdge b a with
        | mk m' hm' =>
          simp only [hA, hB] at hmult ⊢
          have hm_eq : m = m' := by
            funext u v
            exact hmult u v
          subst m'
          rfl
    rcases lt_or_gt_of_ne hiy'_ne with hlt | hlt
    · have hratio' :=
        mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
          (L := V) (H := B) (k := k) hlt hBsupport hKsupportV M hport hg
          hVlower hbound hcardB'
      simpa [V, B, K] using hratio'
    · have hKsupport' : mckayWormaldMultigraphSupportedBy
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' i)) V := by
        rw [hedge_comm y' i]
        exact hKsupportV
      have hratio' :=
        mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
          (L := V) (H := B) (k := k) hlt hBsupport hKsupport' M hport hg
          hVlower hbound hcardB'
      have hBcomm : B.multiplicity y' i = B.multiplicity i y' :=
        B.multiplicity_comm y' i
      rw [hBcomm] at hratio'
      simpa [V, B, K, hedge_comm, mul_comm, mul_left_comm, mul_assoc] using hratio'
  obtain ⟨qB⟩ := Fintype.card_pos_iff.mp hcardB'
  have hdegreeBi := mckayWormaldGraphClass_degree_le hBsupport qB i
  have hdegreeBy' := mckayWormaldGraphClass_degree_le hBsupport qB y'
  have hsingleI_at_i :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge i y) i = 1 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hiy_ne, hiy_ne.symm]
  have hsingleY_at_i :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge y y') i = 0 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hiy_ne, hiy'_ne]
  have hdegBi_lower : mckayWormaldMultigraphDegree H i + 1 ≤
      mckayWormaldMultigraphDegree B i := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add,
      mckayWormaldMultigraphDegree_add, hsingleI_at_i, hsingleY_at_i]
  have hsingleY_at_y' :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge y y') y' = 1 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hyy'_ne, hyy'_ne.symm]
  have hdegBy'_lower : 1 ≤ mckayWormaldMultigraphDegree B y' := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add, mckayWormaldMultigraphDegree_add,
      hsingleY_at_y']
    omega
  have hresI : k i - mckayWormaldMultigraphDegree B i ≤
      k i - mckayWormaldMultigraphDegree H i - 1 := by
    omega
  have hresY' : k y' - mckayWormaldMultigraphDegree B y' ≤
      mckayWormaldDegreeMaximum k - 1 := by
    have hky' := mckayWormaldDegree_le_maximum k y'
    omega
  have hnum :
      (k i - mckayWormaldMultigraphDegree B i) *
          (k y' - mckayWormaldMultigraphDegree B y') ≤
        (k i - mckayWormaldMultigraphDegree H i - 1) *
          (mckayWormaldDegreeMaximum k - 1) := by
    calc
      _ ≤ (k i - mckayWormaldMultigraphDegree H i - 1) *
          (k y' - mckayWormaldMultigraphDegree B y') :=
        Nat.mul_le_mul_right _ hresI
      _ ≤ _ := Nat.mul_le_mul_left _ hresY'
  have hDpos : 0 < M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have harg : mckayWormaldMultigraphEdgeCount B +
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum V - 3) ≤
      mckayWormaldMultigraphEdgeCount H +
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    rw [hBedge]
    omega
  have hrem : M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k ≤
      M - mckayWormaldMultigraphEdgeCount B -
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum V - 3) := by
    rw [Nat.sub_sub, Nat.sub_sub]
    apply Nat.sub_le_sub_left
    exact harg
  have hRpos : 0 < M - mckayWormaldMultigraphEdgeCount B -
      mckayWormaldDegreeMaximum k *
        (mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum V - 3) := by
    omega
  have hdenR : 0 <
      ((B.multiplicity i y' + 1 : ℕ) : ℝ) *
        ((2 * (M - mckayWormaldMultigraphEdgeCount B -
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ) := by
    positivity
  have hnumR :
      (((k i - mckayWormaldMultigraphDegree B i) *
        (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) ≤
        (((k i - mckayWormaldMultigraphDegree H i - 1) *
          (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have hnum_nonneg : 0 ≤
      (((k i - mckayWormaldMultigraphDegree H i - 1) *
        (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le _)
  have hfactorR : (1 : ℝ) ≤ ((B.multiplicity i y' + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ B.multiplicity i y' + 1 by omega)
  have hden_ge :
      ((2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k) : ℕ) : ℝ) ≤
        ((B.multiplicity i y' + 1 : ℕ) : ℝ) *
          ((2 * (M - mckayWormaldMultigraphEdgeCount B -
            mckayWormaldDegreeMaximum k *
              (mckayWormaldDegreeMaximum k +
                mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ) := by
    have hremR :
        ((2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k) : ℕ) : ℝ) ≤
          ((2 * (M - mckayWormaldMultigraphEdgeCount B -
            mckayWormaldDegreeMaximum k *
              (mckayWormaldDegreeMaximum k +
                mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ) := by
      exact_mod_cast Nat.mul_le_mul_left 2 hrem
    calc
      _ ≤ (1 : ℝ) *
          ((2 * (M - mckayWormaldMultigraphEdgeCount B -
            mckayWormaldDegreeMaximum k *
              (mckayWormaldDegreeMaximum k +
                mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ) := by
        simpa using hremR
      _ ≤ _ := mul_le_mul_of_nonneg_right hfactorR (by positivity)
  have hDposR : 0 <
      ((2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k) : ℕ) : ℝ) := by
    exact_mod_cast Nat.mul_pos (by omega) hDpos
  have hratio' :
      (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
          (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
        (((k i - mckayWormaldMultigraphDegree H i - 1) *
          (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
          ((2 * (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k) : ℕ) : ℝ) := by
    calc
      _ ≤ (((k i - mckayWormaldMultigraphDegree B i) *
          (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
            (((B.multiplicity i y' + 1 : ℕ) : ℝ) *
              ((2 * (M - mckayWormaldMultigraphEdgeCount B -
                mckayWormaldDegreeMaximum k *
                  (mckayWormaldDegreeMaximum k +
                    mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ)) := hratio
      _ ≤ (((k i - mckayWormaldMultigraphDegree H i - 1) *
          (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
            (((B.multiplicity i y' + 1 : ℕ) : ℝ) *
              ((2 * (M - mckayWormaldMultigraphEdgeCount B -
                mckayWormaldDegreeMaximum k *
                  (mckayWormaldDegreeMaximum k +
                    mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ)) := by
        apply (div_le_div_iff₀ hdenR hdenR).2
        exact mul_le_mul_of_nonneg_right hnumR (le_of_lt hdenR)
      _ ≤ _ := div_le_div_of_nonneg_left hnum_nonneg hDposR hden_ge
  simpa [V, B, K, Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc]
    using hratio'

/-- Reindexes the loop source choices with an off-support pre-existing-edge collision by their two
distinct outside mate cells, each fibre injecting into the three-edge conditioned class. -/
theorem mckayWormaldLoopCloseSwitchingSourcePreexistingCollision_card_le_restrictedConditionedClasses
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} ≤
      Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj i y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd
                  (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                  (closeSwitchingSingleEdge y.1 y'.1))
                (closeSwitchingSingleEdge i y'.1)) k) := by
  let S := {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1}
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj i y'}
  let yOf : S → Y := fun z =>
    ⟨(mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1).1,
      mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1.1⟩
  let y'Of : (z : S) → Y' (yOf z) := fun z =>
    ⟨(mckayWormaldLoopCloseSwitchingSourcePointMap z.1 3).1, by
      have hcell := mckayWormaldLoopCloseSwitchingSourceOutsideCell_ne z.1.1 z.1.2
      constructor
      · simpa [yOf, mckayWormaldLoopCloseSwitchingSourcePointMap] using hcell.symm
      · constructor
        · simpa [yOf, mckayWormaldLoopCloseSwitchingSourcePreexistingCollision,
            mckayWormaldLoopCloseSwitchingSourcePointMap] using z.2.2
        · exact mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1.2⟩
  have hmem (z : S) :
      ∃ q : mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingPreexistingSupport L i (yOf z).1
            (y'Of z).1 i)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i (yOf z).1))
              (closeSwitchingSingleEdge (yOf z).1 (y'Of z).1))
            (closeSwitchingSingleEdge i (y'Of z).1)) k,
        q.1 = z.1.1.1 := by
    apply mckayWormaldLoopCloseSwitchingSourcePreexistingCollision_targetClass_mem
      hHsupport z.1
    · rfl
    · rfl
    · simpa [mckayWormaldLoopCloseSwitchingSourcePreexistingCollision, yOf, y'Of,
        mckayWormaldLoopCloseSwitchingSourcePointMap] using z.2.1
    · exact (y'Of z).2.2.1
  let f : S →
      (Σ y : Y,
        Σ y' : Y' y,
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                (closeSwitchingSingleEdge y.1 y'.1))
              (closeSwitchingSingleEdge i y'.1)) k) :=
    fun z => ⟨yOf z, y'Of z, Classical.choose (hmem z)⟩
  have hfval (z : S) :
      (f z).2.2.1 = z.1.1.1 := by
    dsimp [f]
    exact Classical.choose_spec (hmem z)
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨pz, xz⟩, hz⟩ ⟨⟨pw, xw⟩, hw⟩ hzw
  have hfst :
      (f ⟨⟨pz, xz⟩, hz⟩).1.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).1.1 :=
    congrArg (fun t => (t.1 : Fin n)) hzw
  have hthird :
      (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).2.1.1 :=
    congrArg (fun t => (t.2.1 : Fin n)) hzw
  have hp : pz.1 = pw.1 := by
    calc
      pz.1 = (f ⟨⟨pz, xz⟩, hz⟩).2.2.1 :=
        (hfval ⟨⟨pz, xz⟩, hz⟩).symm
      _ = (f ⟨⟨pw, xw⟩, hw⟩).2.2.1 :=
        congrArg (fun t => t.2.2.1) hzw
      _ = pw.1 := hfval ⟨⟨pw, xw⟩, hw⟩
  have hpgraph : pz = pw := Subtype.ext hp
  cases hpgraph
  have hnotI : ¬ L.Adj i
      (mckayWormaldLoopCloseSwitchingSourcePointMap ⟨pz, xz⟩ 1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1.1
  have hnotJ : ¬ L.Adj i
      (mckayWormaldLoopCloseSwitchingSourcePointMap ⟨pz, xz⟩ 3).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1.2
  have hcellI :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf] using hnotI
  have hcellJ :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf, y'Of] using hnotJ
  let hxI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xz.1.1.1.1, ⟨xz.1.1.1.2, rfl⟩⟩
  let hyI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xw.1.1.1.1, ⟨xw.1.1.1.2, by
      simpa [f, yOf, mckayWormaldLoopCloseSwitchingSourcePointMap] using hfst.symm⟩⟩
  let hxJ :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xz.1.2.1.1, ⟨xz.1.2.1.2, rfl⟩⟩
  let hyJ :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xw.1.2.1.1, ⟨xw.1.2.1.2, by
      simpa [f, y'Of, mckayWormaldLoopCloseSwitchingSourcePointMap] using hthird.symm⟩⟩
  have hxyI : hxI = hyI :=
    (Fintype.card_le_one_iff.mp hcellI) hxI hyI
  have hxyJ : hxJ = hyJ :=
    (Fintype.card_le_one_iff.mp hcellJ) hxJ hyJ
  have hportI : (xz.1.1.1).1 = (xw.1.1.1).1 := by
    calc
      (xz.1.1.1).1 = hxI.1 := rfl
      _ = hyI.1 := congrArg (fun x => x.1) hxyI
      _ = (xw.1.1.1).1 := rfl
  have hportJ : (xz.1.2.1).1 = (xw.1.2.1).1 := by
    calc
      (xz.1.2.1).1 = hxJ.1 := rfl
      _ = hyJ.1 := congrArg (fun x => x.1) hxyJ
      _ = (xw.1.2.1).1 := rfl
  apply Subtype.ext
  apply congrArg (fun r : mckayWormaldLoopCloseSwitchingSourcePair pz i =>
    (⟨pz, r⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i))
  apply Subtype.ext
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact hportI
  · apply Subtype.ext
    apply Subtype.ext
    exact hportJ

/-- The ordered loop source choices with an off-support pre-existing-edge collision number at most
`(g_max - 1)² (k i - h i - 1) / (2 (M - e(H) - Δ')) · |C(L, H)| · (k i - h i)`. -/
theorem mckayWormaldLoopCloseSwitchingSourcePreexistingCollision_card_le_preexistingRow
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
        mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
          ¬ L.Adj
            (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
            (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) ^ 2 *
          ((k i - mckayWormaldMultigraphDegree H i - 1 : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj i y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge y.1 y'.1)) k
  let K : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
          (closeSwitchingSingleEdge y.1 y'.1))
        (closeSwitchingSingleEdge i y'.1)) k
  have hcollNat :
      Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} ≤
        Fintype.card (Σ y : Y, Σ y' : Y' y, K y y') := by
    simpa only [Y, Y', K] using
      (mckayWormaldLoopCloseSwitchingSourcePreexistingCollision_card_le_restrictedConditionedClasses
        hHsupport)
  have hcollNat' :
      Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} ≤
        ∑ y : Y, ∑ y' : Y' y, Fintype.card (K y y') := by
    simpa only [Fintype.card_sigma] using hcollNat
  let coeff : ℝ :=
    ((((mckayWormaldDegreeMaximum k - 1) *
        (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)))
  have hDpos : 0 < M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp [coeff]
    apply div_nonneg
    · exact_mod_cast (Nat.zero_le _)
    · have hDposR : (0 : ℝ) < 2 *
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        have hDposR' : (0 : ℝ) <
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
          exact_mod_cast hDpos
        positivity
      exact le_of_lt hDposR
  have hfixed (y : Y) (y' : Y' y) :
      (Fintype.card (K y y') : ℝ) ≤ coeff * (Fintype.card (B y y') : ℝ) := by
    have hiy_ne : i ≠ y.1 := by
      intro h
      apply y.2
      simpa [h] using L.loop i
    have hyy'_ne : y.1 ≠ y'.1 := Ne.symm y'.2.1
    have hiy'_ne : i ≠ y'.1 := by
      intro h
      apply y'.2.2.2
      simpa [h] using L.loop i
    let V := mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 i
    let B' := mckayWormaldMultigraphAdd
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
      (closeSwitchingSingleEdge y.1 y'.1)
    let K' := mckayWormaldMultigraphAdd B' (closeSwitchingSingleEdge i y'.1)
    have hBsupport : mckayWormaldMultigraphSupportedBy B' V := by
      intro u v huv
      change H.multiplicity u v +
        (closeSwitchingSingleEdge i y.1).multiplicity u v +
        (closeSwitchingSingleEdge y.1 y'.1).multiplicity u v ≠ 0 at huv
      by_cases hH : H.multiplicity u v = 0
      · by_cases hI : (closeSwitchingSingleEdge i y.1).multiplicity u v = 0
        · have hY : (closeSwitchingSingleEdge y.1 y'.1).multiplicity u v ≠ 0 := by
            intro hY
            apply huv
            simp [hH, hI, hY]
          exact mckayWormaldCloseSwitchingPreexistingSupport_middle_edge_supported
            L i y.1 y'.1 i hY
        · exact mckayWormaldCloseSwitchingPreexistingSupport_first_edge_supported
            L i y.1 y'.1 i hI
      · exact Or.inl (hHsupport hH)
    have hKsupportV : mckayWormaldMultigraphSupportedBy K' V := by
      simpa [K', B', V] using
        (mckayWormaldCloseSwitchingPreexistingSupport_threeEdge_profile_supported
          L H i y.1 y'.1 i hHsupport)
    have hsingle_edge_count (a b : Fin n) (hab : a ≠ b) :
        mckayWormaldMultigraphEdgeCount (closeSwitchingSingleEdge a b) = 1 := by
      by_cases hlt : a < b
      · exact mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hlt
      · have hba : b < a := lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hab)
        have hsym : closeSwitchingSingleEdge a b = closeSwitchingSingleEdge b a := by
          have hmult (u v : Fin n) :
              (closeSwitchingSingleEdge a b).multiplicity u v =
                (closeSwitchingSingleEdge b a).multiplicity u v := by
            simp [closeSwitchingSingleEdge, or_comm]
          cases hA : closeSwitchingSingleEdge a b with
          | mk m hm =>
            cases hB : closeSwitchingSingleEdge b a with
            | mk m' hm' =>
              simp only [hA, hB] at hmult ⊢
              have hm_eq : m = m' := by
                funext u v
                exact hmult u v
              subst m'
              rfl
        rw [hsym]
        exact mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hba
    have hsingleI := hsingle_edge_count i y.1 hiy_ne
    have hsingleY := hsingle_edge_count y.1 y'.1 hyy'_ne
    have hBedge : mckayWormaldMultigraphEdgeCount B' =
        mckayWormaldMultigraphEdgeCount H + 2 := by
      dsimp [B']
      rw [mckayWormaldMultigraphEdgeCount_add,
        mckayWormaldMultigraphEdgeCount_add, hsingleI, hsingleY]
    have hVmax : mckayWormaldSupportDegreeMaximum V ≤
        mckayWormaldSupportDegreeMaximum L + 2 := by
      simpa [V] using
        (mckayWormaldLoopCloseSwitchingPreexistingSupport_degreeMaximum_le
          L i y.1 y'.1 hiy_ne hyy'_ne hiy'_ne)
    have hVlower : 3 ≤ mckayWormaldSupportDegreeMaximum V := by
      simpa [V] using
        (mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_ge_three
          L i y.1 y'.1 i hiy_ne)
    have hprod : mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum V - 3) ≤
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 1) := by
      apply Nat.mul_le_mul_left
      omega
    have hbound : mckayWormaldMultigraphEdgeCount B' +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum V - 3) + 1 ≤ M := by
      unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
      rw [hBedge]
      omega
    have hbound' : mckayWormaldMultigraphEdgeCount B' +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum V - 3) ≤ M := by
      omega
    have hedge_comm (a b : Fin n) :
        closeSwitchingSingleEdge a b = closeSwitchingSingleEdge b a := by
      have hmult (u v : Fin n) :
          (closeSwitchingSingleEdge a b).multiplicity u v =
            (closeSwitchingSingleEdge b a).multiplicity u v := by
        simp [closeSwitchingSingleEdge, or_comm]
      cases hA : closeSwitchingSingleEdge a b with
      | mk m hm =>
        cases hB : closeSwitchingSingleEdge b a with
        | mk m' hm' =>
          simp only [hA, hB] at hmult ⊢
          have hm_eq : m = m' := by
            funext u v
            exact hmult u v
          subst m'
          rfl
    have hsafe_pos : 0 <
        mckayWormaldCloseSwitchingSafeChoiceCount V B' k i y'.1 := by
      rcases lt_or_gt_of_ne hiy'_ne with hlt | hlt
      · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
          V B' k i y'.1 M hlt hport hg hVlower hbound'
        rw [hsafe]
        unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
        omega
      · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
          V B' k y'.1 i M hlt hport hg hVlower hbound'
        have hsafe' :
            mckayWormaldCloseSwitchingSafeChoiceCount V B' k i y'.1 =
              mckayWormaldCloseSwitchingSafeChoiceCount V B' k y'.1 i := by
          unfold mckayWormaldCloseSwitchingSafeChoiceCount
          rw [hedge_comm y'.1 i]
        rw [hsafe'] at *
        unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
        omega
    by_cases hK : 0 < Fintype.card (mckayWormaldGraphClass V K' k)
    · have hK' : 0 < Fintype.card
          (mckayWormaldGraphClass V
            (mckayWormaldMultigraphAdd B' (closeSwitchingSingleEdge i y'.1)) k) := by
        simpa [K'] using hK
      have hB : 0 < Fintype.card (mckayWormaldGraphClass V B' k) := by
        rcases lt_or_gt_of_ne hiy'_ne with hlt | hlt
        · exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
            (L := V) (H := B') (k := k) hlt hBsupport hKsupportV hsafe_pos hK'
        · have hsafe_pos' : 0 <
              mckayWormaldCloseSwitchingSafeChoiceCount V B' k y'.1 i := by
            unfold mckayWormaldCloseSwitchingSafeChoiceCount
            rw [hedge_comm y'.1 i]
            exact hsafe_pos
          have hKsupport' : mckayWormaldMultigraphSupportedBy
              (mckayWormaldMultigraphAdd B' (closeSwitchingSingleEdge y'.1 i)) V := by
            rw [hedge_comm y'.1 i]
            exact hKsupportV
          have hK'' : 0 < Fintype.card
              (mckayWormaldGraphClass V
                (mckayWormaldMultigraphAdd B' (closeSwitchingSingleEdge y'.1 i)) k) := by
            rw [hedge_comm y'.1 i]
            exact hK'
          exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
            (L := V) (H := B') (k := k) hlt hBsupport hKsupport' hsafe_pos' hK''
      have hratio :=
        mckayWormaldLoopCloseSwitchingPreexistingRatio_le
          (L := L) (H := H) (k := k) (i := i) (y := y.1) (y' := y'.1)
          hHsupport M hport hg hglobal y.2 y'.2.2.1 y'.2.2.2
          (by simpa [V, B'] using hB)
      have hcardBR : (0 : ℝ) <
          (Fintype.card (mckayWormaldGraphClass V B' k) : ℝ) := by
        exact_mod_cast hB
      have hfinal := (div_le_iff₀ hcardBR).mp hratio
      simpa [coeff, V, B, K, B', K', mul_assoc, mul_comm, mul_left_comm] using hfinal
    · have hKzero : Fintype.card (mckayWormaldGraphClass V K' k) = 0 := by
        omega
      rw [hKzero]
      have hcardB_nonneg : 0 ≤
          (Fintype.card (mckayWormaldGraphClass V B' k) : ℝ) := by
        exact_mod_cast (Nat.zero_le _)
      simpa [B, B', V] using mul_nonneg hcoeff_nonneg hcardB_nonneg
  have hsumK :
      (∑ y : Y, ∑ y' : Y' y, (Fintype.card (K y y') : ℝ)) ≤
        coeff * (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) := by
    calc
      (∑ y : Y, ∑ y' : Y' y, (Fintype.card (K y y') : ℝ)) ≤
          ∑ y : Y, ∑ y' : Y' y, coeff * (Fintype.card (B y y') : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        apply Finset.sum_le_sum
        intro y' hy'
        exact hfixed y y'
      _ = coeff * (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl
        intro y hy
        rw [Finset.mul_sum]
  have hbaseNat :
      Fintype.card (Σ y : Y, Σ y' : Y' y, B y y') ≤
        (mckayWormaldDegreeMaximum k - 1) *
          Fintype.card
            (Σ p : mckayWormaldGraphClass L H k,
              mckayWormaldResidualCellPortFiber p i) := by
    simpa only [Y, Y', B] using
      (mckayWormaldLoopCloseSwitchingPreexistingConditionedBaseClasses_card_le_sourceResidual_i_mul_offSupportNeighbors
        hHsupport)
  have hbaseNat' :
      (∑ y : Y, ∑ y' : Y' y, Fintype.card (B y y')) ≤
        (mckayWormaldDegreeMaximum k - 1) *
          (Fintype.card (mckayWormaldGraphClass L H k) *
            (k i - mckayWormaldMultigraphDegree H i)) := by
    calc
      (∑ y : Y, ∑ y' : Y' y, Fintype.card (B y y')) =
          Fintype.card (Σ y : Y, Σ y' : Y' y, B y y') := by
        simp only [Fintype.card_sigma]
      _ ≤ (mckayWormaldDegreeMaximum k - 1) *
            Fintype.card
              (Σ p : mckayWormaldGraphClass L H k,
                mckayWormaldResidualCellPortFiber p i) := hbaseNat
      _ = (mckayWormaldDegreeMaximum k - 1) *
          (∑ p : mckayWormaldGraphClass L H k,
            Fintype.card (mckayWormaldResidualCellPortFiber p i)) := by
        rw [Fintype.card_sigma]
      _ = (mckayWormaldDegreeMaximum k - 1) *
          (∑ p : mckayWormaldGraphClass L H k,
            (k i - mckayWormaldMultigraphDegree H i)) := by
        apply congrArg (fun t => (mckayWormaldDegreeMaximum k - 1) * t)
        apply Finset.sum_congr rfl
        intro p hp
        exact mckayWormaldResidualCellPortFiber_card p hHsupport i
      _ = (mckayWormaldDegreeMaximum k - 1) *
          (Fintype.card (mckayWormaldGraphClass L H k) *
            (k i - mckayWormaldMultigraphDegree H i)) := by
        simp
  have hbaseR :
      (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) ≤
        ((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ)) := by
    exact_mod_cast hbaseNat'
  have hmain :
      (Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} : ℝ) ≤
        coeff * (((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ))) := by
    calc
      _ ≤ (∑ y : Y, ∑ y' : Y' y, (Fintype.card (K y y') : ℝ)) := by
        exact_mod_cast hcollNat'
      _ ≤ coeff * (∑ y : Y, ∑ y' : Y' y, (Fintype.card (B y y') : ℝ)) := hsumK
      _ ≤ coeff * (((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ))) :=
        mul_le_mul_of_nonneg_left hbaseR hcoeff_nonneg
  dsimp [coeff] at hmain
  simp only [Nat.cast_mul] at hmain
  convert hmain using 1; ring

theorem mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupport_card_eq_two_mul_unordered
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n} :
    Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} =
      2 * Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} := by
  let eOrdered :
      {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} ≃
        (Σ p : mckayWormaldGraphClass L H k,
          {xy : mckayWormaldLoopCloseSwitchingSourcePair p i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1}) :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  let eUnordered :
      {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} ≃
        (Σ p : mckayWormaldGraphClass L H k,
          {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1}) :=
    { toFun := fun z => ⟨z.1.1, ⟨z.1.2, z.2⟩⟩
      invFun := fun z => ⟨⟨z.1, z.2.1⟩, z.2.2⟩
      left_inv := by
        intro z
        rfl
      right_inv := by
        intro z
        rfl }
  have hOrdered := Fintype.card_congr eOrdered
  have hUnordered := Fintype.card_congr eUnordered
  rw [Fintype.card_sigma] at hOrdered hUnordered
  calc
    Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} =
        ∑ p : mckayWormaldGraphClass L H k,
          Fintype.card
            {xy : mckayWormaldLoopCloseSwitchingSourcePair p i //
              mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                  (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
                ¬ L.Adj
                  (mckayWormaldLoopCloseSwitchingSourcePointMap
                    (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
                  (mckayWormaldLoopCloseSwitchingSourcePointMap
                    (⟨p, xy⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1} :=
      hOrdered
    _ = ∑ p : mckayWormaldGraphClass L H k,
          2 * Fintype.card
            {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
              mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                  (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
                ¬ L.Adj
                  (mckayWormaldLoopCloseSwitchingSourcePointMap
                    (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
                  (mckayWormaldLoopCloseSwitchingSourcePointMap
                    (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1} := by
      apply Finset.sum_congr rfl
      intro p hp
      exact mckayWormaldLoopCloseSwitchingSourcePairPreexistingCollisionOffSupport_card_eq_two_mul_unordered
        p i
    _ = 2 * (∑ p : mckayWormaldGraphClass L H k,
          Fintype.card
            {xy : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i //
              mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                  (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) ∧
                ¬ L.Adj
                  (mckayWormaldLoopCloseSwitchingSourcePointMap
                    (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 1).1
                  (mckayWormaldLoopCloseSwitchingSourcePointMap
                    (⟨p, xy.1⟩ : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) 3).1}) := by
      rw [Finset.mul_sum]
    _ = 2 * Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} := by
      rw [hUnordered]

/-- Lemma 3.5 of McKay's paper, pre-existing-edge case for a loop: the unordered source choices
with an off-support pre-existing-edge collision number at most
`(g_max - 1)² / (2 (M - e(H) - Δ')) · |C(L, H)| · choose (k i - h i) 2`. -/
theorem mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupportUnordered_card_le_preexistingRow
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
        mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
          ¬ L.Adj
            (mckayWormaldLoopCloseSwitchingSourcePointMap
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
            (mckayWormaldLoopCloseSwitchingSourcePointMap
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) := by
  have hordered :=
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollision_card_le_preexistingRow
      (L := L) (H := H) (k := k) (i := i)
      hHsupport M hport hg hglobal
  have hnorm :=
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupport_card_eq_two_mul_unordered
      (L := L) (H := H) (k := k) (i := i)
  have hnormR :
      (Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} : ℝ) =
        2 * (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} : ℝ) := by
    exact_mod_cast hnorm
  let orderedRhs : ℝ :=
    (((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) ^ 2 *
        ((k i - mckayWormaldMultigraphDegree H i - 1 : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
      (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
      ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ)
  have htwice :
      2 * (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} : ℝ) ≤
        orderedRhs := by
    calc
      _ = (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision z ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap z 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap z 3).1} : ℝ) :=
        hnormR.symm
      _ ≤ orderedRhs := by
        dsimp [orderedRhs]
        exact hordered
  have hhalf :
      (Fintype.card
          {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
            mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
                (mckayWormaldLoopCloseSwitchingSourcePointMap
                  (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} : ℝ) ≤
        orderedRhs / 2 := by
    linarith
  calc
    (Fintype.card
        {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
          mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
              (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
              (mckayWormaldLoopCloseSwitchingSourcePointMap
                (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1} : ℝ) ≤
        orderedRhs / 2 := hhalf
    _ = (((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) ^ 2 /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) := by
      dsimp [orderedRhs]
      by_cases hr : 0 < k i - mckayWormaldMultigraphDegree H i
      · have hsub :
            ((k i - mckayWormaldMultigraphDegree H i - 1 : ℕ) : ℝ) =
              (k i - mckayWormaldMultigraphDegree H i : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)]
          norm_num
        have hdiff :
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) =
              (k i : ℝ) - (mckayWormaldMultigraphDegree H i : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [Nat.cast_choose_two]
        rw [hsub, hdiff]
        ring
      · have hr0 : k i - mckayWormaldMultigraphDegree H i = 0 :=
          Nat.eq_zero_of_not_pos hr
        simp [hr0]

/-- A switching that pairs two ports `P 0`, `P 2` of the cell `u` whose old mates lie outside `u`
raises the multiplicity of the loop cell `uu` by two. -/
theorem mckayWormaldLoopCloseSwitchingCellMultiplicity_loop_add_two
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ t, q.1 (P t) = P (closeSwitchingOldIndex t))
    (u : Fin n)
    (hP0 : (P 0).1 = u)
    (hP2 : (P 2).1 = u)
    (hP1 : (P 1).1 ≠ u)
    (hP3 : (P 3).1 ≠ u) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u u =
      mckayWormaldCellMultiplicity k q u u + 2 := by
  let r := closeSwitchingOnMap q P hP hold
  obtain ⟨hP', hold', hq⟩ := closeSwitchingOnMap_swap_inverse q P hP hold
  have hP'0 : (closeSwitchingSwapEndpoints P 0).1 = u := by
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using hP0
  have hP'1 : (closeSwitchingSwapEndpoints P 1).1 = u := by
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using hP2
  have hP'2 : (closeSwitchingSwapEndpoints P 2).1 ≠ u := by
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using hP1
  have hP'3 : (closeSwitchingSwapEndpoints P 3).1 ≠ u := by
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using hP3
  have hsub := mckayWormaldCellMultiplicity_loop_sub_two_of_old_pair
    r (closeSwitchingSwapEndpoints P) hP' hold' u hP'0 hP'1 hP'2 hP'3
  rw [← hq] at hsub
  change mckayWormaldCellMultiplicity k r u u =
    mckayWormaldCellMultiplicity k q u u + 2
  omega

/-- The off-support pre-existing-edge collision of an unordered loop source choice, evaluated at its
representative. -/
def mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupportUnordered {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) : Prop :=
  mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
    ¬ L.Adj
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1

/-- An unordered loop source choice is unsafe if it has a support collision or an off-support
pre-existing-edge collision. These are the two cases of McKay's proof of Lemma 3.5; no
common-cell case arises for loops, because every loop source point map is injective and its two
outside mate cells are distinct. -/
def mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i) : Prop :=
  mckayWormaldLoopCloseSwitchingSourceSupportCollision
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∨
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupportUnordered z

/-- The switching of a safe unordered source choice, as a pairing in the class `C(L, H + ii)`. -/
def mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_source_not_unsafe
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i)
    (hz : ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z) :
    mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k := by
  let sz := mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z
  let p := sz.1.1
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap sz
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)
  let r := closeSwitchingOnMap p P
    (mckayWormaldLoopCloseSwitchingSourcePointMap_injective sz.1 sz.2)
    (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw sz)
  have hP : Function.Injective P := by
    change Function.Injective
      (mckayWormaldLoopCloseSwitchingSourcePointMap ⟨sz.1, sz.2⟩)
    exact mckayWormaldLoopCloseSwitchingSourcePointMap_injective sz.1 sz.2
  have hold : ∀ t, p.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [p, P] using
      mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw sz
  have hP0 : (P 0).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      sz.2.1.1.1.2
  have hP2 : (P 2).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      sz.2.1.2.1.2
  have hnot01 : ¬ L.Adj (P 0).1 (P 1).1 := by
    have h := mckayWormaldResidualCellPortFiber_not_adj sz.1 i sz.2.1.1
    change ¬ L.Adj i (P 1).1 at h
    rw [← hP0] at h
    exact h
  have hnot23 : ¬ L.Adj (P 2).1 (P 3).1 := by
    have h := mckayWormaldResidualCellPortFiber_not_adj sz.1 i sz.2.1.2
    change ¬ L.Adj i (P 3).1 at h
    rw [← hP2] at h
    exact h
  have hP1 : (P 1).1 ≠ i := by
    intro h
    apply hnot01
    rw [hP0, h]
    exact L.loop i
  have hP3 : (P 3).1 ≠ i := by
    intro h
    apply hnot23
    rw [hP2, h]
    exact L.loop i
  have hP13 : (P 1).1 ≠ (P 3).1 := by
    have h := mckayWormaldLoopCloseSwitchingSourceOutsideCell_ne sz.1 sz.2
    change (P 1).1 ≠ (P 3).1 at h
    exact h
  have hnot10 : ¬ L.Adj (P 1).1 (P 0).1 := by
    intro h
    exact hnot01 ((L.adj_comm _ _).mp h)
  have hnot32 : ¬ L.Adj (P 3).1 (P 2).1 := by
    intro h
    exact hnot23 ((L.adj_comm _ _).mp h)
  have hnotSupport :
      ¬ mckayWormaldLoopCloseSwitchingSourceSupportCollision sz := by
    intro hsupport
    apply hz
    change mckayWormaldLoopCloseSwitchingSourceSupportCollision sz ∨
      mckayWormaldLoopCloseSwitchingSourcePreexistingCollision sz ∧
        ¬ L.Adj (P 1).1 (P 3).1
    exact Or.inl hsupport
  have hnewL : ¬ L.Adj (P 1).1 (P 3).1 := by
    intro h
    apply hnotSupport
    simpa [P, mckayWormaldLoopCloseSwitchingSourceSupportCollision] using h
  have hnotPreexisting :
      ¬ mckayWormaldLoopCloseSwitchingSourcePreexistingCollision sz := by
    intro hpreexisting
    apply hz
    change mckayWormaldLoopCloseSwitchingSourceSupportCollision sz ∨
      mckayWormaldLoopCloseSwitchingSourcePreexistingCollision sz ∧
        ¬ L.Adj (P 1).1 (P 3).1
    exact Or.inr ⟨hpreexisting, hnewL⟩
  have hnewzero :
      mckayWormaldCellMultiplicity k p (P 1).1 (P 3).1 = 0 := by
    by_contra hzero
    apply hnotPreexisting
    simpa [p, P, mckayWormaldLoopCloseSwitchingSourcePreexistingCollision] using hzero
  have hloopAdd :
      mckayWormaldCellMultiplicity k r i i =
        mckayWormaldCellMultiplicity k p i i + 2 := by
    simpa [r] using
      mckayWormaldLoopCloseSwitchingCellMultiplicity_loop_add_two
        p P hP hold i hP0 hP2 hP1 hP3
  have hold01 :
      mckayWormaldCellMultiplicity k r (P 0).1 (P 1).1 + 1 =
        mckayWormaldCellMultiplicity k p (P 0).1 (P 1).1 := by
    dsimp [r]
    apply mckayWormaldCellMultiplicity_sub_one_of_old_pair
      p P hP hold (P 0).1 (P 1).1 0 rfl rfl
    · intro j hj hji
      fin_cases j
      · exact False.elim (hji rfl)
      · exact False.elim (hP1 (hj.trans hP0))
      · exact hP13.symm
      · exact False.elim (hP3 (hj.trans hP0))
    · intro j hj
      fin_cases j
      · exact fun h => hP1 (h.symm.trans hP2)
      · exact hP13.symm
      · exact fun h => hP1 (h.symm.trans hP0)
      · exact False.elim (hP3 (hj.trans hP0))
  have hold10 :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 0).1 + 1 =
        mckayWormaldCellMultiplicity k p (P 1).1 (P 0).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p]
    exact hold01
  have hold23 :
      mckayWormaldCellMultiplicity k r (P 2).1 (P 3).1 + 1 =
        mckayWormaldCellMultiplicity k p (P 2).1 (P 3).1 := by
    dsimp [r]
    apply mckayWormaldCellMultiplicity_sub_one_of_old_pair
      p P hP hold (P 2).1 (P 3).1 2 rfl rfl
    · intro j hj hji
      fin_cases j
      · exact hP13
      · exact False.elim (hP1 (hj.trans hP2))
      · exact False.elim (hji rfl)
      · exact False.elim (hP3 (hj.trans hP2))
    · intro j hj
      fin_cases j
      · intro h
        apply hP3
        have h' : (P 2).1 = (P 3).1 := by
          simpa [closeSwitchingNewIndex] using h
        exact h'.symm.trans hP2
      · exact False.elim (hP1 (hj.trans hP2))
      · intro h
        apply hP3
        have h' : (P 0).1 = (P 3).1 := by
          simpa [closeSwitchingNewIndex] using h
        exact h'.symm.trans hP0
      · exact False.elim (hP3 (hj.trans hP2))
  have hold32 :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 2).1 + 1 =
        mckayWormaldCellMultiplicity k p (P 3).1 (P 2).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p]
    exact hold23
  have hnew13 :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 3).1 =
        mckayWormaldCellMultiplicity k p (P 1).1 (P 3).1 + 1 := by
    dsimp [r]
    apply mckayWormaldCellMultiplicity_add_one_of_new_pair
      p P hP hold (P 1).1 (P 3).1 1 rfl rfl
    · intro j hj
      fin_cases j
      · exact False.elim (hP1 (hj.symm.trans hP0))
      · intro h
        apply hP3
        have h' : (P 0).1 = (P 3).1 := by
          simpa [closeSwitchingOldIndex] using h
        exact h'.symm.trans hP0
      · exact False.elim (hP1 (hj.symm.trans hP2))
      · intro h
        apply hP3
        have h' : (P 2).1 = (P 3).1 := by
          simpa [closeSwitchingOldIndex] using h
        exact h'.symm.trans hP2
    · intro j hj hji
      fin_cases j
      · exact False.elim (hP1 (hj.symm.trans hP0))
      · exact False.elim (hji rfl)
      · exact False.elim (hP1 (hj.symm.trans hP2))
      · simpa [closeSwitchingNewIndex] using hP13
  have hnew31 :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 1).1 =
        mckayWormaldCellMultiplicity k p (P 3).1 (P 1).1 + 1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p]
    exact hnew13
  have hreq_loop :
      mckayWormaldRequiredCellMultiplicity K i i =
        mckayWormaldRequiredCellMultiplicity H i i + 2 := by
    simp [K, mckayWormaldRequiredCellMultiplicity,
      mckayWormaldMultigraphAdd, closeSwitchingSingleEdge]
    omega
  have hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v := by
    intro u v hnot
    have hsingle : ¬ (u = i ∧ v = i) := by
      intro h
      apply hnot
      rcases h with ⟨hu, hv⟩
      exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hu.trans hP0.symm, hv.trans hP2.symm⟩))))
    simp [K, mckayWormaldRequiredCellMultiplicity,
      mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hsingle]
  refine ⟨r, ?_⟩
  constructor
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnot01 huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnot01 ((L.adj_comm _ _).mp huv))
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnot23 huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnot23 ((L.adj_comm _ _).mp huv))
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        calc
          mckayWormaldCellMultiplicity k r (P 0).1 (P 2).1 =
              mckayWormaldCellMultiplicity k r i i := by rw [hP0, hP2]
          _ =
              mckayWormaldCellMultiplicity k p i i + 2 := hloopAdd
          _ = mckayWormaldRequiredCellMultiplicity H i i + 2 := by
            rw [sz.1.2.1 i i (L.loop i)]
          _ = mckayWormaldRequiredCellMultiplicity K (P 0).1 (P 2).1 := by
            rw [hP0, hP2]
            exact hreq_loop.symm
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        calc
          mckayWormaldCellMultiplicity k r (P 2).1 (P 0).1 =
              mckayWormaldCellMultiplicity k r i i := by rw [hP2, hP0]
          _ =
              mckayWormaldCellMultiplicity k p i i + 2 := hloopAdd
          _ = mckayWormaldRequiredCellMultiplicity H i i + 2 := by
            rw [sz.1.2.1 i i (L.loop i)]
          _ = mckayWormaldRequiredCellMultiplicity K (P 2).1 (P 0).1 := by
            rw [hP2, hP0]
            exact hreq_loop.symm
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnewL huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnewL ((L.adj_comm _ _).mp huv))
    · calc
        mckayWormaldCellMultiplicity k r u v =
            mckayWormaldCellMultiplicity k p u v :=
          mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
            p P hP hold u v ha
        _ = mckayWormaldRequiredCellMultiplicity H u v :=
          sz.1.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity K u v :=
          (hKrequired ha).symm
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hp : mckayWormaldCellMultiplicity k p (P 0).1 (P 1).1 ≤ 1 := by
          simpa [p] using sz.1.2.2 (P 0).1 (P 1).1 hnot01
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hp : mckayWormaldCellMultiplicity k p (P 1).1 (P 0).1 ≤ 1 := by
          simpa [p] using sz.1.2.2 (P 1).1 (P 0).1 hnot10
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hp : mckayWormaldCellMultiplicity k p (P 2).1 (P 3).1 ≤ 1 := by
          simpa [p] using sz.1.2.2 (P 2).1 (P 3).1 hnot23
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hp : mckayWormaldCellMultiplicity k p (P 3).1 (P 2).1 ≤ 1 := by
          simpa [p] using sz.1.2.2 (P 3).1 (P 2).1 hnot32
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (huv (by simpa [hP0, hP2] using L.loop i))
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (huv (by simpa [hP0, hP2] using L.loop i))
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        rw [hnewzero] at hnew13
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hnewzero31 :
            mckayWormaldCellMultiplicity k p (P 3).1 (P 1).1 = 0 := by
          rw [mckayWormaldCellMultiplicity_comm k p]
          exact hnewzero
        rw [hnewzero31] at hnew31
        omega
    · rw [mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
      p P hP hold u v ha]
      exact sz.1.2.2 u v huv

/-- The two collision cases combine at McKay's scale `Δ`: the unsafe unordered source choices
number at most `Δ / (2 (M - e(H) - Δ')) · |C(L, H)| · choose (k i - h i) 2`. -/
theorem mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered_card_le_lemma35_loop
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
        mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
      (mckayWormaldCloseSwitchingDelta L k : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) := by
  let Z := mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i
  let S : Z → Prop := fun z =>
    mckayWormaldLoopCloseSwitchingSourceSupportCollision
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)
  let P : Z → Prop := fun z =>
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollision
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z) 3).1
  have hunsafe_le :
      Fintype.card {z : Z //
        mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} ≤
        Fintype.card {z : Z // S z ∨ P z} := by
    apply Fintype.card_subtype_mono _ _
    intro z hz
    simpa [mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered,
      mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupportUnordered,
      S, P] using hz
  have hrowsNat :
      Fintype.card {z : Z //
        mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} ≤
        Fintype.card {z : Z // S z} + Fintype.card {z : Z // P z} := by
    calc
      Fintype.card {z : Z //
          mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} ≤
          Fintype.card {z : Z // S z ∨ P z} := hunsafe_le
      _ ≤ Fintype.card {z : Z // S z} + Fintype.card {z : Z // P z} :=
        Fintype.card_subtype_or _ _
  let g : ℕ := mckayWormaldDegreeMaximum k
  let l : ℕ := mckayWormaldSupportDegreeMaximum L
  let r : ℕ := k i - mckayWormaldMultigraphDegree H i
  let c : ℕ := Fintype.card (mckayWormaldGraphClass L H k)
  let D : ℕ := M - mckayWormaldMultigraphEdgeCount H -
    mckayWormaldCloseSwitchingDeltaPrime L k
  have hsupp0 := mckayWormaldLoopCloseSwitchingSourceSupportCollisionUnordered_card_le_supportRow
    (L := L) (H := H) (k := k) (i := i)
    hHsupport M hport hg hglobal
  have hsupp :
      (Fintype.card {z : Z // S z} : ℝ) ≤
        (((g * (l - 2) : ℕ) : ℝ) / (2 * (D : ℝ))) *
          (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) := by
    simpa only [Z, S, g, l, r, c, D] using hsupp0
  have hpre0 :=
    mckayWormaldLoopCloseSwitchingSourcePreexistingCollisionOffSupportUnordered_card_le_preexistingRow
      (L := L) (H := H) (k := k) (i := i)
      hHsupport M hport hg hglobal
  have hpre :
      (Fintype.card {z : Z // P z} : ℝ) ≤
        ((((g - 1 : ℕ) : ℝ) ^ 2) / (2 * (D : ℝ))) *
          (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) := by
    simpa only [Z, P, g, r, c, D] using hpre0
  have hrowsR :
      (Fintype.card {z : Z //
        mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
        (Fintype.card {z : Z // S z} : ℝ) +
          (Fintype.card {z : Z // P z} : ℝ) := by
    exact_mod_cast hrowsNat
  have hrowSum :
      (Fintype.card {z : Z // S z} : ℝ) +
          (Fintype.card {z : Z // P z} : ℝ) ≤
          (((g * (l - 2) : ℕ) : ℝ) / (2 * (D : ℝ))) *
            (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) +
          ((((g - 1 : ℕ) : ℝ) ^ 2) / (2 * (D : ℝ))) *
            (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) := by
    exact add_le_add hsupp hpre
  have hn : 0 < n := by
    by_contra hn
    have hn0 : n = 0 := by omega
    subst n
    simp [mckayWormaldDegreeMaximum] at hg
  let v0 : Fin n := ⟨0, hn⟩
  have hsupportDegree_v0 : 2 ≤ mckayWormaldSupportDegree L v0 := by
    have hcard : 1 ≤ Fintype.card {w : Fin n // L.Adj v0 w} := by
      exact Fintype.card_pos_iff.mpr ⟨⟨v0, L.loop v0⟩⟩
    simp only [mckayWormaldSupportDegree]
    omega
  have hl : 2 ≤ l := by
    dsimp [l]
    exact hsupportDegree_v0.trans
      (mckayWormaldSupportDegree_le_maximum L v0)
  have hdelta :
      (g - 1) + g * (l - 2) + (g - 1) ^ 2 =
        mckayWormaldCloseSwitchingDelta L k := by
    unfold mckayWormaldCloseSwitchingDelta
    have hsum : g + l - 3 = (g - 1) + (l - 2) := by omega
    rw [hsum]
    have hg' : g - 1 + 1 = g := by
      dsimp [g]
      exact Nat.sub_add_cancel hg
    let a : ℕ := g - 1
    let b : ℕ := l - 2
    have hga : g = a + 1 := by
      dsimp [a]
      exact hg'.symm
    change a + g * b + a ^ 2 = g * (a + b)
    rw [hga]
    ring
  have hdelta_le :
      g * (l - 2) + (g - 1) ^ 2 ≤
        mckayWormaldCloseSwitchingDelta L k := by
    calc
      g * (l - 2) + (g - 1) ^ 2 ≤
          (g - 1) + g * (l - 2) + (g - 1) ^ 2 := by omega
      _ = mckayWormaldCloseSwitchingDelta L k := hdelta
  have hDpos : 0 < D := by
    dsimp [D]
    omega
  have hDposR : (0 : ℝ) < 2 * (D : ℝ) := by
    have hDposR' : (0 : ℝ) < (D : ℝ) := by
      exact_mod_cast hDpos
    exact mul_pos (by norm_num) hDposR'
  have hcoef :
      (((g * (l - 2) + (g - 1) ^ 2 : ℕ) : ℝ) /
        (2 * (D : ℝ))) ≤
        (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * (D : ℝ)) := by
    apply div_le_div_of_nonneg_right
    · exact_mod_cast hdelta_le
    · exact le_of_lt hDposR
  have hrowEq :
      (((g * (l - 2) : ℕ) : ℝ) / (2 * (D : ℝ))) *
            (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) +
          ((((g - 1 : ℕ) : ℝ) ^ 2) / (2 * (D : ℝ))) *
            (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) =
        (((g * (l - 2) + (g - 1) ^ 2 : ℕ) : ℝ) /
          (2 * (D : ℝ))) * (c : ℝ) *
            ((Nat.choose r 2 : ℕ) : ℝ) := by
    push_cast
    ring
  have hmain :
      (Fintype.card {z : Z //
        mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
        (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * (D : ℝ)) * (c : ℝ) *
            ((Nat.choose r 2 : ℕ) : ℝ) := by
    calc
      (Fintype.card {z : Z //
          mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
          (Fintype.card {z : Z // S z} : ℝ) +
            (Fintype.card {z : Z // P z} : ℝ) := hrowsR
      _ ≤
          (((g * (l - 2) : ℕ) : ℝ) / (2 * (D : ℝ))) *
              (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) +
            ((((g - 1 : ℕ) : ℝ) ^ 2) / (2 * (D : ℝ))) *
              (c : ℝ) * ((Nat.choose r 2 : ℕ) : ℝ) := hrowSum
      _ = (((g * (l - 2) + (g - 1) ^ 2 : ℕ) : ℝ) /
          (2 * (D : ℝ))) * (c : ℝ) *
            ((Nat.choose r 2 : ℕ) : ℝ) := hrowEq
      _ ≤ (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * (D : ℝ)) * (c : ℝ) *
            ((Nat.choose r 2 : ℕ) : ℝ) := by
        have hfirst :
            (((g * (l - 2) + (g - 1) ^ 2 : ℕ) : ℝ) /
              (2 * (D : ℝ))) * (c : ℝ) ≤
              (mckayWormaldCloseSwitchingDelta L k : ℝ) /
                (2 * (D : ℝ)) * (c : ℝ) :=
          mul_le_mul_of_nonneg_right hcoef (by
            exact_mod_cast (Nat.zero_le c))
        exact mul_le_mul_of_nonneg_right hfirst (by
          exact_mod_cast (Nat.zero_le (Nat.choose r 2)))
  simpa only [Z, c, r, D] using hmain

/-- Unordered loop incidences at `i`: unordered source choices whose switching (at the
representative) is injective on the four points and lands in `C(L, H + ii)`. -/
def mckayWormaldLoopCloseSwitchingIncidenceUnordered {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :=
  {z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i //
    ∃ hP : Function.Injective
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z)),
      ∃ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
        q.1 = closeSwitchingOnMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z).1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z))
          hP
          (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw
            (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z))}

noncomputable instance mckayWormaldLoopCloseSwitchingIncidenceUnorderedFintype {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) := by
  unfold mckayWormaldLoopCloseSwitchingIncidenceUnordered
  infer_instance

/-- A safe unordered source choice, as an unordered incidence. -/
def mckayWormaldLoopCloseSwitchingSourceSafeUnordered_incidence
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i)
    (hz : ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z) :
    mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i := by
  refine ⟨z, ?_⟩
  have hP :=
    mckayWormaldLoopCloseSwitchingSourcePointMap_injective
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z).1
      (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z).2
  refine ⟨hP,
    mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_source_not_unsafe z hz, ?_⟩
  rfl

/-- Lemma 3.5 of McKay's paper for a loop at `i`: the unordered incidences number at least
`choose (k i - h i) 2 · (1 - Δ / (2 (M - e(H) - Δ'))) · |C(L, H)|`. The proof subtracts the unsafe
unordered source choices from the binomial source count and injects the safe ones into the
incidences. -/
theorem mckayWormaldLoopCloseSwitchingIncidenceUnordered_card_ge_lemma35_loop
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ)) ≤
      (Fintype.card (mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) : ℝ) := by
  let Z := mckayWormaldLoopCloseSwitchingSourceChoiceUnordered L H k i
  let I := mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i
  let a : ℝ := (Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ)
  let c : ℝ := Fintype.card (mckayWormaldGraphClass L H k)
  let D : ℕ := M - mckayWormaldMultigraphEdgeCount H -
    mckayWormaldCloseSwitchingDeltaPrime L k
  let correction : ℝ :=
    1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) / (2 * (D : ℝ))
  change a * correction * c ≤ (Fintype.card I : ℝ)
  let f : {z : Z // ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} → I :=
    fun z => mckayWormaldLoopCloseSwitchingSourceSafeUnordered_incidence z.1 z.2
  have hf : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    change z.1 = w.1
    simpa [f, mckayWormaldLoopCloseSwitchingSourceSafeUnordered_incidence] using
      congrArg
        (fun q : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i => q.1) h
  have hinc : Fintype.card {z : Z //
      ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} ≤ Fintype.card I :=
    Fintype.card_le_of_injective f hf
  have hpartition := Fintype.card_subtype_compl
    (α := Z)
    (p := fun z : Z => mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z)
  have hunsafe_le : Fintype.card {z : Z //
      mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} ≤ Fintype.card Z :=
    Fintype.card_subtype_le _
  have hsource := mckayWormaldLoopCloseSwitchingSourceChoiceUnordered_card
    L H k i hHsupport
  have hunsafe := mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered_card_le_lemma35_loop
    (i := i) hHsupport M hport hg hglobal
  have hsourceR : (Fintype.card Z : ℝ) = a * c := by
    rw [hsource]
    dsimp [Z, a, c]
    push_cast
    ring
  have hratio : 1 - correction =
      (mckayWormaldCloseSwitchingDelta L k : ℝ) / (2 * (D : ℝ)) := by
    dsimp [correction]
    ring
  have ha : (0 : ℝ) ≤ a := by
    dsimp [a]
    exact Nat.cast_nonneg _
  have hc : (0 : ℝ) ≤ c := by
    dsimp [c]
    exact Nat.cast_nonneg _
  by_cases hcorrection : correction ≤ 0
  · calc
      a * correction * c = (a * c) * correction := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (mul_nonneg ha hc) hcorrection
      _ ≤ (Fintype.card I : ℝ) := by
        exact Nat.cast_nonneg _
  · have hsafeR : (Fintype.card {z : Z //
        ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≥
        a * correction * c := by
      have hunsafeR : (Fintype.card {z : Z //
          mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
          (1 - correction) * (a * c) := by
        calc
          (Fintype.card {z : Z //
              mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
              (mckayWormaldCloseSwitchingDelta L k : ℝ) /
                (2 * (D : ℝ)) * c * a := by
            exact hunsafe
          _ = (1 - correction) * (a * c) := by
            rw [hratio]
            ring
      have hsafeR' : (Fintype.card {z : Z //
          ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) =
          (Fintype.card Z : ℝ) -
              (Fintype.card {z : Z //
                mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) := by
        have hpartitionR :
            (Fintype.card {z : Z //
              ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) =
            ((Fintype.card Z - Fintype.card {z : Z //
              mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℕ) : ℝ) :=
          congrArg (fun m : ℕ => (m : ℝ)) hpartition
        calc
          (Fintype.card {z : Z //
              ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) =
              ((Fintype.card Z - Fintype.card {z : Z //
                mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℕ) : ℝ) :=
            hpartitionR
          _ = (Fintype.card Z : ℝ) -
              (Fintype.card {z : Z //
                mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) :=
            Nat.cast_sub hunsafe_le
      rw [hsafeR', hsourceR]
      linarith
    have hincR : (Fintype.card {z : Z //
        ¬ mckayWormaldLoopCloseSwitchingSourceUnsafeUnordered z} : ℝ) ≤
        (Fintype.card I : ℝ) := by
      exact_mod_cast hinc
    exact le_trans hsafeR hincR

/-- The ordered incidence underlying an unordered one. -/
def mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) :
    mckayWormaldLoopCloseSwitchingIncidence L H k i :=
  ⟨mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z.1, z.2⟩

/-- The involution on target choices that toggles the loop orientation and the outside-edge
orientation together; the relative orientation of the outside edge is kept. McKay's two-to-one
normalization of the target count identifies its orbits. -/
def mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    mckayWormaldLoopCloseSwitchingTargetChoice i q →
      mckayWormaldLoopCloseSwitchingTargetChoice i q :=
  fun z =>
    ⟨z.1, ⟨⟨z.2.1.1, if z.2.1.2 = 0 then 1 else 0⟩,
      if z.2.2 = 0 then 1 else 0⟩⟩

theorem mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle_pointMap_eq_oldPair
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetChoice i q) :
    mckayWormaldLoopCloseSwitchingTargetPointMap q
        (mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q z) =
      mckayWormaldLoopCloseSwitchingTargetPointMap q z ∘ closeSwitchingOldIndex := by
  by_cases hc : z.2.2 = 0
  · by_cases hb : z.2.1.2 = 0
    · funext t
      fin_cases t <;>
        simp [mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, closeSwitchingOldIndex, hc, hb]
    · funext t
      fin_cases t <;>
        simp [mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, closeSwitchingOldIndex, hc, hb]
  · by_cases hb : z.2.1.2 = 0
    · funext t
      fin_cases t <;>
        simp [mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, closeSwitchingOldIndex, hc, hb]
    · funext t
      fin_cases t <;>
        simp [mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, closeSwitchingOldIndex, hc, hb]

/-- Unordered target choices for a pairing `q ∈ C(L, H + ii)`: one representative of each orbit of
`mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle`. -/
def mckayWormaldLoopCloseSwitchingTargetChoiceUnordered {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :=
  mckayWormaldLowerOrbit (mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q)

noncomputable instance mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedFintype
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
  Fintype (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q) := by
  unfold mckayWormaldLoopCloseSwitchingTargetChoiceUnordered
  exact @mckayWormaldLowerOrbitFintype
    (mckayWormaldLoopCloseSwitchingTargetChoice i q)
    (mckayWormaldLoopCloseSwitchingTargetChoiceFintype i q) _

/-- The lower representative of the orbit of a target choice under the orientation toggle. -/
noncomputable def mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetChoice i q) :
    mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q := by
  let α := mckayWormaldLoopCloseSwitchingTargetChoice i q
  let f := mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q
  have hswap : ∀ b : Fin 2, (if b = 0 then 1 else 0) ≠ b := by
    intro b
    fin_cases b <;> decide
  have hswap_involutive : Function.Involutive (fun b : Fin 2 => if b = 0 then 1 else 0) := by
    intro b
    fin_cases b <;> rfl
  have hinv : Function.Involutive f := by
    intro x
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · exact hswap_involutive x.2.1.2
      · exact hswap_involutive x.2.2
  have hfree : ∀ x, f x ≠ x := by
    intro x h
    apply hswap x.2.1.2
    exact congrArg (fun y => y.2.1.2) h
  change {x : α // Fintype.equivFin α x < Fintype.equivFin α (f x)}
  by_cases h : Fintype.equivFin α z < Fintype.equivFin α (f z)
  · exact ⟨z, h⟩
  · have hne := mckayWormaldOrbit_order_ne f hfree z
    have hreverse : Fintype.equivFin α (f z) < Fintype.equivFin α z :=
      (lt_or_gt_of_ne hne).resolve_left h
    refine ⟨f z, ?_⟩
    rw [hinv z]
    exact hreverse

theorem mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize_spec
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetChoice i q) :
    (mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i q z).1 = z ∨
      (mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i q z).1 =
        mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q z := by
  let α := mckayWormaldLoopCloseSwitchingTargetChoice i q
  let f := mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q
  by_cases h : Fintype.equivFin α z < Fintype.equivFin α (f z)
  · left
    simp [mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize, h, α, f]
    rfl
  · right
    simp [mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize, h, α, f]
    rfl

theorem mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize_eq_or_toggle
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (x y : mckayWormaldLoopCloseSwitchingTargetChoice i q)
    (hxy :
      mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i q x =
        mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i q y) :
    x = y ∨
      x = mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q y := by
  let f := mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q
  have hswap_involutive :
      Function.Involutive (fun b : Fin 2 => if b = 0 then 1 else 0) := by
    intro b
    fin_cases b <;> rfl
  have hinv : Function.Involutive f := by
    intro z
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · exact hswap_involutive z.2.1.2
      · exact hswap_involutive z.2.2
  have hval := congrArg Subtype.val hxy
  have hx := mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize_spec i q x
  have hy := mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize_spec i q y
  rcases hx with hx | hx <;> rcases hy with hy | hy
  · left
    exact hx.symm.trans (hval.trans hy)
  · right
    exact hx.symm.trans (hval.trans hy)
  · right
    have hfx : f x = y := hx.symm.trans (hval.trans hy)
    calc
      x = f (f x) := (hinv x).symm
      _ = f y := congrArg f hfx
      _ = mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q y := rfl
  · left
    have hfx : f x = f y := hx.symm.trans (hval.trans hy)
    exact hinv.injective hfx

theorem mckayWormaldLoopCloseSwitchingTargetChoiceUnordered_card_mul_two
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    2 * Fintype.card
        (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q) =
      Fintype.card (mckayWormaldLoopCloseSwitchingTargetChoice i q) := by
  let α := mckayWormaldLoopCloseSwitchingTargetChoice i q
  let f : α → α := fun z =>
    ⟨z.1, ⟨⟨z.2.1.1, if z.2.1.2 = 0 then 1 else 0⟩,
      if z.2.2 = 0 then 1 else 0⟩⟩
  have hswap : Function.Involutive (fun b : Fin 2 => if b = 0 then 1 else 0) := by
    intro b
    fin_cases b <;> rfl
  have hswap_free : ∀ b : Fin 2, (if b = 0 then 1 else 0) ≠ b := by
    intro b
    fin_cases b <;> decide
  have hinv : Function.Involutive f := by
    intro z
    apply Prod.ext
    · rfl
    · apply Prod.ext
      · apply Prod.ext
        · rfl
        · exact hswap z.2.1.2
      · exact hswap z.2.2
  have hfree : ∀ z, f z ≠ z := by
    intro z h
    apply hswap_free z.2.1.2
    exact congrArg (fun w : α => w.2.1.2) h
  have horbit := mckayWormaldLowerOrbit_card_mul_two f hinv hfree
  change 2 * Fintype.card (mckayWormaldLowerOrbit f) = _
  rw [horbit]

/-- Unordered target choices summed over all pairings `q ∈ C(L, H + ii)`. -/
def mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :=
  Σ q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
    mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q

noncomputable instance mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigmaFintype
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma L H k i) := by
  unfold mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma
  infer_instance

theorem mckayWormaldLoopCloseSwitchingTargetChoiceSigma_card_eq_two_mul_unordered
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype.card
        (Σ q : mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
          mckayWormaldLoopCloseSwitchingTargetChoice i q) =
      2 * Fintype.card
        (mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma L H k i) := by
  unfold mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma
  rw [Fintype.card_sigma]
  calc
    (∑ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
        Fintype.card (mckayWormaldLoopCloseSwitchingTargetChoice i q)) =
        ∑ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
          2 * Fintype.card
            (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered_card_mul_two i q).symm
    _ = 2 * (∑ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
        Fintype.card
          (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q)) := by
      rw [Finset.mul_sum]
    _ = 2 * Fintype.card
        (Σ q : mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
          mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q) := by
      rw [Fintype.card_sigma]

/-- A target loop occurrence with an orientation, as a port of cell `i` whose partner in `q` also
lies in cell `i`; this map enumerates all such ports. -/
def mckayWormaldLoopCloseSwitchingTargetLoopCellMap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    (mckayWormaldLoopPairOccurrence k q.1 i × Fin 2) →
      mckayWormaldCellPairFiber k q.1 i i :=
  fun z => by
    refine ⟨(mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair
      q z.1 z.2).1, ?_, ?_⟩
    · by_cases hb : z.2 = 0
      · simp only [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hb]
        exact z.1.1.2.1
      · simp only [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hb]
        exact z.1.1.2.2
    · by_cases hb : z.2 = 0
      · simp only [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hb]
        exact z.1.1.2.2
      · simp only [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hb]
        change (q.1.1 (q.1.1 z.1.1.1)).1 = i
        rw [q.1.property.1]
        exact z.1.1.2.1

theorem mckayWormaldLoopCloseSwitchingTargetLoopCellMap_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    Function.Injective (mckayWormaldLoopCloseSwitchingTargetLoopCellMap q) := by
  intro z w h
  have hport :
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2).1 =
        (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q w.1 w.2).1 :=
    congrArg Subtype.val h
  have hpair :
      mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2 =
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q w.1 w.2 := by
    apply Prod.ext
    · exact hport
    · calc
        (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2).2 =
            q.1.1
              (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2).1 :=
          (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate q z.1 z.2).symm
        _ = q.1.1
              (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q w.1 w.2).1 :=
          congrArg q.1.1 hport
        _ = (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q w.1 w.2).2 :=
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate q w.1 w.2
  exact mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_injective q hpair

theorem mckayWormaldLoopCloseSwitchingTargetLoopCellMap_surjective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    Function.Surjective (mckayWormaldLoopCloseSwitchingTargetLoopCellMap q) := by
  have hinj := mckayWormaldLoopCloseSwitchingTargetLoopCellMap_injective q
  have hcard :
      Fintype.card
          (mckayWormaldLoopPairOccurrence k q.1 i × Fin 2) =
        Fintype.card (mckayWormaldCellPairFiber k q.1 i i) := by
    rw [Fintype.card_prod, Fintype.card_fin]
    have hhalf := mckayWormaldLoopPairOccurrence_card_mul_two k q.1 i
    simpa [mckayWormaldCellMultiplicity, Nat.mul_comm] using hhalf
  have hbij :=
    (Fintype.bijective_iff_injective_and_card
      (mckayWormaldLoopCloseSwitchingTargetLoopCellMap q)).2
      ⟨hinj, hcard⟩
  exact hbij.2

/-- For a loop incidence, the multigraph `H + ii` has multiplicity zero on the pair of outside mate
cells. In the case where the two outside cells coincide, the proof reverses the switching and
applies the two-occurrence loop identity. -/
theorem mckayWormaldLoopCloseSwitchingIncidence_target_outside_multiplicity_eq_zero
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity
        (mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1).1
        (mckayWormaldLoopCloseSwitchingSourcePointMap z.1 3).1 = 0 := by
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)
  rcases z with ⟨z, hz⟩
  rcases hz with ⟨hPinc, q, hqinc⟩
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z
  let u := (P 1).1
  let v := (P 3).1
  have hP : Function.Injective P := by
    simpa [P] using hPinc
  have hold : ∀ t, z.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z
  have hq : q.1 = closeSwitchingOnMap z.1.1 P hP hold := by
    simpa [P] using hqinc
  have hP0 : (P 0).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      z.2.1.1.1.2
  have hP2 : (P 2).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      z.2.1.2.1.2
  have hnot01 : ¬ L.Adj i (P 1).1 := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      (mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1.1)
  have hnot23 : ¬ L.Adj i (P 3).1 := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      (mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1.2)
  have hKsupport' : mckayWormaldMultigraphSupportedBy K L := by
    simpa [K] using hKsupport
  have hui : (P 1).1 ≠ i := by
    intro hui
    apply hnot01
    simpa [hui] using L.loop i
  have hvi : (P 3).1 ≠ i := by
    intro hvi
    apply hnot23
    simpa [hvi] using L.loop i
  have hK_eq_H : K.multiplicity u v = H.multiplicity u v := by
    simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hui, hvi, u, v]
  have hui' : u ≠ i := by
    simpa [u] using hui
  have hKdiag : K.multiplicity u u = H.multiplicity u u := by
    simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hui']
  have hzero : K.multiplicity u v = 0 := by
    by_contra hKuv
    have hLuv : L.Adj u v := hKsupport' hKuv
    have hsource := z.1.2.1 u v hLuv
    have htarget := q.2.1 u v hLuv
    by_cases huv : u ≠ v
    · have hadd :
          mckayWormaldCellMultiplicity k q.1 u v =
            mckayWormaldCellMultiplicity k z.1.1 u v + 1 := by
        rw [hq]
        apply mckayWormaldCellMultiplicity_add_one_of_new_pair
          z.1.1 P hP hold u v 1
        · simp [u]
        · change (P 3).1 = v
          rfl
        · intro j hj htarget
          fin_cases j
          · exact hui' (hj.symm.trans hP0)
          · apply hvi
            calc
              (P 3).1 = v := rfl
              _ = (P 0).1 := htarget.symm
              _ = i := hP0
          · exact hui' (hj.symm.trans hP2)
          · exact huv (by simpa [v] using hj.symm)
        · intro j hj hji htarget
          fin_cases j
          · exact hui' (hj.symm.trans hP0)
          · exact hji rfl
          · exact hui' (hj.symm.trans hP2)
          · exact huv (by simpa [v] using hj.symm)
      have hsource' :
          mckayWormaldCellMultiplicity k z.1.1 u v = H.multiplicity u v := by
        simpa [mckayWormaldRequiredCellMultiplicity, huv] using hsource
      have htarget' :
          mckayWormaldCellMultiplicity k q.1 u v = K.multiplicity u v := by
        simpa [mckayWormaldRequiredCellMultiplicity, huv] using htarget
      omega
    · have huv' : u = v := by exact not_ne_iff.mp huv
      have hsource' :
          mckayWormaldCellMultiplicity k z.1.1 u u =
            2 * H.multiplicity u u := by
        simpa [mckayWormaldRequiredCellMultiplicity] using
          (z.1.2.1 u u (L.loop u))
      have htarget' :
          mckayWormaldCellMultiplicity k q.1 u u =
            2 * K.multiplicity u u := by
        simpa [mckayWormaldRequiredCellMultiplicity] using
          (q.2.1 u u (L.loop u))
      let P' := closeSwitchingSwapEndpoints P
      let Q := P' ∘ closeSwitchingNewIndex
      have hP' : Function.Injective P' :=
        closeSwitchingSwapEndpoints_injective P hP
      have hnew_inj : Function.Injective closeSwitchingNewIndex :=
        Function.Involutive.injective closeSwitchingNewIndex_involutive
      have hQ : Function.Injective Q := by
        intro a b hab
        apply hnew_inj
        apply hP'
        simpa [Q] using hab
      have hQ0 : Q 0 = P 1 := by
        rfl
      have hQ1 : Q 1 = P 3 := by
        rfl
      have hQ2 : Q 2 = P 0 := by
        rfl
      have hQ3 : Q 3 = P 2 := by
        rfl
      have hholdQ : ∀ t, q.1.1 (Q t) = Q (closeSwitchingOldIndex t) := by
        intro t
        fin_cases t
        · calc
            q.1.1 (Q 0) = q.1.1 (P 1) := congrArg q.1.1 hQ0
            _ = (closeSwitchingOnMap z.1.1 P hP hold).1 (P 1) := by rw [hq]
            _ = P 3 := by
              calc
                (closeSwitchingOnMap z.1.1 P hP hold).1 (P 1) =
                    closeSwitchingMateOnMap z.1.1 P (P 1) :=
                  closeSwitchingOnMap_apply z.1.1 P hP hold (P 1)
                _ = P (closeSwitchingNewIndex 1) :=
                  closeSwitchingMateOnMap_apply z.1.1 P hP 1
                _ = P 3 := by rfl
            _ = Q (closeSwitchingOldIndex 0) := by
              simpa [closeSwitchingOldIndex] using hQ1.symm
        · calc
            q.1.1 (Q 1) = q.1.1 (P 3) := congrArg q.1.1 hQ1
            _ = (closeSwitchingOnMap z.1.1 P hP hold).1 (P 3) := by rw [hq]
            _ = P 1 := by
              calc
                (closeSwitchingOnMap z.1.1 P hP hold).1 (P 3) =
                    closeSwitchingMateOnMap z.1.1 P (P 3) :=
                  closeSwitchingOnMap_apply z.1.1 P hP hold (P 3)
                _ = P (closeSwitchingNewIndex 3) :=
                  closeSwitchingMateOnMap_apply z.1.1 P hP 3
                _ = P 1 := by rfl
            _ = Q (closeSwitchingOldIndex 1) := by
              simpa [closeSwitchingOldIndex] using hQ0.symm
        · calc
            q.1.1 (Q 2) = q.1.1 (P 0) := congrArg q.1.1 hQ2
            _ = (closeSwitchingOnMap z.1.1 P hP hold).1 (P 0) := by rw [hq]
            _ = P 2 := by
              calc
                (closeSwitchingOnMap z.1.1 P hP hold).1 (P 0) =
                    closeSwitchingMateOnMap z.1.1 P (P 0) :=
                  closeSwitchingOnMap_apply z.1.1 P hP hold (P 0)
                _ = P (closeSwitchingNewIndex 0) :=
                  closeSwitchingMateOnMap_apply z.1.1 P hP 0
                _ = P 2 := by rfl
            _ = Q (closeSwitchingOldIndex 2) := by
              simpa [closeSwitchingOldIndex] using hQ3.symm
        · calc
            q.1.1 (Q 3) = q.1.1 (P 2) := congrArg q.1.1 hQ3
            _ = (closeSwitchingOnMap z.1.1 P hP hold).1 (P 2) := by rw [hq]
            _ = P 0 := by
              calc
                (closeSwitchingOnMap z.1.1 P hP hold).1 (P 2) =
                    closeSwitchingMateOnMap z.1.1 P (P 2) :=
                  closeSwitchingOnMap_apply z.1.1 P hP hold (P 2)
                _ = P (closeSwitchingNewIndex 2) :=
                  closeSwitchingMateOnMap_apply z.1.1 P hP 2
                _ = P 0 := by rfl
            _ = Q (closeSwitchingOldIndex 3) := by
              simpa [closeSwitchingOldIndex] using hQ2.symm
      have hP0ne : (P 0).1 ≠ u := by
        intro h
        apply hnot01
        have hiu : i = u := hP0.symm.trans h
        have hP1i : (P 1).1 = i := by
          calc
            (P 1).1 = u := rfl
            _ = i := hiu.symm
        simpa [hP1i] using L.loop i
      have hP2ne : (P 2).1 ≠ u := by
        intro h
        apply hnot23
        have hju : i = u := hP2.symm.trans h
        have hP3i : (P 3).1 = i := by
          calc
            (P 3).1 = v := rfl
            _ = u := huv'.symm
            _ = i := hju.symm
        simpa [hP3i] using L.loop i
      have hQ0cell : (Q 0).1 = u := by
        simp [hQ0, u]
      have hQ1cell : (Q 1).1 = u := by
        simp [hQ1, u, v, huv']
      have hQ2cell : (Q 2).1 ≠ u := by
        rw [hQ2]
        exact hP0ne
      have hQ3cell : (Q 3).1 ≠ u := by
        rw [hQ3]
        exact hP2ne
      have hloop :=
        mckayWormaldCellMultiplicity_loop_sub_two_of_old_pair
          q.1 Q hQ hholdQ u hQ0cell hQ1cell hQ2cell hQ3cell
      have hswitch :
          closeSwitchingOnMap q.1 Q hQ hholdQ = z.1.1 := by
        apply Subtype.ext
        funext x
        by_cases hx : x ∈ Set.range P
        · rcases hx with ⟨t, rfl⟩
          fin_cases t
          · calc
              (closeSwitchingOnMap q.1 Q hQ hholdQ).1 (P 0) =
                  closeSwitchingMateOnMap q.1 Q (P 0) :=
                closeSwitchingOnMap_apply q.1 Q hQ hholdQ (P 0)
              _ = closeSwitchingMateOnMap q.1 Q (Q 2) := by rw [← hQ2]
              _ = Q (closeSwitchingNewIndex 2) :=
                closeSwitchingMateOnMap_apply q.1 Q hQ 2
              _ = P 1 := by simpa [closeSwitchingNewIndex] using hQ0
              _ = z.1.1.1 (P 0) := (hold 0).symm
          · calc
              (closeSwitchingOnMap q.1 Q hQ hholdQ).1 (P 1) =
                  closeSwitchingMateOnMap q.1 Q (P 1) :=
                closeSwitchingOnMap_apply q.1 Q hQ hholdQ (P 1)
              _ = closeSwitchingMateOnMap q.1 Q (Q 0) := by rw [← hQ0]
              _ = Q (closeSwitchingNewIndex 0) :=
                closeSwitchingMateOnMap_apply q.1 Q hQ 0
              _ = P 0 := by simpa [closeSwitchingNewIndex] using hQ2
              _ = z.1.1.1 (P 1) := (hold 1).symm
          · calc
              (closeSwitchingOnMap q.1 Q hQ hholdQ).1 (P 2) =
                  closeSwitchingMateOnMap q.1 Q (P 2) :=
                closeSwitchingOnMap_apply q.1 Q hQ hholdQ (P 2)
              _ = closeSwitchingMateOnMap q.1 Q (Q 3) := by rw [← hQ3]
              _ = Q (closeSwitchingNewIndex 3) :=
                closeSwitchingMateOnMap_apply q.1 Q hQ 3
              _ = P 3 := by simpa [closeSwitchingNewIndex] using hQ1
              _ = z.1.1.1 (P 2) := (hold 2).symm
          · calc
              (closeSwitchingOnMap q.1 Q hQ hholdQ).1 (P 3) =
                  closeSwitchingMateOnMap q.1 Q (P 3) :=
                closeSwitchingOnMap_apply q.1 Q hQ hholdQ (P 3)
              _ = closeSwitchingMateOnMap q.1 Q (Q 1) := by rw [← hQ1]
              _ = Q (closeSwitchingNewIndex 1) :=
                closeSwitchingMateOnMap_apply q.1 Q hQ 1
              _ = P 2 := by simpa [closeSwitchingNewIndex] using hQ3
              _ = z.1.1.1 (P 3) := (hold 3).symm
        · have hxQ : x ∉ Set.range Q := by
            intro hxQ
            rcases hxQ with ⟨t, rfl⟩
            fin_cases t
            · exact hx ⟨1, hQ0.symm⟩
            · exact hx ⟨3, hQ1.symm⟩
            · exact hx ⟨0, hQ2.symm⟩
            · exact hx ⟨2, hQ3.symm⟩
          calc
            (closeSwitchingOnMap q.1 Q hQ hholdQ).1 x =
                closeSwitchingMateOnMap q.1 Q x :=
              closeSwitchingOnMap_apply q.1 Q hQ hholdQ x
            _ = q.1.1 x :=
              closeSwitchingMateOnMap_eq_of_not_mem_range q.1 Q hxQ
            _ = (closeSwitchingOnMap z.1.1 P hP hold).1 x := by rw [hq]
            _ = closeSwitchingMateOnMap z.1.1 P x :=
              closeSwitchingOnMap_apply z.1.1 P hP hold x
            _ = z.1.1.1 x :=
              closeSwitchingMateOnMap_eq_of_not_mem_range z.1.1 P hx
      rw [hswitch] at hloop
      omega
  simpa [K, P, u, v] using hzero

/-- The target pairing in `C(L, H + ii)` of a loop incidence (chosen from the existential in its
definition). -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetPairing {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k :=
  Classical.choose (Classical.choose_spec z.2)

theorem mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1 =
      closeSwitchingOnMap z.1.1.1
        (mckayWormaldLoopCloseSwitchingSourcePointMap z.1)
        (Classical.choose z.2)
        (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z.1) := by
  exact Classical.choose_spec (Classical.choose_spec z.2)

/-- The outside edge `{y, y'}` of a loop incidence, as an unprescribed occurrence of the target
pairing on the outside cell pair. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    closeSwitchingTargetOutsideChoice i i
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z) := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z.1
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z.1
  have hqP1 :
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1.1 (P 1) =
        P 3 := by
    rw [mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap z.1.1.1 P (P 1) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 1)
      _ = P (closeSwitchingNewIndex 1) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 1
      _ = P 3 := by rfl
  have hzeroK :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity
          (P 1).1 (P 3).1 = 0 := by
    simpa [P] using
      (mckayWormaldLoopCloseSwitchingIncidence_target_outside_multiplicity_eq_zero
        hKsupport z)
  have hzero :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity
          (P 1).1
          ((mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1.1
            (P 1)).1 = 0 := by
    rw [hqP1]
    exact hzeroK
  simpa [closeSwitchingTargetOutsideChoice] using
    (Classical.choose
      (mckayWormaldUnprescribedPairingEdgeOccurrence_exists_sourcePoint_eq_or_mate
        (p := mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
        (x := P 1) hzero))

theorem mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
        (mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z) =
        mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1 ∨
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z) =
        (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1) := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z.1
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z.1
  have hqP1 :
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1.1 (P 1) =
        P 3 := by
    rw [mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap z.1.1.1 P (P 1) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 1)
      _ = P (closeSwitchingNewIndex 1) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 1
      _ = P 3 := by rfl
  have hzeroK :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity
          (P 1).1 (P 3).1 = 0 := by
    simpa [P] using
      (mckayWormaldLoopCloseSwitchingIncidence_target_outside_multiplicity_eq_zero
        hKsupport z)
  have hzero :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity
          (P 1).1
          ((mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1.1
            (P 1)).1 = 0 := by
    rw [hqP1]
    exact hzeroK
  have hspec :=
    Classical.choose_spec
      (mckayWormaldUnprescribedPairingEdgeOccurrence_exists_sourcePoint_eq_or_mate
        (p := mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
        (x := P 1) hzero)
  simpa [mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence, P,
    closeSwitchingTargetOutsideChoice] using hspec

/-- The orientation of the outside occurrence for which its first endpoint is the mate `y` of the
first source port. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) : Fin 2 :=
  if mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
      (mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z) =
      mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1 then 0 else 1

/-- The first source port `x` of a loop incidence, as a port of cell `i` whose partner `x'` in the
target pairing also lies in cell `i`. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldCellPairFiber k
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1 i i := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z.1
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z.1
  have hP0 : (P 0).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      z.1.2.1.1.1.2
  have hP2 : (P 2).1 = i := by
    simpa [P, mckayWormaldLoopCloseSwitchingSourcePointMap] using
      z.1.2.1.2.1.2
  have hqP0 :
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1.1 (P 0) = P 2 := by
    rw [mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 0) =
          closeSwitchingMateOnMap z.1.1.1 P (P 0) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 0)
      _ = P (closeSwitchingNewIndex 0) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 0
      _ = P 2 := by rfl
  exact ⟨P 0, hP0, by rw [hqP0, hP2]⟩

theorem mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell_fst {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell z).1 =
      mckayWormaldLoopCloseSwitchingSourcePointMap z.1 0 := by
  rfl

/-- The target loop occurrence and its orientation, selected from the target cell fibre. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldLoopPairOccurrence k
        (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z).1 i × Fin 2 :=
  Classical.choose
    (mckayWormaldLoopCloseSwitchingTargetLoopCellMap_surjective
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
      (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell z))

theorem mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldLoopCloseSwitchingTargetLoopCellMap
        (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
        (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z) =
      mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell z :=
  Classical.choose_spec
    (mckayWormaldLoopCloseSwitchingTargetLoopCellMap_surjective
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
      (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell z))

/-- The target choice of a loop incidence, combining the selected loop and outside coordinates. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    Σ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
      mckayWormaldLoopCloseSwitchingTargetChoice i q :=
  ⟨mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z,
    ⟨(mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z).1,
      ⟨⟨mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z,
          mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation hKsupport z⟩,
        (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z).2⟩⟩⟩

/-- The unordered target choice of a loop incidence: its target choice, normalized under the
orientation toggle. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceTargetChoiceUnordered {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma L H k i :=
  ⟨mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z,
    mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i
      (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
      (mckayWormaldLoopCloseSwitchingIncidenceTargetChoice hKsupport z).2⟩

/-- The selected target loop pair of an incidence is `(x, x')`, the two source ports. -/
theorem mckayWormaldLoopCloseSwitchingIncidenceTargetOrientedLoopPair_eq_sourcePair {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair
        (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
        (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z).1
        (mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z).2 =
      (mckayWormaldLoopCloseSwitchingSourcePointMap z.1 0,
        mckayWormaldLoopCloseSwitchingSourcePointMap z.1 2) := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z.1
  let q := mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z
  let x := mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z.1
  have hqP0 : q.1.1 (P 0) = P 2 := by
    dsimp [q]
    rw [mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 0) =
          closeSwitchingMateOnMap z.1.1.1 P (P 0) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 0)
      _ = P (closeSwitchingNewIndex 0) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 0
      _ = P 2 := by rfl
  have hcell := mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice_spec z
  have hfirst :
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q x.1 x.2).1 = P 0 := by
    have h := congrArg Subtype.val hcell
    simpa [q, x, P, mckayWormaldLoopCloseSwitchingTargetLoopCellMap,
      mckayWormaldLoopCloseSwitchingIncidenceTargetLoopCell_fst] using h
  apply Prod.ext
  · exact hfirst
  · calc
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q x.1 x.2).2 =
          q.1.1
            (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q x.1 x.2).1 :=
        (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate q x.1 x.2).symm
      _ = q.1.1 (P 0) := congrArg q.1.1 hfirst
      _ = P 2 := hqP0

/-- The selected outside edge, with its chosen orientation, is `(y, y')`, the two mates. -/
theorem mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientedEndpointPair_eq_sourcePair
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    closeSwitchingTargetOrientedEndpointPair
        (mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z)
        (mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z)
        (mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation hKsupport z) =
      (mckayWormaldLoopCloseSwitchingSourcePointMap z.1 1,
        mckayWormaldLoopCloseSwitchingSourcePointMap z.1 3) := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z.1
  let q := mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z
  let a := mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z
  let b := mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation hKsupport z
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z.1
  have hqP1 : q.1.1 (P 1) = P 3 := by
    dsimp [q]
    rw [mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap z.1.1.1 P (P 1) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 1)
      _ = P (closeSwitchingNewIndex 1) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 1
      _ = P 3 := by rfl
  have ha := mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence_spec
    hKsupport z
  have hspec :
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = P 1 ∨
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = q.1.1 (P 1) := by
    simpa [a, q, P] using ha
  change closeSwitchingTargetOrientedEndpointPair q a b =
      (P 1, P 3)
  by_cases hs :
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = P 1
  · have hb : b = 0 := by
      simp [b, mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation, a, P, hs]
    simp only [closeSwitchingTargetOrientedEndpointPair, ite_eq_left hb]
    change
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a,
        q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)) =
      (P 1, P 3)
    rw [hs, hqP1]
  · have ha2 :
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = q.1.1 (P 1) :=
      hspec.resolve_left hs
    have hqq : q.1.1 (q.1.1 (P 1)) = P 1 := q.1.property.1 _
    have hb : b ≠ 0 := by
      simp [b, mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation, a, P, hs]
    simp only [closeSwitchingTargetOrientedEndpointPair, ite_eq_right hb]
    change
      (q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a),
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a) =
      (P 1, P 3)
    rw [ha2, hqq, hqP1]

/-- The point map of the target choice of an incidence is the source point map with endpoints
swapped (`closeSwitchingSwapEndpoints`). -/
theorem mckayWormaldLoopCloseSwitchingIncidenceTargetPointMap_eq_swap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidence L H k i) :
    mckayWormaldLoopCloseSwitchingTargetPointMap
        (mckayWormaldLoopCloseSwitchingIncidenceTargetChoice hKsupport z).1
        (mckayWormaldLoopCloseSwitchingIncidenceTargetChoice hKsupport z).2 =
      closeSwitchingSwapEndpoints
        (mckayWormaldLoopCloseSwitchingSourcePointMap z.1) := by
  let P := mckayWormaldLoopCloseSwitchingSourcePointMap z.1
  let q := mckayWormaldLoopCloseSwitchingIncidenceTargetPairing z
  let x := mckayWormaldLoopCloseSwitchingIncidenceTargetLoopChoice z
  let a := mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOccurrence hKsupport z
  let b := mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientation hKsupport z
  have hloop := mckayWormaldLoopCloseSwitchingIncidenceTargetOrientedLoopPair_eq_sourcePair z
  have hloop' :
      mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q x.1 x.2 =
        (P 0, P 2) := by
    simpa [P, q, x] using hloop
  have houtside :=
    mckayWormaldLoopCloseSwitchingIncidenceTargetOutsideOrientedEndpointPair_eq_sourcePair
      hKsupport z
  have houtside' :
      closeSwitchingTargetOrientedEndpointPair q a b =
        (P 1, P 3) := by
    simpa [P, q, x, a, b] using houtside
  change mckayWormaldLoopCloseSwitchingTargetPointMap q
      ⟨x.1, ⟨⟨a, b⟩, x.2⟩⟩ = closeSwitchingSwapEndpoints P
  funext t
  fin_cases t
  · change
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q x.1 x.2).1 = P 0
    exact congrArg Prod.fst hloop'
  · change
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q x.1 x.2).2 = P 2
    exact congrArg Prod.snd hloop'
  · change (closeSwitchingTargetOrientedEndpointPair q a b).1 = P 1
    exact congrArg Prod.fst houtside'
  · change (closeSwitchingTargetOrientedEndpointPair q a b).2 = P 3
    exact congrArg Prod.snd houtside'

/-- The target choice of an unordered incidence, computed at its underlying ordered incidence. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) :
    Σ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
      mckayWormaldLoopCloseSwitchingTargetChoice i q :=
  mckayWormaldLoopCloseSwitchingIncidenceTargetChoice hKsupport
    (mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying z)

/-- The unordered target choice of an unordered incidence: its target choice, normalized under
the orientation toggle. -/
noncomputable def mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) :
    mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma L H k i :=
  ⟨(mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice hKsupport z).1,
    mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i
      (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice hKsupport z).1
      (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice hKsupport z).2⟩

theorem mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetPointMap_eq_swap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) :
    mckayWormaldLoopCloseSwitchingTargetPointMap
        (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice hKsupport z).1
        (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice hKsupport z).2 =
      closeSwitchingSwapEndpoints
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z.1)) := by
  simpa [mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice,
    mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying] using
    mckayWormaldLoopCloseSwitchingIncidenceTargetPointMap_eq_swap hKsupport
      (mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying z)

theorem mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered_sourcePointMap_eq_or_newIndex
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (z w : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i)
    (h :
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered
          hKsupport z =
        mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered
          hKsupport w) :
    mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z.1) =
        mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative w.1) ∨
      mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z.1) =
        mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative w.1) ∘
            closeSwitchingNewIndex := by
  have hSigma := Sigma.ext_iff.mp h
  have hnormalize_cases {q r : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k}
      (e : q = r)
      (x : mckayWormaldLoopCloseSwitchingTargetChoice i q)
      (y : mckayWormaldLoopCloseSwitchingTargetChoice i r)
      (hn :
        HEq
          (mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i q x)
          (mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i r y)) :
      cast (congrArg (mckayWormaldLoopCloseSwitchingTargetChoice i) e) x = y ∨
        cast (congrArg (mckayWormaldLoopCloseSwitchingTargetChoice i) e) x =
          mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i r y := by
    cases e
    apply mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize_eq_or_toggle
    exact eq_of_heq hn
  have hpoint_cases {q r : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k}
      (e : q = r)
      (x : mckayWormaldLoopCloseSwitchingTargetChoice i q)
      (y : mckayWormaldLoopCloseSwitchingTargetChoice i r)
      (hxy :
        cast (congrArg (mckayWormaldLoopCloseSwitchingTargetChoice i) e) x = y ∨
          cast (congrArg (mckayWormaldLoopCloseSwitchingTargetChoice i) e) x =
            mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i r y) :
      mckayWormaldLoopCloseSwitchingTargetPointMap q x =
          mckayWormaldLoopCloseSwitchingTargetPointMap r y ∨
        mckayWormaldLoopCloseSwitchingTargetPointMap q x =
          mckayWormaldLoopCloseSwitchingTargetPointMap r y ∘
            closeSwitchingOldIndex := by
    cases e
    rcases hxy with hxy | hxy
    · left
      simpa using congrArg (mckayWormaldLoopCloseSwitchingTargetPointMap q) hxy
    · right
      calc
        mckayWormaldLoopCloseSwitchingTargetPointMap q x =
            mckayWormaldLoopCloseSwitchingTargetPointMap q
              (mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle i q y) := by
          congr
        _ = mckayWormaldLoopCloseSwitchingTargetPointMap q y ∘
              closeSwitchingOldIndex :=
          mckayWormaldLoopCloseSwitchingTargetChoiceLoopToggle_pointMap_eq_oldPair i q y
  let sz := mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z.1
  let sw := mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative w.1
  let Pz := mckayWormaldLoopCloseSwitchingSourcePointMap sz
  let Pw := mckayWormaldLoopCloseSwitchingSourcePointMap sw
  let qz := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport z).1
  let qw := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport w).1
  let xz := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport z).2
  let xw := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport w).2
  have hq : qz = qw := hSigma.1
  have hn : HEq
      (mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i qz xz)
      (mckayWormaldLoopCloseSwitchingTargetChoiceLoopNormalize i qw xw) := by
    exact hSigma.2
  have htargetMap := hpoint_cases hq xz xw (hnormalize_cases hq xz xw hn)
  have htransportz :
      mckayWormaldLoopCloseSwitchingTargetPointMap qz xz =
        closeSwitchingSwapEndpoints Pz := by
    simpa [qz, xz, Pz, sz,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying] using
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetPointMap_eq_swap
        hKsupport z
  have htransportw :
      mckayWormaldLoopCloseSwitchingTargetPointMap qw xw =
        closeSwitchingSwapEndpoints Pw := by
    simpa [qw, xw, Pw, sw,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying] using
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetPointMap_eq_swap
        hKsupport w
  have hswap_eq_iff (P Q : Fin 4 → mckayWormaldPort k)
      (heq : closeSwitchingSwapEndpoints P = closeSwitchingSwapEndpoints Q) :
      P = Q := by
    funext t
    have ht := congrFun heq (closeSwitchingSwapIndex t)
    fin_cases t <;>
      simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using ht
  have hswap_new_iff (P Q : Fin 4 → mckayWormaldPort k)
      (heq : closeSwitchingSwapEndpoints P =
        closeSwitchingSwapEndpoints Q ∘ closeSwitchingOldIndex) :
      P = Q ∘ closeSwitchingNewIndex := by
    funext t
    have ht := congrFun heq (closeSwitchingSwapIndex t)
    fin_cases t <;>
      simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex,
        closeSwitchingOldIndex, closeSwitchingNewIndex] using ht
  rcases htargetMap with htargetMap | htargetMap
  · left
    exact hswap_eq_iff Pz Pw (by
      calc
        closeSwitchingSwapEndpoints Pz =
            mckayWormaldLoopCloseSwitchingTargetPointMap qz xz :=
          htransportz.symm
        _ = mckayWormaldLoopCloseSwitchingTargetPointMap qw xw := htargetMap
        _ = closeSwitchingSwapEndpoints Pw := htransportw)
  · right
    exact hswap_new_iff Pz Pw (by
      calc
        closeSwitchingSwapEndpoints Pz =
            mckayWormaldLoopCloseSwitchingTargetPointMap qz xz :=
          htransportz.symm
        _ = mckayWormaldLoopCloseSwitchingTargetPointMap qw xw ∘
              closeSwitchingOldIndex := htargetMap
        _ = closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex := by
          rw [htransportw])

theorem mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered_injective
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L) :
    Function.Injective (fun z : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i =>
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered
        hKsupport z) := by
  intro z w hzw
  have hsourceMap :=
    mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered_sourcePointMap_eq_or_newIndex
      hKsupport z w hzw
  let sz := mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative z.1
  let sw := mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative w.1
  let Pz := mckayWormaldLoopCloseSwitchingSourcePointMap sz
  let Pw := mckayWormaldLoopCloseSwitchingSourcePointMap sw
  let pz := sz.1
  let pw := sw.1
  let qz := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport z).1
  let qw := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport w).1
  let xz := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport z).2
  let xw := (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice
    hKsupport w).2
  have hSigma := Sigma.ext_iff.mp hzw
  have hq : qz = qw := hSigma.1
  have hPz : Function.Injective Pz := by
    simpa [Pz, sz] using Classical.choose z.2
  have holdz : ∀ t, pz.1.1 (Pz t) = Pz (closeSwitchingOldIndex t) := by
    simpa [Pz, pz, sz] using
      mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw sz
  have hforwardz :
      closeSwitchingOnMap pz.1 Pz hPz holdz = qz.1 := by
    symm
    simpa [qz, Pz, pz, sz,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying] using
      mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec
        (mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying z)
  obtain ⟨hPz', holdz', hsourcez⟩ :=
    closeSwitchingOnMap_swap_inverse pz.1 Pz hPz holdz
  have holdzq : ∀ t,
      qz.1.1 (closeSwitchingSwapEndpoints Pz t) =
        closeSwitchingSwapEndpoints Pz (closeSwitchingOldIndex t) := by
    intro t
    rw [← hforwardz]
    exact holdz' t
  have houterz :
      closeSwitchingOnMap
          (closeSwitchingOnMap pz.1 Pz hPz holdz)
          (closeSwitchingSwapEndpoints Pz) hPz' holdz' =
        closeSwitchingOnMap qz.1
          (closeSwitchingSwapEndpoints Pz) hPz' holdzq := by
    apply Subtype.ext
    change closeSwitchingMateOnMap
        (closeSwitchingOnMap pz.1 Pz hPz holdz)
          (closeSwitchingSwapEndpoints Pz) =
      closeSwitchingMateOnMap qz.1 (closeSwitchingSwapEndpoints Pz)
    rw [hforwardz]
  have hsourcez' :
      pz.1 = closeSwitchingOnMap qz.1
          (closeSwitchingSwapEndpoints Pz) hPz' holdzq :=
    hsourcez.trans houterz
  have hPw : Function.Injective Pw := by
    simpa [Pw, sw] using Classical.choose w.2
  have holdw : ∀ t, pw.1.1 (Pw t) = Pw (closeSwitchingOldIndex t) := by
    simpa [Pw, pw, sw] using
      mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw sw
  have hforwardw :
      closeSwitchingOnMap pw.1 Pw hPw holdw = qw.1 := by
    symm
    simpa [qw, Pw, pw, sw,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceTargetChoice,
      mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying] using
      mckayWormaldLoopCloseSwitchingIncidenceTargetPairing_spec
        (mckayWormaldLoopCloseSwitchingIncidenceUnorderedUnderlying w)
  obtain ⟨hPw', holdw', hsourcew⟩ :=
    closeSwitchingOnMap_swap_inverse pw.1 Pw hPw holdw
  have holdwq : ∀ t,
      qw.1.1 (closeSwitchingSwapEndpoints Pw t) =
        closeSwitchingSwapEndpoints Pw (closeSwitchingOldIndex t) := by
    intro t
    rw [← hforwardw]
    exact holdw' t
  have houterw :
      closeSwitchingOnMap
          (closeSwitchingOnMap pw.1 Pw hPw holdw)
          (closeSwitchingSwapEndpoints Pw) hPw' holdw' =
        closeSwitchingOnMap qw.1
          (closeSwitchingSwapEndpoints Pw) hPw' holdwq := by
    apply Subtype.ext
    change closeSwitchingMateOnMap
        (closeSwitchingOnMap pw.1 Pw hPw holdw)
          (closeSwitchingSwapEndpoints Pw) =
      closeSwitchingMateOnMap qw.1 (closeSwitchingSwapEndpoints Pw)
    rw [hforwardw]
  have hsourcew' :
      pw.1 = closeSwitchingOnMap qw.1
          (closeSwitchingSwapEndpoints Pw) hPw' holdwq :=
    hsourcew.trans houterw
  have hclose_congr
      (q r : FinitePairingOn (mckayWormaldPort k))
      (P Q : Fin 4 → mckayWormaldPort k)
      (hq : q = r) (hP : P = Q)
      (hqP : Function.Injective P)
      (hqold : ∀ t, q.1 (P t) = P (closeSwitchingOldIndex t))
      (hrQ : Function.Injective Q)
      (hrold : ∀ t, r.1 (Q t) = Q (closeSwitchingOldIndex t)) :
      closeSwitchingOnMap q P hqP hqold =
        closeSwitchingOnMap r Q hrQ hrold := by
    cases hq
    cases hP
    rfl
  have hinner :
      closeSwitchingOnMap pz.1 Pz hPz holdz =
        closeSwitchingOnMap pw.1 Pw hPw holdw := by
    calc
      closeSwitchingOnMap pz.1 Pz hPz holdz = qz.1 := hforwardz
      _ = qw.1 := congrArg Subtype.val hq
      _ = closeSwitchingOnMap pw.1 Pw hPw holdw := hforwardw.symm
  rcases hsourceMap with hmap | hmap
  · have hswap : closeSwitchingSwapEndpoints Pz =
        closeSwitchingSwapEndpoints Pw := by
      exact congrArg closeSwitchingSwapEndpoints hmap
    have houter :
        closeSwitchingOnMap qz.1 (closeSwitchingSwapEndpoints Pz)
            hPz' holdzq =
          closeSwitchingOnMap qw.1 (closeSwitchingSwapEndpoints Pw)
            hPw' holdwq :=
      hclose_congr (q := qz.1) (r := qw.1)
        (P := closeSwitchingSwapEndpoints Pz)
        (Q := closeSwitchingSwapEndpoints Pw)
        (hq := congrArg Subtype.val hq) (hP := hswap)
        hPz' holdzq hPw' holdwq
    have hsourcePairing : pz.1 = pw.1 := by
      calc
        pz.1 = closeSwitchingOnMap qz.1
            (closeSwitchingSwapEndpoints Pz) hPz' holdzq := hsourcez'
        _ = closeSwitchingOnMap qw.1
            (closeSwitchingSwapEndpoints Pw) hPw' holdwq := houter
        _ = pw.1 := hsourcew'.symm
    have hp : pz = pw := by
      apply Subtype.ext
      exact hsourcePairing
    have hsource : z.1 = w.1 := by
      have hgraph : z.1.1 = w.1.1 := by
        simpa [pz, pw, sz, sw,
          mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative] using hp
      have hordered_transport {p r : mckayWormaldGraphClass L H k}
          (e : p = r)
          (x : mckayWormaldLoopCloseSwitchingSourcePair p i)
          (y : mckayWormaldLoopCloseSwitchingSourcePair r i)
          (hx : x.1.1.1.1 = y.1.1.1.1)
          (hy : x.1.2.1.1 = y.1.2.1.1) : HEq x y := by
        cases e
        apply heq_of_eq
        apply Subtype.ext
        apply Prod.ext
        · apply Subtype.ext
          apply Subtype.ext
          exact hx
        · apply Subtype.ext
          apply Subtype.ext
          exact hy
      have hunordered_transport {p r : mckayWormaldGraphClass L H k}
          (e : p = r)
          (x : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i)
          (y : mckayWormaldLoopCloseSwitchingSourcePairUnordered r i)
          (hxy : HEq x.1 y.1) : HEq x y := by
        cases e
        apply heq_of_eq
        apply Subtype.ext
        exact eq_of_heq hxy
      have hres : HEq z.1.2 w.1.2 := by
        apply hunordered_transport hgraph
        apply hordered_transport hgraph
        · have h0 := congrFun hmap 0
          simpa [Pz, Pw, sz, sw,
            mckayWormaldLoopCloseSwitchingSourcePointMap,
            mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative] using h0
        · have h2 := congrFun hmap 2
          simpa [Pz, Pw, sz, sw,
            mckayWormaldLoopCloseSwitchingSourcePointMap,
            mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative] using h2
      exact Sigma.ext hgraph hres
    exact Subtype.ext hsource
  · have hswap : closeSwitchingSwapEndpoints Pz =
        closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex := by
      dsimp [Pz, Pw]
      rw [hmap]
      funext t
      fin_cases t <;> rfl
    have hPcomp : Function.Injective
        (closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex) := by
      intro a b hab
      apply Function.Involutive.injective closeSwitchingOldIndex_involutive
      apply hPw'
      exact hab
    have holdcomp : ∀ t,
        qw.1.1 ((closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex) t) =
          (closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex)
            (closeSwitchingOldIndex t) := by
      intro t
      change qw.1.1 (closeSwitchingSwapEndpoints Pw
          (closeSwitchingOldIndex t)) =
        closeSwitchingSwapEndpoints Pw
          (closeSwitchingOldIndex (closeSwitchingOldIndex t))
      exact holdwq (closeSwitchingOldIndex t)
    have houter_reparam :
        closeSwitchingOnMap qw.1
            (closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex)
            hPcomp holdcomp =
          closeSwitchingOnMap qw.1
            (closeSwitchingSwapEndpoints Pw) hPw' holdwq := by
      apply Subtype.ext
      exact closeSwitchingOnMap_reparam_oldIndex qw.1
        (closeSwitchingSwapEndpoints Pw) hPw' holdwq hPcomp holdcomp
    have houter :
        closeSwitchingOnMap qz.1 (closeSwitchingSwapEndpoints Pz)
            hPz' holdzq =
          closeSwitchingOnMap qw.1 (closeSwitchingSwapEndpoints Pw)
            hPw' holdwq := by
      calc
        closeSwitchingOnMap qz.1 (closeSwitchingSwapEndpoints Pz)
              hPz' holdzq =
            closeSwitchingOnMap qw.1
              (closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex)
              hPcomp holdcomp :=
          hclose_congr (q := qz.1) (r := qw.1)
            (P := closeSwitchingSwapEndpoints Pz)
            (Q := closeSwitchingSwapEndpoints Pw ∘ closeSwitchingOldIndex)
            (hq := congrArg Subtype.val hq) (hP := hswap)
            hPz' holdzq hPcomp holdcomp
        _ = closeSwitchingOnMap qw.1
              (closeSwitchingSwapEndpoints Pw) hPw' holdwq := houter_reparam
    have hsourcePairing : pz.1 = pw.1 := by
      calc
        pz.1 = closeSwitchingOnMap qz.1
            (closeSwitchingSwapEndpoints Pz) hPz' holdzq := hsourcez'
        _ = closeSwitchingOnMap qw.1
            (closeSwitchingSwapEndpoints Pw) hPw' holdwq := houter
        _ = pw.1 := hsourcew'.symm
    have hp : pz = pw := by
      apply Subtype.ext
      exact hsourcePairing
    have hgraph : z.1.1 = w.1.1 := by
      simpa [pz, pw, sz, sw,
        mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative] using hp
    have hlower_not_swap {p r : mckayWormaldGraphClass L H k}
        (e : p = r)
        (x : mckayWormaldLoopCloseSwitchingSourcePairUnordered p i)
        (y : mckayWormaldLoopCloseSwitchingSourcePairUnordered r i)
        (hx : x.1.1.1.1.1 = y.1.1.2.1.1)
        (hy : x.1.1.2.1.1 = y.1.1.1.1.1) : False := by
      cases e
      let R := mckayWormaldResidualCellPortFiber p i
      let f : {xy : R × R // xy.1 ≠ xy.2} →
          {xy : R × R // xy.1 ≠ xy.2} := fun xy =>
        ⟨(xy.1.2, xy.1.1), Ne.symm xy.2⟩
      have hinv : Function.Involutive f := by
        intro xy
        apply Subtype.ext
        rfl
      have hne : x.1 ≠ f y.1 := by
        simpa [f, R, mckayWormaldLoopCloseSwitchingSourcePairUnordered] using
          (mckayWormaldLowerOrbit_val_ne_f f hinv x y)
      apply hne
      apply Subtype.ext
      apply Prod.ext
      · apply Subtype.ext
        apply Subtype.ext
        exact hx
      · apply Subtype.ext
        apply Subtype.ext
        exact hy
    apply False.elim
    exact hlower_not_swap hgraph z.1.2 w.1.2 (by
      have h0 := congrFun hmap 0
      simpa [Pz, Pw, sz, sw,
        mckayWormaldLoopCloseSwitchingSourcePointMap,
        mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative,
        closeSwitchingNewIndex, Function.comp_apply] using h0) (by
      have h2 := congrFun hmap 2
      simpa [Pz, Pw, sz, sw,
        mckayWormaldLoopCloseSwitchingSourcePointMap,
        mckayWormaldLoopCloseSwitchingSourceChoiceUnorderedRepresentative,
        closeSwitchingNewIndex, Function.comp_apply] using h2)

/-- The unordered target choices number exactly
`2 (μ_H(ii) + 1) (N / 2 - e(H + ii)) · |C(L, H + ii)|`, where `N` is the number of ports; this is
the count in Lemma 3.4. -/
theorem mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma_card {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L) :
    Fintype.card
        (mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma L H k i) =
      2 * (H.multiplicity i i + 1) *
        (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) *
        Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) := by
  have hqcard (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
      Fintype.card (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q) =
        2 * (H.multiplicity i i + 1) *
          (Fintype.card (mckayWormaldPort k) / 2 -
            mckayWormaldMultigraphEdgeCount
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) := by
    have hfull := mckayWormaldLoopCloseSwitchingTargetChoice_card i q hKsupport
    have htwo := mckayWormaldLoopCloseSwitchingTargetChoiceUnordered_card_mul_two i q
    have hocc : Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) =
        Fintype.card (mckayWormaldPort k) / 2 := by
      have h := pairingEdgeOccurrence_card_mul_two q.1
      omega
    rw [hocc] at hfull
    ring_nf at hfull htwo ⊢
    omega
  unfold mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma
  rw [Fintype.card_sigma]
  calc
    (∑ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
        Fintype.card (mckayWormaldLoopCloseSwitchingTargetChoiceUnordered i q)) =
      ∑ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
        2 * (H.multiplicity i i + 1) *
          (Fintype.card (mckayWormaldPort k) / 2 -
            mckayWormaldMultigraphEdgeCount
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact hqcard q
    _ = Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) *
        (2 * (H.multiplicity i i + 1) *
          (Fintype.card (mckayWormaldPort k) / 2 -
            mckayWormaldMultigraphEdgeCount
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)))) := by
      simp [Finset.sum_const]
    _ = 2 * (H.multiplicity i i + 1) *
        (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) *
        Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) := by
      ring

/-- Lemma 3.4 of McKay's paper for a loop: the unordered incidences inject into the unordered target
choices, so there are at most `2 (μ_H(ii) + 1) (N / 2 - e(H + ii)) · |C(L, H + ii)|` of them, where
`N` is the number of ports. -/
theorem mckayWormaldLoopCloseSwitchingIncidenceUnordered_card_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L) :
    Fintype.card (mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) ≤
      2 * (H.multiplicity i i + 1) *
        (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) *
        Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) := by
  calc
    Fintype.card (mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) ≤
        Fintype.card
          (mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma L H k i) :=
      Fintype.card_le_of_injective
        (fun z : mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i =>
          mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered
            hKsupport z)
        (mckayWormaldLoopCloseSwitchingIncidenceUnorderedTargetChoiceUnordered_injective
          hKsupport)
    _ = 2 * (H.multiplicity i i + 1) *
        (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) *
        Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :=
      mckayWormaldLoopCloseSwitchingTargetChoiceUnorderedSigma_card
        L H k i hKsupport

set_option maxHeartbeats 1000000 in
/-- The one-loop case of Theorem 3.6 of McKay's paper: if `e(H) + Δ' < M` and `C(L, H)` is
nonempty, then `|C(L, H + ii)| / |C(L, H)|` is at least
`choose (k i - h i) 2 · (1 - Δ / (2 (M - e(H) - Δ'))) / (2 (μ_H(ii) + 1) (M - e(H) - 1))`.
The proof combines the Lemma 3.5 lower bound on the incidences with the Lemma 3.4 upper bound. -/
theorem mckayWormaldGraphClass_add_singleLoop_normalized_ratio_ge_lemma35
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hden : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) /
      ((2 * (H.multiplicity i i + 1) *
        (M - mckayWormaldMultigraphEdgeCount H - 1) : ℕ) : ℝ)) ≤
      (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
  have hDeltaPrime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    omega
  have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount H - 1 := by
    omega
  have hhalf : Fintype.card (mckayWormaldPort k) / 2 = M := by
    rw [hport]
    omega
  have hsingle :
      mckayWormaldMultigraphEdgeCount (closeSwitchingSingleEdge i i) = 1 := by
    unfold mckayWormaldMultigraphEdgeCount
    have hloop :
        (∑ v : Fin n, (closeSwitchingSingleEdge i i).multiplicity v v) = 1 := by
      rw [Finset.sum_eq_single i]
      · simp [closeSwitchingSingleEdge]
      · intro v hv hvi
        simp [closeSwitchingSingleEdge, hvi]
      · intro hnot
        exact (hnot (by simp)).elim
    have hupper :
        (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
          (closeSwitchingSingleEdge i i).multiplicity u v) = 0 := by
      apply Fintype.sum_eq_zero
      intro u
      rw [Finset.sum_eq_zero]
      intro v hv
      have huv : u < v := Finset.mem_Ioi.mp hv
      have hnot : ¬ ((u = i ∧ v = i) ∨ (u = i ∧ v = i)) := by
        intro h
        rcases h with ⟨hui, hvi⟩ | ⟨hui, hvi⟩
        · exact (ne_of_lt huv) (hui.trans hvi.symm)
        · exact (ne_of_lt huv) (hui.trans hvi.symm)
      change (if (u = i ∧ v = i) ∨ (u = i ∧ v = i) then 1 else 0) = 0
      rw [ite_eq_right hnot]
    rw [hloop, hupper]
  have hupper := mckayWormaldLoopCloseSwitchingIncidenceUnordered_card_le
    L H k i hKsupport
  rw [hhalf, mckayWormaldMultigraphEdgeCount_add, hsingle] at hupper
  have hupperR :
      (Fintype.card (mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) : ℝ) ≤
        (2 : ℝ) * ((H.multiplicity i i + 1 : ℕ) : ℝ) *
          ((M - mckayWormaldMultigraphEdgeCount H - 1 : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) := by
    exact_mod_cast hupper
  have hlower := mckayWormaldLoopCloseSwitchingIncidenceUnordered_card_ge_lemma35_loop
    (i := i) hHsupport M hport hg hden
  have hsourceR :
      (0 : ℝ) < (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  have hdenNat :
      0 < 2 * (H.multiplicity i i + 1) *
        (M - mckayWormaldMultigraphEdgeCount H - 1) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hremaining
  have hdenR :
      (0 : ℝ) <
        ((2 * (H.multiplicity i i + 1) *
          (M - mckayWormaldMultigraphEdgeCount H - 1) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  apply (div_le_div_iff₀ hdenR hsourceR).2
  calc
    (((Nat.choose (k i - mckayWormaldMultigraphDegree H i) 2 : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ)) ≤
      (Fintype.card (mckayWormaldLoopCloseSwitchingIncidenceUnordered L H k i) : ℝ) :=
      hlower
    _ ≤ (2 : ℝ) * ((H.multiplicity i i + 1 : ℕ) : ℝ) *
          ((M - mckayWormaldMultigraphEdgeCount H - 1 : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) := hupperR
    _ =
        (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) *
          ((2 * (H.multiplicity i i + 1) *
            (M - mckayWormaldMultigraphEdgeCount H - 1) : ℕ) : ℝ) := by
      push_cast
      ring

end
end
end Games.FeigeKilian
