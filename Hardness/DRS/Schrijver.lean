import Hardness.DRS.Cycle
import Hardness.DRS.CyclicStable

/-!
# Schrijver's theorem, the half of it that [DRS05, §2] uses

[DRS05] is Dinur–Regev–Smyth, *The Hardness of 3-Uniform Hypergraph Coloring*.  Its Lemma 2.2
is proved from the chromatic number of the *Schrijver graph*

> `χ(SG(n,s,π)) = n - 2s + 2`   [Schrijver 1978],

a strengthening of the Lovász–Kneser theorem `χ(KG(n,s)) = n - 2s + 2` [Lovász 1978].  Only the
**lower** bound is used, and only in the following combinatorial form: a palette of
`n - 2s + 1` colours — one colour short of the chromatic number — always leaves a monochromatic
edge of `SG(n,s,π)`, i.e. two disjoint stable `s`-sets of the same colour.

That lower bound is *proved* here, by Meunier's short combinatorial argument, from the octahedral
Tucker lemma `Hardness.DRS.octahedral_tucker`.  The combinatorial half of the argument is in
`Hardness.DRS.CyclicStable`; this file only transports its conclusion
`Hardness.DRS.no_proper_cyclicStable_colouring`, stated about positions `{0, …, k-1}`,
along `i ↦ (i : ZMod k)` to the cycle `ZMod k`, where `Hardness.DRS.Cycle` defines stability.

References:
* A. Schrijver, *Vertex-critical subgraphs of Kneser graphs*, Nieuw Archief voor Wiskunde (3)
  **26**(3):454–461, 1978.
* L. Lovász, *Kneser's conjecture, chromatic number, and homotopy*, J. Combin. Theory Ser. A
  **25**(3):319–324, 1978.
* F. Meunier, *The chromatic number of almost stable Kneser hypergraphs*, J. Combin. Theory
  Ser. A **118**(6):1820–1828, 2011, §4.

## Reading the statement

`schrijver_lower_bound` is exactly `χ(SG(k, r, id)) > k - 2r + 1`, stated at the critical palette
size `k - 2 * r + 1`; `exists_monochromatic_stable_pair` is the monotone consequence for
any palette of at most that many colours, which is the form used in `Hardness.DRS.Kneser`.

Example: for `k = 5`, `r = 2` the palette has `2` colours and the stable
`2`-subsets of the `5`-cycle form a `5`-cycle, whose chromatic number is indeed `3`.  Since
`r ≥ 1` the two sets produced are disjoint and nonempty, hence distinct: an edge.
-/

namespace Hardness.DRS

open Finset

/-! ### Positions and the cycle -/

variable {k : ℕ}

/-- Positions `{0, …, n-1}` read as elements of the cycle `ZMod n`. -/
def toCycle (n : ℕ) (S : Finset ℕ) : Finset (ZMod n) :=
  Finset.image (fun i : ℕ => (i : ZMod n)) S

theorem natCast_injOn_range (n : ℕ) :
    Set.InjOn (fun i : ℕ => (i : ZMod n)) (Finset.range n) := by
  intro a ha b hb hab
  simp only [Finset.coe_range, Set.mem_Iio] at ha hb
  have hv := congrArg ZMod.val hab
  rwa [ZMod.val_natCast_of_lt ha, ZMod.val_natCast_of_lt hb] at hv

theorem card_toCycle {S : Finset ℕ} (h : S ⊆ Finset.range k) : (toCycle k S).card = S.card :=
  Finset.card_image_of_injOn ((natCast_injOn_range k).mono (Finset.coe_subset.2 h))

/-- A cyclically stable set of positions becomes a stable subset of the cycle.  The wrap-around
clause of `CyclicStable` is exactly what makes `k - 1` and `0` non-adjacent here. -/
theorem isStable_toCycle {S : Finset ℕ} (hsub : S ⊆ Finset.range k) (hS : CyclicStable k S) :
    IsStable (toCycle k S) := by
  intro i hi hi'
  simp only [toCycle, Finset.mem_image] at hi hi'
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, hb'⟩ := hi'
  have han : a < k := Finset.mem_range.1 (hsub ha)
  have hbn : b < k := Finset.mem_range.1 (hsub hb)
  have hcast : ((a + 1 : ℕ) : ZMod k) = (b : ZMod k) := by push_cast; exact hb'.symm
  rcases Nat.lt_or_ge (a + 1) k with hlt | hge
  · have hab : a + 1 = b := by
      have hv := congrArg ZMod.val hcast
      rwa [ZMod.val_natCast_of_lt hlt, ZMod.val_natCast_of_lt hbn] at hv
    exact hS.1 a ha (hab ▸ hb)
  · have hak : a + 1 = k := by omega
    have hb0 : b = 0 := by
      rw [hak, ZMod.natCast_self] at hcast
      have hv := congrArg ZMod.val hcast.symm
      rwa [ZMod.val_natCast_of_lt hbn, ZMod.val_zero] at hv
    have hak' : a = k - 1 := by omega
    exact hS.2 (hb0 ▸ hb) (hak' ▸ ha)

theorem disjoint_toCycle {S T : Finset ℕ} (hS : S ⊆ Finset.range k) (hT : T ⊆ Finset.range k)
    (h : Disjoint S T) : Disjoint (toCycle k S) (toCycle k T) := by
  rw [Finset.disjoint_left]
  intro i hi hi'
  simp only [toCycle, Finset.mem_image] at hi hi'
  obtain ⟨a, ha, rfl⟩ := hi
  obtain ⟨b, hb, hb'⟩ := hi'
  have han : a < k := Finset.mem_range.1 (hS ha)
  have hbn : b < k := Finset.mem_range.1 (hT hb)
  have hab : b = a := by
    have hv := congrArg ZMod.val hb'
    rwa [ZMod.val_natCast_of_lt hbn, ZMod.val_natCast_of_lt han] at hv
  exact (Finset.disjoint_left.1 h ha) (hab ▸ hb)

theorem mem_stableSubsets_toCycle [NeZero k] {r : ℕ} {S : Finset ℕ} (hsub : S ⊆ Finset.range k)
    (hst : CyclicStable k S) (hcard : S.card = r) : toCycle k S ∈ stableSubsets k r :=
  mem_stableSubsets.2 ⟨by rw [card_toCycle hsub, hcard], isStable_toCycle hsub hst⟩

/-! ### Schrijver's lower bound -/

/-- **Schrijver 1978, lower bound.**  `χ(SG(k, r, id)) ≥ k - 2r + 2`: any colouring of the
stable `r`-subsets of the `k`-cycle by `k - 2r + 1` colours has a monochromatic edge, i.e. two
*disjoint* stable `r`-subsets of the same colour.

Proved from `Hardness.DRS.no_proper_cyclicStable_colouring`, i.e. ultimately from the octahedral
Tucker lemma `Hardness.DRS.octahedral_tucker`, by Meunier's argument (module
`Hardness.DRS.CyclicStable`). -/
theorem schrijver_lower_bound {k r : ℕ} [NeZero k] (hr : 1 ≤ r) (h2r : 2 * r ≤ k)
    (f : Finset (ZMod k) → Fin (k - 2 * r + 1)) :
    ∃ T₁ ∈ stableSubsets k r, ∃ T₂ ∈ stableSubsets k r, Disjoint T₁ T₂ ∧ f T₁ = f T₂ := by
  classical
  by_contra hcon
  push Not at hcon
  refine no_proper_cyclicStable_colouring hr h2r (fun S => (f (toCycle k S)).val) ?_ ?_
  · intro S
    have := (f (toCycle k S)).isLt
    omega
  · intro S T hS hT hSst hTst hScard hTcard hdisj hval
    exact hcon _ (mem_stableSubsets_toCycle hS hSst hScard) _
      (mem_stableSubsets_toCycle hT hTst hTcard) (disjoint_toCycle hS hT hdisj)
      (Fin.val_injective hval)

/-! ### `decide`-checks: the conclusion is true, and the palette size is critical

`SG(5, 2)` is the `5`-cycle, whose chromatic number is `3 = 5 - 2*2 + 2`.  So a palette of
`2 = 5 - 2*2 + 1` colours must repeat on an edge, and a palette of `3` need not: the statement
proved above is true at `(k, r) = (5, 2)` and would be false with one more colour.  Note that
`Disjoint S S` fails for these `S` (they have `2` elements), so the pair produced is an edge,
not a vertex paired with itself. -/

example : ∀ g : {S // S ∈ stableSubsets 5 2} → Fin 2,
    ∃ S T : {S // S ∈ stableSubsets 5 2}, Disjoint S.1 T.1 ∧ g S = g T := by decide

example : ¬ (∀ g : {S // S ∈ stableSubsets 5 2} → Fin 3,
    ∃ S T : {S // S ∈ stableSubsets 5 2}, Disjoint S.1 T.1 ∧ g S = g T) := by decide

/-- The form of Schrijver's lower bound used in `Hardness.DRS.Kneser`: *at most* `k - 2r + 1`
colours still force a monochromatic edge.  Proved from `schrijver_lower_bound` by padding the
palette. -/
theorem exists_monochromatic_stable_pair {k r c : ℕ} [NeZero k] (hr : 1 ≤ r) (hc : 0 < c)
    (hck : c + 2 * r ≤ k + 1) (f : Finset (ZMod k) → Fin c) :
    ∃ T₁ ∈ stableSubsets k r, ∃ T₂ ∈ stableSubsets k r, Disjoint T₁ T₂ ∧ f T₁ = f T₂ := by
  have h2r : 2 * r ≤ k := by omega
  have hle : c ≤ k - 2 * r + 1 := by omega
  obtain ⟨T₁, hT₁, T₂, hT₂, hdisj, hcol⟩ :=
    schrijver_lower_bound hr h2r (fun S => (f S).castLE hle)
  exact ⟨T₁, hT₁, T₂, hT₂, hdisj, by simpa [Fin.ext_iff] using hcol⟩

end Hardness.DRS
