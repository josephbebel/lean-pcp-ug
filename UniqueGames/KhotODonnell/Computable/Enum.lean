import UniqueGames.KhotODonnell.Construction.NegProbOp

/-!
# Explicit witnesses for `OuterAux`: the cyclic enumeration and the edge permutations

In the Khot–O'Donnell reduction, `UniqueGames.KhotODonnell.outerAux` (in
`UniqueGames.KhotODonnell.Construction.NegProbOp`) is selected by `Classical.choice` from
`nonempty_outerAux`, so its seven fields are not given by formulas. This file gives explicit
computable formulas for those fields and proves for them the specifications that
`nonempty_outerAux` establishes.

## The cyclic enumeration (`enum`)

`enum` is the cyclic map `k ↦ k % d` composed with an enumeration of the target multiset. The
existential statements in `UniqueGames.KhotODonnell.Reduction.Regularize` and
`UniqueGames.KhotODonnell.Reduction.RegularizeWeighted` go through `Finset.equivFin`, which is
noncomputable in mathlib. This file gives the same chain as definitions:

| existential | `def` | `_spec` |
|---|---|---|
| `exists_approx_fibers` | `approxFibers D d hd k = k % d` | `approxFibers_spec` |
| `exists_uniform_enum_approx` | `uniformEnumApprox` | `uniformEnumApprox_spec` |
| `exists_weighted_enum_approx` | `weightedEnumApprox` | `weightedEnumApprox_spec` |

The target enumeration is the sorted list of the multiplicity-weighted edge set,
`weightedList s mult = (s.sort (· ≤ ·)).flatMap fun x => List.replicate (mult x) x`, indexed by
`Fin (∑ e ∈ s, mult e)` through its length. With this list the length and the weighted-sum
identity follow from `List.length_flatMap` and one induction over `List.flatMap`. It requires
`[LinearOrder α]`, since mathlib has no computable list of the elements of a general `Finset`; in
the Khot–O'Donnell application the edge type is `Fin Gm.nE`.

## The edge permutations (`perm`, `ref`)

The unique-game hypothesis `IsUniqueGame` is an `∃ f : Fin sA → Fin sB` with a decidable body.
`permOf acc dflt e x` is the least `y` with `acc e x y`, with a fallback `dflt x` when there is
none; under the unique-game hypothesis it equals `f` pointwise, so no search over the function
space is needed. `permAll` uses `permOf` on the edge set and, off it, reuses the permutation of
the distinguished edge, as `nonempty_outerAux` does (off the edge set the constraint is arbitrary
and `permOf` need not be a bijection). `equivOfBij` turns a bijection `Fin sA → Fin sB` into an
`Equiv` computably, by taking the least preimage; mathlib's `Equiv.ofBijective` goes through
`Function.surjInv` and is noncomputable. The distinguished edge is `posMultEdge`, the least edge
of positive multiplicity.

## Using `outerAuxOf` in place of `outerAux`

`outerAuxOf` has the type of `outerAux` (plus `[LinearOrder Ed]`), and `outerApproxOf` /
`outerApproxOf_spec` mirror `outerApprox` / `outerApprox_spec`. No equation relates
`outerAuxOf` to `outerAux`, since `outerAux` is an arbitrary choice. The substitution is still
sound: every use of `outerAux` in `UniqueGames.KhotODonnell.Construction.NegProbOp`
(`outerApprox`, `koOuterOf`, ...) goes only through `nonempty_outerOfAux_U`, `outerOfAux_card_V`,
`outerOfAux_yes` and `outerOfAux_no`, each of which is proved for an arbitrary
`aux : OuterAux edges left mult acc D`. Accordingly `outerApproxOf_spec` is `outerApprox_spec`
with `outerAux` replaced by `outerAuxOf`, proved by the same four lemmas; and
`koOuterOfExplicit` with `koOuterOfExplicit_card_V`, `koOuterOfExplicit_yes` and
`koOuterOfExplicit_no` restate `koOuterOf` and its three lemmas at the Khot–O'Donnell instance
(`Ed = Fin Gm.nE`) with the same proofs.

## Computability checks

`#print axioms` does not test computability (`Finset.filter` reports `Classical.choice` from
erased proofs). Instead each section ends with `#guard` evaluations; a `noncomputable` definition
cannot be evaluated by `#guard`. `outerOfAux` itself is noncomputable because it calls
`Equiv.ofBijective`; `equivOfBij` provides a computable replacement for that equivalence.
-/

/-! ### Decidability instances

`Slice.YoungBasis.Basic` declares `attribute [instance] Classical.propDecidable` globally, which
registers a noncomputable `Decidable` instance at default priority (1000) for every proposition in
every module that imports it, `UniqueGames.KhotODonnell.Construction.NegProbOp` included. That
makes even `Finset.sort` on a `LinearOrder` noncomputable (`LinearOrder.toDecidableLE` has
priority 900). The two lines below remove that instance in this file and register
`Classical.propDecidable` again at low priority, as core Lean does, so that it remains available
as a last resort. This also makes the `Finset.filter` instances in this file agree with those in
`UniqueGames.KhotODonnell.Reduction.Regularize`, which does not import that attribute. -/

attribute [-instance] Classical.propDecidable
attribute [instance 10] Classical.propDecidable

namespace UniqueGames.KhotODonnell

open scoped BigOperators

namespace ComputableEnum

/-! ## The cyclic fibres

`exists_approx_fibers` is witnessed by `σ k = k % d`. Here it is as a `def`, with the counting
bounds `div_le_card_filter_mod`, `card_filter_mod_le` and `abs_card_filter_mod_sub_le` of
`UniqueGames.KhotODonnell.Reduction.Regularize`. -/

/-- The cyclic fibre map, `k ↦ k % d`: the explicit witness of `exists_approx_fibers`. -/
def approxFibers (D d : ℕ) (hd : 0 < d) (k : Fin D) : Fin d := ⟨(k : ℕ) % d, Nat.mod_lt _ hd⟩

@[simp] lemma approxFibers_val (D d : ℕ) (hd : 0 < d) (k : Fin D) :
    ((approxFibers D d hd k : Fin d) : ℕ) = (k : ℕ) % d := rfl

/-- The fibres of `approxFibers` are the `k % d = i` fibres of `Finset.range D`. -/
lemma card_fiber_approxFibers (D d : ℕ) (hd : 0 < d) (i : Fin d) :
    ((Finset.univ : Finset (Fin D)).filter fun k => approxFibers D d hd k = i).card
      = ((Finset.range D).filter fun k => k % d = (i : ℕ)).card := by
  classical
  rw [← card_filter_mod_fin D d (i : ℕ)]
  refine congrArg Finset.card
    (Finset.filter_congr (q := fun k : Fin D => (k : ℕ) % d = (i : ℕ)) fun k _ => ?_)
  simp [approxFibers, Fin.ext_iff]

/-- Summing along `approxFibers` is a fibre-weighted sum. -/
lemma sum_comp_approxFibers (D d : ℕ) (hd : 0 < d) (F : Fin d → ℝ) :
    ∑ k : Fin D, F (approxFibers D d hd k)
      = ∑ i : Fin d, ((((Finset.range D).filter fun k => k % d = (i : ℕ)).card : ℕ) : ℝ) * F i := by
  classical
  rw [← Finset.sum_fiberwise_of_maps_to
    (fun k (_ : k ∈ Finset.univ) => Finset.mem_univ (approxFibers D d hd k))
    (fun k => F (approxFibers D d hd k))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2], Finset.sum_const,
    nsmul_eq_mul, card_fiber_approxFibers]

/-- `exists_approx_fibers` for the explicit `approxFibers`: for `|F i| ≤ 1`, the sum of `F` along
the cyclic map differs from `(D / d) · ∑ F` by at most `d`. -/
theorem approxFibers_spec (D d : ℕ) (hd : 0 < d) (F : Fin d → ℝ) (hF : ∀ i, |F i| ≤ 1) :
    |(∑ k, F (approxFibers D d hd k)) - ((D : ℝ) / (d : ℝ)) * ∑ i, F i| ≤ (d : ℝ) := by
  rw [sum_comp_approxFibers D d hd F]
  exact abs_sum_sub_smul_le _ ((D : ℝ) / (d : ℝ)) F
    (fun i => abs_card_filter_mod_sub_le D d (i : ℕ) hd i.2) hF

-- `approxFibers` evaluates: `7` slots over `3` targets cycle `0,1,2,0,1,2,0`.
#guard (List.ofFn fun k => ((approxFibers 7 3 (by decide) k : Fin 3) : ℕ)) = [0, 1, 2, 0, 1, 2, 0]

/-! ## Enumerating a finset by a sorted list

Mathlib's `Finset.toList` and `Finset.equivFin` are noncomputable; `Finset.sort` is not, so a
`LinearOrder` on the element type gives a computable enumeration. -/

section Sorted

variable {α : Type*} [LinearOrder α]

/-- The sorted list of a finset — a computable stand-in for `Finset.toList`. -/
def sortList (s : Finset α) : List α := s.sort (· ≤ ·)

lemma length_sortList (s : Finset α) : (sortList s).length = s.card := Finset.length_sort _

lemma mem_of_mem_sortList {s : Finset α} {x : α} (h : x ∈ sortList s) : x ∈ s :=
  (Finset.mem_sort (· ≤ ·)).mp h

lemma sum_map_sortList {β : Type*} [AddCommMonoid β] (s : Finset α) (g : α → β) :
    ((sortList s).map g).sum = ∑ x ∈ s, g x := by
  rw [sortList, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.sort_eq, Finset.sum_map_val]

/-- The `i`-th element of a finset in increasing order. -/
def uniformTargets (s : Finset α) (i : Fin s.card) : α :=
  (sortList s)[(i : ℕ)]'(by rw [length_sortList]; exact i.isLt)

lemma uniformTargets_mem (s : Finset α) (i : Fin s.card) : uniformTargets s i ∈ s :=
  mem_of_mem_sortList (List.getElem_mem _)

lemma sum_uniformTargets {β : Type*} [AddCommMonoid β] (s : Finset α) (f : α → β) :
    ∑ i : Fin s.card, f (uniformTargets s i) = ∑ x ∈ s, f x := by
  rw [← sum_map_sortList s f, ← Fin.sum_univ_fun_getElem]
  exact Fintype.sum_equiv (finCongr (length_sortList s).symm) _ _ fun _ => rfl

/-- The multiplicity-weighted list of a finset: each element repeated `mult` times. -/
def weightedList (s : Finset α) (mult : α → ℕ) : List α :=
  (sortList s).flatMap fun x => List.replicate (mult x) x

lemma length_weightedList (s : Finset α) (mult : α → ℕ) :
    (weightedList s mult).length = ∑ e ∈ s, mult e := by
  rw [weightedList, List.length_flatMap]
  have h : ((sortList s).map fun x => (List.replicate (mult x) x).length).sum
      = ((sortList s).map mult).sum := by simp
  rw [h, sum_map_sortList]

lemma mem_of_mem_weightedList {s : Finset α} {mult : α → ℕ} {x : α}
    (h : x ∈ weightedList s mult) : x ∈ s := by
  rw [weightedList, List.mem_flatMap] at h
  obtain ⟨y, hy, hxy⟩ := h
  rw [List.mem_replicate] at hxy
  exact hxy.2 ▸ mem_of_mem_sortList hy

omit [LinearOrder α] in
/-- The sum over a `flatMap` is the sum of the sums of the pieces. -/
lemma sum_map_flatMap {β : Type*} [AddCommMonoid β] (l : List α) (h : α → List β) :
    (l.flatMap h).sum = (l.map fun x => (h x).sum).sum := by
  induction l with
  | nil => simp
  | cons a t ih => simp [ih]

lemma sum_map_weightedList (s : Finset α) (mult : α → ℕ) (f : α → ℝ) :
    ((weightedList s mult).map f).sum = ∑ x ∈ s, (mult x : ℝ) * f x := by
  rw [weightedList, List.map_flatMap, sum_map_flatMap, ← sum_map_sortList s
    (fun x => (mult x : ℝ) * f x)]
  refine congrArg List.sum (List.map_congr_left fun x _ => ?_)
  simp [List.map_replicate, List.sum_replicate]

/-- The `i`-th element of the multiplicity-weighted list. -/
def weightedTargets (s : Finset α) (mult : α → ℕ) (i : Fin (∑ e ∈ s, mult e)) : α :=
  (weightedList s mult)[(i : ℕ)]'(by rw [length_weightedList]; exact i.isLt)

lemma weightedTargets_mem (s : Finset α) (mult : α → ℕ) (i : Fin (∑ e ∈ s, mult e)) :
    weightedTargets s mult i ∈ s :=
  mem_of_mem_weightedList (List.getElem_mem _)

lemma sum_weightedTargets (s : Finset α) (mult : α → ℕ) (f : α → ℝ) :
    ∑ i : Fin (∑ e ∈ s, mult e), f (weightedTargets s mult i) = ∑ x ∈ s, (mult x : ℝ) * f x := by
  rw [← sum_map_weightedList s mult f, ← Fin.sum_univ_fun_getElem]
  exact Fintype.sum_equiv (finCongr (length_weightedList s mult).symm) _ _ fun _ => rfl

/-! ## The two approximate enumerations -/

/-- The uniform approximate enumeration: the explicit witness of
`exists_uniform_enum_approx`. -/
def uniformEnumApprox (s : Finset α) (hs : s.Nonempty) (D : ℕ) (k : Fin D) : α :=
  uniformTargets s (approxFibers D s.card (Finset.card_pos.mpr hs) k)

lemma uniformEnumApprox_mem (s : Finset α) (hs : s.Nonempty) (D : ℕ) (k : Fin D) :
    uniformEnumApprox s hs D k ∈ s := uniformTargets_mem _ _

/-- `exists_uniform_enum_approx` for the explicit `uniformEnumApprox`. -/
theorem uniformEnumApprox_spec (s : Finset α) (hs : s.Nonempty) (D : ℕ) (f : α → ℝ)
    (hf : ∀ x, |f x| ≤ 1) :
    |(∑ k, f (uniformEnumApprox s hs D k)) - ((D : ℝ) / (s.card : ℝ)) * ∑ x ∈ s, f x|
      ≤ (s.card : ℝ) := by
  have h := approxFibers_spec D s.card (Finset.card_pos.mpr hs)
    (fun i => f (uniformTargets s i)) fun i => hf _
  rwa [sum_uniformTargets s f] at h

/-- The weighted approximate enumeration: the explicit witness of
`exists_weighted_enum_approx`. -/
def weightedEnumApprox (s : Finset α) (mult : α → ℕ) (hpos : 0 < ∑ e ∈ s, mult e) (D : ℕ)
    (k : Fin D) : α :=
  weightedTargets s mult (approxFibers D (∑ e ∈ s, mult e) hpos k)

lemma weightedEnumApprox_mem (s : Finset α) (mult : α → ℕ) (hpos : 0 < ∑ e ∈ s, mult e) (D : ℕ)
    (k : Fin D) : weightedEnumApprox s mult hpos D k ∈ s := weightedTargets_mem _ _ _

/-- `exists_weighted_enum_approx` for the explicit `weightedEnumApprox`. -/
theorem weightedEnumApprox_spec (s : Finset α) (mult : α → ℕ) (hpos : 0 < ∑ e ∈ s, mult e)
    (D : ℕ) (f : α → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ k, f (weightedEnumApprox s mult hpos D k))
        - ((D : ℝ) / ((∑ e ∈ s, mult e : ℕ) : ℝ)) * ∑ x ∈ s, (mult x : ℝ) * f x|
      ≤ ((∑ e ∈ s, mult e : ℕ) : ℝ) := by
  have h := approxFibers_spec D (∑ e ∈ s, mult e) hpos
    (fun i => f (weightedTargets s mult i)) fun i => hf _
  rwa [sum_weightedTargets s mult f] at h

end Sorted

-- The weighted list and the two enumerations evaluate.
#guard (weightedList ({0, 2} : Finset ℕ) (fun x => x + 1)) = [0, 2, 2, 2]

#guard (List.ofFn fun k =>
    weightedEnumApprox ({0, 2} : Finset ℕ) (fun x => x + 1) (by decide) 6 k)
  = [0, 2, 2, 2, 0, 2]

#guard (List.ofFn fun k => uniformEnumApprox ({5, 3, 9} : Finset ℕ) (by decide) 5 k)
  = [3, 5, 9, 3, 5]

/-! ## The least satisfying label

Under the unique-game hypothesis the label map `f` of an edge is determined pointwise as the
unique `y` with `acc e x y`, so taking the least such `y` recovers it without a search over the
function space. -/

section Perm

variable {sA sB : ℕ} {Ed : Type*}

/-- The explicit per-edge label map: `permOf acc dflt e x` is the least `y` with `acc e x y`,
and `dflt x` when there is none. -/
def permOf (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (dflt : Fin sA → Fin sB) (e : Ed) (x : Fin sA) : Fin sB :=
  if h : (Finset.univ.filter fun y => acc e x y).Nonempty then
    (Finset.univ.filter fun y => acc e x y).min' h
  else dflt x

/-- If `acc e x y ↔ f x = y` for all `x, y`, then `permOf` at `e` equals `f` pointwise. -/
lemma permOf_apply {acc : Ed → Fin sA → Fin sB → Prop} [∀ e x y, Decidable (acc e x y)]
    {dflt : Fin sA → Fin sB} {e : Ed} {f : Fin sA → Fin sB}
    (hf : ∀ x y, acc e x y ↔ f x = y) (x : Fin sA) : permOf acc dflt e x = f x := by
  have hmemf : f x ∈ (Finset.univ.filter fun y => acc e x y) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hf x (f x)).mpr rfl⟩
  have hne : (Finset.univ.filter fun y => acc e x y).Nonempty := ⟨f x, hmemf⟩
  have hmem := Finset.min'_mem (Finset.univ.filter fun y => acc e x y) hne
  rw [Finset.mem_filter] at hmem
  have hrw : permOf acc dflt e x = (Finset.univ.filter fun y => acc e x y).min' hne := by
    simp only [permOf, dite_eq_left_of_eq_true (eq_true hne)]
  rw [hrw]
  exact ((hf x _).mp hmem.2).symm

lemma permOf_eq {acc : Ed → Fin sA → Fin sB → Prop} [∀ e x y, Decidable (acc e x y)]
    {dflt : Fin sA → Fin sB} {e : Ed} {f : Fin sA → Fin sB}
    (hf : ∀ x y, acc e x y ↔ f x = y) : permOf acc dflt e = f :=
  funext (permOf_apply hf)

/-- The unique-game condition at edge `e`: the constraint `acc e` is the graph of a map
`f : Fin sA → Fin sB` in which every `y` has exactly one preimage. This is the form of the
hypothesis taken by `nonempty_outerAux`. -/
def UniqueAt (acc : Ed → Fin sA → Fin sB → Prop) (e : Ed) : Prop :=
  ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
    ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1

lemma permOf_bijective {acc : Ed → Fin sA → Fin sB → Prop} [∀ e x y, Decidable (acc e x y)]
    {dflt : Fin sA → Fin sB} {e : Ed} (h : UniqueAt acc e) :
    Function.Bijective (permOf acc dflt e) := by
  obtain ⟨f, hf, hf1⟩ := h
  rw [permOf_eq (dflt := dflt) hf]
  exact bijective_of_one_preimage hf1

lemma permOf_iff {acc : Ed → Fin sA → Fin sB → Prop} [∀ e x y, Decidable (acc e x y)]
    {dflt : Fin sA → Fin sB} {e : Ed} (h : UniqueAt acc e) (x : Fin sA) (y : Fin sB) :
    acc e x y ↔ permOf acc dflt e x = y := by
  obtain ⟨f, hf, -⟩ := h
  rw [permOf_apply (dflt := dflt) hf x]
  exact hf x y

/-- The label map on the whole edge type: `permOf` on edges in `edges`, and the map of the
distinguished edge `e₀` elsewhere. Off the edge set the constraint is arbitrary and `permOf` need
not be a bijection; `nonempty_outerAux` makes the same choice. -/
def permAll [DecidableEq Ed] (edges : Finset Ed) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (dflt : Fin sA → Fin sB) (e₀ : Ed) (e : Ed) :
    Fin sA → Fin sB :=
  if e ∈ edges then permOf acc dflt e else permOf acc dflt e₀

lemma permAll_of_mem [DecidableEq Ed] {edges : Finset Ed} {acc : Ed → Fin sA → Fin sB → Prop}
    [∀ e x y, Decidable (acc e x y)] {dflt : Fin sA → Fin sB} {e₀ e : Ed} (he : e ∈ edges) :
    permAll edges acc dflt e₀ e = permOf acc dflt e := by
  simp only [permAll, ite_eq_left_of_eq_true _ _ (eq_true he)]

lemma permAll_of_not_mem [DecidableEq Ed] {edges : Finset Ed} {acc : Ed → Fin sA → Fin sB → Prop}
    [∀ e x y, Decidable (acc e x y)] {dflt : Fin sA → Fin sB} {e₀ e : Ed} (he : e ∉ edges) :
    permAll edges acc dflt e₀ e = permOf acc dflt e₀ := by
  simp only [permAll, ite_eq_right_of_eq_false _ _ (eq_false he)]

lemma permAll_bijective [DecidableEq Ed] {edges : Finset Ed} {acc : Ed → Fin sA → Fin sB → Prop}
    [∀ e x y, Decidable (acc e x y)] {dflt : Fin sA → Fin sB} {e₀ : Ed} (he₀ : e₀ ∈ edges)
    (huniq : ∀ e ∈ edges, UniqueAt acc e) (e : Ed) :
    Function.Bijective (permAll edges acc dflt e₀ e) := by
  by_cases he : e ∈ edges
  · rw [permAll_of_mem he]; exact permOf_bijective (huniq e he)
  · rw [permAll_of_not_mem he]; exact permOf_bijective (huniq e₀ he₀)

lemma permAll_iff [DecidableEq Ed] {edges : Finset Ed} {acc : Ed → Fin sA → Fin sB → Prop}
    [∀ e x y, Decidable (acc e x y)] {dflt : Fin sA → Fin sB} {e₀ : Ed}
    (huniq : ∀ e ∈ edges, UniqueAt acc e) (e : Ed) (he : e ∈ edges) (x : Fin sA) (y : Fin sB) :
    acc e x y ↔ permAll edges acc dflt e₀ e x = y := by
  rw [permAll_of_mem he]
  exact permOf_iff (huniq e he) x y

/-! ### A computable `Equiv` from a bijection `Fin sA → Fin sB`

`Equiv.ofBijective` runs through `Function.surjInv` and is noncomputable.  On `Fin` the inverse is
the least preimage. -/

lemma filter_preimage_nonempty {f : Fin sA → Fin sB} (hf : Function.Bijective f) (y : Fin sB) :
    (Finset.univ.filter fun x => f x = y).Nonempty := by
  obtain ⟨x, hx⟩ := hf.2 y
  exact ⟨x, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hx⟩⟩

/-- The inverse of a bijection `Fin sA → Fin sB`, computably: the least preimage. -/
def bijInv (f : Fin sA → Fin sB) (hf : Function.Bijective f) (y : Fin sB) : Fin sA :=
  (Finset.univ.filter fun x => f x = y).min' (filter_preimage_nonempty hf y)

lemma bijInv_spec (f : Fin sA → Fin sB) (hf : Function.Bijective f) (y : Fin sB) :
    f (bijInv f hf y) = y :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_preimage_nonempty hf y))).2

/-- A computable `Equiv.ofBijective` for `Fin sA ≃ Fin sB`. -/
def equivOfBij (f : Fin sA → Fin sB) (hf : Function.Bijective f) : Fin sA ≃ Fin sB where
  toFun := f
  invFun := bijInv f hf
  left_inv x := hf.1 (bijInv_spec f hf (f x))
  right_inv y := bijInv_spec f hf y

@[simp] lemma equivOfBij_apply (f : Fin sA → Fin sB) (hf : Function.Bijective f) (x : Fin sA) :
    equivOfBij f hf x = f x := rfl

/-! ### A fallback label map

`permOf` needs a total fallback of type `Fin sA → Fin sB`. One exists as soon as
`sA ≠ 0 → sB ≠ 0`, which the unique-game hypothesis supplies; under that hypothesis the fallback
is never used. -/

/-- A constant fallback, total because `x : Fin sA` witnesses `sA ≠ 0`. -/
def dfltPerm (sA sB : ℕ) (h : sA ≠ 0 → sB ≠ 0) (x : Fin sA) : Fin sB :=
  ⟨0, Nat.pos_of_ne_zero (h (by have := x.isLt; omega))⟩

lemma sB_ne_zero_of_uniqueAt {acc : Ed → Fin sA → Fin sB → Prop} {e₀ : Ed}
    (h : UniqueAt acc e₀) : sA ≠ 0 → sB ≠ 0 := by
  intro hA hB
  obtain ⟨f, -, -⟩ := h
  subst hB
  exact (f ⟨0, Nat.pos_of_ne_zero hA⟩).elim0

end Perm

/-! ### The distinguished edge -/

section DistinguishedEdge

variable {Ed : Type*} [LinearOrder Ed]

omit [LinearOrder Ed] in
lemma filter_pos_mult_nonempty {edges : Finset Ed} {mult : Ed → ℕ}
    (hM : 0 < ∑ e ∈ edges, mult e) : (edges.filter fun e => 0 < mult e).Nonempty := by
  by_contra hcon
  rw [Finset.not_nonempty_iff_eq_empty, Finset.filter_eq_empty_iff] at hcon
  have hzero : (∑ e ∈ edges, mult e) = 0 :=
    Finset.sum_eq_zero fun e he => by have := hcon he; omega
  omega

/-- The distinguished edge: the least edge of positive multiplicity. It exists because the total
multiplicity is positive. -/
def posMultEdge (edges : Finset Ed) (mult : Ed → ℕ) (hM : 0 < ∑ e ∈ edges, mult e) : Ed :=
  (edges.filter fun e => 0 < mult e).min' (filter_pos_mult_nonempty hM)

lemma posMultEdge_mem (edges : Finset Ed) (mult : Ed → ℕ) (hM : 0 < ∑ e ∈ edges, mult e) :
    posMultEdge edges mult hM ∈ edges :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_pos_mult_nonempty hM))).1

lemma posMultEdge_mult_pos (edges : Finset Ed) (mult : Ed → ℕ)
    (hM : 0 < ∑ e ∈ edges, mult e) : 0 < mult (posMultEdge edges mult hM) :=
  (Finset.mem_filter.mp (Finset.min'_mem _ (filter_pos_mult_nonempty hM))).2

end DistinguishedEdge

end ComputableEnum

/-! ## The assembled `OuterAux` -/

section Assemble

open ComputableEnum

variable {nA nB sA sB : ℕ} {Ed : Type} [LinearOrder Ed]

/-- The fallback label map used by `outerAuxOf`; under the unique-game hypothesis it is never
used. -/
def auxDflt (edges : Finset Ed) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, UniqueAt acc e) : Fin sA → Fin sB :=
  dfltPerm sA sB (sB_ne_zero_of_uniqueAt (huniq _ (posMultEdge_mem edges mult hM)))

/-- The `perm` field of `outerAuxOf`: the label map of each edge (`permAll` with the distinguished
edge `posMultEdge`). -/
def auxPerm (edges : Finset Ed) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, UniqueAt acc e) : Ed → Fin sA → Fin sB :=
  permAll edges acc (auxDflt edges mult acc hM huniq) (posMultEdge edges mult hM)

lemma auxPerm_bij (edges : Finset Ed) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, UniqueAt acc e) (e : Ed) :
    Function.Bijective (auxPerm edges mult acc hM huniq e) :=
  permAll_bijective (posMultEdge_mem edges mult hM) huniq e

lemma auxPerm_spec (edges : Finset Ed) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, UniqueAt acc e) (e : Ed) (he : e ∈ edges) (x : Fin sA) (y : Fin sB) :
    acc e x y ↔ auxPerm edges mult acc hM huniq e x = y :=
  permAll_iff huniq e he x y

/-- The `ref` field, explicitly: the distinguished edge's permutation, made an `Equiv` by
`equivOfBij` rather than the noncomputable `Equiv.ofBijective`. -/
def auxRef (edges : Finset Ed) (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop)
    [∀ e x y, Decidable (acc e x y)] (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, UniqueAt acc e) : Fin sA ≃ Fin sB :=
  equivOfBij (auxPerm edges mult acc hM huniq (posMultEdge edges mult hM))
    (auxPerm_bij edges mult acc hM huniq _)

omit [LinearOrder Ed] in
/-- Every copy's incident edge list carries positive total multiplicity — its own edge is in it. -/
lemma wnbr_mult_pos (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    (u : Σ e : ↥edges, Fin (mult (e : Ed))) :
    0 < ∑ e ∈ wnbr edges left (left (u.1 : Ed)), mult e := by
  have hmem : (u.1 : Ed) ∈ wnbr edges left (left (u.1 : Ed)) := mem_wnbr.mpr ⟨u.1.2, rfl⟩
  exact lt_of_lt_of_le u.2.pos
    (Finset.single_le_sum (f := mult) (fun _ _ => Nat.zero_le _) hmem)

/-- The `enum` field of `outerAuxOf`: copy `u` enumerates the multiplicity-weighted list of edges
at its left endpoint cyclically over `D` slots. -/
def auxEnum (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ) (D : ℕ)
    (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D) : Ed :=
  weightedEnumApprox (wnbr edges left (left (u.1 : Ed))) mult (wnbr_mult_pos edges left mult u) D k

lemma auxEnum_mem (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ) (D : ℕ)
    (u : Σ e : ↥edges, Fin (mult (e : Ed))) (k : Fin D) :
    auxEnum edges left mult D u k ∈ wnbr edges left (left (u.1 : Ed)) :=
  weightedEnumApprox_mem _ _ _ _ _

lemma auxEnum_approx (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ) (D : ℕ)
    (u : Σ e : ↥edges, Fin (mult (e : Ed))) (f : Ed → ℝ) (hf : ∀ x, |f x| ≤ 1) :
    |(∑ k, f (auxEnum edges left mult D u k))
        - ((D : ℝ) / ((wdeg edges left mult (left (u.1 : Ed)) : ℕ) : ℝ))
            * ∑ x ∈ wnbr edges left (left (u.1 : Ed)), (mult x : ℝ) * f x|
      ≤ ((∑ e ∈ edges, mult e : ℕ) : ℝ) := by
  have h := weightedEnumApprox_spec (wnbr edges left (left (u.1 : Ed))) mult
    (wnbr_mult_pos edges left mult u) D f hf
  refine le_trans (le_of_eq ?_) (le_trans h ?_)
  · rfl
  · exact_mod_cast wdeg_le edges left mult (left (u.1 : Ed))

/-- The data `OuterAux` given by explicit formulas: the same type as
`UniqueGames.KhotODonnell.outerAux` (plus `[LinearOrder Ed]`). -/
def outerAuxOf (edges : Finset Ed) (left : Ed → Fin nA) (mult : Ed → ℕ)
    (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1) (D : ℕ) :
    OuterAux edges left mult acc D where
  perm := auxPerm edges mult acc hM huniq
  perm_bij := auxPerm_bij edges mult acc hM huniq
  perm_spec := fun e he x y => auxPerm_spec edges mult acc hM huniq e he x y
  ref := auxRef edges mult acc hM huniq
  enum := auxEnum edges left mult D
  enum_mem := auxEnum_mem edges left mult D
  enum_approx := auxEnum_approx edges left mult D

end Assemble

/-! ## `outerApprox` built from `outerAuxOf` -/

section DropIn

variable {nA nB sA sB : ℕ} {Ed : Type} [LinearOrder Ed]

/-- `outerApprox` with `outerAux` replaced by `outerAuxOf`. It is `noncomputable` because
`outerOfAux` builds its `edgePerm` with mathlib's noncomputable `Equiv.ofBijective`;
`ComputableEnum.equivOfBij` is a computable replacement for that step. -/
noncomputable def outerApproxOf (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1) (eta : ℝ) :
    UniqueGames.LongCodeOuter.{0, 0} sA (outerDeg (∑ e ∈ edges, mult e) eta) :=
  outerOfAux edges left right mult acc
    (outerAuxOf edges left mult acc hM huniq (outerDeg (∑ e ∈ edges, mult e) eta))

/-- `outerApprox_spec` for `outerApproxOf`. It is proved by the same four lemmas
(`nonempty_outerOfAux_U`, `outerOfAux_card_V`, `outerOfAux_yes`, `outerOfAux_no`), each stated for
an arbitrary `aux : OuterAux …`, so substituting `outerAuxOf` for `outerAux` requires no change to
the proofs that use `outerApprox`. -/
theorem outerApproxOf_spec (edges : Finset Ed) (left : Ed → Fin nA) (right : Ed → Fin nB)
    (mult : Ed → ℕ) (acc : Ed → Fin sA → Fin sB → Prop) [∀ e x y, Decidable (acc e x y)]
    (hM : 0 < ∑ e ∈ edges, mult e)
    (huniq : ∀ e ∈ edges, ∃ f : Fin sA → Fin sB, (∀ x y, acc e x y ↔ f x = y) ∧
      ∀ y : Fin sB, (Finset.univ.filter fun x => f x = y).card = 1)
    {eta : ℝ} (heta : 0 < eta) :
    Nonempty (outerApproxOf edges left right mult acc hM huniq eta).U ∧
      NeZero (outerDeg (∑ e ∈ edges, mult e) eta) ∧
      outerDeg (∑ e ∈ edges, mult e) eta ≤ (∑ e ∈ edges, mult e) * (⌈1 / eta⌉₊ + 1) ∧
      Fintype.card (outerApproxOf edges left right mult acc hM huniq eta).V = nB ∧
      (∀ c : ℝ, (∃ lA lB, c ≤ wvalue edges left right mult acc lA lB) →
        ∃ labU labV, c - eta ≤ UniqueGames.longCodeOuterValue
          (outerApproxOf edges left right mult acc hM huniq eta) labU labV) ∧
      (∀ c : ℝ, (∀ lA lB, wvalue edges left right mult acc lA lB ≤ c) →
        ∀ labU labV, UniqueGames.longCodeOuterValue
          (outerApproxOf edges left right mult acc hM huniq eta) labU labV ≤ c + eta) := by
  have hD : 0 < outerDeg (∑ e ∈ edges, mult e) eta := outerDeg_pos hM eta
  have hslack : ((∑ e ∈ edges, mult e : ℕ) : ℝ)
      / ((outerDeg (∑ e ∈ edges, mult e) eta : ℕ) : ℝ) ≤ eta := outerDeg_slack hM heta
  refine ⟨nonempty_outerOfAux_U _ _ _ _ _ _ hM, ⟨hD.ne'⟩, le_of_eq rfl,
    outerOfAux_card_V _ _ _ _ _ _, fun c hc => ?_, fun c hno labU labV => ?_⟩
  · exact outerOfAux_yes edges left right mult acc _ hM hD hslack c hc
  · exact outerOfAux_no edges left right mult acc _ hM hD hslack c hno labU labV

end DropIn

/-! ## The Khot–O'Donnell instance

`koOuterOf` instantiates `outerApprox` at `Ed = Fin Gm.nE`, which has the `LinearOrder` that
`outerApproxOf` requires. The four declarations below are `koOuterOf`, `koOuterOf_card_V`,
`koOuterOf_yes` and `koOuterOf_no` with `outerApprox` replaced by `outerApproxOf`, with the same
proofs. -/

section CallSite

variable (Gm : DKKMS.WeightedBundledGame) (eps : ℝ)

/-- The regularized outer game `koOuterOf`, built from `outerAuxOf` instead of `outerAux`. -/
noncomputable def koOuterOfExplicit (huniq : Gm.IsUniqueGame) :
    UniqueGames.LongCodeOuter.{0, 0} Gm.sA
      (outerDeg (∑ e ∈ Gm.game.edges, koMultOf Gm eps e) (koEta eps)) :=
  outerApproxOf Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
    (fun e => Gm.game.accepts e) (koMultOf_sum_pos Gm eps) (koUniqFilter Gm huniq) (koEta eps)

lemma koOuterOfExplicit_card_V (huniq : Gm.IsUniqueGame) :
    Fintype.card (koOuterOfExplicit Gm eps huniq).V = Gm.nB := Fintype.card_fin _

/-- Completeness for `koOuterOfExplicit`; the statement of `koOuterOf_yes`. -/
lemma koOuterOfExplicit_yes {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (huniq : Gm.IsUniqueGame) (c : ℝ)
    (hc : ∃ lA lB, c ≤ wvalue Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
      (fun e => Gm.game.accepts e) lA lB) :
    ∃ labU labV, c - koEta eps
      ≤ UniqueGames.longCodeOuterValue (koOuterOfExplicit Gm eps huniq) labU labV :=
  (outerApproxOf_spec Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
    (fun e => Gm.game.accepts e) (koMultOf_sum_pos Gm eps) (koUniqFilter Gm huniq)
    (koEta_pos heps heps')).2.2.2.2.1 c hc

/-- Soundness for `koOuterOfExplicit`; the statement of `koOuterOf_no`. -/
lemma koOuterOfExplicit_no {eps : ℝ} (heps : 0 < eps) (heps' : eps ≤ 1 / 100)
    (huniq : Gm.IsUniqueGame) (c : ℝ)
    (hno : ∀ lA lB, wvalue Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
      (fun e => Gm.game.accepts e) lA lB ≤ c) (labU labV) :
    UniqueGames.longCodeOuterValue (koOuterOfExplicit Gm eps huniq) labU labV ≤ c + koEta eps :=
  (outerApproxOf_spec Gm.game.edges Gm.game.left Gm.game.right (koMultOf Gm eps)
    (fun e => Gm.game.accepts e) (koMultOf_sum_pos Gm eps) (koUniqFilter Gm huniq)
    (koEta_pos heps heps')).2.2.2.2.2 c hno labU labV

end CallSite

/-! ## Evaluation checks for the label maps -/

section Guards

open ComputableEnum

/-- A one-edge unique game on three labels whose constraint is `y = x + 1`. -/
private def testAcc (_ : Fin 1) (x y : Fin 3) : Prop := y = x + 1

private instance testAccDec (e : Fin 1) (x y : Fin 3) : Decidable (testAcc e x y) :=
  inferInstanceAs (Decidable (y = x + 1))

-- `permOf` evaluates to the constraint's permutation.
#guard (List.ofFn fun x : Fin 3 =>
    ((permOf testAcc (fun _ => (0 : Fin 3)) 0 x : Fin 3) : ℕ)) = [1, 2, 0]

-- `permAll` evaluates, and reuses the distinguished edge off the edge set.
#guard (List.ofFn fun x : Fin 3 =>
    ((permAll ({0} : Finset (Fin 1)) testAcc (fun _ => (0 : Fin 3)) 0 0 x : Fin 3) : ℕ))
  = [1, 2, 0]

-- `bijInv` / `equivOfBij` evaluate: the inverse of `x ↦ x + 1` on `Fin 3` is `x ↦ x + 2`.
#guard (List.ofFn fun y : Fin 3 =>
    (((equivOfBij (fun x : Fin 3 => x + 1)
        (Finite.injective_iff_bijective.mp (by decide))).symm y : Fin 3) : ℕ)) = [2, 0, 1]

-- `posMultEdge` evaluates to the least edge of positive multiplicity.
#guard ((posMultEdge ({0, 1, 2} : Finset (Fin 3)) (fun e => if e = 0 then 0 else 1)
    (by decide) : Fin 3) : ℕ) = 1

/-! ### `outerAuxOf` itself evaluates

A two-edge unique game on one left vertex and one right vertex, alphabets of size `3`, with edge `e`
carrying the constraint `y = x + e` and multiplicity `1 + e`.  Both edges are incident to the single
left vertex, so a copy's edge list is `[0, 1, 1]` and the `5` slots enumerate it cyclically. -/

/-- The edge set `{0, 1}` of the test game. -/
private def testEdges : Finset (Fin 2) := {0, 1}

/-- The multiplicity `1 + e` of edge `e` in the test game. -/
private def testMult (e : Fin 2) : ℕ := (e : ℕ) + 1

/-- The constraint `y = x + e` of edge `e` in the test game. -/
private def testAcc2 (e : Fin 2) (x y : Fin 3) : Prop := y = x + ⟨(e : ℕ), by omega⟩

private instance testAcc2Dec (e : Fin 2) (x y : Fin 3) : Decidable (testAcc2 e x y) :=
  inferInstanceAs (Decidable (y = _))

private theorem testUniq : ∀ e ∈ testEdges, ∃ f : Fin 3 → Fin 3,
    (∀ x y, testAcc2 e x y ↔ f x = y) ∧
      ∀ y : Fin 3, (Finset.univ.filter fun x => f x = y).card = 1 := by decide

private theorem testM : 0 < ∑ e ∈ testEdges, testMult e := by decide

-- the `enum` field cycles `[0, 1, 1]` over five slots
#guard (List.ofFn fun k : Fin 5 =>
    (((outerAuxOf testEdges (fun _ => (0 : Fin 1)) testMult testAcc2 testM testUniq 5).enum
        ⟨⟨1, by decide⟩, ⟨0, by decide⟩⟩ k : Fin 2) : ℕ)) = [0, 1, 1, 0, 1]

-- the `perm` field is `x ↦ x + e`
#guard (List.ofFn fun x : Fin 3 =>
    (((outerAuxOf testEdges (fun _ => (0 : Fin 1)) testMult testAcc2 testM testUniq 5).perm 1 x
      : Fin 3) : ℕ)) = [1, 2, 0]

-- the `ref` field is the permutation of the least positive-multiplicity edge, here the identity
#guard (List.ofFn fun x : Fin 3 =>
    (((outerAuxOf testEdges (fun _ => (0 : Fin 1)) testMult testAcc2 testM testUniq 5).ref x
      : Fin 3) : ℕ)) = [0, 1, 2]

end Guards

end UniqueGames.KhotODonnell
