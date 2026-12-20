import Games.FeigeKilian.Configuration.PairingOn
import Games.FeigeKilian.McKayWormald.PrescribedPairs
import Games.FeigeKilian.McKayWormald.ConfigurationClasses

/-!
# The prescribed-multiplicity graph class `𝒞(L, H; k)`

This file models the class `𝒞(L, H; k)` of McKay–Wormald (1991), Section 3, written `C(L, H)`
in McKay (1985), Section 3. Its elements are the pairings of the ports of a degree sequence `k`
whose multigraph agrees with the multigraph `H` on every edge of a support graph `L` and is
simple outside `L`. The ports form the dependent sum of the cells, `L` is simple apart from a
mandatory loop at every vertex, and `H` records edge multiplicities rather than only their
support.

The file defines the main term `mckayWormaldGraphClassRatioMainTerm` of the ratio
`|𝒞(L, H + J; k)| / |𝒞(L, H; k)|` in Lemma 3.3 of McKay–Wormald, and proves the finite counting
statements of McKay (1985), Section 3, for the close-switching that adds one prescribed edge or
loop: the incidence bounds of Lemmas 3.1, 3.2, 3.4 and 3.5, and the resulting upper and lower
bounds on the ratio for a single edge.

## Main definitions

* `mckayWormaldGraphClass`: the class `𝒞(L, H; k)`.
* `mckayWormaldGraphClassRatioMainTerm`: the main term of McKay–Wormald Lemma 3.3.
* `closeSwitchingOnMap`: the four-point close-switching of a pairing.
* `mckayWormaldCloseSwitchingIncidence`: the closely related pairs counted by `M` in McKay (1985).

## Main results

* `mckayWormaldGraphClass_pairOccurrenceMarking_extensions_sigma_card`: the number of pairings
  in `𝒞(L, H + J; k)` with a marked copy of `J`, together with a completion of the marking.
* `mckayWormaldCloseSwitchingIncidence_card_le`, `mckayWormaldCloseSwitchingIncidence_card_ge`,
  `mckayWormaldCloseSwitchingIncidence_card_le_lemma34`,
  `mckayWormaldCloseSwitchingIncidence_card_ge_lemma35_nonloop`: Lemmas 3.1, 3.2, 3.4 and 3.5
  of McKay (1985) for a non-loop edge.
* `mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le` and
  `mckayWormaldGraphClass_add_singleEdge_normalized_ratio_ge_lemma35`: upper and lower bounds on
  the ratio for one added non-loop edge; `mckayWormaldGraphClass_add_singleLoop_ratio_le` is the
  upper bound for one added loop.

## References

* B. D. McKay, *Asymptotics for symmetric 0-1 matrices with prescribed row sums* (1985).
* B. D. McKay and N. C. Wormald, *Asymptotic enumeration by degree sequence of graphs with
  degrees `o(n^(1/2))`* (1991).
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped BigOperators

/-- The ports of a degree sequence `k`: cell `v` contains `k v` ports. -/
def mckayWormaldPort {n : ℕ} (k : Fin n → ℕ) :=
  Σ v : Fin n, Fin (k v)

noncomputable instance mckayWormaldPortFintype {n : ℕ} (k : Fin n → ℕ) :
    Fintype (mckayWormaldPort k) := by
  unfold mckayWormaldPort
  infer_instance

/-- A support graph on `V`: a symmetric adjacency relation with a loop at every vertex. -/
structure MckayWormaldSupportGraph (V : Type*) where
  Adj : V → V → Prop
  adj_comm : ∀ u v, Adj u v ↔ Adj v u
  loop : ∀ v, Adj v v

/-- A multigraph, represented by its symmetric edge-multiplicity function. -/
structure MckayWormaldMultigraph (V : Type*) where
  multiplicity : V → V → ℕ
  multiplicity_comm : ∀ u v, multiplicity u v = multiplicity v u

/-- The sum `H + J` of two multigraphs: multiplicities add. -/
def mckayWormaldMultigraphAdd {V : Type*}
    (H J : MckayWormaldMultigraph V) : MckayWormaldMultigraph V where
  multiplicity u v := H.multiplicity u v + J.multiplicity u v
  multiplicity_comm := by
    intro u v
    rw [H.multiplicity_comm u v, J.multiplicity_comm u v]

/-- The support condition: every edge of `H` with nonzero multiplicity is an edge of `L`. -/
def mckayWormaldMultigraphSupportedBy {V : Type*}
    (H : MckayWormaldMultigraph V) (L : MckayWormaldSupportGraph V) : Prop :=
  ∀ ⦃u v⦄, H.multiplicity u v ≠ 0 → L.Adj u v

/-- The support graph whose only edges are the mandatory loops. -/
def mckayWormaldLoopSupportGraph (V : Type*) : MckayWormaldSupportGraph V where
  Adj u v := u = v
  adj_comm := fun _ _ => eq_comm
  loop := fun _ => rfl

/-- The multigraph with no edges. -/
def mckayWormaldZeroMultigraph (V : Type*) : MckayWormaldMultigraph V where
  multiplicity _ _ := 0
  multiplicity_comm := by simp

/-- The degree `h_v` of `v` in a multigraph on `Fin n`. A loop contributes twice:
`h_v = 2 μ_H(vv) + ∑_{u ≠ v} μ_H(vu)`. -/
def mckayWormaldMultigraphDegree {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) (v : Fin n) : ℕ :=
  2 * H.multiplicity v v +
    ∑ u ∈ (Finset.univ.erase v), H.multiplicity v u

/-- The number of loops `e₁(H) = ∑_v μ_H(vv)`, counted with multiplicity. -/
def mckayWormaldMultigraphLoopCount {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) : ℕ :=
  ∑ v : Fin n, H.multiplicity v v

/-- The number of edges `e(H)`, counted with multiplicity: each loop once and each non-loop pair
`{u, v}` through its representative `u < v`. -/
def mckayWormaldMultigraphEdgeCount {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) : ℕ :=
  (∑ v : Fin n, H.multiplicity v v) +
    ∑ u : Fin n, ∑ v ∈ Finset.Ioi u, H.multiplicity u v

/-- Edge count is additive: `e(H + J) = e(H) + e(J)`. -/
theorem mckayWormaldMultigraphEdgeCount_add {n : ℕ}
    (H J : MckayWormaldMultigraph (Fin n)) :
    mckayWormaldMultigraphEdgeCount (mckayWormaldMultigraphAdd H J) =
      mckayWormaldMultigraphEdgeCount H + mckayWormaldMultigraphEdgeCount J := by
  unfold mckayWormaldMultigraphEdgeCount
  simp only [mckayWormaldMultigraphAdd, Finset.sum_add_distrib]
  omega

/-- Vertex degree is additive under multigraph addition. -/
theorem mckayWormaldMultigraphDegree_add {n : ℕ}
    (H J : MckayWormaldMultigraph (Fin n)) (v : Fin n) :
    mckayWormaldMultigraphDegree (mckayWormaldMultigraphAdd H J) v =
      mckayWormaldMultigraphDegree H v +
        mckayWormaldMultigraphDegree J v := by
  unfold mckayWormaldMultigraphDegree mckayWormaldMultigraphAdd
  simp only [Finset.sum_add_distrib]
  omega

/-- The maximum cell size `k_max` of a degree sequence. -/
def mckayWormaldDegreeMaximum {n : ℕ} (k : Fin n → ℕ) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup k

lemma mckayWormaldDegree_le_maximum {n : ℕ} (k : Fin n → ℕ) (v : Fin n) :
    k v ≤ mckayWormaldDegreeMaximum k := by
  exact Finset.le_sup (Finset.mem_univ v)

/-- The degree of `v` in the support graph `L`. The subtype counts the loop at `v` once, and the
`+ 1` adds its second incidence, following the convention that a loop contributes `2` to the
degree. -/
def mckayWormaldSupportDegree {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (v : Fin n) : ℕ :=
  Fintype.card {w : Fin n // L.Adj v w} + 1

/-- The maximum degree `l_max` of the support graph `L`. -/
def mckayWormaldSupportDegreeMaximum {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) : ℕ :=
  (Finset.univ : Finset (Fin n)).sup (mckayWormaldSupportDegree L)

lemma mckayWormaldSupportDegree_le_maximum {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (v : Fin n) :
    mckayWormaldSupportDegree L v ≤ mckayWormaldSupportDegreeMaximum L := by
  exact Finset.le_sup (Finset.mem_univ v)

/-- For a map `f` on a finite type, the points `x` that precede `f x` in the enumeration
`Fintype.equivFin`. For a fixed-point-free involution this is one representative of each
two-element orbit. The enumeration only orients the orbits; the cardinality does not depend on
it. -/
noncomputable def mckayWormaldLowerOrbit {α : Type*} [Fintype α] (f : α → α) :=
  {x : α // Fintype.equivFin α x < Fintype.equivFin α (f x)}

/-- The points `x` that come after `f x` in the enumeration `Fintype.equivFin`; for
fixed-point-free `f` this is the complement of `mckayWormaldLowerOrbit f`. -/
noncomputable def mckayWormaldUpperOrbit {α : Type*} [Fintype α] (f : α → α) :=
  {x : α // Fintype.equivFin α (f x) < Fintype.equivFin α x}

noncomputable instance mckayWormaldLowerOrbitFintype {α : Type*} [Fintype α]
    (f : α → α) : Fintype (mckayWormaldLowerOrbit f) := by
  unfold mckayWormaldLowerOrbit
  infer_instance

noncomputable instance mckayWormaldUpperOrbitFintype {α : Type*} [Fintype α]
    (f : α → α) : Fintype (mckayWormaldUpperOrbit f) := by
  unfold mckayWormaldUpperOrbit
  infer_instance

lemma mckayWormaldOrbit_order_ne {α : Type*} [Fintype α]
    (f : α → α) (hfree : ∀ x, f x ≠ x) (x : α) :
    Fintype.equivFin α x ≠ Fintype.equivFin α (f x) := by
  intro h
  exact hfree x ((Fintype.equivFin α).injective h.symm)

/-- For fixed-point-free `f`, every point lies in exactly one of `mckayWormaldLowerOrbit f` and
`mckayWormaldUpperOrbit f`. -/
noncomputable def mckayWormaldOrbitOrientationEquiv {α : Type*} [Fintype α]
    (f : α → α) (hfree : ∀ x, f x ≠ x) :
    α ≃ mckayWormaldLowerOrbit f ⊕ mckayWormaldUpperOrbit f where
  toFun x :=
    if h : Fintype.equivFin α x < Fintype.equivFin α (f x) then
      Sum.inl ⟨x, h⟩
    else
      Sum.inr ⟨x, (lt_or_gt_of_ne
        (mckayWormaldOrbit_order_ne f hfree x)).resolve_left h⟩
  invFun s :=
    match s with
    | Sum.inl x => x.1
    | Sum.inr x => x.1
  left_inv x := by
    by_cases h : Fintype.equivFin α x < Fintype.equivFin α (f x)
    · simp [h]
    · simp [h]
  right_inv s := by
    rcases s with x | x
    · rcases x with ⟨x, hx⟩
      change (if h : Fintype.equivFin α x < Fintype.equivFin α (f x) then
          Sum.inl (⟨x, h⟩ : mckayWormaldLowerOrbit f)
        else
          Sum.inr (⟨x, (lt_or_gt_of_ne
            (mckayWormaldOrbit_order_ne f hfree x)).resolve_left h⟩ :
            mckayWormaldUpperOrbit f)) =
        Sum.inl (⟨x, hx⟩ : mckayWormaldLowerOrbit f)
      rw [dite_eq_left hx]
    · rcases x with ⟨x, hx⟩
      change (if h : Fintype.equivFin α x < Fintype.equivFin α (f x) then
          Sum.inl (⟨x, h⟩ : mckayWormaldLowerOrbit f)
        else
          Sum.inr (⟨x, (lt_or_gt_of_ne
            (mckayWormaldOrbit_order_ne f hfree x)).resolve_left h⟩ :
            mckayWormaldUpperOrbit f)) =
        Sum.inr (⟨x, hx⟩ : mckayWormaldUpperOrbit f)
      rw [dite_eq_right (not_lt_of_ge (le_of_lt hx))]

/-- An involution maps the lower orbit representatives bijectively onto the upper ones. -/
noncomputable def mckayWormaldLowerUpperEquiv {α : Type*} [Fintype α]
    (f : α → α) (hinv : Function.Involutive f) :
    mckayWormaldLowerOrbit f ≃ mckayWormaldUpperOrbit f where
  toFun x :=
    ⟨f x.1, by
      rw [hinv x.1]
      exact x.2⟩
  invFun x :=
    ⟨f x.1, by
      rw [hinv x.1]
      exact x.2⟩
  left_inv x := by
    apply Subtype.ext
    exact hinv x.1
  right_inv x := by
    apply Subtype.ext
    exact hinv x.1

theorem mckayWormaldLowerOrbit_card_mul_two {α : Type*} [Fintype α]
    (f : α → α) (hinv : Function.Involutive f) (hfree : ∀ x, f x ≠ x) :
    2 * Fintype.card (mckayWormaldLowerOrbit f) = Fintype.card α := by
  have hcard := Fintype.card_congr (mckayWormaldOrbitOrientationEquiv f hfree)
  rw [Fintype.card_sum] at hcard
  have hlowerupper := Fintype.card_congr (mckayWormaldLowerUpperEquiv f hinv)
  omega

lemma mckayWormaldLowerOrbit_val_ne_f {α : Type*} [Fintype α]
    (f : α → α) (hinv : Function.Involutive f)
    (x y : mckayWormaldLowerOrbit f) :
    x.1 ≠ f y.1 := by
  intro hxy
  have hyx : f x.1 = y.1 := by
    calc
      f x.1 = f (f y.1) := congrArg f hxy
      _ = y.1 := hinv y.1
  have hreverse :
      Fintype.equivFin α (f y.1) < Fintype.equivFin α y.1 := by
    calc
      Fintype.equivFin α (f y.1) = Fintype.equivFin α x.1 :=
        congrArg (Fintype.equivFin α) hxy.symm
      _ < Fintype.equivFin α (f x.1) := x.2
      _ = Fintype.equivFin α y.1 := congrArg (Fintype.equivFin α) hyx
  exact (lt_asymm y.2 hreverse)

/-- The ports of cell `u` whose mate under `p` lies in cell `v`. Keeping the whole port in the
fibre, rather than its index in `Fin (k u)`, avoids transport between cells of different sizes. -/
def mckayWormaldCellPairFiber {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u v : Fin n) :=
  {x : mckayWormaldPort k // x.1 = u ∧ (p.1 x).1 = v}

noncomputable instance mckayWormaldCellPairFiberFintype {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u v : Fin n) :
    Fintype (mckayWormaldCellPairFiber k p u v) := by
  unfold mckayWormaldCellPairFiber
  infer_instance

/-- The number of ports of cell `u` paired into cell `v`. For `u ≠ v` this is the multiplicity
of the edge `uv` in the multigraph of `p`; for `u = v` it is twice the number of loops at `u`. -/
def mckayWormaldCellMultiplicity {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u v : Fin n) : ℕ :=
  Fintype.card (mckayWormaldCellPairFiber k p u v)

/-- Transport of a fixed-point-free pairing along an equivalence of finite types. -/
noncomputable def mckayWormaldPairingConjugate
    {α β : Type*} [Fintype α] [Fintype β]
    (e : α ≃ β) (p : FinitePairingOn α) : FinitePairingOn β :=
  ⟨fun x => e (p.1 (e.symm x)), by
    constructor
    · intro x
      simp only [Equiv.symm_apply_apply]
      rw [p.property.1]
      simp
    · intro x h
      apply p.property.2 (e.symm x)
      apply e.injective
      simpa using h⟩

/-- The ports of the constant degree sequence `d` form the product `Fin n × Fin d`. -/
noncomputable def mckayWormaldConstantDegreePortEquiv (n d : ℕ) :
    mckayWormaldPort (fun _ : Fin n => d) ≃ Fin n × Fin d :=
  Equiv.sigmaEquivProd (Fin n) (Fin d)

/-- A pairing of the ports of the constant degree sequence `d`, viewed on `Fin n × Fin d`. -/
noncomputable def mckayWormaldConstantDegreePairing {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d))) :
    FinitePairingOn (Fin n × Fin d) :=
  mckayWormaldPairingConjugate
    (mckayWormaldConstantDegreePortEquiv n d) p

lemma mckayWormaldConstantDegreePortEquiv_symm_apply
    {n d : ℕ} (u : Fin n) (i : Fin d) :
    (mckayWormaldConstantDegreePortEquiv n d).symm (u, i) =
      (⟨u, i⟩ : mckayWormaldPort (fun _ : Fin n => d)) := by
  exact Equiv.sigmaEquivProd_symm_apply (Fin n) (Fin d) (u, i)

lemma mckayWormaldConstantDegreePortEquiv_fst_apply
    {n d : ℕ} (x : mckayWormaldPort (fun _ : Fin n => d)) :
    (mckayWormaldConstantDegreePortEquiv n d x).1 = x.1 := by
  exact congrArg Prod.fst (Equiv.sigmaEquivProd_apply (Fin n) (Fin d) x)

/-- The map from the cell-pair fibre of `p` to `pairingCellFiber` of the same pairing viewed on
`Fin n × Fin d`; used to compare the two cardinalities. -/
noncomputable def mckayWormaldConstantDegreeCellFiberMap {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d)))
    (u v : Fin n) :
    mckayWormaldCellPairFiber (fun _ : Fin n => d) p u v →
      pairingCellFiber (mckayWormaldConstantDegreePairing p) u v :=
  fun x => by
    rcases x with ⟨⟨u', i⟩, hu, hv⟩
    change u' = u at hu
    subst u'
    refine ⟨i, ?_⟩
    change (mckayWormaldConstantDegreePortEquiv n d
      (p.1 ((mckayWormaldConstantDegreePortEquiv n d).symm (u, i)))).1 = v
    rw [mckayWormaldConstantDegreePortEquiv_symm_apply]
    rw [mckayWormaldConstantDegreePortEquiv_fst_apply]
    exact hv

lemma mckayWormaldConstantDegreeCellFiberMap_val {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d)))
    (u v : Fin n)
    (x : mckayWormaldCellPairFiber (fun _ : Fin n => d) p u v) :
    (mckayWormaldConstantDegreeCellFiberMap p u v x).1 = x.1.2 := by
  rcases x with ⟨⟨u', i⟩, hu, hv⟩
  change u' = u at hu
  subst u'
  rfl

theorem mckayWormaldConstantDegreeCellFiberMap_injective {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d)))
    (u v : Fin n) :
    Function.Injective (mckayWormaldConstantDegreeCellFiberMap p u v) := by
  intro x y h
  apply Subtype.ext
  apply Sigma.ext
  · exact x.2.1.trans y.2.1.symm
  · apply heq_of_eq
    calc
      x.1.2 = (mckayWormaldConstantDegreeCellFiberMap p u v x).1 :=
        (mckayWormaldConstantDegreeCellFiberMap_val p u v x).symm
      _ = (mckayWormaldConstantDegreeCellFiberMap p u v y).1 :=
        congrArg Subtype.val h
      _ = y.1.2 := mckayWormaldConstantDegreeCellFiberMap_val p u v y

theorem mckayWormaldConstantDegreeCellFiberMap_surjective {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d)))
    (u v : Fin n) :
    Function.Surjective (mckayWormaldConstantDegreeCellFiberMap p u v) := by
  intro y
  refine ⟨⟨⟨u, y.1⟩, rfl, ?_⟩, ?_⟩
  · change (p.1 (⟨u, y.1⟩ : mckayWormaldPort (fun _ : Fin n => d))).1 = v
    have hy := y.2
    change (mckayWormaldConstantDegreePortEquiv n d
      (p.1 ((mckayWormaldConstantDegreePortEquiv n d).symm (u, y.1)))).1 = v at hy
    rw [mckayWormaldConstantDegreePortEquiv_symm_apply] at hy
    rw [mckayWormaldConstantDegreePortEquiv_fst_apply] at hy
    exact hy
  · apply Subtype.ext
    rfl

theorem mckayWormaldConstantDegreeCellMultiplicity_eq {n d : ℕ}
    (p : FinitePairingOn (mckayWormaldPort (fun _ : Fin n => d)))
    (u v : Fin n) :
    mckayWormaldCellMultiplicity (fun _ : Fin n => d) p u v =
      pairingCellMultiplicity (mckayWormaldConstantDegreePairing p) u v := by
  exact Fintype.card_congr (Equiv.ofBijective
    (mckayWormaldConstantDegreeCellFiberMap p u v)
    ⟨mckayWormaldConstantDegreeCellFiberMap_injective p u v,
      mckayWormaldConstantDegreeCellFiberMap_surjective p u v⟩)

/-- The pairing maps the `(u, v)` cell-pair fibre bijectively onto the `(v, u)` fibre. -/
noncomputable def mckayWormaldCellPairFiberEquiv {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u v : Fin n) :
    mckayWormaldCellPairFiber k p u v ≃ mckayWormaldCellPairFiber k p v u where
  toFun x :=
    ⟨p.1 x.1, x.2.2, by
      rw [p.property.1 x.1]
      exact x.2.1⟩
  invFun x :=
    ⟨p.1 x.1, x.2.2, by
      rw [p.property.1 x.1]
      exact x.2.1⟩
  left_inv x := by
    apply Subtype.ext
    exact p.property.1 x.1
  right_inv x := by
    apply Subtype.ext
    exact p.property.1 x.1

lemma mckayWormaldCellMultiplicity_comm {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u v : Fin n) :
    mckayWormaldCellMultiplicity k p u v =
      mckayWormaldCellMultiplicity k p v u := by
  exact Fintype.card_congr (mckayWormaldCellPairFiberEquiv k p u v)

/-- The ports of cell `u` are indexed by `Fin (k u)`. -/
noncomputable def mckayWormaldPortCellEquiv {n : ℕ} (k : Fin n → ℕ) (u : Fin n) :
    Fin (k u) ≃ {x : mckayWormaldPort k // x.1 = u} where
  toFun i := ⟨⟨u, i⟩, rfl⟩
  invFun x := by
    rcases x with ⟨⟨v, i⟩, hv⟩
    change v = u at hv
    subst v
    exact i
  left_inv i := by
    rfl
  right_inv x := by
    rcases x with ⟨⟨v, i⟩, hv⟩
    change v = u at hv
    subst v
    rfl

theorem mckayWormaldPortCell_card_ne {n : ℕ} (k : Fin n → ℕ) (u : Fin n)
    (x : mckayWormaldPort k) (hx : x.1 = u) :
    Fintype.card {y : mckayWormaldPort k // y.1 = u ∧ y ≠ x} = k u - 1 := by
  let x' : {y : mckayWormaldPort k // y.1 = u} := ⟨x, hx⟩
  let e :
      {y : mckayWormaldPort k // y.1 = u ∧ y ≠ x} ≃
        {y : {z : mckayWormaldPort k // z.1 = u} // y ≠ x'} := {
    toFun := fun y => ⟨⟨y.1, y.2.1⟩, by
      intro h
      apply y.2.2
      exact congrArg Subtype.val h⟩
    invFun := fun y => ⟨y.1.1, y.1.2, by
      intro h
      apply y.2
      apply Subtype.ext
      exact h⟩
    left_inv := by
      intro y
      apply Subtype.ext
      rfl
    right_inv := by
      intro y
      apply Subtype.ext
      rfl}
  rw [Fintype.card_congr e]
  rw [Fintype.card_subtype_compl (fun y : {z : mckayWormaldPort k // z.1 = u} => y = x')]
  rw [Fintype.card_subtype_eq x']
  have hcard : Fintype.card {z : mckayWormaldPort k // z.1 = u} = k u := by
    simpa using (Fintype.card_congr (mckayWormaldPortCellEquiv k u)).symm
  omega

/-- The ports of cell `u`, split according to the cell containing their mate. -/
noncomputable def mckayWormaldPortSourceFiberEquiv {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u : Fin n) :
    {x : mckayWormaldPort k // x.1 = u} ≃
      Σ v : Fin n, mckayWormaldCellPairFiber k p u v where
  toFun x :=
    ⟨(p.1 x.1).1, ⟨x.1, x.2, rfl⟩⟩
  invFun z := ⟨z.2.1, z.2.2.1⟩
  left_inv x := by
    apply Subtype.ext
    rfl
  right_inv z := by
    rcases z with ⟨v, ⟨⟨u', i⟩, hu, hv⟩⟩
    change u' = u at hu
    subst u'
    change (p.1 ⟨u, i⟩).1 = v at hv
    subst v
    rfl

theorem mckayWormaldCellMultiplicity_row_sum {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (u : Fin n) :
    ∑ v : Fin n, mckayWormaldCellMultiplicity k p u v = k u := by
  have hcard := Fintype.card_congr (mckayWormaldPortSourceFiberEquiv k p u)
  rw [Fintype.card_sigma] at hcard
  have hsource : Fintype.card {x : mckayWormaldPort k // x.1 = u} = k u := by
    calc
      Fintype.card {x : mckayWormaldPort k // x.1 = u} = Fintype.card (Fin (k u)) :=
        (Fintype.card_congr (mckayWormaldPortCellEquiv k u)).symm
      _ = k u := Fintype.card_fin _
  rw [hsource] at hcard
  simpa [mckayWormaldCellMultiplicity] using hcard.symm

/-- The number of endpoints in cell `u` paired into cell `v` that `H` requires: `2 μ_H(uu)` for a
loop, since a loop has both endpoints in its cell, and `μ_H(uv)` for `u ≠ v`. -/
def mckayWormaldRequiredCellMultiplicity {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) (u v : Fin n) : ℕ :=
  if u = v then 2 * H.multiplicity u v else H.multiplicity u v

theorem mckayWormaldMultigraphDegree_eq_requiredCellMultiplicity_sum
    {n : ℕ} (H : MckayWormaldMultigraph (Fin n)) (u : Fin n) :
    mckayWormaldMultigraphDegree H u =
      ∑ v : Fin n, mckayWormaldRequiredCellMultiplicity H u v := by
  calc
    mckayWormaldMultigraphDegree H u =
        (∑ v ∈ (Finset.univ.erase u), H.multiplicity u v) +
          2 * H.multiplicity u u := by
      unfold mckayWormaldMultigraphDegree
      omega
    _ = (∑ v ∈ (Finset.univ.erase u),
          mckayWormaldRequiredCellMultiplicity H u v) +
          mckayWormaldRequiredCellMultiplicity H u u := by
      congr 1
      · apply Finset.sum_congr rfl
        intro v hv
        have hvu : v ≠ u := Finset.ne_of_mem_erase hv
        have huv : u ≠ v := Ne.symm hvu
        simp [mckayWormaldRequiredCellMultiplicity, huv]
      · simp [mckayWormaldRequiredCellMultiplicity]
    _ = ∑ v : Fin n, mckayWormaldRequiredCellMultiplicity H u v := by
      rw [Finset.sum_erase_add (s := (Finset.univ : Finset (Fin n)))
        (f := fun v => mckayWormaldRequiredCellMultiplicity H u v) (a := u) (by simp)]

/-- The number of families of injections `Fin (j v) ↪ A v` is
`∏_v [|A v|]_{j v}` (falling factorials). -/
theorem mckayWormaldCellPortSelection_card
    {n : ℕ} (A : Fin n → Type*) [∀ v, Fintype (A v)] (j : Fin n → ℕ) :
    Fintype.card (∀ v, Fin (j v) ↪ A v) =
      ∏ v : Fin n, Nat.descFactorial (Fintype.card (A v)) (j v) := by
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro v hv
  simp

/-- The graph class `𝒞(L, H; k)` of McKay–Wormald: pairings of the ports of `k` whose multigraph
has exactly the multiplicities of `H` on the edges of `L` (a loop of multiplicity `m` counted as
`2m` endpoints) and is simple outside `L`. -/
def mckayWormaldGraphClass {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ) :=
  {p : FinitePairingOn (mckayWormaldPort k) //
    (∀ u v, L.Adj u v →
      mckayWormaldCellMultiplicity k p u v =
        mckayWormaldRequiredCellMultiplicity H u v) ∧
      (∀ u v, ¬ L.Adj u v → mckayWormaldCellMultiplicity k p u v ≤ 1)}

/-- If `H` is supported by `L` and `𝒞(L, H; k)` is nonempty, then `h_v ≤ k_v` for every
vertex `v`. -/
theorem mckayWormaldGraphClass_degree_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    mckayWormaldMultigraphDegree H v ≤ k v := by
  rw [mckayWormaldMultigraphDegree_eq_requiredCellMultiplicity_sum,
    ← mckayWormaldCellMultiplicity_row_sum k p.1 v]
  apply Finset.sum_le_sum
  intro u hu
  by_cases huv : L.Adj v u
  · exact le_of_eq (p.2.1 v u huv).symm
  · have hHzero : H.multiplicity v u = 0 := by
      by_contra h
      exact huv (hHsupport h)
    have hne : v ≠ u := by
      intro h
      subst u
      exact huv (L.loop v)
    have hrequired :
        mckayWormaldRequiredCellMultiplicity H v u = 0 := by
      simp [mckayWormaldRequiredCellMultiplicity, hne, hHzero]
    simp [hrequired]

noncomputable instance mckayWormaldGraphClassFintype {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ) : Fintype (mckayWormaldGraphClass L H k) := by
  unfold mckayWormaldGraphClass
  infer_instance

/-- Unordered pairs of distinct vertices, represented by `(u, v)` with `u < v`. -/
def mckayWormaldNonloopCellPair (n : ℕ) :=
  {uv : Fin n × Fin n // uv.1 < uv.2}

noncomputable instance mckayWormaldNonloopCellPairFintype (n : ℕ) :
    Fintype (mckayWormaldNonloopCellPair n) := by
  unfold mckayWormaldNonloopCellPair
  infer_instance

/-- Unordered non-loop pairs, reindexed by the smaller endpoint `u` and the interval `Ioi u`. -/
noncomputable def mckayWormaldNonloopCellPairSigmaEquiv (n : ℕ) :
    mckayWormaldNonloopCellPair n ≃
      Σ u : Fin n, {v : Fin n // v ∈ Finset.Ioi u} where
  toFun uv := ⟨uv.1.1, ⟨uv.1.2, (Finset.mem_Ioi).2 uv.2⟩⟩
  invFun z := ⟨⟨z.1, z.2.1⟩, (Finset.mem_Ioi).1 z.2.2⟩
  left_inv uv := by
    rcases uv with ⟨⟨u, v⟩, huv⟩
    rfl
  right_inv z := by
    rcases z with ⟨u, ⟨v, hv⟩⟩
    rfl

theorem mckayWormaldNonloopCellPair_prod_eq_nested
    {n : ℕ} (f : Fin n → Fin n → ℝ) :
    (∏ uv : mckayWormaldNonloopCellPair n, f uv.1.1 uv.1.2) =
      ∏ u : Fin n, ∏ v ∈ Finset.Ioi u, f u v := by
  rw [Fintype.prod_equiv (mckayWormaldNonloopCellPairSigmaEquiv n)
    (fun uv : mckayWormaldNonloopCellPair n => f uv.1.1 uv.1.2)
    (fun z : Σ u : Fin n, {v : Fin n // v ∈ Finset.Ioi u} =>
      f z.1 z.2.1)]
  · rw [Fintype.prod_sigma]
    apply Finset.prod_congr rfl
    intro u hu
    change (∏ v : {v : Fin n // v ∈ Finset.Ioi u}, f u v.1) =
      ∏ v ∈ Finset.Ioi u, f u v
    symm
    exact Finset.prod_subtype (p := fun v : Fin n => v ∈ Finset.Ioi u)
      (Finset.Ioi u) (fun v => Iff.rfl) (fun v => f u v)
  · intro ⟨⟨u, v⟩, huv⟩
    rfl

/-- The loop edges of `p` at cell `v`, one representative per edge: the lower orbit of the mate
involution on the `(v, v)` cell-pair fibre. The orientation comes from an arbitrary enumeration
and only serves to divide the fibre size by two. -/
noncomputable def mckayWormaldLoopPairOccurrence {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k)) (v : Fin n) :=
  mckayWormaldLowerOrbit (fun x : mckayWormaldCellPairFiber k p v v =>
    (mckayWormaldCellPairFiberEquiv k p v v) x)

noncomputable instance mckayWormaldLoopPairOccurrenceFintype {n : ℕ}
    (k : Fin n → ℕ) (p : FinitePairingOn (mckayWormaldPort k)) (v : Fin n) :
    Fintype (mckayWormaldLoopPairOccurrence k p v) := by
  unfold mckayWormaldLoopPairOccurrence
  infer_instance

theorem mckayWormaldLoopPairOccurrence_card_mul_two {n : ℕ}
    (k : Fin n → ℕ) (p : FinitePairingOn (mckayWormaldPort k)) (v : Fin n) :
    2 * Fintype.card (mckayWormaldLoopPairOccurrence k p v) =
      mckayWormaldCellMultiplicity k p v v := by
  have hinv : Function.Involutive
      (fun x : mckayWormaldCellPairFiber k p v v =>
        (mckayWormaldCellPairFiberEquiv k p v v) x) := by
    intro x
    exact (mckayWormaldCellPairFiberEquiv k p v v).left_inv x
  have hfree : ∀ x : mckayWormaldCellPairFiber k p v v,
      (mckayWormaldCellPairFiberEquiv k p v v) x ≠ x := by
    intro x h
    apply p.property.2 x.1
    exact congrArg Subtype.val h
  have h := mckayWormaldLowerOrbit_card_mul_two
    (fun x : mckayWormaldCellPairFiber k p v v =>
      (mckayWormaldCellPairFiberEquiv k p v v) x) hinv hfree
  simpa [mckayWormaldLoopPairOccurrence, mckayWormaldCellMultiplicity] using h

/-- A marked copy of `J` in the pairing `p`: for each `v`, an injective choice of `μ_J(vv)` loop
edges of `p` at `v`, and for each pair `u < v`, an injective choice of `μ_J(uv)` ports of cell
`u` paired into cell `v`. -/
def mckayWormaldPairOccurrenceMarking {n : ℕ} (k : Fin n → ℕ)
    (p : FinitePairingOn (mckayWormaldPort k))
    (J : MckayWormaldMultigraph (Fin n)) :=
  (∀ v : Fin n,
      Fin (J.multiplicity v v) ↪ mckayWormaldLoopPairOccurrence k p v) ×
    (∀ uv : mckayWormaldNonloopCellPair n,
      Fin (J.multiplicity uv.1.1 uv.1.2) ↪
        mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)

noncomputable instance mckayWormaldPairOccurrenceMarkingFintype {n : ℕ}
    (k : Fin n → ℕ) (p : FinitePairingOn (mckayWormaldPort k))
    (J : MckayWormaldMultigraph (Fin n)) :
    Fintype (mckayWormaldPairOccurrenceMarking k p J) := by
  unfold mckayWormaldPairOccurrenceMarking
  infer_instance

/-- Labels for the edges of `J`, counted with multiplicity: a loop label `(v, t)` with
`t < μ_J(vv)`, or a non-loop label `(uv, t)` with `u < v` and `t < μ_J(uv)`. A marking assigns
each label a source endpoint. -/
def mckayWormaldPairOccurrenceIndex {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :=
  (Σ v : Fin n, Fin (J.multiplicity v v)) ⊕
    (Σ uv : mckayWormaldNonloopCellPair n,
      Fin (J.multiplicity uv.1.1 uv.1.2))

noncomputable instance mckayWormaldPairOccurrenceIndexFintype {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :
    Fintype (mckayWormaldPairOccurrenceIndex J) := by
  unfold mckayWormaldPairOccurrenceIndex
  infer_instance

/-- The source endpoint a marking assigns to a label: the representative of a marked loop edge,
or the port in the smaller cell of a marked non-loop edge. -/
def mckayWormaldPairOccurrenceSourcePoint {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    mckayWormaldPairOccurrenceIndex J → mckayWormaldPort k
  | Sum.inl z => ((m.1 z.1 z.2).1).1
  | Sum.inr z => (m.2 z.1 z.2).1

theorem mckayWormaldPairOccurrenceSourcePoint_injective
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    Function.Injective (mckayWormaldPairOccurrenceSourcePoint m) := by
  have hcross :
      ∀ (v : Fin n) (i : Fin (J.multiplicity v v))
        (uv : mckayWormaldNonloopCellPair n)
        (j : Fin (J.multiplicity uv.1.1 uv.1.2)),
        mckayWormaldPairOccurrenceSourcePoint m (Sum.inl ⟨v, i⟩) ≠
          mckayWormaldPairOccurrenceSourcePoint m (Sum.inr ⟨uv, j⟩) := by
    intro v i uv j h
    have hsource :
        ((m.1 v i).1).1 = (m.2 uv j).1 := h
    have hcell :
        v = uv.1.1 := by
      calc
        v = (((m.1 v i).1).1).1 := (((m.1 v i).1).2.1).symm
        _ = ((m.2 uv j).1).1 := congrArg (fun x : mckayWormaldPort k => x.1) hsource
        _ = uv.1.1 := (m.2 uv j).2.1
    have hmate :
        ((p.1 ((m.1 v i).1).1).1) =
          ((p.1 (m.2 uv j).1).1) := by
      exact congrArg (fun x : mckayWormaldPort k => (p.1 x).1) hsource
    have hloopMate :
        ((p.1 ((m.1 v i).1).1).1) = v :=
      ((m.1 v i).1).2.2
    have hnonloopMate :
        ((p.1 (m.2 uv j).1).1) = uv.1.2 :=
      (m.2 uv j).2.2
    have huv : uv.1.1 = uv.1.2 := by
      calc
        uv.1.1 = v := hcell.symm
        _ = ((p.1 ((m.1 v i).1).1).1) := hloopMate.symm
        _ = ((p.1 (m.2 uv j).1).1) := hmate
        _ = uv.1.2 := hnonloopMate
    exact (ne_of_lt uv.2) huv

  intro a b hab
  rcases a with a | a
  · rcases a with ⟨v, i⟩
    rcases b with b | b
    · rcases b with ⟨w, j⟩
      have hvw : v = w := by
        calc
          v = ((m.1 v i).1).1.1 := (((m.1 v i).1).2.1).symm
          _ = ((m.1 w j).1).1.1 :=
            congrArg (fun x : mckayWormaldPort k => x.1) hab
          _ = w := ((m.1 w j).1).2.1
      subst w
      have hocc : m.1 v i = m.1 v j := by
        apply Subtype.ext
        apply Subtype.ext
        exact hab
      have hij : i = j := (m.1 v).injective hocc
      subst j
      rfl
    · rcases b with ⟨uv, j⟩
      exact False.elim (hcross v i uv j hab)
  · rcases a with ⟨uv, i⟩
    rcases b with b | b
    · rcases b with ⟨v, j⟩
      exfalso
      apply hcross v j uv i
      exact hab.symm
    · rcases b with ⟨uw, j⟩
      have hsource :
          (m.2 uv i).1 = (m.2 uw j).1 := hab
      have hcell :
          uv.1.1 = uw.1.1 := by
        calc
          uv.1.1 = ((m.2 uv i).1).1 := (((m.2 uv i).2).1).symm
          _ = ((m.2 uw j).1).1 :=
            congrArg (fun x : mckayWormaldPort k => x.1) hsource
          _ = uw.1.1 := (m.2 uw j).2.1
      have hmate :
          ((p.1 (m.2 uv i).1).1) =
            ((p.1 (m.2 uw j).1).1) := by
        exact congrArg (fun x : mckayWormaldPort k => (p.1 x).1) hsource
      have htarget :
          uv.1.2 = uw.1.2 := by
        calc
          uv.1.2 = ((p.1 (m.2 uv i).1).1) := ((m.2 uv i).2.2).symm
          _ = ((p.1 (m.2 uw j).1).1) := hmate
          _ = uw.1.2 := (m.2 uw j).2.2
      have huv : uv = uw := by
        apply Subtype.ext
        exact Prod.ext hcell htarget
      subst uw
      have hij : i = j := (m.2 uv).injective (Subtype.ext hsource)
      subst j
      rfl

/-- The set of source endpoints of all marked edges. -/
noncomputable def mckayWormaldPairOccurrenceSourceSet {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    Finset (mckayWormaldPort k) :=
  Finset.univ.image (mckayWormaldPairOccurrenceSourcePoint m)

theorem mckayWormaldPairOccurrenceSourceSet_card
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    (mckayWormaldPairOccurrenceSourceSet m).card =
      Fintype.card (mckayWormaldPairOccurrenceIndex J) := by
  rw [mckayWormaldPairOccurrenceSourceSet,
    Finset.card_image_of_injective _
      (mckayWormaldPairOccurrenceSourcePoint_injective m),
    Finset.card_univ]

theorem mckayWormaldPairOccurrenceSourcePoint_ne_mate
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    ∀ a b : mckayWormaldPairOccurrenceIndex J,
      mckayWormaldPairOccurrenceSourcePoint m a ≠
        p.1 (mckayWormaldPairOccurrenceSourcePoint m b) := by
  intro a b h
  rcases a with a | a
  · rcases a with ⟨v, i⟩
    rcases b with b | b
    · rcases b with ⟨w, j⟩
      have hvw : v = w := by
        calc
          v = (((m.1 v i).1).1).1 := (((m.1 v i).1).2.1).symm
          _ = (((p.1 ((m.1 w j).1).1).1)) := congrArg
            (fun x : mckayWormaldPort k => x.1) h
          _ = w := ((m.1 w j).1).2.2
      subst w
      have hcf :
          (m.1 v i).1 =
            mckayWormaldCellPairFiberEquiv k p v v ((m.1 v j).1) := by
        apply Subtype.ext
        exact h
      have hinv : Function.Involutive
          (fun x : mckayWormaldCellPairFiber k p v v =>
            (mckayWormaldCellPairFiberEquiv k p v v) x) := by
        intro x
        exact (mckayWormaldCellPairFiberEquiv k p v v).left_inv x
      exact mckayWormaldLowerOrbit_val_ne_f
        (fun x : mckayWormaldCellPairFiber k p v v =>
          (mckayWormaldCellPairFiberEquiv k p v v) x) hinv
        (m.1 v i) (m.1 v j) hcf
    · rcases b with ⟨uv, j⟩
      have hcell :
          v = uv.1.2 := by
        calc
          v = (((m.1 v i).1).1).1 := (((m.1 v i).1).2.1).symm
          _ = ((p.1 (m.2 uv j).1).1) := congrArg
            (fun x : mckayWormaldPort k => x.1) h
          _ = uv.1.2 := (m.2 uv j).2.2
      have hback :
          p.1 ((m.1 v i).1).1 = (m.2 uv j).1 := by
        calc
          p.1 ((m.1 v i).1).1 =
              p.1 (p.1 (m.2 uv j).1) := congrArg p.1 h
          _ = (m.2 uv j).1 := p.property.1 _
      have hmatecell :
          v = uv.1.1 := by
        calc
          v = (p.1 ((m.1 v i).1).1).1 := ((m.1 v i).1).2.2.symm
          _ = ((m.2 uv j).1).1 := congrArg
            (fun x : mckayWormaldPort k => x.1) hback
          _ = uv.1.1 := (m.2 uv j).2.1
      have huv : uv.1.1 = uv.1.2 := by
        calc
          uv.1.1 = v := hmatecell.symm
          _ = uv.1.2 := hcell
      exact (ne_of_lt uv.2) huv
  · rcases a with ⟨uv, i⟩
    rcases b with b | b
    · rcases b with ⟨v, j⟩
      have hcell :
          uv.1.1 = v := by
        calc
          uv.1.1 = ((m.2 uv i).1).1 := (((m.2 uv i).2).1).symm
          _ = ((p.1 ((m.1 v j).1).1).1) := congrArg
            (fun x : mckayWormaldPort k => x.1) h
          _ = v := ((m.1 v j).1).2.2
      have hback :
          p.1 (m.2 uv i).1 = ((m.1 v j).1).1 := by
        calc
          p.1 (m.2 uv i).1 =
              p.1 (p.1 ((m.1 v j).1).1) := congrArg p.1 h
          _ = ((m.1 v j).1).1 := p.property.1 _
      have hmatecell :
          uv.1.2 = v := by
        calc
          uv.1.2 = (p.1 (m.2 uv i).1).1 := ((m.2 uv i).2.2).symm
          _ = (((m.1 v j).1).1).1 := congrArg
            (fun x : mckayWormaldPort k => x.1) hback
          _ = v := ((m.1 v j).1).2.1
      have huv : uv.1.1 = uv.1.2 := by
        calc
          uv.1.1 = v := hcell
          _ = uv.1.2 := hmatecell.symm
      exact (ne_of_lt uv.2) huv
    · rcases b with ⟨uw, j⟩
      have hsource :
          (m.2 uv i).1 = p.1 (m.2 uw j).1 := h
      have hcell :
          uv.1.1 = uw.1.2 := by
        calc
          uv.1.1 = ((m.2 uv i).1).1 := (((m.2 uv i).2).1).symm
          _ = ((p.1 (m.2 uw j).1).1) := congrArg
            (fun x : mckayWormaldPort k => x.1) hsource
          _ = uw.1.2 := (m.2 uw j).2.2
      have hback :
          p.1 (m.2 uv i).1 = (m.2 uw j).1 := by
        calc
          p.1 (m.2 uv i).1 =
              p.1 (p.1 (m.2 uw j).1) := congrArg p.1 hsource
          _ = (m.2 uw j).1 := p.property.1 _
      have hcell' :
          uv.1.2 = uw.1.1 := by
        calc
          uv.1.2 = (p.1 (m.2 uv i).1).1 := ((m.2 uv i).2.2).symm
          _ = ((m.2 uw j).1).1 := congrArg
            (fun x : mckayWormaldPort k => x.1) hback
          _ = uw.1.1 := (m.2 uw j).2.1
      have hbad : uw.1.2 < uw.1.1 := by
        calc
          uw.1.2 = uv.1.1 := hcell.symm
          _ < uv.1.2 := uv.2
          _ = uw.1.1 := hcell'
      exact (lt_asymm uw.2 hbad)

theorem mckayWormaldPairOccurrenceSourceSet_disjoint_mate
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    Disjoint (mckayWormaldPairOccurrenceSourceSet m)
      ((mckayWormaldPairOccurrenceSourceSet m).image p.1) := by
  rw [Finset.disjoint_left]
  intro x hx hximage
  rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
  rcases Finset.mem_image.mp hximage with ⟨y, hy, hpy⟩
  rcases Finset.mem_image.mp hy with ⟨b, hb, hby⟩
  apply mckayWormaldPairOccurrenceSourcePoint_ne_mate m a b
  calc
    mckayWormaldPairOccurrenceSourcePoint m a = x := hax
    _ = p.1 y := hpy.symm
    _ = p.1 (mckayWormaldPairOccurrenceSourcePoint m b) :=
      congrArg p.1 hby.symm

/-- The partial pairing formed by the marked edges: its support is the set of marked source
endpoints and their mates, and its mate map is that of `p`. -/
noncomputable def mckayWormaldPairOccurrencePartialPairing
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    PartialPairing (mckayWormaldPort k) where
  support := mckayWormaldPairOccurrenceSourceSet m ∪
    (mckayWormaldPairOccurrenceSourceSet m).image p.1
  mate := fun x => ⟨p.1 x.1, by
    rcases Finset.mem_union.mp x.2 with hx | hx
    · exact Finset.mem_union.mpr
        (Or.inr (Finset.mem_image.mpr ⟨x.1, hx, rfl⟩))
    · rcases Finset.mem_image.mp hx with ⟨y, hy, hxy⟩
      apply Finset.mem_union.mpr
      left
      have hpx : p.1 x.1 = y := by
        rw [← hxy]
        exact p.property.1 y
      rw [hpx]
      exact hy⟩
  involutive := by
    intro x
    apply Subtype.ext
    change p.1 (p.1 x.1) = x.1
    exact p.property.1 x.1
  fixedFree := by
    intro x h
    apply p.property.2 x.1
    exact congrArg Subtype.val h

theorem mckayWormaldPairOccurrencePartialPairing_extends
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    pairingExtends (mckayWormaldPairOccurrencePartialPairing m) p := by
  intro x
  rfl

theorem mckayWormaldPairOccurrencePartialPairing_support_card
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    (mckayWormaldPairOccurrencePartialPairing m).support.card =
      2 * Fintype.card (mckayWormaldPairOccurrenceIndex J) := by
  change (mckayWormaldPairOccurrenceSourceSet m ∪
      (mckayWormaldPairOccurrenceSourceSet m).image p.1).card = _
  rw [Finset.card_union_of_disjoint
      (mckayWormaldPairOccurrenceSourceSet_disjoint_mate m),
    Finset.card_image_of_injective _ (fun x y h => by
      calc
        x = p.1 (p.1 x) := (p.property.1 x).symm
        _ = p.1 (p.1 y) := congrArg p.1 h
        _ = y := p.property.1 y),
    mckayWormaldPairOccurrenceSourceSet_card m]
  omega

theorem mckayWormaldPairOccurrencePartialPairing_complement_card
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    Fintype.card
        (PartialPairing.complement
          (mckayWormaldPairOccurrencePartialPairing m)) =
      (∑ v : Fin n, k v) -
        2 * Fintype.card (mckayWormaldPairOccurrenceIndex J) := by
  have hcomp :
      Fintype.card
          (PartialPairing.complement
            (mckayWormaldPairOccurrencePartialPairing m)) =
        Fintype.card (mckayWormaldPort k) -
          (mckayWormaldPairOccurrencePartialPairing m).support.card := by
    change Fintype.card
        {x : mckayWormaldPort k //
          x ∉ (mckayWormaldPairOccurrencePartialPairing m).support} =
      Fintype.card (mckayWormaldPort k) -
        (mckayWormaldPairOccurrencePartialPairing m).support.card
    rw [Fintype.card_subtype_compl]
    simp
  have hport : Fintype.card (mckayWormaldPort k) =
      ∑ v : Fin n, k v := by
    change Fintype.card (Σ v : Fin n, Fin (k v)) = _
    rw [Fintype.card_sigma]
    simp
  rw [hcomp, hport,
    mckayWormaldPairOccurrencePartialPairing_support_card m]

theorem mckayWormaldPairOccurrenceIndex_card_eq_edgeCount
    {n : ℕ} (J : MckayWormaldMultigraph (Fin n)) :
    Fintype.card (mckayWormaldPairOccurrenceIndex J) =
      mckayWormaldMultigraphEdgeCount J := by
  change Fintype.card
      ((Σ v : Fin n, Fin (J.multiplicity v v)) ⊕
        (Σ uv : mckayWormaldNonloopCellPair n,
          Fin (J.multiplicity uv.1.1 uv.1.2))) = _
  rw [Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
  simp only [Fintype.card_fin]
  unfold mckayWormaldMultigraphEdgeCount
  have hsum :
      (∑ x : mckayWormaldNonloopCellPair n,
          J.multiplicity x.1.1 x.1.2) =
        ∑ u : Fin n, ∑ v ∈ Finset.Ioi u, J.multiplicity u v := by
    rw [Fintype.sum_equiv (mckayWormaldNonloopCellPairSigmaEquiv n)
      (fun x : mckayWormaldNonloopCellPair n =>
        J.multiplicity x.1.1 x.1.2)
      (fun z : Σ u : Fin n, {v : Fin n // v ∈ Finset.Ioi u} =>
        J.multiplicity z.1 z.2.1)
      (by
        intro x
        rfl)]
    rw [Fintype.sum_sigma]
    apply Finset.sum_congr rfl
    intro u hu
    change (∑ v : {v : Fin n // v ∈ Finset.Ioi u}, J.multiplicity u v.1) =
      ∑ v ∈ Finset.Ioi u, J.multiplicity u v
    symm
    exact Finset.sum_subtype (p := fun v : Fin n => v ∈ Finset.Ioi u)
      (Finset.Ioi u) (fun v => Iff.rfl) (fun v => J.multiplicity u v)
  rw [hsum]

theorem mckayWormaldPairOccurrenceExtensions_card
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J)
    (M : ℕ)
    (hM : Fintype.card (mckayWormaldPort k) = 2 * M) :
    Fintype.card
        (pairingExtensions (mckayWormaldPairOccurrencePartialPairing m)) =
      (2 * (M - mckayWormaldMultigraphEdgeCount J) - 1).doubleFactorial := by
  apply pairingExtensions_card_eq_doubleFactorial
    (mckayWormaldPairOccurrencePartialPairing m) M
  · exact hM
  · rw [mckayWormaldPairOccurrencePartialPairing_support_card,
      mckayWormaldPairOccurrenceIndex_card_eq_edgeCount]

theorem mckayWormaldPairOccurrenceMarking_card {n : ℕ}
    (k : Fin n → ℕ) (p : FinitePairingOn (mckayWormaldPort k))
    (J : MckayWormaldMultigraph (Fin n)) :
    Fintype.card (mckayWormaldPairOccurrenceMarking k p J) =
      (∏ v : Fin n,
        Nat.descFactorial
          (Fintype.card (mckayWormaldLoopPairOccurrence k p v))
          (J.multiplicity v v)) *
      (∏ uv : mckayWormaldNonloopCellPair n,
        Nat.descFactorial
        (Fintype.card
            (mckayWormaldCellPairFiber k p uv.1.1 uv.1.2))
          (J.multiplicity uv.1.1 uv.1.2)) := by
  change Fintype.card
      ((∀ v : Fin n,
          Fin (J.multiplicity v v) ↪ mckayWormaldLoopPairOccurrence k p v) ×
        (∀ uv : mckayWormaldNonloopCellPair n,
          Fin (J.multiplicity uv.1.1 uv.1.2) ↪
            mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)) = _
  rw [Fintype.card_prod, Fintype.card_pi, Fintype.card_pi]
  apply congrArg₂ Nat.mul
  · apply Finset.prod_congr rfl
    intro v hv
    simp
  · apply Finset.prod_congr rfl
    intro uv huv
    simp

theorem mckayWormaldGraphClass_pairOccurrenceMarking_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    Fintype.card (mckayWormaldPairOccurrenceMarking k p.1 J) =
      (∏ v : Fin n,
        Nat.descFactorial
          ((mckayWormaldMultigraphAdd H J).multiplicity v v)
          (J.multiplicity v v)) *
      (∏ uv : mckayWormaldNonloopCellPair n,
        Nat.descFactorial
          ((mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2)
          (J.multiplicity uv.1.1 uv.1.2)) := by
  rw [mckayWormaldPairOccurrenceMarking_card]
  apply congrArg₂ Nat.mul
  · apply Finset.prod_congr rfl
    intro v hv
    have hhalf := mckayWormaldLoopPairOccurrence_card_mul_two k p.1 v
    have hexact := p.2.1 v v (L.loop v)
    have hexact' :
        mckayWormaldCellMultiplicity k p.1 v v =
          2 * (mckayWormaldMultigraphAdd H J).multiplicity v v := by
      simpa [mckayWormaldRequiredCellMultiplicity] using hexact
    have hcard :
        Fintype.card (mckayWormaldLoopPairOccurrence k p.1 v) =
          (mckayWormaldMultigraphAdd H J).multiplicity v v := by
      omega
    rw [hcard]
  · apply Finset.prod_congr rfl
    intro uv huv
    by_cases hzero : J.multiplicity uv.1.1 uv.1.2 = 0
    · simp [hzero]
    · have hpos :
          (mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2 ≠ 0 := by
        simp only [mckayWormaldMultigraphAdd]
        omega
      have hadj : L.Adj uv.1.1 uv.1.2 := hHJsupport hpos
      have hexact := p.2.1 uv.1.1 uv.1.2 hadj
      have hne : uv.1.1 ≠ uv.1.2 := ne_of_lt uv.2
      have hcell :
          mckayWormaldCellMultiplicity k p.1 uv.1.1 uv.1.2 =
            (mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2 := by
        simpa [mckayWormaldRequiredCellMultiplicity, hne] using hexact
      change Nat.descFactorial
        (mckayWormaldCellMultiplicity k p.1 uv.1.1 uv.1.2)
        (J.multiplicity uv.1.1 uv.1.2) = _
      rw [hcell]

theorem mckayWormaldGraphClass_pairOccurrenceMarking_sigma_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    Fintype.card
        (Σ p : mckayWormaldGraphClass
            L (mckayWormaldMultigraphAdd H J) k,
          mckayWormaldPairOccurrenceMarking k p.1 J) =
      Fintype.card
          (mckayWormaldGraphClass
            L (mckayWormaldMultigraphAdd H J) k) *
        ((∏ v : Fin n,
          Nat.descFactorial
            ((mckayWormaldMultigraphAdd H J).multiplicity v v)
            (J.multiplicity v v)) *
        (∏ uv : mckayWormaldNonloopCellPair n,
          Nat.descFactorial
            ((mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2)
            (J.multiplicity uv.1.1 uv.1.2))) := by
  rw [Fintype.card_sigma]
  let C : ℕ :=
    (∏ v : Fin n,
      Nat.descFactorial
        ((mckayWormaldMultigraphAdd H J).multiplicity v v)
        (J.multiplicity v v)) *
    (∏ uv : mckayWormaldNonloopCellPair n,
      Nat.descFactorial
        ((mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2)
        (J.multiplicity uv.1.1 uv.1.2))
  change (∑ p : mckayWormaldGraphClass
      L (mckayWormaldMultigraphAdd H J) k,
      Fintype.card (mckayWormaldPairOccurrenceMarking k p.1 J)) =
    Fintype.card
      (mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k) * C
  calc
    (∑ p : mckayWormaldGraphClass
        L (mckayWormaldMultigraphAdd H J) k,
        Fintype.card (mckayWormaldPairOccurrenceMarking k p.1 J)) =
        ∑ _p : mckayWormaldGraphClass
          L (mckayWormaldMultigraphAdd H J) k, C := by
      apply Finset.sum_congr rfl
      intro p hp
      exact mckayWormaldGraphClass_pairOccurrenceMarking_card p hHJsupport
    _ = Fintype.card
          (mckayWormaldGraphClass
            L (mckayWormaldMultigraphAdd H J) k) * C := by
      simp [C]

set_option maxHeartbeats 1200000 in
/-- Counts the pairings in `𝒞(L, H + J; k)` together with a marked copy of `J` and a completion of
the marked partial pairing to a perfect matching. This is the unrestricted side of the
valid-completion comparison in McKay–Wormald Lemma 3.3: the completions need not be simple
outside `L`. -/
theorem mckayWormaldGraphClass_pairOccurrenceMarking_extensions_sigma_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (M : ℕ)
    (hM : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    Fintype.card
        (Σ p : mckayWormaldGraphClass
            L (mckayWormaldMultigraphAdd H J) k,
          Σ m : mckayWormaldPairOccurrenceMarking k p.1 J,
            pairingExtensions
              (mckayWormaldPairOccurrencePartialPairing m)) =
      Fintype.card
          (mckayWormaldGraphClass
            L (mckayWormaldMultigraphAdd H J) k) *
        ((∏ v : Fin n,
          Nat.descFactorial
            ((mckayWormaldMultigraphAdd H J).multiplicity v v)
            (J.multiplicity v v)) *
        (∏ uv : mckayWormaldNonloopCellPair n,
          Nat.descFactorial
            ((mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2)
            (J.multiplicity uv.1.1 uv.1.2))) *
        (2 * (M - mckayWormaldMultigraphEdgeCount J) - 1).doubleFactorial := by
  simp only [Fintype.card_sigma]
  calc
    (∑ p : mckayWormaldGraphClass
        L (mckayWormaldMultigraphAdd H J) k,
        ∑ m : mckayWormaldPairOccurrenceMarking k p.1 J,
          Fintype.card
            (pairingExtensions
              (mckayWormaldPairOccurrencePartialPairing m))) =
        ∑ p : mckayWormaldGraphClass
          L (mckayWormaldMultigraphAdd H J) k,
          ∑ m : mckayWormaldPairOccurrenceMarking k p.1 J,
            (2 * (M - mckayWormaldMultigraphEdgeCount J) - 1).doubleFactorial := by
      apply Finset.sum_congr rfl
      intro p hp
      apply Finset.sum_congr rfl
      intro m hm
      exact mckayWormaldPairOccurrenceExtensions_card m M hM
    _ = ∑ p : mckayWormaldGraphClass
          L (mckayWormaldMultigraphAdd H J) k,
          Fintype.card (mckayWormaldPairOccurrenceMarking k p.1 J) *
            (2 * (M - mckayWormaldMultigraphEdgeCount J) - 1).doubleFactorial := by
      apply Finset.sum_congr rfl
      intro p hp
      simp
    _ = ∑ p : mckayWormaldGraphClass
          L (mckayWormaldMultigraphAdd H J) k,
          (((∏ v : Fin n,
            Nat.descFactorial
              ((mckayWormaldMultigraphAdd H J).multiplicity v v)
              (J.multiplicity v v)) *
          (∏ uv : mckayWormaldNonloopCellPair n,
            Nat.descFactorial
              ((mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2)
              (J.multiplicity uv.1.1 uv.1.2))) *
            (2 * (M - mckayWormaldMultigraphEdgeCount J) - 1).doubleFactorial) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [mckayWormaldGraphClass_pairOccurrenceMarking_card p hHJsupport]
    _ = _ := by
      simp
      ring

/-- The ports of cell `v` whose mate lies in a cell `w` with `μ_H(vw) ≠ 0`. -/
def mckayWormaldPrescribedPortFiber {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :=
  {x : mckayWormaldPort k //
    x.1 = v ∧ H.multiplicity v (p.1.1 x).1 ≠ 0}

noncomputable instance mckayWormaldPrescribedPortFiberFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    Fintype (mckayWormaldPrescribedPortFiber p v) := by
  unfold mckayWormaldPrescribedPortFiber
  infer_instance

/-- The vertices `w` with `μ_H(vw) ≠ 0`. -/
def mckayWormaldPositiveVertex {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) (v : Fin n) :=
  {w : Fin n // H.multiplicity v w ≠ 0}

noncomputable instance mckayWormaldPositiveVertexFintype {n : ℕ}
    (H : MckayWormaldMultigraph (Fin n)) (v : Fin n) :
    Fintype (mckayWormaldPositiveVertex H v) := by
  unfold mckayWormaldPositiveVertex
  infer_instance

/-- The ports of `mckayWormaldPrescribedPortFiber p v`, split by the cell of their mate. -/
noncomputable def mckayWormaldPrescribedPortFiberEquiv {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    mckayWormaldPrescribedPortFiber p v ≃
      Σ w : mckayWormaldPositiveVertex H v,
        mckayWormaldCellPairFiber k p.1 v w.1 where
  toFun x :=
    ⟨⟨(p.1.1 x.1).1, x.2.2⟩, ⟨x.1, x.2.1, rfl⟩⟩
  invFun z := ⟨z.2.1, z.2.2.1, by
    rw [z.2.2.2]
    exact z.1.2⟩
  left_inv x := by
    rfl
  right_inv z := by
    rcases z with ⟨⟨w, hw⟩, ⟨x, hx, hxw⟩⟩
    have hxw' : (p.1.1 x).1 = w := by
      simpa using hxw
    subst w
    apply Sigma.ext
    · rfl
    · apply heq_of_eq
      apply Subtype.ext
      rfl

theorem mckayWormaldPrescribedPortFiber_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) (v : Fin n) :
    Fintype.card (mckayWormaldPrescribedPortFiber p v) =
      mckayWormaldMultigraphDegree H v := by
  have hcard := Fintype.card_congr (mckayWormaldPrescribedPortFiberEquiv p v)
  rw [Fintype.card_sigma] at hcard
  calc
    Fintype.card (mckayWormaldPrescribedPortFiber p v) =
        ∑ w : mckayWormaldPositiveVertex H v,
          Fintype.card (mckayWormaldCellPairFiber k p.1 v w.1) := by
      simpa using hcard
    _ = ∑ w : mckayWormaldPositiveVertex H v,
          mckayWormaldRequiredCellMultiplicity H v w.1 := by
      apply Finset.sum_congr rfl
      intro w hw
      exact p.2.1 v w.1 (hHsupport w.2)
    _ = ∑ w : Fin n, mckayWormaldRequiredCellMultiplicity H v w := by
      let s := (Finset.univ : Finset (Fin n)).filter
        (fun w => H.multiplicity v w ≠ 0)
      have hs : ∀ w : Fin n, w ∈ s ↔ H.multiplicity v w ≠ 0 := by
        simp [s]
      calc
        (∑ w : mckayWormaldPositiveVertex H v,
            mckayWormaldRequiredCellMultiplicity H v w.1) =
            ∑ w ∈ s, mckayWormaldRequiredCellMultiplicity H v w := by
          symm
          exact Finset.sum_subtype s hs
            (fun w => mckayWormaldRequiredCellMultiplicity H v w)
        _ = ∑ w ∈ (Finset.univ : Finset (Fin n)),
            mckayWormaldRequiredCellMultiplicity H v w := by
          apply Finset.sum_subset
          · intro w hw
            simp
          · intro w hw hnot
            have hz : H.multiplicity v w = 0 := by
              by_contra hne
              exact hnot (by simp [s, hne])
            simp [mckayWormaldRequiredCellMultiplicity, hz]
        _ = ∑ w : Fin n, mckayWormaldRequiredCellMultiplicity H v w := by
          simp
    _ = mckayWormaldMultigraphDegree H v :=
      (mckayWormaldMultigraphDegree_eq_requiredCellMultiplicity_sum H v).symm

/-- Pairings whose multigraph is simple: no loops and every non-loop multiplicity at most
one. -/
def mckayWormaldSimplePairingCarrier {n : ℕ} (k : Fin n → ℕ) :=
  {p : FinitePairingOn (mckayWormaldPort k) //
    (∀ v, mckayWormaldCellMultiplicity k p v v = 0) ∧
      (∀ u v, u ≠ v → mckayWormaldCellMultiplicity k p u v ≤ 1)}

noncomputable instance mckayWormaldSimplePairingCarrierFintype {n : ℕ}
    (k : Fin n → ℕ) : Fintype (mckayWormaldSimplePairingCarrier k) := by
  unfold mckayWormaldSimplePairingCarrier
  infer_instance

/-- For the loop-only support graph and the zero multigraph, the graph class is exactly the set
of simple pairings. -/
noncomputable def mckayWormaldGraphClass_loopSupport_zeroEquiv {n : ℕ}
    (k : Fin n → ℕ) :
    mckayWormaldGraphClass (mckayWormaldLoopSupportGraph (Fin n))
        (mckayWormaldZeroMultigraph (Fin n)) k ≃
      mckayWormaldSimplePairingCarrier k where
  toFun p :=
    ⟨p.1, by
      constructor
      · intro v
        simpa [mckayWormaldRequiredCellMultiplicity, mckayWormaldZeroMultigraph] using
          p.2.1 v v rfl
      · intro u v huv
        exact p.2.2 u v huv⟩
  invFun p :=
    ⟨p.1, by
      constructor
      · intro u v huv
        subst v
        simpa [mckayWormaldRequiredCellMultiplicity, mckayWormaldZeroMultigraph] using
          p.2.1 u
      · intro u v huv
        exact p.2.2 u v huv⟩
  left_inv p := by
    apply Subtype.ext
    rfl
  right_inv p := by
    apply Subtype.ext
    rfl

theorem mckayWormaldGraphClass_loopSupport_zero_card_eq_simplePairingCard
    {n : ℕ} (k : Fin n → ℕ) :
    Fintype.card
        (mckayWormaldGraphClass (mckayWormaldLoopSupportGraph (Fin n))
          (mckayWormaldZeroMultigraph (Fin n)) k) =
      Fintype.card (mckayWormaldSimplePairingCarrier k) := by
  exact Fintype.card_congr (mckayWormaldGraphClass_loopSupport_zeroEquiv k)

/-- The factor `∏ [μ_{H+J}(x x')]_{μ_J(x x')}` in the denominator of McKay–Wormald Lemma 3.3,
with `[a]_b` the falling factorial. The product runs over unordered pairs: each loop once, and
each non-loop pair through its representative `u < v`. -/
def mckayWormaldAddedMultiplicityFactor {n : ℕ}
    (H J : MckayWormaldMultigraph (Fin n)) : ℝ :=
    (∏ v : Fin n,
      (Nat.descFactorial
        ((mckayWormaldMultigraphAdd H J).multiplicity v v)
        (J.multiplicity v v) : ℝ)) *
    (∏ u : Fin n, ∏ v ∈ Finset.Ioi u,
      (Nat.descFactorial
        ((mckayWormaldMultigraphAdd H J).multiplicity u v)
        (J.multiplicity u v) : ℝ))

/-- The main term of McKay–Wormald Lemma 3.3:
`∏_v [k_v - h_v]_{j_v} / (2^{e₁(J) + e(J)} [M/2 - e(H)]_{e(J)} ∏ [μ_{H+J}(x x')]_{μ_J(x x')})`,
where `M = ∑_v k_v`, `h_v` and `j_v` are the degrees of `H` and `J`, `e₁(J)` is the number of
loops of `J`, and `[a]_b` is the falling factorial. -/
def mckayWormaldGraphClassRatioMainTerm {n : ℕ}
    (H J : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ) : ℝ :=
  (∏ v : Fin n,
      (Nat.descFactorial
        (k v - mckayWormaldMultigraphDegree H v)
        (mckayWormaldMultigraphDegree J v) : ℝ)) /
    ((2 : ℝ) ^ (mckayWormaldMultigraphLoopCount J +
        mckayWormaldMultigraphEdgeCount J) *
      (Nat.descFactorial
        ((∑ v : Fin n, k v) / 2 - mckayWormaldMultigraphEdgeCount H)
          (mckayWormaldMultigraphEdgeCount J) : ℝ) *
      mckayWormaldAddedMultiplicityFactor H J)

/-- If the `J`-incidences at some vertex do not fit into its ports left over by `H`, the class
`𝒞(L, H + J; k)` is empty. -/
theorem mckayWormaldGraphClass_card_eq_zero_of_degree_exceeds {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L)
    (v : Fin n)
    (hbad :
      mckayWormaldMultigraphDegree J v >
        k v - mckayWormaldMultigraphDegree H v) :
    Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H J) k) = 0 := by
  by_contra hcard
  obtain ⟨p⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard)
  have hdegree :=
    mckayWormaldGraphClass_degree_le hHJsupport p v
  rw [mckayWormaldMultigraphDegree_add] at hdegree
  omega

/-- Under the same condition the main term `mckayWormaldGraphClassRatioMainTerm H J k`
vanishes. -/
theorem mckayWormaldGraphClassRatioMainTerm_eq_zero_of_degree_exceeds {n : ℕ}
    (H J : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ) (v : Fin n)
    (hbad :
      mckayWormaldMultigraphDegree J v >
        k v - mckayWormaldMultigraphDegree H v) :
    mckayWormaldGraphClassRatioMainTerm H J k = 0 := by
  rw [mckayWormaldGraphClassRatioMainTerm]
  have hdf :
      Nat.descFactorial
          (k v - mckayWormaldMultigraphDegree H v)
          (mckayWormaldMultigraphDegree J v) = 0 := by
    exact Nat.descFactorial_eq_zero_iff_lt.mpr hbad
  have hprod :
      (∏ v' : Fin n,
        (Nat.descFactorial
          (k v' - mckayWormaldMultigraphDegree H v')
          (mckayWormaldMultigraphDegree J v') : ℝ)) = 0 := by
    apply Finset.prod_eq_zero (Finset.mem_univ v)
    exact_mod_cast hdf
  rw [hprod]
  simp

theorem mckayWormaldGraphClass_pairOccurrenceMarking_card_cast {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    (Fintype.card (mckayWormaldPairOccurrenceMarking k p.1 J) : ℝ) =
      mckayWormaldAddedMultiplicityFactor H J := by
  rw [mckayWormaldGraphClass_pairOccurrenceMarking_card p hHJsupport]
  simp only [Nat.cast_mul, Nat.cast_prod]
  unfold mckayWormaldAddedMultiplicityFactor
  rw [show
    (∏ uv : mckayWormaldNonloopCellPair n,
        ((mckayWormaldMultigraphAdd H J).multiplicity uv.1.1 uv.1.2).descFactorial
          (J.multiplicity uv.1.1 uv.1.2) : ℝ) =
      ∏ u : Fin n, ∏ v ∈ Finset.Ioi u,
        (Nat.descFactorial
          ((mckayWormaldMultigraphAdd H J).multiplicity u v)
          (J.multiplicity u v) : ℝ) by
      simpa [mckayWormaldNonloopCellPair] using
        mckayWormaldNonloopCellPair_prod_eq_nested (n := n)
          (fun u v =>
            (Nat.descFactorial
              ((mckayWormaldMultigraphAdd H J).multiplicity u v)
              (J.multiplicity u v) : ℝ))]

/-- The two endpoint labels associated with each marked occurrence.  The source label is the
canonical endpoint selected by the marking, while the target label is its mate. -/
abbrev mckayWormaldPairOccurrenceEndpointIndex {n : ℕ}
    (J : MckayWormaldMultigraph (Fin n)) :=
  mckayWormaldPairOccurrenceIndex J ⊕ mckayWormaldPairOccurrenceIndex J

/-- The cell containing an endpoint label, before evaluating the label in a concrete pairing. -/
def mckayWormaldPairOccurrenceEndpointCell {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} :
    mckayWormaldPairOccurrenceEndpointIndex J → Fin n
  | Sum.inl (Sum.inl z) => z.1
  | Sum.inl (Sum.inr z) => z.1.1.1
  | Sum.inr (Sum.inl z) => z.1
  | Sum.inr (Sum.inr z) => z.1.1.2

/-- The endpoint labels in cell `v` split into source labels and mate labels. -/
def mckayWormaldPairOccurrenceEndpointCellSplitEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
      mckayWormaldPairOccurrenceEndpointCell a = v} ≃
      (({a : mckayWormaldPairOccurrenceIndex J //
          mckayWormaldPairOccurrenceEndpointCell (Sum.inl a) = v}) ⊕
       ({a : mckayWormaldPairOccurrenceIndex J //
          mckayWormaldPairOccurrenceEndpointCell (Sum.inr a) = v})) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | a
    · exact Sum.inl ⟨a, hx⟩
    · exact Sum.inr ⟨a, hx⟩
  invFun x := by
    rcases x with a | a
    · exact ⟨Sum.inl a.1, a.2⟩
    · exact ⟨Sum.inr a.1, a.2⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | a <;> rfl
  right_inv x := by
    rcases x with a | a <;> rfl

/-- The source labels in cell `v` split into loop labels and non-loop labels. -/
def mckayWormaldPairOccurrenceSourceCellSplitEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    {a : mckayWormaldPairOccurrenceIndex J //
      mckayWormaldPairOccurrenceEndpointCell (Sum.inl a) = v} ≃
      (({a : Σ u : Fin n, Fin (J.multiplicity u u) //
          mckayWormaldPairOccurrenceEndpointCell (Sum.inl (Sum.inl a)) = v}) ⊕
       ({a : Σ uv : mckayWormaldNonloopCellPair n,
          Fin (J.multiplicity uv.1.1 uv.1.2) //
          mckayWormaldPairOccurrenceEndpointCell (Sum.inl (Sum.inr a)) = v})) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | a
    · exact Sum.inl ⟨a, hx⟩
    · exact Sum.inr ⟨a, hx⟩
  invFun x := by
    rcases x with a | a
    · exact ⟨Sum.inl a.1, a.2⟩
    · exact ⟨Sum.inr a.1, a.2⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | a <;> rfl
  right_inv x := by
    rcases x with a | a <;> rfl

/-- The mate labels in cell `v` split into loop labels and non-loop labels. -/
def mckayWormaldPairOccurrenceTargetCellSplitEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    {a : mckayWormaldPairOccurrenceIndex J //
      mckayWormaldPairOccurrenceEndpointCell (Sum.inr a) = v} ≃
      (({a : Σ u : Fin n, Fin (J.multiplicity u u) //
          mckayWormaldPairOccurrenceEndpointCell (Sum.inr (Sum.inl a)) = v}) ⊕
       ({a : Σ uv : mckayWormaldNonloopCellPair n,
          Fin (J.multiplicity uv.1.1 uv.1.2) //
          mckayWormaldPairOccurrenceEndpointCell (Sum.inr (Sum.inr a)) = v})) where
  toFun x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | a
    · exact Sum.inl ⟨a, hx⟩
    · exact Sum.inr ⟨a, hx⟩
  invFun x := by
    rcases x with a | a
    · exact ⟨Sum.inl a.1, a.2⟩
    · exact ⟨Sum.inr a.1, a.2⟩
  left_inv x := by
    rcases x with ⟨x, hx⟩
    rcases x with a | a <;> rfl
  right_inv x := by
    rcases x with a | a <;> rfl

/-- The loop labels at cell `v` are indexed by `Fin (μ_J(vv))`. -/
def mckayWormaldPairOccurrenceLoopCellEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    {z : Σ u : Fin n, Fin (J.multiplicity u u) // z.1 = v} ≃
      Fin (J.multiplicity v v) where
  toFun z := by
    rcases z with ⟨⟨u, i⟩, h⟩
    change u = v at h
    subst u
    exact i
  invFun i := ⟨⟨v, i⟩, rfl⟩
  left_inv z := by
    rcases z with ⟨⟨u, i⟩, h⟩
    change u = v at h
    subst u
    rfl
  right_inv i := by rfl

/-- The non-loop labels with smaller endpoint `v`: pairs `(w, t)` with `v < w` and
`t < μ_J(vw)`. -/
def mckayWormaldPairOccurrenceNonloopSourceEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    {z : Σ uv : mckayWormaldNonloopCellPair n,
        Fin (J.multiplicity uv.1.1 uv.1.2) // z.1.1.1 = v} ≃
      Σ w : {w : Fin n // w ∈ Finset.Ioi v},
        Fin (J.multiplicity v w.1) where
  toFun z := by
    rcases z with ⟨⟨⟨⟨u, w⟩, huw⟩, j⟩, h⟩
    change u = v at h
    subst u
    exact ⟨⟨w, (Finset.mem_Ioi).2 huw⟩, j⟩
  invFun z := by
    rcases z with ⟨⟨w, hw⟩, j⟩
    let uv : mckayWormaldNonloopCellPair n :=
      ⟨(v, w), (Finset.mem_Ioi).1 hw⟩
    have hj : Fin (J.multiplicity uv.1.1 uv.1.2) := by
      simpa [uv] using j
    exact ⟨⟨uv, hj⟩, by simp [uv]⟩
  left_inv z := by
    rcases z with ⟨⟨⟨⟨u, w⟩, huw⟩, j⟩, h⟩
    change u = v at h
    subst u
    rfl
  right_inv z := by
    rcases z with ⟨⟨w, hw⟩, j⟩
    rfl

/-- The non-loop labels with larger endpoint `v`: pairs `(u, t)` with `u < v` and
`t < μ_J(uv)`. -/
def mckayWormaldPairOccurrenceNonloopTargetEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    {z : Σ uv : mckayWormaldNonloopCellPair n,
        Fin (J.multiplicity uv.1.1 uv.1.2) // z.1.1.2 = v} ≃
      Σ u : {u : Fin n // u ∈ Finset.Iio v},
        Fin (J.multiplicity u.1 v) where
  toFun z := by
    rcases z with ⟨⟨⟨⟨u, w⟩, huw⟩, j⟩, h⟩
    change w = v at h
    subst w
    exact ⟨⟨u, (Finset.mem_Iio).2 huw⟩, j⟩
  invFun z := by
    rcases z with ⟨⟨u, hu⟩, j⟩
    let uv : mckayWormaldNonloopCellPair n :=
      ⟨(u, v), (Finset.mem_Iio).1 hu⟩
    have hj : Fin (J.multiplicity uv.1.1 uv.1.2) := by
      simpa [uv] using j
    exact ⟨⟨uv, hj⟩, by simp [uv]⟩
  left_inv z := by
    rcases z with ⟨⟨⟨⟨u, w⟩, huw⟩, j⟩, h⟩
    change w = v at h
    subst w
    rfl
  right_inv z := by
    rcases z with ⟨⟨u, hu⟩, j⟩
    rfl

/-- Exact endpoint-cell profile for the marked `J` labels.  This is the finite residual degree
profile used when completing a marked partial pairing. -/
theorem mckayWormaldPairOccurrenceEndpointCell_card {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    Fintype.card
        {a : mckayWormaldPairOccurrenceEndpointIndex J //
          mckayWormaldPairOccurrenceEndpointCell a = v} =
      mckayWormaldMultigraphDegree J v := by
  have hleft :
      Fintype.card
          {a : (Σ u : Fin n, Fin (J.multiplicity u u)) //
            mckayWormaldPairOccurrenceEndpointCell (Sum.inl (Sum.inl a)) = v} =
        J.multiplicity v v := by
    change Fintype.card
        {z : Σ u : Fin n, Fin (J.multiplicity u u) // z.1 = v} =
      J.multiplicity v v
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (mckayWormaldPairOccurrenceLoopCellEquiv (J := J) v))
  have hsource :
      Fintype.card
          {a : (Σ uv : mckayWormaldNonloopCellPair n,
              Fin (J.multiplicity uv.1.1 uv.1.2)) //
            mckayWormaldPairOccurrenceEndpointCell (Sum.inl (Sum.inr a)) = v} =
        ∑ w ∈ Finset.Ioi v, J.multiplicity v w := by
    change Fintype.card
        {z : Σ uv : mckayWormaldNonloopCellPair n,
          Fin (J.multiplicity uv.1.1 uv.1.2) // z.1.1.1 = v} =
      ∑ w ∈ Finset.Ioi v, J.multiplicity v w
    have hcard := Fintype.card_congr
      (mckayWormaldPairOccurrenceNonloopSourceEquiv (J := J) v)
    rw [Fintype.card_sigma] at hcard
    calc
      Fintype.card
          {z : Σ uv : mckayWormaldNonloopCellPair n,
            Fin (J.multiplicity uv.1.1 uv.1.2) // z.1.1.1 = v} =
          ∑ w : {w : Fin n // w ∈ Finset.Ioi v},
            Fintype.card (Fin (J.multiplicity v w.1)) := by
        simpa using hcard
      _ = ∑ w : {w : Fin n // w ∈ Finset.Ioi v}, J.multiplicity v w.1 := by
        simp only [Fintype.card_fin]
      _ = ∑ w ∈ Finset.Ioi v, J.multiplicity v w := by
        symm
        exact Finset.sum_subtype (Finset.Ioi v)
          (fun w => by simp)
          (fun w => J.multiplicity v w)
  have htarget :
      Fintype.card
          {a : (Σ u : Fin n, Fin (J.multiplicity u u)) //
            mckayWormaldPairOccurrenceEndpointCell (Sum.inr (Sum.inl a)) = v} =
        J.multiplicity v v := by
    change Fintype.card
        {z : Σ u : Fin n, Fin (J.multiplicity u u) // z.1 = v} =
      J.multiplicity v v
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (mckayWormaldPairOccurrenceLoopCellEquiv (J := J) v))
  have hmate :
      Fintype.card
          {a : (Σ uv : mckayWormaldNonloopCellPair n,
              Fin (J.multiplicity uv.1.1 uv.1.2)) //
            mckayWormaldPairOccurrenceEndpointCell (Sum.inr (Sum.inr a)) = v} =
        ∑ u ∈ Finset.Iio v, J.multiplicity u v := by
    change Fintype.card
        {z : Σ uv : mckayWormaldNonloopCellPair n,
          Fin (J.multiplicity uv.1.1 uv.1.2) // z.1.1.2 = v} =
      ∑ u ∈ Finset.Iio v, J.multiplicity u v
    have hcard := Fintype.card_congr
      (mckayWormaldPairOccurrenceNonloopTargetEquiv (J := J) v)
    rw [Fintype.card_sigma] at hcard
    calc
      Fintype.card
          {z : Σ uv : mckayWormaldNonloopCellPair n,
            Fin (J.multiplicity uv.1.1 uv.1.2) // z.1.1.2 = v} =
          ∑ u : {u : Fin n // u ∈ Finset.Iio v},
            Fintype.card (Fin (J.multiplicity u.1 v)) := by
        simpa using hcard
      _ = ∑ u : {u : Fin n // u ∈ Finset.Iio v}, J.multiplicity u.1 v := by
        simp only [Fintype.card_fin]
      _ = ∑ u ∈ Finset.Iio v, J.multiplicity u v := by
        symm
        exact Finset.sum_subtype (Finset.Iio v)
          (fun u => by simp)
          (fun u => J.multiplicity u v)
  have hsourceSplit := Fintype.card_congr
    (mckayWormaldPairOccurrenceSourceCellSplitEquiv (J := J) v)
  rw [Fintype.card_sum] at hsourceSplit
  have htargetSplit := Fintype.card_congr
    (mckayWormaldPairOccurrenceTargetCellSplitEquiv (J := J) v)
  rw [Fintype.card_sum] at htargetSplit
  have houter := Fintype.card_congr
    (mckayWormaldPairOccurrenceEndpointCellSplitEquiv (J := J) v)
  rw [Fintype.card_sum] at houter
  calc
    Fintype.card
          {a : mckayWormaldPairOccurrenceEndpointIndex J //
            mckayWormaldPairOccurrenceEndpointCell a = v} =
        Fintype.card
          {a : mckayWormaldPairOccurrenceIndex J //
            mckayWormaldPairOccurrenceEndpointCell (Sum.inl a) = v} +
          Fintype.card
            {a : mckayWormaldPairOccurrenceIndex J //
              mckayWormaldPairOccurrenceEndpointCell (Sum.inr a) = v} := by
      simpa using houter
    _ = (J.multiplicity v v + ∑ w ∈ Finset.Ioi v, J.multiplicity v w) +
        (J.multiplicity v v + ∑ u ∈ Finset.Iio v, J.multiplicity u v) := by
      rw [hsourceSplit, htargetSplit, hleft, hsource, htarget, hmate]
    _ = mckayWormaldMultigraphDegree J v := by
      have hsym :
          (∑ u ∈ Finset.Iio v, J.multiplicity u v) =
            ∑ u ∈ Finset.Iio v, J.multiplicity v u := by
        apply Finset.sum_congr rfl
        intro u hu
        exact J.multiplicity_comm u v
      have hparts :
          Finset.Iio v ∪ Finset.Ioi v =
            (Finset.univ.erase v) := by
        ext u
        simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
          Finset.mem_erase, Finset.mem_univ]
        constructor
        · intro hu
          rcases hu with hu | hu
          · exact ⟨ne_of_lt hu, trivial⟩
          · exact ⟨ne_of_gt hu, trivial⟩
        · intro huv
          exact lt_or_gt_of_ne huv.1
      have hdisjoint : Disjoint (Finset.Iio v) (Finset.Ioi v) :=
        Finset.disjoint_left.2 (by
          intro u hui uhi
          exact lt_asymm (Finset.mem_Iio.mp hui) (Finset.mem_Ioi.mp uhi))
      rw [hsym]
      calc
        J.multiplicity v v + ∑ w ∈ Finset.Ioi v, J.multiplicity v w +
              (J.multiplicity v v + ∑ u ∈ Finset.Iio v, J.multiplicity v u) =
            2 * J.multiplicity v v +
              ((∑ u ∈ Finset.Iio v, J.multiplicity v u) +
                ∑ w ∈ Finset.Ioi v, J.multiplicity v w) := by omega
        _ = 2 * J.multiplicity v v +
              ∑ u ∈ (Finset.univ.erase v), J.multiplicity v u := by
          rw [← Finset.sum_union hdisjoint, hparts]
        _ = mckayWormaldMultigraphDegree J v := by
          rfl

/-- The ordered cell pair carried by an endpoint label.  The mate copy reverses the canonical
non-loop orientation, so this is the directed incidence profile of the marked `J`-pairs. -/
def mckayWormaldPairOccurrenceEndpointCellPair {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} :
    mckayWormaldPairOccurrenceEndpointIndex J → Fin n × Fin n
  | Sum.inl (Sum.inl z) => (z.1, z.1)
  | Sum.inr (Sum.inl z) => (z.1, z.1)
  | Sum.inl (Sum.inr z) => (z.1.1.1, z.1.1.2)
  | Sum.inr (Sum.inr z) => (z.1.1.2, z.1.1.1)

/-- The diagonal endpoint labels are exactly the two copies of the loop labels at that cell. -/
noncomputable def mckayWormaldPairOccurrenceDiagonalCellPairEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (u : Fin n) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
      mckayWormaldPairOccurrenceEndpointCellPair a = (u, u)} ≃
      (Fin (J.multiplicity u u) ⊕ Fin (J.multiplicity u u)) where
  toFun a := by
    rcases a with ⟨a, ha⟩
    rcases a with a | a
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h : w = u := congrArg Prod.fst ha
        exact Sum.inl (by simpa [h] using j)
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.1 = u := congrArg Prod.fst ha
        have hhigh : uv.1.2 = u := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt uv.2) (hlow.trans hhigh.symm))
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h : w = u := congrArg Prod.fst ha
        exact Sum.inr (by simpa [h] using j)
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.2 = u := congrArg Prod.fst ha
        have hhigh : uv.1.1 = u := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt uv.2) (hhigh.trans hlow.symm))
  invFun a := by
    rcases a with a | a
    · exact ⟨Sum.inl (Sum.inl ⟨u, a⟩), rfl⟩
    · exact ⟨Sum.inr (Sum.inl ⟨u, a⟩), rfl⟩
  left_inv a := by
    rcases a with ⟨a, ha⟩
    rcases a with a | a
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h : w = u := congrArg Prod.fst ha
        subst w
        rfl
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.1 = u := congrArg Prod.fst ha
        have hhigh : uv.1.2 = u := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt uv.2) (hlow.trans hhigh.symm))
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h : w = u := congrArg Prod.fst ha
        subst w
        rfl
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.2 = u := congrArg Prod.fst ha
        have hhigh : uv.1.1 = u := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt uv.2) (hhigh.trans hlow.symm))
  right_inv a := by
    rcases a with a | a <;> rfl

/-- For `u < v`, the directed cell-pair fibre is the source copy of the unique unordered
representative `(u,v)`. -/
noncomputable def mckayWormaldPairOccurrenceSourceCellPairEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} {u v : Fin n} (huv : u < v) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
      mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} ≃
      Fin (J.multiplicity u v) where
  toFun a := by
    rcases a with ⟨a, ha⟩
    rcases a with a | a
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt huv) (h₁.symm.trans h₂))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.1 = u := congrArg Prod.fst ha
        have hhigh : uv.1.2 = v := congrArg Prod.snd ha
        have huv' : uv = ⟨(u, v), huv⟩ := by
          apply Subtype.ext
          exact Prod.ext hlow hhigh
        subst uv
        exact j
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt huv) (h₁.symm.trans h₂))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.2 = u := congrArg Prod.fst ha
        have hhigh : uv.1.1 = v := congrArg Prod.snd ha
        have hreverse : v < u := by
          simpa [hhigh, hlow] using uv.2
        exact False.elim (lt_asymm huv hreverse)
  invFun j :=
    ⟨Sum.inl (Sum.inr ⟨⟨(u, v), huv⟩, j⟩), rfl⟩
  left_inv a := by
    rcases a with ⟨a, ha⟩
    rcases a with a | a
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt huv) (h₁.symm.trans h₂))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.1 = u := congrArg Prod.fst ha
        have hhigh : uv.1.2 = v := congrArg Prod.snd ha
        have huv' : uv = ⟨(u, v), huv⟩ := by
          apply Subtype.ext
          exact Prod.ext hlow hhigh
        subst uv
        rfl
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt huv) (h₁.symm.trans h₂))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.2 = u := congrArg Prod.fst ha
        have hhigh : uv.1.1 = v := congrArg Prod.snd ha
        have hreverse : v < u := by
          simpa [hhigh, hlow] using uv.2
        exact False.elim (lt_asymm huv hreverse)
  right_inv j := by
    rfl

/-- For `v < u`, the directed cell-pair fibre is the mate copy of `(v,u)`. -/
noncomputable def mckayWormaldPairOccurrenceTargetCellPairEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} {u v : Fin n} (hvu : v < u) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
      mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} ≃
      Fin (J.multiplicity v u) where
  toFun a := by
    rcases a with ⟨a, ha⟩
    rcases a with a | a
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt hvu) (h₂.symm.trans h₁))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.1 = u := congrArg Prod.fst ha
        have hhigh : uv.1.2 = v := congrArg Prod.snd ha
        have hreverse : u < v := by
          simpa [hhigh, hlow] using uv.2
        exact False.elim (lt_asymm hvu hreverse)
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt hvu) (h₂.symm.trans h₁))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.2 = u := congrArg Prod.fst ha
        have hhigh : uv.1.1 = v := congrArg Prod.snd ha
        have huv' : uv = ⟨(v, u), hvu⟩ := by
          apply Subtype.ext
          exact Prod.ext hhigh hlow
        subst uv
        exact j
  invFun j :=
    ⟨Sum.inr (Sum.inr ⟨⟨(v, u), hvu⟩, j⟩), rfl⟩
  left_inv a := by
    rcases a with ⟨a, ha⟩
    rcases a with a | a
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt hvu) (h₂.symm.trans h₁))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.1 = u := congrArg Prod.fst ha
        have hhigh : uv.1.2 = v := congrArg Prod.snd ha
        have hreverse : u < v := by
          simpa [hhigh, hlow] using uv.2
        exact False.elim (lt_asymm hvu hreverse)
    · rcases a with a | a
      · rcases a with ⟨w, j⟩
        have h₁ : w = u := congrArg Prod.fst ha
        have h₂ : w = v := congrArg Prod.snd ha
        exact False.elim ((ne_of_lt hvu) (h₂.symm.trans h₁))
      · rcases a with ⟨uv, j⟩
        have hlow : uv.1.2 = u := congrArg Prod.fst ha
        have hhigh : uv.1.1 = v := congrArg Prod.snd ha
        have huv' : uv = ⟨(v, u), hvu⟩ := by
          apply Subtype.ext
          exact Prod.ext hhigh hlow
        subst uv
        rfl
  right_inv j := by
    rfl

/-- Exact directed cell-pair profile of all marked endpoint labels. -/
theorem mckayWormaldPairOccurrenceEndpointCellPair_card {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (u v : Fin n) :
    Fintype.card
        {a : mckayWormaldPairOccurrenceEndpointIndex J //
          mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} =
      mckayWormaldRequiredCellMultiplicity J u v := by
  classical
  by_cases huv : u = v
  · subst v
    rw [Fintype.card_congr
      (mckayWormaldPairOccurrenceDiagonalCellPairEquiv (J := J) u)]
    simp [mckayWormaldRequiredCellMultiplicity, two_mul]
  · by_cases huvlt : u < v
    · rw [Fintype.card_congr
        (mckayWormaldPairOccurrenceSourceCellPairEquiv (J := J) huvlt)]
      simp [mckayWormaldRequiredCellMultiplicity, huv]
    · have hvult : v < u := (lt_or_gt_of_ne huv).resolve_left huvlt
      rw [Fintype.card_congr
        (mckayWormaldPairOccurrenceTargetCellPairEquiv (J := J) hvult)]
      simp [mckayWormaldRequiredCellMultiplicity, huv,
        J.multiplicity_comm]

/-- The port that a marking assigns to an endpoint label. -/
def mckayWormaldPairOccurrenceEndpointPoint {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    mckayWormaldPairOccurrenceEndpointIndex J → mckayWormaldPort k
  | Sum.inl a => mckayWormaldPairOccurrenceSourcePoint m a
  | Sum.inr a => p.1 (mckayWormaldPairOccurrenceSourcePoint m a)

theorem mckayWormaldPairOccurrenceEndpointPoint_cell {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J)
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    (mckayWormaldPairOccurrenceEndpointPoint m a).1 =
      mckayWormaldPairOccurrenceEndpointCell a := by
  rcases a with a | a
  · rcases a with a | a
    · rcases a with ⟨v, i⟩
      change ((m.1 v i).1).1.1 = v
      exact ((m.1 v i).1).2.1
    · rcases a with ⟨uv, i⟩
      change (m.2 uv i).1.1 = uv.1.1
      exact (m.2 uv i).2.1
  · rcases a with a | a
    · rcases a with ⟨v, i⟩
      change (p.1 ((m.1 v i).1).1).1 = v
      exact ((m.1 v i).1).2.2
    · rcases a with ⟨uv, i⟩
      change (p.1 (m.2 uv i).1).1 = uv.1.2
      exact (m.2 uv i).2.2

theorem mckayWormaldPairOccurrenceEndpointPoint_injective {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    Function.Injective (mckayWormaldPairOccurrenceEndpointPoint m) := by
  intro a b hab
  rcases a with a | a
  · rcases b with b | b
    · exact congrArg Sum.inl
        (mckayWormaldPairOccurrenceSourcePoint_injective m hab)
    · change mckayWormaldPairOccurrenceSourcePoint m a =
        p.1 (mckayWormaldPairOccurrenceSourcePoint m b) at hab
      exact False.elim
        (mckayWormaldPairOccurrenceSourcePoint_ne_mate m a b hab)
  · rcases b with b | b
    · change p.1 (mckayWormaldPairOccurrenceSourcePoint m a) =
        mckayWormaldPairOccurrenceSourcePoint m b at hab
      exact False.elim
        (mckayWormaldPairOccurrenceSourcePoint_ne_mate m b a hab.symm)
    · apply congrArg Sum.inr
      apply mckayWormaldPairOccurrenceSourcePoint_injective m
      change p.1 (mckayWormaldPairOccurrenceSourcePoint m a) =
        p.1 (mckayWormaldPairOccurrenceSourcePoint m b) at hab
      calc
        mckayWormaldPairOccurrenceSourcePoint m a =
            p.1 (p.1 (mckayWormaldPairOccurrenceSourcePoint m a)) := by
              symm
              exact p.property.1 _
        _ = p.1 (p.1 (mckayWormaldPairOccurrenceSourcePoint m b)) :=
          congrArg p.1 hab
        _ = mckayWormaldPairOccurrenceSourcePoint m b :=
          p.property.1 _

/-- The finite set of concrete ports used by the marked endpoint labels. -/
noncomputable def mckayWormaldPairOccurrenceEndpointPointSet {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    Finset (mckayWormaldPort k) :=
  Finset.univ.image (mckayWormaldPairOccurrenceEndpointPoint m)

theorem mckayWormaldPairOccurrenceEndpointPointSet_eq_support {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    mckayWormaldPairOccurrenceEndpointPointSet m =
      (mckayWormaldPairOccurrencePartialPairing m).support := by
  change Finset.univ.image (mckayWormaldPairOccurrenceEndpointPoint m) =
    Finset.univ.image (mckayWormaldPairOccurrenceSourcePoint m) ∪
      (Finset.univ.image (mckayWormaldPairOccurrenceSourcePoint m)).image p.1
  ext x
  simp only [Finset.mem_image, Finset.mem_univ, true_and,
    mckayWormaldPairOccurrenceEndpointPoint, Finset.mem_union]
  have houter :
      (∃ a : mckayWormaldPairOccurrenceIndex J ⊕
          mckayWormaldPairOccurrenceIndex J,
          (match a with
            | Sum.inl a => mckayWormaldPairOccurrenceSourcePoint m a
            | Sum.inr a => p.1
                (mckayWormaldPairOccurrenceSourcePoint m a)) = x) ↔
        (∃ a : mckayWormaldPairOccurrenceIndex J,
          mckayWormaldPairOccurrenceSourcePoint m a = x) ∨
          (∃ a : mckayWormaldPairOccurrenceIndex J,
            p.1 (mckayWormaldPairOccurrenceSourcePoint m a) = x) := by
    constructor
    · rintro ⟨a, hax⟩
      rcases a with a | a
      · exact Or.inl ⟨a, hax⟩
      · exact Or.inr ⟨a, hax⟩
    · rintro (hx | hx)
      · rcases hx with ⟨a, hax⟩
        exact ⟨Sum.inl a, hax⟩
      · rcases hx with ⟨a, hax⟩
        exact ⟨Sum.inr a, hax⟩
  have himage :
      (∃ a : mckayWormaldPairOccurrenceIndex J,
        p.1 (mckayWormaldPairOccurrenceSourcePoint m a) = x) ↔
        ∃ y : mckayWormaldPort k,
          (∃ a : mckayWormaldPairOccurrenceIndex J,
            mckayWormaldPairOccurrenceSourcePoint m a = y) ∧
            p.1 y = x := by
    constructor
    · rintro ⟨a, hax⟩
      exact ⟨mckayWormaldPairOccurrenceSourcePoint m a, ⟨a, rfl⟩, hax⟩
    · rintro ⟨y, ⟨a, hay⟩, hyx⟩
      exact ⟨a, by rw [hay]; exact hyx⟩
  apply Iff.trans houter
  constructor
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (himage.mp hx)
  · rintro (hx | hx)
    · exact Or.inl hx
    · exact Or.inr (himage.mpr hx)

/-- The ports of cell `v` in the support of the marked partial pairing. -/
abbrev mckayWormaldPairOccurrenceEndpointCellPort {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n) :=
  {x : mckayWormaldPort k //
    x.1 = v ∧ x ∈ (mckayWormaldPairOccurrencePartialPairing m).support}

theorem mckayWormaldPairOccurrenceEndpointCellPort_exists {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n)
    (x : mckayWormaldPairOccurrenceEndpointCellPort m v) :
    ∃ a : {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v},
      mckayWormaldPairOccurrenceEndpointPoint m a.1 = x.1 := by
  have hx : x.1 ∈ mckayWormaldPairOccurrenceEndpointPointSet m := by
    rw [mckayWormaldPairOccurrenceEndpointPointSet_eq_support m]
    exact x.2.2
  rcases Finset.mem_image.mp hx with ⟨a, ha, hax⟩
  have hcell :
      mckayWormaldPairOccurrenceEndpointCell a = v := by
    calc
      mckayWormaldPairOccurrenceEndpointCell a =
          (mckayWormaldPairOccurrenceEndpointPoint m a).1 :=
            (mckayWormaldPairOccurrenceEndpointPoint_cell m a).symm
      _ = x.1.1 :=
        congrArg (fun y : mckayWormaldPort k => y.1) hax
      _ = v := x.2.1
  exact ⟨⟨a, hcell⟩, hax⟩

/-- An endpoint label whose port is the given marked port of cell `v`, chosen with
`Classical.choose`. -/
noncomputable def mckayWormaldPairOccurrenceEndpointCellPortWitness {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n)
    (x : mckayWormaldPairOccurrenceEndpointCellPort m v) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v} :=
  Classical.choose (mckayWormaldPairOccurrenceEndpointCellPort_exists m v x)

theorem mckayWormaldPairOccurrenceEndpointCellPortWitness_spec {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n)
    (x : mckayWormaldPairOccurrenceEndpointCellPort m v) :
    mckayWormaldPairOccurrenceEndpointPoint m
        (mckayWormaldPairOccurrenceEndpointCellPortWitness m v x).1 = x.1 :=
  Classical.choose_spec
    (mckayWormaldPairOccurrenceEndpointCellPort_exists m v x)

/-- Evaluating an endpoint label in cell `v` gives a marked port of cell `v`. -/
def mckayWormaldPairOccurrenceEndpointCellPortForward {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n)
    (a : {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v}) :
    mckayWormaldPairOccurrenceEndpointCellPort m v := by
  refine ⟨mckayWormaldPairOccurrenceEndpointPoint m a.1, ?_, ?_⟩
  · exact (mckayWormaldPairOccurrenceEndpointPoint_cell m a.1).trans a.2
  · have hmem :
        mckayWormaldPairOccurrenceEndpointPoint m a.1 ∈
          mckayWormaldPairOccurrenceEndpointPointSet m :=
      Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩
    rw [mckayWormaldPairOccurrenceEndpointPointSet_eq_support m] at hmem
    exact hmem

/-- The endpoint labels in cell `v` correspond bijectively to the marked ports of cell `v`. -/
def mckayWormaldPairOccurrenceEndpointCellPortEquiv {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v} ≃
      mckayWormaldPairOccurrenceEndpointCellPort m v where
  toFun := mckayWormaldPairOccurrenceEndpointCellPortForward m v
  invFun := mckayWormaldPairOccurrenceEndpointCellPortWitness m v
  left_inv a := by
    apply Subtype.ext
    apply mckayWormaldPairOccurrenceEndpointPoint_injective m
    simpa [mckayWormaldPairOccurrenceEndpointCellPortForward] using
      (mckayWormaldPairOccurrenceEndpointCellPortWitness_spec m v
        (mckayWormaldPairOccurrenceEndpointCellPortForward m v a))
  right_inv x := by
    apply Subtype.ext
    simpa [mckayWormaldPairOccurrenceEndpointCellPortForward] using
      (mckayWormaldPairOccurrenceEndpointCellPortWitness_spec m v x)

theorem mckayWormaldPairOccurrenceEndpointCellPort_card {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n) :
    Fintype.card (mckayWormaldPairOccurrenceEndpointCellPort m v) =
      mckayWormaldMultigraphDegree J v := by
  rw [← Fintype.card_congr
    (mckayWormaldPairOccurrenceEndpointCellPortEquiv m v)]
  exact mckayWormaldPairOccurrenceEndpointCell_card v

/-- The residual ports in one cell after removing the marked endpoint support. -/
abbrev mckayWormaldPairOccurrenceResidualCellPort {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n) :=
  {x : {x : mckayWormaldPort k // x.1 = v} //
    x.1 ∉ (mckayWormaldPairOccurrencePartialPairing m).support}

theorem mckayWormaldPairOccurrenceResidualCellPort_card {n : ℕ}
    {k : Fin n → ℕ} {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (v : Fin n) :
    Fintype.card (mckayWormaldPairOccurrenceResidualCellPort m v) =
      k v - mckayWormaldMultigraphDegree J v := by
  have hfull :
      Fintype.card {x : mckayWormaldPort k // x.1 = v} = k v := by
    simpa only [Fintype.card_fin] using
      (Fintype.card_congr (mckayWormaldPortCellEquiv k v)).symm
  have hsupport :
      Fintype.card
          {x : {x : mckayWormaldPort k // x.1 = v} //
            x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support} =
        Fintype.card (mckayWormaldPairOccurrenceEndpointCellPort m v) := by
    exact Fintype.card_congr
      { toFun := fun x =>
          ⟨x.1.1, ⟨x.1.2, x.2⟩⟩
        invFun := fun x =>
          ⟨⟨x.1, x.2.1⟩, x.2.2⟩
        left_inv := by
          intro x
          rfl
        right_inv := by
          intro x
          rfl }
  have hcomp :
      Fintype.card (mckayWormaldPairOccurrenceResidualCellPort m v) =
        Fintype.card {x : mckayWormaldPort k // x.1 = v} -
          Fintype.card
            {x : {x : mckayWormaldPort k // x.1 = v} //
              x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support} := by
    change Fintype.card
        {x : {x : mckayWormaldPort k // x.1 = v} //
          ¬ x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support} =
      Fintype.card {x : mckayWormaldPort k // x.1 = v} -
        Fintype.card
          {x : {x : mckayWormaldPort k // x.1 = v} //
            x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support}
    exact Fintype.card_subtype_compl
      (fun x : {x : mckayWormaldPort k // x.1 = v} =>
        x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support)
  calc
    Fintype.card (mckayWormaldPairOccurrenceResidualCellPort m v) =
        Fintype.card {x : mckayWormaldPort k // x.1 = v} -
          Fintype.card
            {x : {x : mckayWormaldPort k // x.1 = v} //
              x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support} := hcomp
    _ = k v - Fintype.card (mckayWormaldPairOccurrenceEndpointCellPort m v) := by
      rw [hsupport, hfull]
    _ = k v - mckayWormaldMultigraphDegree J v := by
      rw [mckayWormaldPairOccurrenceEndpointCellPort_card m v]

/-- Restrict a marked pairing to the complement of its selected `J`-pairs. -/
def mckayWormaldPairOccurrenceResidualPairing {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) :
    FinitePairingOn
      (PartialPairing.complement
        (mckayWormaldPairOccurrencePartialPairing m)) :=
  restrictPairingExtension
    (mckayWormaldPairOccurrencePartialPairing m)
    ⟨p, mckayWormaldPairOccurrencePartialPairing_extends m⟩

/-- The cell-pair fibre of the restricted pairing, still indexed by the original cells. -/
def mckayWormaldPairOccurrenceResidualCellPairFiber {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :=
  {x : PartialPairing.complement
      (mckayWormaldPairOccurrencePartialPairing m) //
    x.1.1 = u ∧
      ((mckayWormaldPairOccurrenceResidualPairing m).1 x).1.1 = v}

noncomputable instance mckayWormaldPairOccurrenceResidualCellPairFiberFintype
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Fintype (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) := by
  unfold mckayWormaldPairOccurrenceResidualCellPairFiber
  infer_instance

/-- The restricted fibre is the complement of the marked-support fibre in the original fibre. -/
def mckayWormaldPairOccurrenceResidualFiberToCellPairComplementEquiv
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    mckayWormaldPairOccurrenceResidualCellPairFiber m u v ≃
      {x : mckayWormaldCellPairFiber k p u v //
        x.1 ∉ (mckayWormaldPairOccurrencePartialPairing m).support} where
  toFun x := by
    refine ⟨⟨x.1.1, x.2.1, ?_⟩, x.1.2⟩
    exact x.2.2
  invFun x := by
    refine ⟨⟨x.1.1, x.2⟩, x.1.2.1, ?_⟩
    exact x.1.2.2
  left_inv x := by
    rfl
  right_inv x := by
    rfl

/-- The marked part of an original cell-pair fibre. -/
def mckayWormaldPairOccurrenceMarkedCellPairFiber {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :=
  {x : mckayWormaldCellPairFiber k p u v //
    x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support}

noncomputable instance mckayWormaldPairOccurrenceMarkedCellPairFiberFintype
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Fintype (mckayWormaldPairOccurrenceMarkedCellPairFiber m u v) := by
  unfold mckayWormaldPairOccurrenceMarkedCellPairFiber
  infer_instance

/-- The abstract endpoint pair agrees with the concrete cell pair of its selected port. -/
theorem mckayWormaldPairOccurrenceEndpointCellPair_eq_point_pair
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J)
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    mckayWormaldPairOccurrenceEndpointCellPair a =
      ((mckayWormaldPairOccurrenceEndpointPoint m a).1,
        (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a)).1) := by
  rcases a with a | a
  · rcases a with a | a
    · rcases a with ⟨v, i⟩
      apply Prod.ext
      · exact (((m.1 v i).1).2.1).symm
      · exact (((m.1 v i).1).2.2).symm
    · rcases a with ⟨uv, i⟩
      apply Prod.ext
      · exact ((m.2 uv i).2.1).symm
      · exact ((m.2 uv i).2.2).symm
  · rcases a with a | a
    · rcases a with ⟨v, i⟩
      apply Prod.ext
      · exact (((m.1 v i).1).2.2).symm
      · change v = (p.1 (p.1 ((m.1 v i).1).1)).1
        rw [p.property.1]
        exact (((m.1 v i).1).2.1).symm
    · rcases a with ⟨uv, i⟩
      apply Prod.ext
      · exact ((m.2 uv i).2.2).symm
      · change uv.1.1 = (p.1 (p.1 (m.2 uv i).1)).1
        rw [p.property.1]
        exact ((m.2 uv i).2.1).symm

/-- Marked endpoint labels are exactly the marked part of each original cell-pair fibre. -/
def mckayWormaldPairOccurrenceMarkedCellPairFiberEquiv
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    {a : mckayWormaldPairOccurrenceEndpointIndex J //
      mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} ≃
      mckayWormaldPairOccurrenceMarkedCellPairFiber m u v where
  toFun a := by
    have hp :
        ((mckayWormaldPairOccurrenceEndpointPoint m a.1).1,
          (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a.1)).1) =
          (u, v) := by
      rw [← mckayWormaldPairOccurrenceEndpointCellPair_eq_point_pair m a.1, a.2]
    have hmem :
        mckayWormaldPairOccurrenceEndpointPoint m a.1 ∈
          mckayWormaldPairOccurrenceEndpointPointSet m :=
      Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩
    rw [mckayWormaldPairOccurrenceEndpointPointSet_eq_support m] at hmem
    refine ⟨⟨mckayWormaldPairOccurrenceEndpointPoint m a.1, ?_, ?_⟩, hmem⟩
    · exact congrArg Prod.fst hp
    · exact congrArg Prod.snd hp
  invFun x := by
    let xp : mckayWormaldPairOccurrenceEndpointCellPort m u :=
      ⟨x.1.1, x.1.2.1, x.2⟩
    let a := mckayWormaldPairOccurrenceEndpointCellPortWitness m u xp
    refine ⟨a.1, ?_⟩
    show mckayWormaldPairOccurrenceEndpointCellPair a.1 = (u, v)
    have hpoint :
        mckayWormaldPairOccurrenceEndpointPoint m a.1 = x.1.1 :=
      mckayWormaldPairOccurrenceEndpointCellPortWitness_spec m u xp
    have hpair :
        ((mckayWormaldPairOccurrenceEndpointPoint m a.1).1,
          (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a.1)).1) =
          (x.1.1.1, (p.1 x.1.1).1) := by
      rw [hpoint]
    calc
      mckayWormaldPairOccurrenceEndpointCellPair a.1 =
          ((mckayWormaldPairOccurrenceEndpointPoint m a.1).1,
            (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a.1)).1) :=
        mckayWormaldPairOccurrenceEndpointCellPair_eq_point_pair m a.1
      _ = (x.1.1.1, (p.1 x.1.1).1) := hpair
      _ = (u, v) := Prod.ext x.1.2.1 x.1.2.2
  left_inv a := by
    apply Subtype.ext
    apply mckayWormaldPairOccurrenceEndpointPoint_injective m
    have hp :
        ((mckayWormaldPairOccurrenceEndpointPoint m a.1).1,
          (p.1 (mckayWormaldPairOccurrenceEndpointPoint m a.1)).1) =
          (u, v) := by
      rw [← mckayWormaldPairOccurrenceEndpointCellPair_eq_point_pair m a.1, a.2]
    have hmem :
        mckayWormaldPairOccurrenceEndpointPoint m a.1 ∈
          mckayWormaldPairOccurrenceEndpointPointSet m :=
      Finset.mem_image.mpr ⟨a.1, Finset.mem_univ _, rfl⟩
    have hpoint :=
      mckayWormaldPairOccurrenceEndpointCellPortWitness_spec m u
        ⟨mckayWormaldPairOccurrenceEndpointPoint m a.1,
          congrArg Prod.fst hp, by
            rw [mckayWormaldPairOccurrenceEndpointPointSet_eq_support m] at hmem
            exact hmem⟩
    exact hpoint
  right_inv x := by
    apply Subtype.ext
    apply Subtype.ext
    exact mckayWormaldPairOccurrenceEndpointCellPortWitness_spec m u
      ⟨x.1.1, x.1.2.1, x.2⟩

/-- Cardinality form of the marked-pair restriction before substituting the `J` profile. -/
theorem mckayWormaldPairOccurrenceResidualCellPairFiber_card_subtraction
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Fintype.card (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) =
      Fintype.card (mckayWormaldCellPairFiber k p u v) -
        Fintype.card (mckayWormaldPairOccurrenceMarkedCellPairFiber m u v) := by
  have hcomp :
      Fintype.card
          {x : mckayWormaldCellPairFiber k p u v //
            x.1 ∉ (mckayWormaldPairOccurrencePartialPairing m).support} =
        Fintype.card (mckayWormaldCellPairFiber k p u v) -
          Fintype.card
            {x : mckayWormaldCellPairFiber k p u v //
              x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support} := by
    exact Fintype.card_subtype_compl
      (fun x : mckayWormaldCellPairFiber k p u v =>
        x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support)
  calc
    Fintype.card (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) =
        Fintype.card
          {x : mckayWormaldCellPairFiber k p u v //
            x.1 ∉ (mckayWormaldPairOccurrencePartialPairing m).support} := by
      exact Fintype.card_congr
        (mckayWormaldPairOccurrenceResidualFiberToCellPairComplementEquiv m u v)
    _ = Fintype.card (mckayWormaldCellPairFiber k p u v) -
          Fintype.card
            {x : mckayWormaldCellPairFiber k p u v //
              x.1 ∈ (mckayWormaldPairOccurrencePartialPairing m).support} := hcomp
    _ = Fintype.card (mckayWormaldCellPairFiber k p u v) -
          Fintype.card (mckayWormaldPairOccurrenceMarkedCellPairFiber m u v) := by
      rfl

/-- Restriction removes exactly the directed `J`-incidences from every cell pair. -/
theorem mckayWormaldPairOccurrenceResidualCellPairFiber_card
    {n : ℕ} {k : Fin n → ℕ}
    {J : MckayWormaldMultigraph (Fin n)}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (m : mckayWormaldPairOccurrenceMarking k p J) (u v : Fin n) :
    Fintype.card (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) =
      Fintype.card (mckayWormaldCellPairFiber k p u v) -
        mckayWormaldRequiredCellMultiplicity J u v := by
  calc
    Fintype.card (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) =
        Fintype.card (mckayWormaldCellPairFiber k p u v) -
          Fintype.card (mckayWormaldPairOccurrenceMarkedCellPairFiber m u v) :=
      mckayWormaldPairOccurrenceResidualCellPairFiber_card_subtraction m u v
    _ = Fintype.card (mckayWormaldCellPairFiber k p u v) -
          Fintype.card
            {a : mckayWormaldPairOccurrenceEndpointIndex J //
              mckayWormaldPairOccurrenceEndpointCellPair a = (u, v)} := by
      rw [Fintype.card_congr
        (mckayWormaldPairOccurrenceMarkedCellPairFiberEquiv m u v)]
    _ = Fintype.card (mckayWormaldCellPairFiber k p u v) -
          mckayWormaldRequiredCellMultiplicity J u v := by
      rw [mckayWormaldPairOccurrenceEndpointCellPair_card]

/-- The restricted pairing has the exact residual `H` profile and remains simple outside `L`. -/
theorem mckayWormaldPairOccurrenceResidualCellPairFiber_graphClass
    {n : ℕ} {k : Fin n → ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H J : MckayWormaldMultigraph (Fin n)}
    (p : mckayWormaldGraphClass L (mckayWormaldMultigraphAdd H J) k)
    (m : mckayWormaldPairOccurrenceMarking k p.1 J)
    (hHJsupport :
      mckayWormaldMultigraphSupportedBy
        (mckayWormaldMultigraphAdd H J) L) :
    (∀ u v : Fin n, L.Adj u v →
      Fintype.card
          (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) =
        mckayWormaldRequiredCellMultiplicity H u v) ∧
    (∀ u v : Fin n, ¬ L.Adj u v →
      Fintype.card
          (mckayWormaldPairOccurrenceResidualCellPairFiber m u v) ≤ 1) := by
  constructor
  · intro u v huv
    have hcell := p.2.1 u v huv
    rw [mckayWormaldPairOccurrenceResidualCellPairFiber_card m u v]
    change mckayWormaldCellMultiplicity k p.1 u v -
        mckayWormaldRequiredCellMultiplicity J u v =
      mckayWormaldRequiredCellMultiplicity H u v
    rw [hcell]
    by_cases huv' : u = v
    · subst v
      simp only [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, ite_eq_left]
      rw [Nat.mul_add, Nat.add_sub_cancel_right]
    · simp [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, huv']
  · intro u v huv
    have hJzero : J.multiplicity u v = 0 := by
      by_contra hJ
      apply huv
      apply hHJsupport
      simp only [mckayWormaldMultigraphAdd]
      omega
    have hcell := p.2.2 u v huv
    rw [mckayWormaldPairOccurrenceResidualCellPairFiber_card m u v]
    change mckayWormaldCellMultiplicity k p.1 u v -
        mckayWormaldRequiredCellMultiplicity J u v ≤ 1
    simpa [mckayWormaldRequiredCellMultiplicity, hJzero] using hcell

/-! ## Close-switchings

The four-point close-switching of McKay (1985), Section 3 ("closely related" pairings). The old
pairs are `(P 0, P 1)` and `(P 2, P 3)`; the new pairs are `(P 0, P 2)` and `(P 1, P 3)`. -/
/-- The old pairs of a close-switching on its four endpoints: `0 ↔ 1` and `2 ↔ 3`. -/
def closeSwitchingOldIndex : Fin 4 → Fin 4 := ![1, 0, 3, 2]

/-- The new pairs of a close-switching on its four endpoints: `0 ↔ 2` and `1 ↔ 3`. -/
def closeSwitchingNewIndex : Fin 4 → Fin 4 := ![2, 3, 0, 1]

lemma closeSwitchingOldIndex_involutive :
    Function.Involutive closeSwitchingOldIndex := by
  intro i
  fin_cases i <;> rfl

lemma closeSwitchingNewIndex_involutive :
    Function.Involutive closeSwitchingNewIndex := by
  intro i
  fin_cases i <;> rfl

lemma closeSwitchingNewIndex_fixedFree :
    ∀ i, closeSwitchingNewIndex i ≠ i := by
  intro i
  fin_cases i <;> decide

/-- The mate map after switching at `P`: `P t` goes to `P (closeSwitchingNewIndex t)`, and every
other point to its mate under `q`. -/
def closeSwitchingMateOnMap {α : Type*}
    (q : FinitePairingOn α) (P : Fin 4 → α) (x : α) : α :=
  if hx : x ∈ Set.range P then
    P (closeSwitchingNewIndex (Classical.choose hx))
  else
    q.1 x

lemma closeSwitchingMateOnMap_apply
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P) (i : Fin 4) :
    closeSwitchingMateOnMap q P (P i) =
      P (closeSwitchingNewIndex i) := by
  have hi : P i ∈ Set.range P := ⟨i, rfl⟩
  unfold closeSwitchingMateOnMap
  rw [dite_eq_left hi]
  have hchoose : Classical.choose (show P i ∈ Set.range P from hi) = i := by
    apply hP
    exact Classical.choose_spec (show P i ∈ Set.range P from hi)
  rw [hchoose]

lemma closeSwitchingMateOnMap_eq_of_not_mem_range
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α) {x : α}
    (hx : x ∉ Set.range P) :
    closeSwitchingMateOnMap q P x = q.1 x := by
  simp [closeSwitchingMateOnMap, hx]

lemma closeSwitchingMateOnMap_involutive
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i)) :
    Function.Involutive (closeSwitchingMateOnMap q P) := by
  intro x
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    rw [closeSwitchingMateOnMap_apply q P hP i]
    rw [closeSwitchingMateOnMap_apply q P hP
      (closeSwitchingNewIndex i)]
    exact congrArg P (closeSwitchingNewIndex_involutive i)
  · have hqx : q.1 x ∉ Set.range P := by
      intro hq
      rcases hq with ⟨i, hi⟩
      apply hx
      refine ⟨closeSwitchingOldIndex i, ?_⟩
      calc
        P (closeSwitchingOldIndex i) = q.1 (P i) := (hold i).symm
        _ = q.1 (q.1 x) := by rw [hi]
        _ = x := q.property.1 x
    simp only [closeSwitchingMateOnMap, dite_eq_right hx, dite_eq_right hqx]
    exact q.property.1 x

lemma closeSwitchingMateOnMap_fixedFree
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P) :
    ∀ x, closeSwitchingMateOnMap q P x ≠ x := by
  intro x
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    rw [closeSwitchingMateOnMap_apply q P hP i]
    intro heq
    exact closeSwitchingNewIndex_fixedFree i (hP heq)
  · simp only [closeSwitchingMateOnMap, dite_eq_right hx]
    exact q.property.2 x

/-- The pairing obtained from `q` by the close-switching at four distinct points `P` that `q`
pairs as `closeSwitchingOldIndex` prescribes. -/
def closeSwitchingOnMap {α : Type*}
    (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i)) :
    FinitePairingOn α :=
  ⟨closeSwitchingMateOnMap q P,
    ⟨closeSwitchingMateOnMap_involutive q P hP hold,
      closeSwitchingMateOnMap_fixedFree q P hP⟩⟩

lemma closeSwitchingOnMap_apply
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i)) (x : α) :
    (closeSwitchingOnMap q P hP hold).1 x =
      closeSwitchingMateOnMap q P x := by
  rfl

/-- The permutation exchanging positions `1` and `2`. Reordering the four endpoints by it
exchanges the old and the new pairs, so it turns a close-switching into its reverse. -/
def closeSwitchingSwapIndex : Fin 4 → Fin 4 := ![0, 2, 1, 3]

/-- The four endpoints reordered by `closeSwitchingSwapIndex`. -/
def closeSwitchingSwapEndpoints {α : Type*} (P : Fin 4 → α) : Fin 4 → α :=
  P ∘ closeSwitchingSwapIndex

lemma closeSwitchingSwapIndex_injective :
    Function.Injective closeSwitchingSwapIndex := by
  intro i j hij
  fin_cases i <;> fin_cases j <;> simp [closeSwitchingSwapIndex] at hij ⊢

lemma closeSwitchingSwapEndpoints_injective {α : Type*}
    (P : Fin 4 → α) (hP : Function.Injective P) :
    Function.Injective (closeSwitchingSwapEndpoints P) := by
  intro i j hij
  apply closeSwitchingSwapIndex_injective
  apply hP
  exact hij

lemma closeSwitchingSwapEndpoints_range_iff {α : Type*}
    (P : Fin 4 → α) (x : α) :
    x ∈ Set.range (closeSwitchingSwapEndpoints P) ↔ x ∈ Set.range P := by
  constructor
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩
  · rintro ⟨i, rfl⟩
    fin_cases i
    · exact ⟨0, rfl⟩
    · exact ⟨2, rfl⟩
    · exact ⟨1, rfl⟩
    · exact ⟨3, rfl⟩

lemma closeSwitchingOnMap_swap_inverse
    {α : Type*} (q : FinitePairingOn α) (P : Fin 4 → α)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i)) :
    ∃ hP' : Function.Injective (closeSwitchingSwapEndpoints P),
      ∃ hold' : ∀ i,
        (closeSwitchingOnMap q P hP hold).1
            (closeSwitchingSwapEndpoints P i) =
          closeSwitchingSwapEndpoints P (closeSwitchingOldIndex i),
        q = closeSwitchingOnMap (closeSwitchingOnMap q P hP hold)
          (closeSwitchingSwapEndpoints P) hP' hold' := by
  let r := closeSwitchingOnMap q P hP hold
  let P' := closeSwitchingSwapEndpoints P
  have hP' : Function.Injective P' := by
    exact closeSwitchingSwapEndpoints_injective P hP
  have hold' : ∀ i, r.1 (P' i) = P' (closeSwitchingOldIndex i) := by
    intro i
    fin_cases i
    · calc
        r.1 (P 0) = closeSwitchingMateOnMap q P (P 0) :=
          closeSwitchingOnMap_apply q P hP hold (P 0)
        _ = P 2 := closeSwitchingMateOnMap_apply q P hP 0
    · calc
        r.1 (P 2) = closeSwitchingMateOnMap q P (P 2) :=
          closeSwitchingOnMap_apply q P hP hold (P 2)
        _ = P 0 := closeSwitchingMateOnMap_apply q P hP 2
    · calc
        r.1 (P 1) = closeSwitchingMateOnMap q P (P 1) :=
          closeSwitchingOnMap_apply q P hP hold (P 1)
        _ = P 3 := closeSwitchingMateOnMap_apply q P hP 1
    · calc
        r.1 (P 3) = closeSwitchingMateOnMap q P (P 3) :=
          closeSwitchingOnMap_apply q P hP hold (P 3)
        _ = P 1 := closeSwitchingMateOnMap_apply q P hP 3
  refine ⟨hP', hold', ?_⟩
  apply Subtype.ext
  funext x
  by_cases hx : x ∈ Set.range P
  · rcases hx with ⟨i, rfl⟩
    fin_cases i
    · calc
        q.1 (P 0) = P 1 := hold 0
        _ = P' (closeSwitchingNewIndex 0) := by rfl
        _ = closeSwitchingMateOnMap r P' (P' 0) :=
          (closeSwitchingMateOnMap_apply r P' hP' 0).symm
        _ = closeSwitchingMateOnMap r P' (P 0) := by rfl
        _ = (closeSwitchingOnMap r P' hP' hold').1 (P 0) :=
          (closeSwitchingOnMap_apply r P' hP' hold' (P 0)).symm
    · calc
        q.1 (P 1) = P 0 := hold 1
        _ = P' (closeSwitchingNewIndex 2) := by rfl
        _ = closeSwitchingMateOnMap r P' (P' 2) :=
          (closeSwitchingMateOnMap_apply r P' hP' 2).symm
        _ = closeSwitchingMateOnMap r P' (P 1) := by rfl
        _ = (closeSwitchingOnMap r P' hP' hold').1 (P 1) :=
          (closeSwitchingOnMap_apply r P' hP' hold' (P 1)).symm
    · calc
        q.1 (P 2) = P 3 := hold 2
        _ = P' (closeSwitchingNewIndex 1) := by rfl
        _ = closeSwitchingMateOnMap r P' (P' 1) :=
          (closeSwitchingMateOnMap_apply r P' hP' 1).symm
        _ = closeSwitchingMateOnMap r P' (P 2) := by rfl
        _ = (closeSwitchingOnMap r P' hP' hold').1 (P 2) :=
          (closeSwitchingOnMap_apply r P' hP' hold' (P 2)).symm
    · calc
        q.1 (P 3) = P 2 := hold 3
        _ = P' (closeSwitchingNewIndex 3) := by rfl
        _ = closeSwitchingMateOnMap r P' (P' 3) :=
          (closeSwitchingMateOnMap_apply r P' hP' 3).symm
        _ = closeSwitchingMateOnMap r P' (P 3) := by rfl
        _ = (closeSwitchingOnMap r P' hP' hold').1 (P 3) :=
          (closeSwitchingOnMap_apply r P' hP' hold' (P 3)).symm
  · have hx' : x ∉ Set.range P' := by
      intro hx'
      exact hx ((closeSwitchingSwapEndpoints_range_iff P x).mp hx')
    calc
      q.1 x = closeSwitchingMateOnMap q P x :=
        (closeSwitchingMateOnMap_eq_of_not_mem_range q P hx).symm
      _ = r.1 x := (closeSwitchingOnMap_apply q P hP hold x).symm
      _ = closeSwitchingMateOnMap r P' x :=
        (closeSwitchingMateOnMap_eq_of_not_mem_range r P' hx').symm
      _ = (closeSwitchingOnMap r P' hP' hold').1 x :=
        (closeSwitchingOnMap_apply r P' hP' hold' x).symm

/-- The cell multiplicity from `u` to `v` is unchanged by the switching when no old or new pair
of the switching joins cell `u` to cell `v`. -/
theorem mckayWormaldCellMultiplicity_eq_of_cell_pair_untouched
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (u v : Fin n)
    (holdCell : ∀ i, (P i).1 = u →
      (P (closeSwitchingOldIndex i)).1 ≠ v)
    (hnewCell : ∀ i, (P i).1 = u →
      (P (closeSwitchingNewIndex i)).1 ≠ v) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u v =
      mckayWormaldCellMultiplicity k q u v := by
  let r := closeSwitchingOnMap q P hP hold
  have hval (x : mckayWormaldPort k) : r.1 x =
      closeSwitchingMateOnMap q P x := by
    exact closeSwitchingOnMap_apply q P hP hold x
  let sR : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (r.1 x).1 = v)
  let sQ : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (q.1 x).1 = v)
  have hs : sR = sQ := by
    ext x
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and]
    by_cases hxu : x.1 = u
    · by_cases hrange : x ∈ Set.range P
      · rcases hrange with ⟨j, hj⟩
        have hsource : (P j).1 = u := by
          rw [hj]
          exact hxu
        have hRvalue : r.1 x =
            P (closeSwitchingNewIndex j) := by
          rw [← hj]
          calc
            r.1 (P j) = closeSwitchingMateOnMap q P (P j) := hval _
            _ = P (closeSwitchingNewIndex j) :=
              closeSwitchingMateOnMap_apply q P hP j
        have hQvalue : q.1 x =
            P (closeSwitchingOldIndex j) := by
          rw [← hj]
          exact hold j
        have hRfalse : (r.1 x).1 ≠ v := by
          intro hv'
          rw [hRvalue] at hv'
          exact hnewCell j hsource hv'
        have hQfalse : (q.1 x).1 ≠ v := by
          intro hv'
          rw [hQvalue] at hv'
          exact holdCell j hsource hv'
        simp [hRfalse, hQfalse]
      · have hvalue : r.1 x = q.1 x := by
          calc
            r.1 x = closeSwitchingMateOnMap q P x := hval _
            _ = q.1 x :=
              closeSwitchingMateOnMap_eq_of_not_mem_range q P hrange
        simp [hvalue]
    · simp [hxu]
  have hcardR : mckayWormaldCellMultiplicity k r u v = sR.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : mckayWormaldCellMultiplicity k q u v = sQ.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, hcardQ]

/-- One queried cell pair gains exactly one occurrence when it is the only new pair from the
queried source cell into the queried target cell. -/
theorem mckayWormaldCellMultiplicity_add_one_of_new_pair
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (u v : Fin n) (i : Fin 4)
    (hi : (P i).1 = u)
    (hnew : (P (closeSwitchingNewIndex i)).1 = v)
    (holdCell : ∀ j, (P j).1 = u →
      (P (closeSwitchingOldIndex j)).1 ≠ v)
    (hnewCell : ∀ j, (P j).1 = u → j ≠ i →
      (P (closeSwitchingNewIndex j)).1 ≠ v) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u v =
      mckayWormaldCellMultiplicity k q u v + 1 := by
  let r := closeSwitchingOnMap q P hP hold
  have hval (x : mckayWormaldPort k) : r.1 x =
      closeSwitchingMateOnMap q P x := by
    exact closeSwitchingOnMap_apply q P hP hold x
  let sR : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (r.1 x).1 = v)
  let sQ : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (q.1 x).1 = v)
  have hpoint : (P i).1 = u := hi
  have hRvalue : r.1 (P i) =
      P (closeSwitchingNewIndex i) := by
    calc
      r.1 (P i) = closeSwitchingMateOnMap q P (P i) := hval _
      _ = P (closeSwitchingNewIndex i) :=
        closeSwitchingMateOnMap_apply q P hP i
  have hQvalue : q.1 (P i) =
      P (closeSwitchingOldIndex i) := hold i
  have hRmem : (r.1 (P i)).1 = v := by
    rw [hRvalue]
    exact hnew
  have hQnotmem : (q.1 (P i)).1 ≠ v := by
    intro hv'
    rw [hQvalue] at hv'
    exact holdCell i hpoint hv'
  have hs : sR = insert (P i) sQ := by
    ext x
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_insert]
    by_cases hxi : x = P i
    · subst x
      simp [hpoint, hRmem, hQnotmem]
    · by_cases hxu : x.1 = u
      · by_cases hrange : x ∈ Set.range P
        · rcases hrange with ⟨j, hj⟩
          have hsource : (P j).1 = u := by
            rw [hj]
            exact hxu
          have hji : j ≠ i := by
            intro hji
            subst j
            exact hxi (hj.symm)
          have hRvalue' : r.1 x =
              P (closeSwitchingNewIndex j) := by
            rw [← hj]
            calc
              r.1 (P j) = closeSwitchingMateOnMap q P (P j) := hval _
              _ = P (closeSwitchingNewIndex j) :=
                closeSwitchingMateOnMap_apply q P hP j
          have hQvalue' : q.1 x =
              P (closeSwitchingOldIndex j) := by
            rw [← hj]
            exact hold j
          have hRfalse : (r.1 x).1 ≠ v := by
            intro hv'
            rw [hRvalue'] at hv'
            exact hnewCell j hsource hji hv'
          have hQfalse : (q.1 x).1 ≠ v := by
            intro hv'
            rw [hQvalue'] at hv'
            exact holdCell j hsource hv'
          simp [hRfalse, hQfalse, hxi]
        · have hvalue : r.1 x = q.1 x := by
            calc
              r.1 x = closeSwitchingMateOnMap q P x := hval _
              _ = q.1 x :=
                closeSwitchingMateOnMap_eq_of_not_mem_range q P hrange
          simp [hvalue, hxi]
      · simp only [hxu, false_and]
        constructor
        · intro h
          exact False.elim h
        · intro h
          rcases h with h | h
          · exact False.elim (hxi h)
          · exact False.elim h
  have hnotmem : P i ∉ sQ := by
    simp [sQ, hpoint, hQnotmem]
  have hcardR : mckayWormaldCellMultiplicity k r u v = sR.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : mckayWormaldCellMultiplicity k q u v = sQ.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, Finset.card_insert_of_notMem hnotmem, hcardQ]

/-- One queried cell pair loses exactly one occurrence when it is the only old pair from the
queried source cell into the queried target cell. -/
theorem mckayWormaldCellMultiplicity_sub_one_of_old_pair
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (u v : Fin n) (i : Fin 4)
    (hi : (P i).1 = u)
    (holdi : (P (closeSwitchingOldIndex i)).1 = v)
    (holdCell : ∀ j, (P j).1 = u → j ≠ i →
      (P (closeSwitchingOldIndex j)).1 ≠ v)
    (hnewCell : ∀ j, (P j).1 = u →
      (P (closeSwitchingNewIndex j)).1 ≠ v) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u v + 1 =
      mckayWormaldCellMultiplicity k q u v := by
  let r := closeSwitchingOnMap q P hP hold
  have hval (x : mckayWormaldPort k) : r.1 x =
      closeSwitchingMateOnMap q P x := by
    exact closeSwitchingOnMap_apply q P hP hold x
  let sR : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (r.1 x).1 = v)
  let sQ : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (q.1 x).1 = v)
  have hpoint : (P i).1 = u := hi
  have hRvalue : r.1 (P i) =
      P (closeSwitchingNewIndex i) := by
    calc
      r.1 (P i) = closeSwitchingMateOnMap q P (P i) := hval _
      _ = P (closeSwitchingNewIndex i) :=
        closeSwitchingMateOnMap_apply q P hP i
  have hQvalue : q.1 (P i) =
      P (closeSwitchingOldIndex i) := hold i
  have hRnotmem : (r.1 (P i)).1 ≠ v := by
    intro hv'
    rw [hRvalue] at hv'
    exact hnewCell i hpoint hv'
  have hQmem : (q.1 (P i)).1 = v := by
    rw [hQvalue]
    exact holdi
  have hs : sR = sQ.erase (P i) := by
    ext x
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hxi : x = P i
    · subst x
      simp [hRnotmem, hQmem]
    · by_cases hxu : x.1 = u
      · by_cases hrange : x ∈ Set.range P
        · rcases hrange with ⟨j, hj⟩
          have hsource : (P j).1 = u := by
            rw [hj]
            exact hxu
          have hji : j ≠ i := by
            intro hji
            subst j
            exact hxi (hj.symm)
          have hRvalue' : r.1 x =
              P (closeSwitchingNewIndex j) := by
            rw [← hj]
            calc
              r.1 (P j) = closeSwitchingMateOnMap q P (P j) := hval _
              _ = P (closeSwitchingNewIndex j) :=
                closeSwitchingMateOnMap_apply q P hP j
          have hQvalue' : q.1 x =
              P (closeSwitchingOldIndex j) := by
            rw [← hj]
            exact hold j
          have hRfalse : (r.1 x).1 ≠ v := by
            intro hv'
            rw [hRvalue'] at hv'
            exact hnewCell j hsource hv'
          have hQfalse : (q.1 x).1 ≠ v := by
            intro hv'
            rw [hQvalue'] at hv'
            exact holdCell j hsource hji hv'
          simp [hRfalse, hQfalse, hxi]
        · have hvalue : r.1 x = q.1 x := by
            calc
              r.1 x = closeSwitchingMateOnMap q P x := hval _
              _ = q.1 x :=
                closeSwitchingMateOnMap_eq_of_not_mem_range q P hrange
          simp [hvalue, hxi]
      · simp only [hxu, false_and]
        constructor
        · intro h
          exact False.elim h
        · intro h
          exact False.elim h.2
  have hmem : P i ∈ sQ := by
    simp [sQ, hpoint, hQmem]
  have hcardR : mckayWormaldCellMultiplicity k r u v = sR.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : mckayWormaldCellMultiplicity k q u v = sQ.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, hcardQ]
  exact Finset.card_erase_add_one hmem

/-- The eight ordered cell pairs touched by the four-point close-switching. -/
def closeSwitchingCellPairAffected {n : ℕ} {k : Fin n → ℕ}
    (P : Fin 4 → mckayWormaldPort k) (u v : Fin n) : Prop :=
  (u = (P 0).1 ∧ v = (P 1).1) ∨
    (u = (P 1).1 ∧ v = (P 0).1) ∨
    (u = (P 2).1 ∧ v = (P 3).1) ∨
    (u = (P 3).1 ∧ v = (P 2).1) ∨
    (u = (P 0).1 ∧ v = (P 2).1) ∨
    (u = (P 2).1 ∧ v = (P 0).1) ∨
    (u = (P 1).1 ∧ v = (P 3).1) ∨
    (u = (P 3).1 ∧ v = (P 1).1)

theorem mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (u v : Fin n)
    (hnot : ¬ closeSwitchingCellPairAffected P u v) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u v =
      mckayWormaldCellMultiplicity k q u v := by
  apply mckayWormaldCellMultiplicity_eq_of_cell_pair_untouched
    q P hP hold u v
  · intro i hi htarget
    apply hnot
    fin_cases i
    · exact Or.inl ⟨hi.symm, htarget.symm⟩
    · exact Or.inr (Or.inl ⟨hi.symm, htarget.symm⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨hi.symm, htarget.symm⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨hi.symm, htarget.symm⟩)))
  · intro i hi htarget
    apply hnot
    fin_cases i
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hi.symm, htarget.symm⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hi.symm, htarget.symm⟩))))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
        ⟨hi.symm, htarget.symm⟩)))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
        ⟨hi.symm, htarget.symm⟩))))))

theorem mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (hcells : Function.Injective (fun i => (P i).1))
    (u v : Fin n) (i : Fin 4)
    (hi : (P i).1 = u)
    (hnew : (P (closeSwitchingNewIndex i)).1 = v) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u v =
      mckayWormaldCellMultiplicity k q u v + 1 := by
  apply mckayWormaldCellMultiplicity_add_one_of_new_pair
    q P hP hold u v i hi hnew
  · intro j hj htarget
    have hji : j = i := hcells (hj.trans hi.symm)
    have hindex : closeSwitchingOldIndex i ≠ closeSwitchingNewIndex i := by
      fin_cases i <;> decide
    apply hindex
    apply hcells
    subst j
    exact htarget.trans hnew.symm
  · intro j hj hji htarget
    exact False.elim (hji (hcells (hj.trans hi.symm)))

theorem mckayWormaldCellMultiplicity_sub_one_of_old_pair_of_cell_injective
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (hcells : Function.Injective (fun i => (P i).1))
    (u v : Fin n) (i : Fin 4)
    (hi : (P i).1 = u)
    (holdi : (P (closeSwitchingOldIndex i)).1 = v) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u v + 1 =
      mckayWormaldCellMultiplicity k q u v := by
  apply mckayWormaldCellMultiplicity_sub_one_of_old_pair
    q P hP hold u v i hi holdi
  · intro j hj hji htarget
    exact False.elim (hji (hcells (hj.trans hi.symm)))
  · intro j hj htarget
    have hji : j = i := hcells (hj.trans hi.symm)
    have hindex : closeSwitchingNewIndex i ≠ closeSwitchingOldIndex i := by
      fin_cases i <;> decide
    apply hindex
    apply hcells
    subst j
    exact htarget.trans holdi.symm

/-- A loop old pair contributes two endpoint occurrences to its diagonal cell fibre. -/
theorem mckayWormaldCellMultiplicity_loop_sub_two_of_old_pair
    {n : ℕ} {k : Fin n → ℕ}
    (q : FinitePairingOn (mckayWormaldPort k))
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ i, q.1 (P i) = P (closeSwitchingOldIndex i))
    (u : Fin n)
    (hP0 : (P 0).1 = u)
    (hP1 : (P 1).1 = u)
    (hP2 : (P 2).1 ≠ u)
    (hP3 : (P 3).1 ≠ u) :
    mckayWormaldCellMultiplicity k
        (closeSwitchingOnMap q P hP hold) u u + 2 =
      mckayWormaldCellMultiplicity k q u u := by
  let r := closeSwitchingOnMap q P hP hold
  have hval (x : mckayWormaldPort k) : r.1 x =
      closeSwitchingMateOnMap q P x := by
    exact closeSwitchingOnMap_apply q P hP hold x
  let sR : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (r.1 x).1 = u)
  let sQ : Finset (mckayWormaldPort k) :=
    (Finset.univ : Finset (mckayWormaldPort k)).filter (fun x =>
      x.1 = u ∧ (q.1 x).1 = u)
  have hP01 : P 0 ≠ P 1 := by
    intro h
    exact (by decide : (0 : Fin 4) ≠ 1) (hP h)
  have hP10 : P 1 ≠ P 0 := Ne.symm hP01
  have hqP0 : q.1 (P 0) = P 1 := by
    simpa [closeSwitchingOldIndex] using hold 0
  have hqP1 : q.1 (P 1) = P 0 := by
    simpa [closeSwitchingOldIndex] using hold 1
  have hrP0 : r.1 (P 0) = P 2 := by
    calc
      r.1 (P 0) = closeSwitchingMateOnMap q P (P 0) := hval _
      _ = P 2 := closeSwitchingMateOnMap_apply q P hP 0
  have hrP1 : r.1 (P 1) = P 3 := by
    calc
      r.1 (P 1) = closeSwitchingMateOnMap q P (P 1) := hval _
      _ = P 3 := closeSwitchingMateOnMap_apply q P hP 1
  have hnotrange (x : mckayWormaldPort k)
      (hxu : x.1 = u) (hx0 : x ≠ P 0) (hx1 : x ≠ P 1) :
      x ∉ Set.range P := by
    rintro ⟨j, rfl⟩
    fin_cases j
    · exact hx0 rfl
    · exact hx1 rfl
    · exact hP2 hxu
    · exact hP3 hxu
  have hs : sR = (sQ.erase (P 0)).erase (P 1) := by
    ext x
    simp only [sR, sQ, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_erase]
    by_cases hx0 : x = P 0
    · subst x
      simp [hP0, hrP0, hP2, hqP0, hP1]
    by_cases hx1 : x = P 1
    · subst x
      simp [hP1, hrP1, hP3, hqP1, hP0, hP10]
    by_cases hxu : x.1 = u
    · have hnr : x ∉ Set.range P := hnotrange x hxu hx0 hx1
      have hvalue : r.1 x = q.1 x := by
        calc
          r.1 x = closeSwitchingMateOnMap q P x := hval _
          _ = q.1 x := closeSwitchingMateOnMap_eq_of_not_mem_range q P hnr
      simp [hvalue, hxu, hx0, hx1]
    · simp [hxu]
  have hmem0 : P 0 ∈ sQ := by
    simp [sQ, hP0, hqP0, hP1]
  have hmem1 : P 1 ∈ sQ.erase (P 0) := by
    rw [Finset.mem_erase]
    exact ⟨hP10, by simp [sQ, hP1, hqP1, hP0]⟩
  have hcardR : mckayWormaldCellMultiplicity k r u u = sR.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sR]
    exact Fintype.card_subtype _
  have hcardQ : mckayWormaldCellMultiplicity k q u u = sQ.card := by
    unfold mckayWormaldCellMultiplicity mckayWormaldCellPairFiber
    dsimp [sQ]
    exact Fintype.card_subtype _
  rw [hcardR, hs, hcardQ]
  have hcard0 : (sQ.erase (P 0)).card + 1 = sQ.card :=
    Finset.card_erase_add_one hmem0
  have hcard1 : ((sQ.erase (P 0)).erase (P 1)).card + 1 =
      (sQ.erase (P 0)).card := Finset.card_erase_add_one hmem1
  omega

/-- The reverse close-switching that removes one prescribed loop at `i`. Given
`q ∈ 𝒞(L, K; k)`, where `K` requires two more endpoints at the loop `ii` than `H` and agrees
with `H` on untouched cell pairs, and four distinct endpoints with old pairs the loop
`(P 0, P 1)` at `i` and an edge `(P 2, P 3)` outside `L`, the hypotheses on the cells ensure
that the switched pairing lies in `𝒞(L, H; k)`. -/
def mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    {n : ℕ} {k : Fin n → ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H K : MckayWormaldMultigraph (Fin n))
    (i : Fin n)
    (q : mckayWormaldGraphClass L K k)
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ t, q.1.1 (P t) = P (closeSwitchingOldIndex t))
    (hP0 : (P 0).1 = i)
    (hP1 : (P 1).1 = i)
    (hP2 : (P 2).1 ≠ i)
    (hP3 : (P 3).1 ≠ i)
    (hP23 : (P 2).1 ≠ (P 3).1)
    (hnewL0 : ¬ L.Adj (P 0).1 (P 2).1)
    (hnewL1 : ¬ L.Adj (P 1).1 (P 3).1)
    (hnewzero0 :
      mckayWormaldCellMultiplicity k q.1 (P 0).1 (P 2).1 = 0)
    (hnewzero1 :
      mckayWormaldCellMultiplicity k q.1 (P 1).1 (P 3).1 = 0)
    (holdL : ¬ L.Adj (P 2).1 (P 3).1)
    (holdPositive :
      0 < mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1)
    (hreq_loop :
      mckayWormaldRequiredCellMultiplicity K i i =
        mckayWormaldRequiredCellMultiplicity H i i + 2)
    (hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v) :
    mckayWormaldGraphClass L H k := by
  let r := closeSwitchingOnMap q.1 P hP hold
  have hABadd :
      mckayWormaldCellMultiplicity k r (P 0).1 (P 2).1 =
        mckayWormaldCellMultiplicity k q.1 (P 0).1 (P 2).1 + 1 := by
    apply mckayWormaldCellMultiplicity_add_one_of_new_pair
      q.1 P hP hold (P 0).1 (P 2).1 0 rfl rfl
    · intro t ht
      fin_cases t
      · simpa [closeSwitchingOldIndex, hP0, hP1] using Ne.symm hP2
      · simpa [closeSwitchingOldIndex, hP0, hP1] using Ne.symm hP2
      · exact False.elim (hP2 (by simpa [hP0] using ht))
      · exact False.elim (hP3 (by simpa [hP0] using ht))
    · intro t ht hti
      fin_cases t
      · exact False.elim (hti rfl)
      · simpa [closeSwitchingNewIndex, hP1, hP3] using Ne.symm hP23
      · exact False.elim (hP2 (by simpa [hP0] using ht))
      · exact False.elim (hP3 (by simpa [hP0] using ht))
  have hACadd :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 3).1 =
        mckayWormaldCellMultiplicity k q.1 (P 1).1 (P 3).1 + 1 := by
    apply mckayWormaldCellMultiplicity_add_one_of_new_pair
      q.1 P hP hold (P 1).1 (P 3).1 1 rfl rfl
    · intro t ht
      fin_cases t
      · simpa [closeSwitchingOldIndex, hP0, hP1] using Ne.symm hP3
      · simpa [closeSwitchingOldIndex, hP0, hP1] using Ne.symm hP3
      · exact False.elim (hP2 (by simpa [hP1] using ht))
      · exact False.elim (hP3 (by simpa [hP1] using ht))
    · intro t ht hti
      fin_cases t
      · simpa [closeSwitchingNewIndex, hP0, hP2] using hP23
      · exact False.elim (hti rfl)
      · exact False.elim (hP2 (by simpa [hP1] using ht))
      · exact False.elim (hP3 (by simpa [hP1] using ht))
  have hBCsub :
      mckayWormaldCellMultiplicity k r (P 2).1 (P 3).1 + 1 =
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 := by
    apply mckayWormaldCellMultiplicity_sub_one_of_old_pair
      q.1 P hP hold (P 2).1 (P 3).1 2 rfl rfl
    · intro t ht hti
      fin_cases t
      · exact False.elim (hP2 (by simpa [hP0] using ht.symm))
      · exact False.elim (hP2 (by simpa [hP1] using ht.symm))
      · exact False.elim (hti rfl)
      · exact False.elim (hP23 (by simpa using ht.symm))
    · intro t ht
      fin_cases t
      · exact False.elim (hP2 (by simpa [hP0] using ht.symm))
      · exact False.elim (hP2 (by simpa [hP1] using ht.symm))
      · simpa [closeSwitchingNewIndex, hP0, hP3] using Ne.symm hP3
      · exact False.elim (hP23 (by simpa using ht.symm))
  have hCBsub :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 2).1 + 1 =
        mckayWormaldCellMultiplicity k q.1 (P 3).1 (P 2).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k q.1]
    exact hBCsub
  have hAA :
      mckayWormaldCellMultiplicity k r i i + 2 =
        mckayWormaldCellMultiplicity k q.1 i i := by
    exact mckayWormaldCellMultiplicity_loop_sub_two_of_old_pair
      q.1 P hP hold i hP0 hP1 hP2 hP3
  refine ⟨r, ?_⟩
  constructor
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.1 i i (L.loop i)
        have hrow :
            mckayWormaldCellMultiplicity k r i i =
              mckayWormaldRequiredCellMultiplicity H i i := by
          omega
        simpa [hP0, hP1] using hrow
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.1 i i (L.loop i)
        have hrow :
            mckayWormaldCellMultiplicity k r i i =
              mckayWormaldRequiredCellMultiplicity H i i := by
          omega
        simpa [hP0, hP1] using hrow
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (holdL huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (holdL ((L.adj_comm _ _).mp huv)).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL0 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL0 ((L.adj_comm _ _).mp huv)).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL1 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL1 ((L.adj_comm _ _).mp huv)).elim
    · calc
        mckayWormaldCellMultiplicity k r u v =
            mckayWormaldCellMultiplicity k q.1 u v :=
          mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
            q.1 P hP hold u v ha
        _ = mckayWormaldRequiredCellMultiplicity K u v :=
          q.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity H u v := hKrequired ha
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hloop : L.Adj (P 0).1 (P 1).1 := by
          simpa [hP0, hP1] using L.loop i
        exact (huv hloop).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hloop : L.Adj (P 1).1 (P 0).1 := by
          simpa [hP0, hP1] using L.loop i
        exact (huv hloop).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.2 (P 2).1 (P 3).1 huv
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.2 (P 3).1 (P 2).1 huv
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hqzero :
            mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 0).1 = 0 := by
          rw [mckayWormaldCellMultiplicity_comm k q.1]
          exact hnewzero0
        have hrow := hABadd
        rw [mckayWormaldCellMultiplicity_comm k r,
          mckayWormaldCellMultiplicity_comm k q.1] at hrow
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hqzero :
            mckayWormaldCellMultiplicity k q.1 (P 3).1 (P 1).1 = 0 := by
          rw [mckayWormaldCellMultiplicity_comm k q.1]
          exact hnewzero1
        have hrow := hACadd
        rw [mckayWormaldCellMultiplicity_comm k r,
          mckayWormaldCellMultiplicity_comm k q.1] at hrow
        omega
    · rw [mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
      q.1 P hP hold u v ha]
      exact q.2.2 u v huv

/-- The reverse close-switching that removes one prescribed non-loop edge `ij`. Given
`q ∈ 𝒞(L, K; k)`, where `K` requires one more `ij` edge than `H` and agrees with `H` on
untouched cell pairs, and four endpoints in distinct cells with old pairs an `ij` edge
`(P 0, P 1)` and an edge `(P 2, P 3)` not prescribed by `K`, the switched pairing lies in
`𝒞(L, H; k)` when both new pairs are outside `L` and absent from `q`. -/
def mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    {n : ℕ} {k : Fin n → ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n))
    (K : MckayWormaldMultigraph (Fin n))
    (i j : Fin n)
    (q : mckayWormaldGraphClass L K k)
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ t, q.1.1 (P t) = P (closeSwitchingOldIndex t))
    (hcells : Function.Injective (fun t => (P t).1))
    (hP0 : (P 0).1 = i)
    (hP1 : (P 1).1 = j)
    (hnewL0 : ¬ L.Adj (P 0).1 (P 2).1)
    (hnewL1 : ¬ L.Adj (P 1).1 (P 3).1)
    (hnewzero0 :
      mckayWormaldCellMultiplicity k q.1 (P 0).1 (P 2).1 = 0)
    (hnewzero1 :
      mckayWormaldCellMultiplicity k q.1 (P 1).1 (P 3).1 = 0)
    (holdPositive :
      0 < mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1)
    (holdZero : K.multiplicity (P 2).1 (P 3).1 = 0)
    (hKij : K.multiplicity i j ≠ 0)
    (hreq_ij :
      mckayWormaldRequiredCellMultiplicity K i j =
        mckayWormaldRequiredCellMultiplicity H i j + 1)
    (hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v)
    (hKsupport : mckayWormaldMultigraphSupportedBy K L) :
    mckayWormaldGraphClass L H k := by
  let r := closeSwitchingOnMap q.1 P hP hold
  have hcell_ne {a b : Fin 4} (hab : a ≠ b) :
      (P a).1 ≠ (P b).1 := by
    intro h
    exact hab (hcells h)
  have hLij : L.Adj i j := hKsupport hKij
  have hL01 : L.Adj (P 0).1 (P 1).1 := by
    rw [hP0, hP1]
    exact hLij
  have hL10 : L.Adj (P 1).1 (P 0).1 :=
    (L.adj_comm (P 0).1 (P 1).1).mp hL01
  have hreq_comm (M : MckayWormaldMultigraph (Fin n)) (u v : Fin n) :
      mckayWormaldRequiredCellMultiplicity M u v =
        mckayWormaldRequiredCellMultiplicity M v u := by
    by_cases huv : u = v
    · subst v
      rfl
    · simp [mckayWormaldRequiredCellMultiplicity, huv, Ne.symm huv,
        M.multiplicity_comm]
  have hreq01 :
      mckayWormaldRequiredCellMultiplicity
          K
          (P 0).1 (P 1).1 =
        mckayWormaldRequiredCellMultiplicity H (P 0).1 (P 1).1 + 1 := by
    rw [hP0, hP1]
    exact hreq_ij
  have hreq10 :
      mckayWormaldRequiredCellMultiplicity
          K
          (P 1).1 (P 0).1 =
        mckayWormaldRequiredCellMultiplicity H (P 1).1 (P 0).1 + 1 := by
    calc
      mckayWormaldRequiredCellMultiplicity K (P 1).1 (P 0).1 =
          mckayWormaldRequiredCellMultiplicity K (P 0).1 (P 1).1 :=
        hreq_comm K _ _
      _ = mckayWormaldRequiredCellMultiplicity H (P 0).1 (P 1).1 + 1 := hreq01
      _ = mckayWormaldRequiredCellMultiplicity H (P 1).1 (P 0).1 + 1 :=
        congrArg (fun x => x + 1) (hreq_comm H _ _)
  have hL23 : ¬ L.Adj (P 2).1 (P 3).1 := by
    intro hL
    have hqexact := q.2.1 (P 2).1 (P 3).1 hL
    have hqzero :
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 = 0 := by
      calc
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 =
            mckayWormaldRequiredCellMultiplicity
              K
              (P 2).1 (P 3).1 := hqexact
        _ = K.multiplicity (P 2).1 (P 3).1 := by
          simp [mckayWormaldRequiredCellMultiplicity,
            hcell_ne (by decide : (2 : Fin 4) ≠ 3)]
        _ = 0 := holdZero
    exact (Nat.ne_of_gt holdPositive) hqzero
  have hL32 : ¬ L.Adj (P 3).1 (P 2).1 := by
    intro hL
    exact hL23 ((L.adj_comm (P 3).1 (P 2).1).mp hL)
  have hnewL20 : ¬ L.Adj (P 2).1 (P 0).1 := by
    intro hL
    exact hnewL0 ((L.adj_comm (P 2).1 (P 0).1).mp hL)
  have hnewL31 : ¬ L.Adj (P 3).1 (P 1).1 := by
    intro hL
    exact hnewL1 ((L.adj_comm (P 3).1 (P 1).1).mp hL)
  have hnewzero20 :
      mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 0).1 = 0 := by
    rw [mckayWormaldCellMultiplicity_comm k q.1]
    exact hnewzero0
  have hnewzero31 :
      mckayWormaldCellMultiplicity k q.1 (P 3).1 (P 1).1 = 0 := by
    rw [mckayWormaldCellMultiplicity_comm k q.1]
    exact hnewzero1
  have hnew02 :
      mckayWormaldCellMultiplicity k r (P 0).1 (P 2).1 =
        mckayWormaldCellMultiplicity k q.1 (P 0).1 (P 2).1 + 1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
        q.1 P hP hold hcells (P 0).1 (P 2).1 0 rfl rfl)
  have hnew20 :
      mckayWormaldCellMultiplicity k r (P 2).1 (P 0).1 =
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 0).1 + 1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
        q.1 P hP hold hcells (P 2).1 (P 0).1 2 rfl rfl)
  have hnew13 :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 3).1 =
        mckayWormaldCellMultiplicity k q.1 (P 1).1 (P 3).1 + 1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
        q.1 P hP hold hcells (P 1).1 (P 3).1 1 rfl rfl)
  have hnew31 :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 1).1 =
        mckayWormaldCellMultiplicity k q.1 (P 3).1 (P 1).1 + 1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
        q.1 P hP hold hcells (P 3).1 (P 1).1 3 rfl rfl)
  have hold01 :
      mckayWormaldCellMultiplicity k r (P 0).1 (P 1).1 + 1 =
        mckayWormaldCellMultiplicity k q.1 (P 0).1 (P 1).1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_sub_one_of_old_pair_of_cell_injective
        q.1 P hP hold hcells (P 0).1 (P 1).1 0 rfl rfl)
  have hold10 :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 0).1 + 1 =
        mckayWormaldCellMultiplicity k q.1 (P 1).1 (P 0).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k q.1]
    exact hold01
  have hold23 :
      mckayWormaldCellMultiplicity k r (P 2).1 (P 3).1 + 1 =
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_sub_one_of_old_pair_of_cell_injective
        q.1 P hP hold hcells (P 2).1 (P 3).1 2 rfl rfl)
  have hold32 :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 2).1 + 1 =
        mckayWormaldCellMultiplicity k q.1 (P 3).1 (P 2).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k q.1]
    exact hold23
  refine ⟨r, ?_⟩
  constructor
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.1 (P 0).1 (P 1).1 hL01
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.1 (P 1).1 (P 0).1 hL10
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hL23 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hL32 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL0 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL20 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL1 huv).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (hnewL31 huv).elim
    · calc
        mckayWormaldCellMultiplicity k r u v =
            mckayWormaldCellMultiplicity k q.1 u v :=
          mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
            q.1 P hP hold u v ha
        _ = mckayWormaldRequiredCellMultiplicity
              K u v :=
          q.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity H u v :=
          hKrequired ha
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (huv hL01).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact (huv hL10).elim
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.2 (P 2).1 (P 3).1 hL23
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hq := q.2.2 (P 3).1 (P 2).1 hL32
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        omega
    · rw [mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
        q.1 P hP hold u v ha]
      exact q.2.2 u v huv

/-- The ports of cell `v`. -/
def mckayWormaldCellPortFiber {n : ℕ} (k : Fin n → ℕ) (v : Fin n) :=
  {x : mckayWormaldPort k // x.1 = v}

noncomputable instance mckayWormaldCellPortFiberFintype {n : ℕ}
    (k : Fin n → ℕ) (v : Fin n) :
    Fintype (mckayWormaldCellPortFiber k v) := by
  unfold mckayWormaldCellPortFiber
  infer_instance

/-- The ports of cell `v` whose mate lies in a cell `w` with `μ_H(vw) ≠ 0`, as a subtype of
`mckayWormaldCellPortFiber k v`. -/
def mckayWormaldPrescribedCellPortFiber {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :=
  {x : mckayWormaldCellPortFiber k v //
    H.multiplicity v (p.1.1 x.1).1 ≠ 0}

noncomputable instance mckayWormaldPrescribedCellPortFiberFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    Fintype (mckayWormaldPrescribedCellPortFiber p v) := by
  unfold mckayWormaldPrescribedCellPortFiber
  infer_instance

/-- The residual ports of cell `v`: those whose mate lies in a cell `w` with `μ_H(vw) = 0`, that
is, the ports not used by edges prescribed by `H`. -/
def mckayWormaldResidualCellPortFiber {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :=
  {x : mckayWormaldCellPortFiber k v //
    H.multiplicity v (p.1.1 x.1).1 = 0}

noncomputable instance mckayWormaldResidualCellPortFiberFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    Fintype (mckayWormaldResidualCellPortFiber p v) := by
  unfold mckayWormaldResidualCellPortFiber
  infer_instance

/-- The two descriptions of the prescribed ports of a cell agree. -/
def mckayWormaldPrescribedCellPortFiberEquiv {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    mckayWormaldPrescribedPortFiber p v ≃
      mckayWormaldPrescribedCellPortFiber p v where
  toFun x := ⟨⟨x.1, x.2.1⟩, x.2.2⟩
  invFun x := ⟨x.1.1, x.1.2, x.2⟩
  left_inv x := by rfl
  right_inv x := by rfl

theorem mckayWormaldPrescribedCellPortFiber_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) (v : Fin n) :
    Fintype.card (mckayWormaldPrescribedCellPortFiber p v) =
      mckayWormaldMultigraphDegree H v := by
  exact (Fintype.card_congr (mckayWormaldPrescribedCellPortFiberEquiv p v)).symm.trans
    (mckayWormaldPrescribedPortFiber_card p hHsupport v)

/-- The residual ports of a cell are the complement of its prescribed ports. -/
def mckayWormaldResidualCellPortFiberEquiv {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (v : Fin n) :
    mckayWormaldResidualCellPortFiber p v ≃
      {x : mckayWormaldCellPortFiber k v //
        ¬ H.multiplicity v (p.1.1 x.1).1 ≠ 0} where
  toFun x := ⟨x.1, by simpa [not_ne_iff] using x.2⟩
  invFun x := ⟨x.1, by simpa [not_ne_iff] using x.2⟩
  left_inv x := by rfl
  right_inv x := by rfl

theorem mckayWormaldResidualCellPortFiber_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) (v : Fin n) :
    Fintype.card (mckayWormaldResidualCellPortFiber p v) =
      k v - mckayWormaldMultigraphDegree H v := by
  have hcell : Fintype.card (mckayWormaldCellPortFiber k v) = k v := by
    exact (Fintype.card_congr (mckayWormaldPortCellEquiv k v)).symm.trans
      (Fintype.card_fin _)
  have hsplit := Fintype.card_subtype_compl
    (α := mckayWormaldCellPortFiber k v)
    (fun x => H.multiplicity v (p.1.1 x.1).1 ≠ 0)
  calc
    Fintype.card (mckayWormaldResidualCellPortFiber p v) =
        Fintype.card {x : mckayWormaldCellPortFiber k v //
          ¬ H.multiplicity v (p.1.1 x.1).1 ≠ 0} :=
      Fintype.card_congr (mckayWormaldResidualCellPortFiberEquiv p v)
    _ = Fintype.card (mckayWormaldCellPortFiber k v) -
          Fintype.card (mckayWormaldPrescribedCellPortFiber p v) := by
      rw [hsplit]
      rfl
    _ = k v - mckayWormaldMultigraphDegree H v := by
      rw [hcell, mckayWormaldPrescribedCellPortFiber_card p hHsupport v]

/-- The labelled source endpoints for a prescribed `J`: for each cell `v`, an injective choice of
`j_v` ports among those left after removing the `H`-incidences of the source pairing `p`. -/
def mckayWormaldSourceJEndpointChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n)) :=
  ∀ v : Fin n,
    Fin (mckayWormaldMultigraphDegree J v) ↪
      mckayWormaldResidualCellPortFiber p v

noncomputable instance mckayWormaldSourceJEndpointChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n)) :
    Fintype (mckayWormaldSourceJEndpointChoice p J) := by
  unfold mckayWormaldSourceJEndpointChoice
  infer_instance

/-- The number of labelled source endpoint choices is `∏_v [k_v - h_v]_{j_v}`, the numerator of
McKay–Wormald Lemma 3.3. -/
theorem mckayWormaldSourceJEndpointChoice_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (J : MckayWormaldMultigraph (Fin n)) :
    Fintype.card (mckayWormaldSourceJEndpointChoice p J) =
      ∏ v : Fin n,
        Nat.descFactorial
          (k v - mckayWormaldMultigraphDegree H v)
          (mckayWormaldMultigraphDegree J v) := by
  change Fintype.card
      (∀ v : Fin n,
        Fin (mckayWormaldMultigraphDegree J v) ↪
          mckayWormaldResidualCellPortFiber p v) = _
  rw [Fintype.card_pi]
  apply Finset.prod_congr rfl
  intro v hv
  calc
    Fintype.card
        (Fin (mckayWormaldMultigraphDegree J v) ↪
          mckayWormaldResidualCellPortFiber p v) =
        Nat.descFactorial
          (Fintype.card (mckayWormaldResidualCellPortFiber p v))
          (mckayWormaldMultigraphDegree J v) := by
      simpa only [Fintype.card_fin] using
        (Fintype.card_embedding_eq
          (α := Fin (mckayWormaldMultigraphDegree J v))
          (β := mckayWormaldResidualCellPortFiber p v))
    _ = Nat.descFactorial
          (k v - mckayWormaldMultigraphDegree H v)
          (mckayWormaldMultigraphDegree J v) := by
      rw [mckayWormaldResidualCellPortFiber_card p hHsupport v]

/-- Reindexing of the endpoint labels of `J` in cell `v` by `Fin j_v`. It is used to evaluate a
cellwise source endpoint choice on the endpoint labels. -/
noncomputable def mckayWormaldPairOccurrenceEndpointCellFinEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} (v : Fin n) :
    Fin (mckayWormaldMultigraphDegree J v) ≃
      {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v} := by
  have hcard :
      Fintype.card
          {a : mckayWormaldPairOccurrenceEndpointIndex J //
            mckayWormaldPairOccurrenceEndpointCell a = v} =
        mckayWormaldMultigraphDegree J v :=
    mckayWormaldPairOccurrenceEndpointCell_card v
  exact ((Fintype.equivFin
      {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v}).trans
      (Equiv.cast (congrArg Fin hcard))).symm

/-- The endpoint labels of `J`, sorted by their cell. -/
def mckayWormaldPairOccurrenceEndpointIndexCellEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} :
    mckayWormaldPairOccurrenceEndpointIndex J ≃
      Σ v : Fin n, {a : mckayWormaldPairOccurrenceEndpointIndex J //
        mckayWormaldPairOccurrenceEndpointCell a = v} where
  toFun a := ⟨mckayWormaldPairOccurrenceEndpointCell a, ⟨a, rfl⟩⟩
  invFun z := z.2.1
  left_inv a := rfl
  right_inv z := by
    rcases z with ⟨v, ⟨a, ha⟩⟩
    cases ha
    rfl

/-- The endpoint labels of `J`, indexed by a cell `v` and a local index in `Fin j_v`. -/
noncomputable def mckayWormaldPairOccurrenceEndpointIndexCellLabelEquiv {n : ℕ}
    {J : MckayWormaldMultigraph (Fin n)} :
    mckayWormaldPairOccurrenceEndpointIndex J ≃
      Σ v : Fin n, Fin (mckayWormaldMultigraphDegree J v) :=
  (mckayWormaldPairOccurrenceEndpointIndexCellEquiv (J := J)).trans
    (Equiv.sigmaCongrRight (fun v =>
      (mckayWormaldPairOccurrenceEndpointCellFinEquiv (J := J) v).symm))

/-- The port that a cellwise endpoint choice assigns to the local label `(v, t)`. -/
noncomputable def mckayWormaldSourceJCellLabelPoint {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J)
    (z : Σ v : Fin n, Fin (mckayWormaldMultigraphDegree J v)) :
    mckayWormaldPort k :=
  ((c z.1 z.2).1).1

theorem mckayWormaldSourceJCellLabelPoint_cell {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J)
    (z : Σ v : Fin n, Fin (mckayWormaldMultigraphDegree J v)) :
    (mckayWormaldSourceJCellLabelPoint p J c z).1 = z.1 := by
  exact (c z.1 z.2).1.2

theorem mckayWormaldSourceJCellLabelPoint_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J) :
    Function.Injective (mckayWormaldSourceJCellLabelPoint p J c) := by
  intro z w h
  have hcell : z.1 = w.1 := by
    calc
      z.1 = (mckayWormaldSourceJCellLabelPoint p J c z).1 :=
        (mckayWormaldSourceJCellLabelPoint_cell p J c z).symm
      _ = (mckayWormaldSourceJCellLabelPoint p J c w).1 :=
        congrArg (fun x : mckayWormaldPort k => x.1) h
      _ = w.1 := mckayWormaldSourceJCellLabelPoint_cell p J c w
  rcases z with ⟨zv, zi⟩
  rcases w with ⟨wv, wi⟩
  change zv = wv at hcell
  subst wv
  have hres : c zv zi = c zv wi := by
    apply Subtype.ext
    apply Subtype.ext
    exact h
  have hlabel : zi = wi := (c zv).injective hres
  subst wi
  rfl

/-- Evaluate a cellwise source endpoint choice on the labelled endpoints of `J`. -/
noncomputable def mckayWormaldSourceJEndpointPoint {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J)
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    mckayWormaldPort k :=
  mckayWormaldSourceJCellLabelPoint p J c
    (mckayWormaldPairOccurrenceEndpointIndexCellLabelEquiv a)

theorem mckayWormaldSourceJEndpointPoint_cell {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J)
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    (mckayWormaldSourceJEndpointPoint p J c a).1 =
      mckayWormaldPairOccurrenceEndpointCell a := by
  change
    (mckayWormaldSourceJCellLabelPoint p J c
      (mckayWormaldPairOccurrenceEndpointIndexCellLabelEquiv a)).1 =
      mckayWormaldPairOccurrenceEndpointCell a
  rw [mckayWormaldSourceJCellLabelPoint_cell]
  rfl

theorem mckayWormaldSourceJEndpointPoint_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J) :
    Function.Injective (mckayWormaldSourceJEndpointPoint p J c) := by
  intro a b hab
  apply (mckayWormaldPairOccurrenceEndpointIndexCellLabelEquiv (J := J)).injective
  apply mckayWormaldSourceJCellLabelPoint_injective p J c
  exact hab

/-- A residual port of cell `v` is not paired into a cell adjacent to `v` in `L`: there the class
condition forces the cell multiplicity to equal the `H`-multiplicity, which is zero. -/
theorem mckayWormaldResidualCellPortFiber_not_adj {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (v : Fin n)
    (x : mckayWormaldResidualCellPortFiber p v) :
    ¬ L.Adj v (p.1.1 x.1.1).1 := by
  intro hL
  have hclass := p.2.1 v (p.1.1 x.1.1).1 hL
  have hzero :
      mckayWormaldCellMultiplicity k p.1 v (p.1.1 x.1.1).1 = 0 := by
    calc
      mckayWormaldCellMultiplicity k p.1 v (p.1.1 x.1.1).1 =
          mckayWormaldRequiredCellMultiplicity H v
            (p.1.1 x.1.1).1 := hclass
      _ = 0 := by
        by_cases hvw : v = (p.1.1 x.1.1).1
        · have hxzero : H.multiplicity
              (p.1.1 x.1.1).1 (p.1.1 x.1.1).1 = 0 := by
            simpa [hvw] using x.2
          simp [mckayWormaldRequiredCellMultiplicity, hvw, hxzero]
        · simp [mckayWormaldRequiredCellMultiplicity, hvw, x.2]
  have hpos :
      0 < mckayWormaldCellMultiplicity k p.1 v
        (p.1.1 x.1.1).1 := by
    apply Fintype.card_pos_iff.mpr
    exact ⟨⟨x.1.1, ⟨x.1.2, rfl⟩⟩⟩
  omega

/-- A selected source endpoint has an old pair outside the support graph. -/
theorem mckayWormaldSourceJEndpointPoint_mate_not_adj {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J)
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    ¬ L.Adj
      (mckayWormaldSourceJEndpointPoint p J c a).1
      (p.1.1 (mckayWormaldSourceJEndpointPoint p J c a)).1 := by
  let z := mckayWormaldPairOccurrenceEndpointIndexCellLabelEquiv a
  have h := mckayWormaldResidualCellPortFiber_not_adj p z.1 (c z.1 z.2)
  have hpoint :
      mckayWormaldSourceJEndpointPoint p J c a =
        ((c z.1 z.2).1).1 := by
    rfl
  have hrescell :
      (((c z.1 z.2).1).1).1 = z.1 :=
    (c z.1 z.2).1.2
  intro hL
  apply h
  simpa only [hpoint, hrescell] using hL

/-- Since every support graph contains the loop at each vertex, the two cells of a selected old
pair are distinct. -/
theorem mckayWormaldSourceJEndpointPoint_mate_cell_ne {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k)
    (J : MckayWormaldMultigraph (Fin n))
    (c : mckayWormaldSourceJEndpointChoice p J)
    (a : mckayWormaldPairOccurrenceEndpointIndex J) :
    (mckayWormaldSourceJEndpointPoint p J c a).1 ≠
      (p.1.1 (mckayWormaldSourceJEndpointPoint p J c a)).1 := by
  intro hcell
  apply mckayWormaldSourceJEndpointPoint_mate_not_adj p J c a
  rw [hcell]
  exact L.loop _

/-- The forward close-switching that adds one prescribed non-loop edge `ij`. Given
`p ∈ 𝒞(L, H; k)` and four endpoints in distinct cells, with old pairs `(P 0, P 1)` and
`(P 2, P 3)` not prescribed by `H`, `P 0` in cell `i`, `P 2` in cell `j`, and the new pair
`(P 1, P 3)` outside `L` and absent from `p`, the switched pairing lies in `𝒞(L, K; k)`, where `K`
requires one more `ij` edge than `H`. -/
def mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_source_safe_cells
    {n : ℕ} {k : Fin n → ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H K : MckayWormaldMultigraph (Fin n))
    (i j : Fin n)
    (p : mckayWormaldGraphClass L H k)
    (P : Fin 4 → mckayWormaldPort k)
    (hP : Function.Injective P)
    (hold : ∀ t, p.1.1 (P t) = P (closeSwitchingOldIndex t))
    (hcells : Function.Injective (fun t => (P t).1))
    (hP0 : (P 0).1 = i)
    (hP2 : (P 2).1 = j)
    (hres0 : H.multiplicity (P 0).1 (P 1).1 = 0)
    (hres1 : H.multiplicity (P 2).1 (P 3).1 = 0)
    (hnewL : ¬ L.Adj (P 1).1 (P 3).1)
    (hnewzero :
      mckayWormaldCellMultiplicity k p.1 (P 1).1 (P 3).1 = 0)
    (hKij : K.multiplicity i j ≠ 0)
    (hreq_ij :
      mckayWormaldRequiredCellMultiplicity K i j =
        mckayWormaldRequiredCellMultiplicity H i j + 1)
    (hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v)
    (hKsupport : mckayWormaldMultigraphSupportedBy K L) :
    mckayWormaldGraphClass L K k := by
  let r := closeSwitchingOnMap p.1 P hP hold
  have hcell_ne {a b : Fin 4} (hab : a ≠ b) :
      (P a).1 ≠ (P b).1 := by
    intro h
    exact hab (hcells h)
  have hreq_zero {u v : Fin n}
      (hz : H.multiplicity u v = 0) :
      mckayWormaldRequiredCellMultiplicity H u v = 0 := by
    by_cases huv : u = v
    · have hz' : H.multiplicity v v = 0 := by
        simpa [huv] using hz
      simp [mckayWormaldRequiredCellMultiplicity, huv, hz']
    · simp [mckayWormaldRequiredCellMultiplicity, huv, hz]
  have hLij : L.Adj i j := hKsupport hKij
  have hL02 : L.Adj (P 0).1 (P 2).1 := by
    rw [hP0, hP2]
    exact hLij
  have hL20 : L.Adj (P 2).1 (P 0).1 :=
    (L.adj_comm _ _).mp hL02
  have hreq_comm (M : MckayWormaldMultigraph (Fin n)) (u v : Fin n) :
      mckayWormaldRequiredCellMultiplicity M u v =
        mckayWormaldRequiredCellMultiplicity M v u := by
    by_cases huv : u = v
    · subst v
      rfl
    · simp [mckayWormaldRequiredCellMultiplicity, huv, Ne.symm huv,
        M.multiplicity_comm]
  have hL01 : ¬ L.Adj (P 0).1 (P 1).1 := by
    intro hL
    have hclass := p.2.1 (P 0).1 (P 1).1 hL
    have hzero :
        mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 1).1 = 0 := by
      calc
        mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 1).1 =
            mckayWormaldRequiredCellMultiplicity H (P 0).1 (P 1).1 :=
          hclass
        _ = 0 := hreq_zero hres0
    have hpos :
        0 < mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 1).1 := by
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨P 0, ⟨rfl, ?_⟩⟩⟩
      simpa [closeSwitchingOldIndex] using
        congrArg (fun z : mckayWormaldPort k => z.1) (hold 0)
    omega
  have hL23 : ¬ L.Adj (P 2).1 (P 3).1 := by
    intro hL
    have hclass := p.2.1 (P 2).1 (P 3).1 hL
    have hzero :
        mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 3).1 = 0 := by
      calc
        mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 3).1 =
            mckayWormaldRequiredCellMultiplicity H (P 2).1 (P 3).1 :=
          hclass
        _ = 0 := hreq_zero hres1
    have hpos :
        0 < mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 3).1 := by
      apply Fintype.card_pos_iff.mpr
      refine ⟨⟨P 2, ⟨rfl, ?_⟩⟩⟩
      simpa [closeSwitchingOldIndex] using
        congrArg (fun z : mckayWormaldPort k => z.1) (hold 2)
    omega
  have hL10 : ¬ L.Adj (P 1).1 (P 0).1 := by
    intro h
    exact hL01 ((L.adj_comm _ _).mp h)
  have hL32 : ¬ L.Adj (P 3).1 (P 2).1 := by
    intro h
    exact hL23 ((L.adj_comm _ _).mp h)
  have hnewL31 : ¬ L.Adj (P 3).1 (P 1).1 := by
    intro h
    exact hnewL ((L.adj_comm _ _).mp h)
  have hnew02 :
      mckayWormaldCellMultiplicity k r (P 0).1 (P 2).1 =
        mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 2).1 + 1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
        p.1 P hP hold hcells (P 0).1 (P 2).1 0 rfl rfl)
  have hnew20 :
      mckayWormaldCellMultiplicity k r (P 2).1 (P 0).1 =
        mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 0).1 + 1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p.1]
    exact hnew02
  have hnew13 :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 3).1 =
        mckayWormaldCellMultiplicity k p.1 (P 1).1 (P 3).1 + 1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
        p.1 P hP hold hcells (P 1).1 (P 3).1 1 rfl rfl)
  have hnew31 :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 1).1 =
        mckayWormaldCellMultiplicity k p.1 (P 3).1 (P 1).1 + 1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p.1]
    exact hnew13
  have hold01 :
      mckayWormaldCellMultiplicity k r (P 0).1 (P 1).1 + 1 =
        mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 1).1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_sub_one_of_old_pair_of_cell_injective
        p.1 P hP hold hcells (P 0).1 (P 1).1 0 rfl rfl)
  have hold10 :
      mckayWormaldCellMultiplicity k r (P 1).1 (P 0).1 + 1 =
        mckayWormaldCellMultiplicity k p.1 (P 1).1 (P 0).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p.1]
    exact hold01
  have hold23 :
      mckayWormaldCellMultiplicity k r (P 2).1 (P 3).1 + 1 =
        mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 3).1 := by
    simpa [r] using
      (mckayWormaldCellMultiplicity_sub_one_of_old_pair_of_cell_injective
        p.1 P hP hold hcells (P 2).1 (P 3).1 2 rfl rfl)
  have hold32 :
      mckayWormaldCellMultiplicity k r (P 3).1 (P 2).1 + 1 =
        mckayWormaldCellMultiplicity k p.1 (P 3).1 (P 2).1 := by
    rw [mckayWormaldCellMultiplicity_comm k r,
      mckayWormaldCellMultiplicity_comm k p.1]
    exact hold23
  refine ⟨r, ?_⟩
  constructor
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hL01 huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hL10 huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hL23 huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hL32 huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hsource := p.2.1 (P 0).1 (P 2).1 hL02
        calc
          mckayWormaldCellMultiplicity k r (P 0).1 (P 2).1 =
              mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 2).1 + 1 :=
            hnew02
          _ = mckayWormaldRequiredCellMultiplicity H (P 0).1 (P 2).1 + 1 :=
            congrArg (fun x => x + 1) hsource
          _ = mckayWormaldRequiredCellMultiplicity K (P 0).1 (P 2).1 := by
            rw [hP0, hP2]
            exact hreq_ij.symm
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hsource := p.2.1 (P 2).1 (P 0).1 hL20
        calc
          mckayWormaldCellMultiplicity k r (P 2).1 (P 0).1 =
              mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 0).1 + 1 :=
            hnew20
          _ = mckayWormaldRequiredCellMultiplicity H (P 2).1 (P 0).1 + 1 :=
            congrArg (fun x => x + 1) hsource
          _ = mckayWormaldRequiredCellMultiplicity K (P 2).1 (P 0).1 := by
            calc
              mckayWormaldRequiredCellMultiplicity H (P 2).1 (P 0).1 + 1 =
                  mckayWormaldRequiredCellMultiplicity H (P 0).1 (P 2).1 + 1 := by
                rw [hreq_comm H _ _]
              _ = mckayWormaldRequiredCellMultiplicity H i j + 1 := by
                rw [hP0, hP2]
              _ = mckayWormaldRequiredCellMultiplicity K i j := hreq_ij.symm
              _ = mckayWormaldRequiredCellMultiplicity K (P 0).1 (P 2).1 := by
                rw [hP0, hP2]
              _ = mckayWormaldRequiredCellMultiplicity K (P 2).1 (P 0).1 := by
                rw [hreq_comm K _ _]
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnewL huv)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (hnewL31 huv)
    · calc
        mckayWormaldCellMultiplicity k r u v =
            mckayWormaldCellMultiplicity k p.1 u v :=
          mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
            p.1 P hP hold u v ha
        _ = mckayWormaldRequiredCellMultiplicity H u v :=
          p.2.1 u v huv
        _ = mckayWormaldRequiredCellMultiplicity K u v :=
          (hKrequired ha).symm
  · intro u v huv
    by_cases ha : closeSwitchingCellPairAffected P u v
    · rcases ha with ha | ha | ha | ha | ha | ha | ha | ha
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hsource := p.2.2 (P 0).1 (P 1).1 hL01
        have hpos :
            0 < mckayWormaldCellMultiplicity k p.1 (P 0).1 (P 1).1 := by
          apply Fintype.card_pos_iff.mpr
          exact ⟨⟨P 0, ⟨rfl, by
            simpa [closeSwitchingOldIndex] using
              congrArg (fun z : mckayWormaldPort k => z.1) (hold 0)⟩⟩⟩
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hsource := p.2.2 (P 1).1 (P 0).1 hL10
        have hpos :
            0 < mckayWormaldCellMultiplicity k p.1 (P 1).1 (P 0).1 := by
          apply Fintype.card_pos_iff.mpr
          exact ⟨⟨P 1, ⟨rfl, by
            simpa [closeSwitchingOldIndex] using
              congrArg (fun z : mckayWormaldPort k => z.1) (hold 1)⟩⟩⟩
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hsource := p.2.2 (P 2).1 (P 3).1 hL23
        have hpos :
            0 < mckayWormaldCellMultiplicity k p.1 (P 2).1 (P 3).1 := by
          apply Fintype.card_pos_iff.mpr
          exact ⟨⟨P 2, ⟨rfl, by
            simpa [closeSwitchingOldIndex] using
              congrArg (fun z : mckayWormaldPort k => z.1) (hold 2)⟩⟩⟩
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        have hsource := p.2.2 (P 3).1 (P 2).1 hL32
        have hpos :
            0 < mckayWormaldCellMultiplicity k p.1 (P 3).1 (P 2).1 := by
          apply Fintype.card_pos_iff.mpr
          exact ⟨⟨P 3, ⟨rfl, by
            simpa [closeSwitchingOldIndex] using
              congrArg (fun z : mckayWormaldPort k => z.1) (hold 3)⟩⟩⟩
        omega
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (huv hL02)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        exact False.elim (huv hL20)
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        rw [hnew13, hnewzero]
      · rcases ha with ⟨hu, hv⟩
        subst u
        subst v
        rw [hnew31]
        rw [mckayWormaldCellMultiplicity_comm k p.1]
        rw [hnewzero]
    · rw [mckayWormaldCellMultiplicity_eq_of_cell_pair_not_affected
      p.1 P hP hold u v ha]
      exact p.2.2 u v huv

/-- The source data of the close-switching that adds an edge `ij`: a pairing in `𝒞(L, H; k)`, a
residual port of cell `i` and a residual port of cell `j`. -/
def mckayWormaldCloseSwitchingSourceChoice {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) :=
  Σ p : mckayWormaldGraphClass L H k,
    mckayWormaldResidualCellPortFiber p i ×
      mckayWormaldResidualCellPortFiber p j

noncomputable instance mckayWormaldCloseSwitchingSourceChoiceFintype {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) :
    Fintype (mckayWormaldCloseSwitchingSourceChoice L H k i j) := by
  unfold mckayWormaldCloseSwitchingSourceChoice
  infer_instance

theorem mckayWormaldCloseSwitchingSourceChoice_card {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) =
      Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) := by
  unfold mckayWormaldCloseSwitchingSourceChoice
  rw [Fintype.card_sigma]
  calc
    (∑ p : mckayWormaldGraphClass L H k,
        Fintype.card (mckayWormaldResidualCellPortFiber p i ×
          mckayWormaldResidualCellPortFiber p j)) =
        ∑ p : mckayWormaldGraphClass L H k,
          (k i - mckayWormaldMultigraphDegree H i) *
            (k j - mckayWormaldMultigraphDegree H j) := by
      apply Finset.sum_congr rfl
      intro p hp
      rw [Fintype.card_prod,
        mckayWormaldResidualCellPortFiber_card p hHsupport i,
        mckayWormaldResidualCellPortFiber_card p hHsupport j]
    _ = Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) := by
      simp [mul_assoc]

/-- Ordered pairs of distinct residual ports of cell `i`. -/
def mckayWormaldLoopCloseSwitchingSourcePair {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :=
  {xy : mckayWormaldResidualCellPortFiber p i ×
      mckayWormaldResidualCellPortFiber p i // xy.1 ≠ xy.2}

noncomputable instance mckayWormaldLoopCloseSwitchingSourcePairFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingSourcePair p i) := by
  classical
  unfold mckayWormaldLoopCloseSwitchingSourcePair
  exact Subtype.fintype _

/-- The source data of the close-switching that adds a loop at `i`: a pairing in `𝒞(L, H; k)`
and an ordered pair of distinct residual ports of cell `i`. -/
def mckayWormaldLoopCloseSwitchingSourceChoice {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :=
  Σ p : mckayWormaldGraphClass L H k,
    mckayWormaldLoopCloseSwitchingSourcePair p i

noncomputable instance mckayWormaldLoopCloseSwitchingSourceChoiceFintype {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingSourceChoice L H k i) := by
  classical
  unfold mckayWormaldLoopCloseSwitchingSourceChoice
  infer_instance

theorem mckayWormaldLoopCloseSwitchingSourceChoice_card {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card (mckayWormaldLoopCloseSwitchingSourceChoice L H k i) =
      Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) := by
  classical
  unfold mckayWormaldLoopCloseSwitchingSourceChoice
  rw [Fintype.card_sigma]
  let hpair {p : mckayWormaldGraphClass L H k} :
      Fintype.card (mckayWormaldLoopCloseSwitchingSourcePair p i) =
        (k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) := by
    let R := mckayWormaldResidualCellPortFiber p i
    let : Fintype {xy : R × R // xy.1 ≠ xy.2} :=
      mckayWormaldLoopCloseSwitchingSourcePairFintype p i
    let e : {xy : R × R // xy.1 = xy.2} ≃ R := {
      toFun := fun xy => xy.1.1
      invFun := fun a => ⟨(a, a), rfl⟩
      left_inv := by
        intro xy
        apply Subtype.ext
        rcases xy with ⟨⟨a, b⟩, hab⟩
        change a = b at hab
        apply Prod.ext
        · rfl
        · exact hab
      right_inv := by
        intro a
        rfl}
    change Fintype.card {xy : R × R // xy.1 ≠ xy.2} = _
    rw [Fintype.card_subtype_compl (p := fun xy : R × R => xy.1 = xy.2)]
    rw [Fintype.card_prod, Fintype.card_congr e,
      mckayWormaldResidualCellPortFiber_card p hHsupport i]
    simp [Nat.mul_sub_left_distrib]
  calc
    (∑ p : mckayWormaldGraphClass L H k,
        Fintype.card (mckayWormaldLoopCloseSwitchingSourcePair p i)) =
        ∑ p : mckayWormaldGraphClass L H k,
          (k i - mckayWormaldMultigraphDegree H i) *
            (k i - mckayWormaldMultigraphDegree H i - 1) := by
      apply Finset.sum_congr rfl
      intro p hp
      exact hpair
    _ = Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) := by
      simp [mul_assoc]

/-- The multigraph with the single edge `ij` (a single loop if `i = j`). -/
def closeSwitchingSingleEdge {n : ℕ} (i j : Fin n) :
    MckayWormaldMultigraph (Fin n) where
  multiplicity u v := if (u = i ∧ v = j) ∨ (u = j ∧ v = i) then 1 else 0
  multiplicity_comm := by
    intro u v
    by_cases huv : (u = i ∧ v = j) ∨ (u = j ∧ v = i)
    · have hvu : (v = i ∧ u = j) ∨ (v = j ∧ u = i) := by
        rcases huv with huv | huv
        · exact Or.inr ⟨huv.2, huv.1⟩
        · exact Or.inl ⟨huv.2, huv.1⟩
      simp [huv, hvu]
    · have hvu : ¬ ((v = i ∧ u = j) ∨ (v = j ∧ u = i)) := by
        intro hvu
        apply huv
        rcases hvu with hvu | hvu
        · exact Or.inr ⟨hvu.2, hvu.1⟩
        · exact Or.inl ⟨hvu.2, hvu.1⟩
      simp [huv, hvu]

/-- The four switching endpoints of a source choice `(p, x, y)`: `x`, its mate `p x`, `y`, and
its mate `p y`. -/
def closeSwitchingPointMap {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) :
    Fin 4 → mckayWormaldPort k :=
  ![z.2.1.1.1, z.1.1.1 (z.2.1.1.1),
    z.2.2.1.1, z.1.1.1 (z.2.2.1.1)]

lemma closeSwitchingPointMap_oldPairLaw {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) :
    ∀ t, z.1.1.1 (closeSwitchingPointMap z t) =
      closeSwitchingPointMap z (closeSwitchingOldIndex t) := by
  intro t
  fin_cases t
  · rfl
  · exact z.1.1.2.1 _
  · rfl
  · exact z.1.1.2.1 _

/-- The incidences of the close-switching that adds the edge `ij`: source choices whose four
endpoints are distinct and whose switched pairing lies in `𝒞(L, H + ij; k)`. Their number plays
the role of `M`, the number of closely related pairs, in McKay (1985) Section 3. -/
def mckayWormaldCloseSwitchingIncidence {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) :=
  {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
    ∃ hP : Function.Injective (closeSwitchingPointMap z),
      ∃ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
        q.1 = closeSwitchingOnMap z.1.1 (closeSwitchingPointMap z) hP
          (closeSwitchingPointMap_oldPairLaw z)}

noncomputable instance mckayWormaldCloseSwitchingIncidenceFintype {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) :
    Fintype (mckayWormaldCloseSwitchingIncidence L H k i j) := by
  unfold mckayWormaldCloseSwitchingIncidence
  infer_instance

/-- The outside pair `(P 1, P 3)` created by a valid close-switching has zero multiplicity in the
target multigraph. It is used to view that pair as an unprescribed edge of the target
pairing. -/
theorem mckayWormaldCloseSwitchingIncidence_target_outside_multiplicity_eq_zero {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
        (closeSwitchingPointMap z.1 1).1
        (closeSwitchingPointMap z.1 3).1 = 0 := by
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)
  rcases z with ⟨z, hz⟩
  rcases hz with ⟨hPinc, q, hqinc⟩
  let P := closeSwitchingPointMap z
  let u := (P 1).1
  let v := (P 3).1
  have hP : Function.Injective P := by
    simpa [P] using hPinc
  have hold : ∀ t, z.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingPointMap_oldPairLaw z
  have hq : q.1 = closeSwitchingOnMap z.1.1 P hP hold := by
    simpa [P] using hqinc
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.2.2.1.2
  have hnot01 : ¬ L.Adj i (P 1).1 := by
    simpa [P, closeSwitchingPointMap] using
      (mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1)
  have hnot23 : ¬ L.Adj j (P 3).1 := by
    simpa [P, closeSwitchingPointMap] using
      (mckayWormaldResidualCellPortFiber_not_adj z.1 j z.2.2)
  have hKsupport' : mckayWormaldMultigraphSupportedBy K L := by
    simpa [K] using hKsupport
  have hKij : K.multiplicity i j ≠ 0 := by
    simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hLij : L.Adj i j := hKsupport' hKij
  have hsingleCond :
      ¬ ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by
    intro h
    rcases h with ⟨hui, hvj⟩ | ⟨huj, hvi⟩
    · apply hnot01
      simpa [u, hui] using L.loop i
    · apply hnot23
      simpa [v, hvi] using (L.adj_comm i j).mp hLij
  have hsingle : (closeSwitchingSingleEdge i j).multiplicity u v = 0 := by
    simp [closeSwitchingSingleEdge, hsingleCond]
  have hK_eq_H : K.multiplicity u v = H.multiplicity u v := by
    simp [K, mckayWormaldMultigraphAdd, hsingle]
  have hKdiag : K.multiplicity u u = H.multiplicity u u := by
    change H.multiplicity u u +
        (if (u = i ∧ u = j) ∨ (u = j ∧ u = i) then 1 else 0) =
      H.multiplicity u u
    have hdiagCond : ¬ ((u = i ∧ u = j) ∨ (u = j ∧ u = i)) := by
      intro h
      rcases h with ⟨hui, huj⟩ | ⟨huj, hui⟩
      · exact (ne_of_lt hij) (hui.symm.trans huj)
      · exact (ne_of_lt hij) (hui.symm.trans huj)
    simp [hdiagCond]
  have hzero : K.multiplicity u v = 0 := by
    by_contra hKuv
    have hLuv : L.Adj u v := hKsupport' hKuv
    have hsource := z.1.2.1 u v hLuv
    have htarget := q.2.1 u v hLuv
    by_cases huv : u ≠ v
    · have hcells : Function.Injective (fun t : Fin 4 => (P t).1) := by
        have h01 : (P 0).1 ≠ (P 1).1 := by
          intro h
          apply hnot01
          rw [← hP0, h]
          exact L.loop _
        have h12 : (P 1).1 ≠ (P 2).1 := by
          intro h
          apply hnot01
          rw [h, hP2]
          exact hLij
        have h23 : (P 2).1 ≠ (P 3).1 := by
          intro h
          apply hnot23
          rw [← hP2, h]
          exact L.loop _
        have h03 : (P 0).1 ≠ (P 3).1 := by
          intro h
          apply hnot23
          have hP3 : (P 3).1 = i := h.symm.trans hP0
          simpa [hP3] using (L.adj_comm i j).mp hLij
        have h02 : (P 0).1 ≠ (P 2).1 := by
          intro h
          apply ne_of_lt hij
          exact hP0.symm.trans (h.trans hP2)
        have h13 : (P 1).1 ≠ (P 3).1 := by
          simpa [u, v] using huv
        intro a b hab
        fin_cases a <;> fin_cases b
        · rfl
        · exact False.elim (h01 hab)
        · exact False.elim (h02 hab)
        · exact False.elim (h03 hab)
        · exact False.elim (h01 hab.symm)
        · rfl
        · exact False.elim (h12 hab)
        · exact False.elim (h13 hab)
        · exact False.elim (h02 hab.symm)
        · exact False.elim (h12 hab.symm)
        · rfl
        · exact False.elim (h23 hab)
        · exact False.elim (h03 hab.symm)
        · exact False.elim (h13 hab.symm)
        · exact False.elim (h23 hab.symm)
        · rfl
      have hadd :
          mckayWormaldCellMultiplicity k q.1 u v =
            mckayWormaldCellMultiplicity k z.1.1 u v + 1 := by
        rw [hq]
        simpa [u, v] using
          (mckayWormaldCellMultiplicity_add_one_of_new_pair_of_cell_injective
            z.1.1 P hP hold hcells u v 1 rfl rfl)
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
        have hju : j = u := hP2.symm.trans h
        have hP3j : (P 3).1 = j := by
          calc
            (P 3).1 = v := rfl
            _ = u := huv'.symm
            _ = j := hju.symm
        simpa [hP3j] using L.loop j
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
            _ = q.1.1 x := closeSwitchingMateOnMap_eq_of_not_mem_range q.1 Q hxQ
            _ = (closeSwitchingOnMap z.1.1 P hP hold).1 x := by rw [hq]
            _ = closeSwitchingMateOnMap z.1.1 P x :=
              closeSwitchingOnMap_apply z.1.1 P hP hold x
            _ = z.1.1.1 x := closeSwitchingMateOnMap_eq_of_not_mem_range z.1.1 P hx
      rw [hswitch] at hloop
      omega
  simpa [K, P, u, v] using hzero

/-- The source choices for adding `ij` whose four endpoints lie in distinct cells and whose new
pair `(P 1, P 3)` is outside `L` and absent from the source pairing. -/
def mckayWormaldCloseSwitchingSourceSafeChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} :=
  {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
    Function.Injective (fun t : Fin 4 =>
        (closeSwitchingPointMap z t).1) ∧
      ¬ L.Adj (closeSwitchingPointMap z 1).1
        (closeSwitchingPointMap z 3).1 ∧
      mckayWormaldCellMultiplicity k z.1.1
        (closeSwitchingPointMap z 1).1
        (closeSwitchingPointMap z 3).1 = 0}

noncomputable instance mckayWormaldCloseSwitchingSourceSafeChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} :
    Fintype (mckayWormaldCloseSwitchingSourceSafeChoice (L := L) (H := H)
      (k := k) (i := i) (j := j)) := by
  unfold mckayWormaldCloseSwitchingSourceSafeChoice
  infer_instance

/-- For a source choice with `i < j` and `H + ij` supported by `L`, the only possible cell
collision among the four switching endpoints is between the two mates `P 1` and `P 3`. -/
theorem mckayWormaldCloseSwitchingSourceChoice_cellInjective_iff {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) :
    Function.Injective (fun t : Fin 4 =>
      (closeSwitchingPointMap z t).1) ↔
      (closeSwitchingPointMap z 1).1 ≠ (closeSwitchingPointMap z 3).1 := by
  let P := closeSwitchingPointMap z
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.2.2.1.2
  have hKij :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity i j ≠ 0 := by
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hLij : L.Adj i j := hKsupport hKij
  have hLji : L.Adj j i := (L.adj_comm i j).mp hLij
  have hnotx : ¬ L.Adj i (P 1).1 := by
    simpa [P, closeSwitchingPointMap] using
      (mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1)
  have hnoty : ¬ L.Adj j (P 3).1 := by
    simpa [P, closeSwitchingPointMap] using
      (mckayWormaldResidualCellPortFiber_not_adj z.1 j z.2.2)
  have h01 : (P 0).1 ≠ (P 1).1 := by
    intro h
    apply hnotx
    rw [← hP0, h]
    exact L.loop _
  have h12 : (P 1).1 ≠ (P 2).1 := by
    intro h
    apply hnotx
    rw [h, hP2]
    exact hLij
  have h23 : (P 2).1 ≠ (P 3).1 := by
    intro h
    apply hnoty
    rw [← hP2, h]
    exact L.loop _
  have h03 : (P 0).1 ≠ (P 3).1 := by
    intro h
    apply hnoty
    have hP3 : (P 3).1 = i := h.symm.trans hP0
    simpa [hP3] using hLji
  have h02 : (P 0).1 ≠ (P 2).1 := by
    intro h
    apply (ne_of_lt hij)
    exact hP0.symm.trans (h.trans hP2)
  constructor
  · intro hI h
    have hidx : (1 : Fin 4) = 3 := hI h
    exact (by decide : (1 : Fin 4) ≠ 3) hidx
  · intro h13 a b hab
    fin_cases a <;> fin_cases b
    · rfl
    · exact False.elim (h01 hab)
    · exact False.elim (h02 hab)
    · exact False.elim (h03 hab)
    · exact False.elim (h01 hab.symm)
    · rfl
    · exact False.elim (h12 hab)
    · exact False.elim (h13 hab)
    · exact False.elim (h02 hab.symm)
    · exact False.elim (h12 hab.symm)
    · rfl
    · exact False.elim (h23 hab)
    · exact False.elim (h03 hab.symm)
    · exact False.elim (h13 hab.symm)
    · exact False.elim (h23 hab.symm)
    · rfl

/-- A safe source choice gives an incidence: the switched pairing lies in
`𝒞(L, H + ij; k)`. -/
def mckayWormaldCloseSwitchingSourceSafeChoice_incidence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingSourceSafeChoice (L := L) (H := H)
      (k := k) (i := i) (j := j)) :
    mckayWormaldCloseSwitchingIncidence L H k i j := by
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)
  let P := closeSwitchingPointMap z.1
  have hcells : Function.Injective (fun t : Fin 4 => (P t).1) := by
    simpa [P] using z.2.1
  have hP : Function.Injective P := by
    intro a b hab
    apply hcells
    exact congrArg (fun x : mckayWormaldPort k => x.1) hab
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.1.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.1.2.2.1.2
  have hres0 : H.multiplicity (P 0).1 (P 1).1 = 0 := by
    rw [hP0]
    simpa [P, closeSwitchingPointMap] using z.1.2.1.2
  have hres1 : H.multiplicity (P 2).1 (P 3).1 = 0 := by
    rw [hP2]
    simpa [P, closeSwitchingPointMap] using z.1.2.2.2
  have hnewL : ¬ L.Adj (P 1).1 (P 3).1 := by
    simpa [P] using z.2.2.1
  have hnewzero :
      mckayWormaldCellMultiplicity k z.1.1.1 (P 1).1 (P 3).1 = 0 := by
    simpa [P] using z.2.2.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingPointMap_oldPairLaw z.1
  have hKij : K.multiplicity i j ≠ 0 := by
    simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hreq_ij :
      mckayWormaldRequiredCellMultiplicity K i j =
        mckayWormaldRequiredCellMultiplicity H i j + 1 := by
    simp [K, mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, ne_of_lt hij]
  have hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v := by
    intro u v hnot
    have hsingle : ¬ ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by
      intro h
      apply hnot
      rcases h with h | h
      · rcases h with ⟨hu, hv⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hu.trans hP0.symm, hv.trans hP2.symm⟩))))
      · rcases h with ⟨hu, hv⟩
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl
          ⟨hu.trans hP2.symm, hv.trans hP0.symm⟩)))))
    simp [K, mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, hsingle]
  let pK :=
    mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_source_safe_cells
      L H K i j z.1.1 P hP hold hcells hP0 hP2 hres0 hres1 hnewL hnewzero
      hKij hreq_ij hKrequired hKsupport
  refine ⟨z.1, ?_⟩
  refine ⟨hP, pK, ?_⟩
  rfl

/-- There are at least as many incidences as safe source choices. -/
theorem mckayWormaldCloseSwitchingIncidence_card_ge_sourceSafeChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
        (mckayWormaldCloseSwitchingSourceSafeChoice (L := L) (H := H)
          (k := k) (i := i) (j := j)) ≤
      Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) := by
  let f : mckayWormaldCloseSwitchingSourceSafeChoice (L := L) (H := H)
      (k := k) (i := i) (j := j) →
      mckayWormaldCloseSwitchingIncidence L H k i j :=
    fun z => mckayWormaldCloseSwitchingSourceSafeChoice_incidence hij hKsupport z
  have hf : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    change z.1 = w.1
    simpa [f, mckayWormaldCloseSwitchingSourceSafeChoice_incidence] using congrArg
      (fun q : mckayWormaldCloseSwitchingIncidence L H k i j => q.1) h
  exact Fintype.card_le_of_injective f hf

/-- McKay (1985) Lemma 3.1, non-loop case: `M ≤ (k_i - h_i) (k_j - h_j) N₁`, where `M` is the
number of incidences and `N₁ = |𝒞(L, H; k)|`. -/
theorem mckayWormaldCloseSwitchingIncidence_card_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) ≤
      Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) := by
  calc
    Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) ≤
        Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) :=
      Fintype.card_subtype_le _
    _ = Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) :=
      mckayWormaldCloseSwitchingSourceChoice_card L H k i j hHsupport

/-- The edges of the multigraph of `p`, one element per edge: loop edges at each cell, and for
each pair `u < v` the ports of `u` paired into `v`. -/
def mckayWormaldPairingEdgeOccurrence {n : ℕ} {k : Fin n → ℕ}
    (p : FinitePairingOn (mckayWormaldPort k)) :=
  (Σ v : Fin n, mckayWormaldLoopPairOccurrence k p v) ⊕
    (Σ uv : mckayWormaldNonloopCellPair n,
      mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)

noncomputable instance mckayWormaldPairingEdgeOccurrenceFintype {n : ℕ}
    {k : Fin n → ℕ} (p : FinitePairingOn (mckayWormaldPort k)) :
    Fintype (mckayWormaldPairingEdgeOccurrence p) := by
  unfold mckayWormaldPairingEdgeOccurrence
  infer_instance

/-- The cell pair of an edge occurrence (`(v, v)` for a loop). -/
def mckayWormaldPairingEdgeOccurrenceCellPair {n : ℕ} {k : Fin n → ℕ}
    {p : FinitePairingOn (mckayWormaldPort k)} :
    mckayWormaldPairingEdgeOccurrence p → Fin n × Fin n
  | Sum.inl ⟨v, _⟩ => (v, v)
  | Sum.inr ⟨uv, _⟩ => uv.1

/-- A representative endpoint of an edge occurrence. -/
def mckayWormaldPairingEdgeOccurrenceSourcePoint {n : ℕ} {k : Fin n → ℕ}
    {p : FinitePairingOn (mckayWormaldPort k)} :
    mckayWormaldPairingEdgeOccurrence p → mckayWormaldPort k
  | Sum.inl ⟨_, x⟩ => x.1.1
  | Sum.inr ⟨_, x⟩ => x.1

theorem mckayWormaldPairingEdgeOccurrenceCellPair_eq_point_pair
    {n : ℕ} {k : Fin n → ℕ}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (a : mckayWormaldPairingEdgeOccurrence p) :
    mckayWormaldPairingEdgeOccurrenceCellPair a =
      ((mckayWormaldPairingEdgeOccurrenceSourcePoint a).1,
        (p.1 (mckayWormaldPairingEdgeOccurrenceSourcePoint a)).1) := by
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    apply Prod.ext
    · exact x.1.2.1.symm
    · exact x.1.2.2.symm
  · rcases a with ⟨uv, x⟩
    apply Prod.ext
    · exact x.2.1.symm
    · exact x.2.2.symm

theorem mckayWormaldPairingEdgeOccurrence_cellMultiplicity_pos
    {n : ℕ} {k : Fin n → ℕ}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (a : mckayWormaldPairingEdgeOccurrence p) :
    0 < mckayWormaldCellMultiplicity k p
        (mckayWormaldPairingEdgeOccurrenceCellPair a).1
        (mckayWormaldPairingEdgeOccurrenceCellPair a).2 := by
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    change 0 < Fintype.card (mckayWormaldCellPairFiber k p v v)
    exact Fintype.card_pos_iff.mpr ⟨x.1⟩
  · rcases a with ⟨uv, x⟩
    change 0 < Fintype.card (mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)
    exact Fintype.card_pos_iff.mpr ⟨x⟩

theorem mckayWormaldPairingEdgeOccurrenceSourcePoint_injective
    {n : ℕ} {k : Fin n → ℕ}
    (p : FinitePairingOn (mckayWormaldPort k)) :
    Function.Injective
      (mckayWormaldPairingEdgeOccurrenceSourcePoint (p := p)) := by
  have hcross :
      ∀ (v : Fin n) (x : mckayWormaldLoopPairOccurrence k p v)
        (uv : mckayWormaldNonloopCellPair n)
        (y : mckayWormaldCellPairFiber k p uv.1.1 uv.1.2),
        mckayWormaldPairingEdgeOccurrenceSourcePoint
            (Sum.inl ⟨v, x⟩) ≠
          mckayWormaldPairingEdgeOccurrenceSourcePoint
            (Sum.inr ⟨uv, y⟩) := by
    intro v x uv y h
    have hsource : x.1.1 = y.1 := h
    have hcell : v = uv.1.1 := by
      calc
        v = x.1.1.1 := x.1.2.1.symm
        _ = y.1.1 := congrArg (fun z : mckayWormaldPort k => z.1) hsource
        _ = uv.1.1 := y.2.1
    have hmate :
        (p.1 x.1.1).1 = (p.1 y.1).1 := by
      exact congrArg (fun z : mckayWormaldPort k => (p.1 z).1) hsource
    have hloopMate : (p.1 x.1.1).1 = v := x.1.2.2
    have hnonloopMate : (p.1 y.1).1 = uv.1.2 := y.2.2
    have huv : uv.1.1 = uv.1.2 := by
      calc
        uv.1.1 = v := hcell.symm
        _ = (p.1 x.1.1).1 := hloopMate.symm
        _ = (p.1 y.1).1 := hmate
        _ = uv.1.2 := hnonloopMate
    exact (ne_of_lt uv.2) huv

  intro a b hab
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    rcases b with b | b
    · rcases b with ⟨w, y⟩
      have hvw : v = w := by
        calc
          v = x.1.1.1 := x.1.2.1.symm
          _ = y.1.1.1 := congrArg (fun z : mckayWormaldPort k => z.1) hab
          _ = w := y.1.2.1
      subst w
      have hxy : x = y := by
        apply Subtype.ext
        apply Subtype.ext
        exact hab
      subst y
      rfl
    · rcases b with ⟨uv, y⟩
      exact False.elim (hcross v x uv y hab)
  · rcases a with ⟨uv, x⟩
    rcases b with b | b
    · rcases b with ⟨v, y⟩
      exfalso
      apply hcross v y uv x
      exact hab.symm
    · rcases b with ⟨uw, y⟩
      have hsource : x.1 = y.1 := hab
      have hcell : uv.1.1 = uw.1.1 := by
        calc
          uv.1.1 = x.1.1 := x.2.1.symm
          _ = y.1.1 := congrArg (fun z : mckayWormaldPort k => z.1) hsource
          _ = uw.1.1 := y.2.1
      have hmate :
          (p.1 x.1).1 = (p.1 y.1).1 := by
        exact congrArg (fun z : mckayWormaldPort k => (p.1 z).1) hsource
      have htarget : uv.1.2 = uw.1.2 := by
        calc
          uv.1.2 = (p.1 x.1).1 := x.2.2.symm
          _ = (p.1 y.1).1 := hmate
          _ = uw.1.2 := y.2.2
      have huv : uv = uw := by
        apply Subtype.ext
        exact Prod.ext hcell htarget
      subst uw
      have hxy : x = y := by
        apply Subtype.ext
        exact hsource
      subst y
      rfl

theorem mckayWormaldPairingEdgeOccurrenceSourcePoint_ne_mate
    {n : ℕ} {k : Fin n → ℕ}
    {p : FinitePairingOn (mckayWormaldPort k)}
    (a b : mckayWormaldPairingEdgeOccurrence p) :
    mckayWormaldPairingEdgeOccurrenceSourcePoint a ≠
      p.1 (mckayWormaldPairingEdgeOccurrenceSourcePoint b) := by
  intro h
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    rcases b with b | b
    · rcases b with ⟨w, y⟩
      have hvw : v = w := by
        calc
          v = x.1.1.1 := x.1.2.1.symm
          _ = (p.1 y.1.1).1 := congrArg (fun z : mckayWormaldPort k => z.1) h
          _ = w := y.1.2.2
      subst w
      have hne :=
        mckayWormaldLowerOrbit_val_ne_f
          (fun z : mckayWormaldCellPairFiber k p v v =>
            mckayWormaldCellPairFiberEquiv k p v v z)
          (fun z => (mckayWormaldCellPairFiberEquiv k p v v).left_inv z)
          x y
      apply hne
      apply Subtype.ext
      exact h
    · rcases b with ⟨uv, y⟩
      have hsource :
          v = uv.1.2 := by
        calc
          v = x.1.1.1 := x.1.2.1.symm
          _ = (p.1 y.1).1 := congrArg (fun z : mckayWormaldPort k => z.1) h
          _ = uv.1.2 := y.2.2
      have hmate : p.1 (x.1.1) = y.1 := by
        calc
          p.1 (x.1.1) = p.1 (p.1 y.1) := congrArg p.1 h
          _ = y.1 := p.property.1 _
      have htarget : uv.1.1 = v := by
        calc
          uv.1.1 = y.1.1 := y.2.1.symm
          _ = (p.1 (x.1.1)).1 :=
            congrArg (fun z : mckayWormaldPort k => z.1) hmate.symm
          _ = v := x.1.2.2
      exact (ne_of_lt uv.2) (htarget.trans hsource)
  · rcases a with ⟨uv, x⟩
    rcases b with b | b
    · rcases b with ⟨w, y⟩
      have hsource : uv.1.1 = w := by
        calc
          uv.1.1 = x.1.1 := x.2.1.symm
          _ = (p.1 y.1.1).1 := congrArg (fun z : mckayWormaldPort k => z.1) h
          _ = w := y.1.2.2
      have hmate : p.1 x.1 = y.1.1 := by
        calc
          p.1 x.1 = p.1 (p.1 y.1.1) := congrArg p.1 h
          _ = y.1.1 := p.property.1 _
      have htarget : uv.1.2 = w := by
        calc
          uv.1.2 = (p.1 x.1).1 := x.2.2.symm
          _ = y.1.1.1 := congrArg (fun z : mckayWormaldPort k => z.1) hmate
          _ = w := y.1.2.1
      exact (ne_of_lt uv.2) (hsource.trans htarget.symm)
    · rcases b with ⟨uw, y⟩
      have hsource : uv.1.1 = uw.1.2 := by
        calc
          uv.1.1 = x.1.1 := x.2.1.symm
          _ = (p.1 y.1).1 := congrArg (fun z : mckayWormaldPort k => z.1) h
          _ = uw.1.2 := y.2.2
      have hmate : p.1 x.1 = y.1 := by
        calc
          p.1 x.1 = p.1 (p.1 y.1) := congrArg p.1 h
          _ = y.1 := p.property.1 _
      have htarget : uv.1.2 = uw.1.1 := by
        calc
          uv.1.2 = (p.1 x.1).1 := x.2.2.symm
          _ = y.1.1 := congrArg (fun z : mckayWormaldPort k => z.1) hmate
          _ = uw.1.1 := y.2.1
      have hlt : uv.1.1 < uv.1.2 := uv.2
      have hlt' : uw.1.1 < uw.1.2 := uw.2
      have hbad : uw.1.2 < uw.1.1 := by
        calc
          uw.1.2 = uv.1.1 := hsource.symm
          _ < uv.1.2 := hlt
          _ = uw.1.1 := htarget
      exact lt_asymm hlt' hbad

/-- The number of edges of the multigraph of `p`, counted with multiplicity. -/
def mckayWormaldPairingEdgeCount {n : ℕ} {k : Fin n → ℕ}
    (p : FinitePairingOn (mckayWormaldPort k)) : ℕ :=
  Fintype.card (mckayWormaldPairingEdgeOccurrence p)

/-- The edges of `p` whose cell pair has zero `H`-multiplicity. -/
def mckayWormaldUnprescribedPairingEdgeOccurrence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) :=
  {a : mckayWormaldPairingEdgeOccurrence p.1 //
    ¬ H.multiplicity
        (mckayWormaldPairingEdgeOccurrenceCellPair a).1
        (mckayWormaldPairingEdgeOccurrenceCellPair a).2 ≠ 0}

noncomputable instance mckayWormaldUnprescribedPairingEdgeOccurrenceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L H k) :
    Fintype (mckayWormaldUnprescribedPairingEdgeOccurrence p) := by
  unfold mckayWormaldUnprescribedPairingEdgeOccurrence
  infer_instance

/-- Unordered non-loop pairs, reindexed by the larger endpoint `v` and the interval `Iio v`. -/
def lowerNonloopCellPairSigmaEquiv (n : ℕ) :
    (Σ v : Fin n, {u : Fin n // u ∈ Finset.Iio v}) ≃
      mckayWormaldNonloopCellPair n where
  toFun z := ⟨(z.2.1, z.1), (Finset.mem_Iio).1 z.2.2⟩
  invFun uv := ⟨uv.1.2, ⟨uv.1.1, (Finset.mem_Iio).2 uv.2⟩⟩
  left_inv z := by rfl
  right_inv uv := by rfl

theorem nonloopCellPair_sum_eq_nested {n : ℕ} (f : Fin n → Fin n → ℕ) :
    (∑ uv : mckayWormaldNonloopCellPair n, f uv.1.1 uv.1.2) =
      ∑ u : Fin n, ∑ v ∈ Finset.Ioi u, f u v := by
  rw [Fintype.sum_equiv (mckayWormaldNonloopCellPairSigmaEquiv n)
    (fun uv : mckayWormaldNonloopCellPair n => f uv.1.1 uv.1.2)
    (fun z : Σ u : Fin n, {v : Fin n // v ∈ Finset.Ioi u} => f z.1 z.2.1)
    (by intro uv; rfl)]
  rw [Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro u hu
  change (∑ v : {v : Fin n // v ∈ Finset.Ioi u}, f u v.1) =
    ∑ v ∈ Finset.Ioi u, f u v
  symm
  exact Finset.sum_subtype (Finset.Ioi u) (fun v => by simp) (fun v => f u v)

/-- A non-loop single edge contributes one to the multigraph edge count. -/
theorem mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt
    {n : ℕ} {i j : Fin n} (hij : i < j) :
    mckayWormaldMultigraphEdgeCount (closeSwitchingSingleEdge i j) = 1 := by
  have hdiagSum :
      (∑ v : Fin n, (closeSwitchingSingleEdge i j).multiplicity v v) = 0 := by
    apply Fintype.sum_eq_zero
    intro v
    have hnot : ¬ ((v = i ∧ v = j) ∨ (v = j ∧ v = i)) := by
      intro h
      rcases h with h | h
      · exact hij.ne (h.1.symm.trans h.2)
      · exact hij.ne' (h.1.symm.trans h.2)
    simp [closeSwitchingSingleEdge, hnot]
  have hupperSum :
      (∑ u : Fin n, ∑ v ∈ Finset.Ioi u,
        (closeSwitchingSingleEdge i j).multiplicity u v) = 1 := by
    let uv₀ : mckayWormaldNonloopCellPair n := ⟨(i, j), hij⟩
    have hsingle' (uv : mckayWormaldNonloopCellPair n) :
        (closeSwitchingSingleEdge i j).multiplicity uv.1.1 uv.1.2 =
          if uv = uv₀ then 1 else 0 := by
      by_cases huv : uv = uv₀
      · subst uv
        simp [uv₀, closeSwitchingSingleEdge]
        rfl
      · have hnot :
            ¬ ((uv.1.1 = i ∧ uv.1.2 = j) ∨
              (uv.1.1 = j ∧ uv.1.2 = i)) := by
          intro h
          rcases h with h | h
          · apply huv
            apply Subtype.ext
            exact Prod.ext h.1 h.2
          · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
            exact hji (by simpa [h.1, h.2] using uv.2)
        simp [closeSwitchingSingleEdge, hnot, huv, uv₀]
    rw [← nonloopCellPair_sum_eq_nested
      (n := n) (fun u v => (closeSwitchingSingleEdge i j).multiplicity u v)]
    simp_rw [hsingle']
    rw [Fintype.sum_ite_eq' uv₀ (fun _ => 1)]
  unfold mckayWormaldMultigraphEdgeCount
  rw [hdiagSum, hupperSum]

theorem nonloopCellPair_lower_sum_eq {n : ℕ} (f : Fin n → Fin n → ℕ)
    (hsym : ∀ u v, f u v = f v u) :
    (∑ v : Fin n, ∑ u ∈ Finset.Iio v, f v u) =
      ∑ uv : mckayWormaldNonloopCellPair n, f uv.1.1 uv.1.2 := by
  calc
    (∑ v : Fin n, ∑ u ∈ Finset.Iio v, f v u) =
        ∑ z : Σ v : Fin n, {u : Fin n // u ∈ Finset.Iio v}, f z.1 z.2.1 := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro v hv
      change (∑ u ∈ Finset.Iio v, f v u) =
        ∑ u : {u : Fin n // u ∈ Finset.Iio v}, f v u.1
      exact Finset.sum_subtype (Finset.Iio v) (fun u => Iff.rfl)
        (fun u => f v u)
    _ = ∑ uv : mckayWormaldNonloopCellPair n, f uv.1.2 uv.1.1 := by
      rw [Fintype.sum_equiv (lowerNonloopCellPairSigmaEquiv n)
        (fun z : Σ v : Fin n, {u : Fin n // u ∈ Finset.Iio v} => f z.1 z.2.1)
        (fun uv : mckayWormaldNonloopCellPair n => f uv.1.2 uv.1.1)
        (by intro z; rfl)]
    _ = ∑ uv : mckayWormaldNonloopCellPair n, f uv.1.1 uv.1.2 := by
      apply Finset.sum_congr rfl
      intro uv huv
      exact hsym uv.1.2 uv.1.1

theorem nonloopCellPair_offdiag_sum_eq_two_mul {n : ℕ} (f : Fin n → Fin n → ℕ)
    (hsym : ∀ u v, f u v = f v u) :
    (∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u) =
      2 * ∑ uv : mckayWormaldNonloopCellPair n, f uv.1.1 uv.1.2 := by
  have hparts (v : Fin n) :
      Finset.Iio v ∪ Finset.Ioi v = (Finset.univ.erase v) := by
    ext u
    simp only [Finset.mem_union, Finset.mem_Iio, Finset.mem_Ioi,
      Finset.mem_erase, Finset.mem_univ]
    constructor
    · intro hu
      rcases hu with hu | hu
      · exact ⟨ne_of_lt hu, trivial⟩
      · exact ⟨ne_of_gt hu, trivial⟩
    · intro huv
      exact lt_or_gt_of_ne huv.1
  have hdisjoint (v : Fin n) : Disjoint (Finset.Iio v) (Finset.Ioi v) :=
    Finset.disjoint_left.2 (by
      intro u hui uhi
      exact lt_asymm (Finset.mem_Iio.mp hui) (Finset.mem_Ioi.mp uhi))
  have hsplit :
      (∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v), f v u) =
        (∑ v : Fin n, ∑ u ∈ Finset.Iio v, f v u) +
          ∑ v : Fin n, ∑ u ∈ Finset.Ioi v, f v u := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    rw [← Finset.sum_union (hdisjoint v), hparts v]
  rw [hsplit, nonloopCellPair_lower_sum_eq f hsym,
    ← nonloopCellPair_sum_eq_nested f]
  omega

theorem pairingEdgeOccurrence_card_mul_two {n : ℕ} {k : Fin n → ℕ}
    (p : FinitePairingOn (mckayWormaldPort k)) :
    2 * Fintype.card (mckayWormaldPairingEdgeOccurrence p) =
      Fintype.card (mckayWormaldPort k) := by
  change 2 * Fintype.card
      ((Σ v : Fin n, mckayWormaldLoopPairOccurrence k p v) ⊕
        (Σ uv : mckayWormaldNonloopCellPair n,
          mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)) = _
  simp only [Fintype.card_sigma, Fintype.card_sum]
  have hloop :
      2 * (∑ v : Fin n, Fintype.card (mckayWormaldLoopPairOccurrence k p v)) =
        ∑ v : Fin n, mckayWormaldCellMultiplicity k p v v := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro v hv
    exact mckayWormaldLoopPairOccurrence_card_mul_two k p v
  have hnonloop :
      2 * (∑ uv : mckayWormaldNonloopCellPair n,
          Fintype.card (mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)) =
        ∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v),
          mckayWormaldCellMultiplicity k p v u := by
    exact (nonloopCellPair_offdiag_sum_eq_two_mul
      (fun u v => mckayWormaldCellMultiplicity k p u v)
      (mckayWormaldCellMultiplicity_comm k p)).symm
  have hrows :
      (∑ v : Fin n, mckayWormaldCellMultiplicity k p v v) +
          ∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v),
            mckayWormaldCellMultiplicity k p v u =
        ∑ v : Fin n, k v := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    calc
      mckayWormaldCellMultiplicity k p v v +
          ∑ u ∈ (Finset.univ.erase v), mckayWormaldCellMultiplicity k p v u =
        (∑ u ∈ (Finset.univ.erase v), mckayWormaldCellMultiplicity k p v u) +
          mckayWormaldCellMultiplicity k p v v := by ac_rfl
      _ = ∑ u : Fin n, mckayWormaldCellMultiplicity k p v u :=
        Finset.sum_erase_add (Finset.univ : Finset (Fin n))
          (fun u => mckayWormaldCellMultiplicity k p v u) (by simp)
      _ = k v := mckayWormaldCellMultiplicity_row_sum k p v
  have hport : Fintype.card (mckayWormaldPort k) = ∑ v : Fin n, k v := by
    change Fintype.card (Σ v : Fin n, Fin (k v)) = _
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
  rw [hport]
  calc
    2 * ((∑ v : Fin n, Fintype.card (mckayWormaldLoopPairOccurrence k p v)) +
        ∑ uv : mckayWormaldNonloopCellPair n,
          Fintype.card (mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)) =
        2 * (∑ v : Fin n, Fintype.card (mckayWormaldLoopPairOccurrence k p v)) +
          2 * (∑ uv : mckayWormaldNonloopCellPair n,
            Fintype.card (mckayWormaldCellPairFiber k p uv.1.1 uv.1.2)) := by
      omega
    _ = (∑ v : Fin n, mckayWormaldCellMultiplicity k p v v) +
          ∑ v : Fin n, ∑ u ∈ (Finset.univ.erase v),
            mckayWormaldCellMultiplicity k p v u := by
      rw [hloop, hnonloop]
    _ = ∑ v : Fin n, k v := hrows

/-- The edges of `p` whose cell pair has nonzero `R`-multiplicity. -/
def prescribedPairingEdgeOccurrence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
  (p : mckayWormaldGraphClass L K k) (R : MckayWormaldMultigraph (Fin n)) :=
  (Σ v : Fin n, {x : mckayWormaldLoopPairOccurrence k p.1 v //
    R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0}) ⊕
    (Σ uv : mckayWormaldNonloopCellPair n,
      {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
        R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0})

noncomputable instance prescribedPairingEdgeOccurrenceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L K k) (R : MckayWormaldMultigraph (Fin n)) :
    Fintype (prescribedPairingEdgeOccurrence p R) := by
  unfold prescribedPairingEdgeOccurrence
  infer_instance

theorem prescribedPairingEdgeOccurrence_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L K k)
    (hKsupport : mckayWormaldMultigraphSupportedBy K L) :
    Fintype.card (prescribedPairingEdgeOccurrence p K) =
      mckayWormaldMultigraphEdgeCount K := by
  change Fintype.card
      ((Σ v : Fin n, {x : mckayWormaldLoopPairOccurrence k p.1 v //
        K.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0}) ⊕
        (Σ uv : mckayWormaldNonloopCellPair n,
          {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
            K.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0})) = _
  simp only [Fintype.card_sum, Fintype.card_sigma]
  have hloop_card (v : Fin n) :
      Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
        K.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0} =
        if K.multiplicity v v = 0 then 0 else K.multiplicity v v := by
    have hpred (x : mckayWormaldLoopPairOccurrence k p.1 v) :
        (K.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0) ↔
          K.multiplicity v v ≠ 0 := by
      simp [x.1.2.1, x.1.2.2]
    have hcardPred :
        Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
          K.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0} =
        Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
          K.multiplicity v v ≠ 0} := by
      apply Fintype.card_congr
      exact
        { toFun := fun x => ⟨x.1, (hpred x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (hpred x.1).mpr x.2⟩
          left_inv := by intro x; exact Subtype.ext rfl
          right_inv := by intro x; exact Subtype.ext rfl }
    rw [hcardPred]
    have hhalf := mckayWormaldLoopPairOccurrence_card_mul_two k p.1 v
    have hexact := p.2.1 v v (L.loop v)
    have hcell :
        mckayWormaldCellMultiplicity k p.1 v v =
          2 * K.multiplicity v v := by
      simpa [mckayWormaldRequiredCellMultiplicity] using hexact
    have hcard :
        Fintype.card (mckayWormaldLoopPairOccurrence k p.1 v) =
          K.multiplicity v v := by
      omega
    by_cases hz : K.multiplicity v v = 0
    · simp [hz]
    · simp [hz, hcard]
  have hnonloop_card (uv : mckayWormaldNonloopCellPair n) :
      Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
        K.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0} =
        if K.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
          K.multiplicity uv.1.1 uv.1.2 := by
    have hpred (x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2) :
        (K.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0) ↔
          K.multiplicity uv.1.1 uv.1.2 ≠ 0 := by
      simp [x.2.1, x.2.2]
    have hcardPred :
        Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
          K.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0} =
        Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
          K.multiplicity uv.1.1 uv.1.2 ≠ 0} := by
      apply Fintype.card_congr
      exact
        { toFun := fun x => ⟨x.1, (hpred x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (hpred x.1).mpr x.2⟩
          left_inv := by intro x; exact Subtype.ext rfl
          right_inv := by intro x; exact Subtype.ext rfl }
    rw [hcardPred]
    by_cases hz : K.multiplicity uv.1.1 uv.1.2 = 0
    · simp [hz]
    · have hadj := hKsupport hz
      have hexact := p.2.1 uv.1.1 uv.1.2 hadj
      have hne : uv.1.1 ≠ uv.1.2 := ne_of_lt uv.2
      have hcell :
          mckayWormaldCellMultiplicity k p.1 uv.1.1 uv.1.2 =
            K.multiplicity uv.1.1 uv.1.2 := by
        simpa [mckayWormaldRequiredCellMultiplicity, hne] using hexact
      have hcard :
          Fintype.card (mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2) =
            K.multiplicity uv.1.1 uv.1.2 := by
        simpa [mckayWormaldCellMultiplicity] using hcell
      simp [hz, hcard]
  simp_rw [hloop_card, hnonloop_card]
  have hloop_zero (v : Fin n) :
      (if K.multiplicity v v = 0 then 0 else K.multiplicity v v) =
        K.multiplicity v v := by
    by_cases hz : K.multiplicity v v = 0 <;> simp [hz]
  have hnonloop_zero (uv : mckayWormaldNonloopCellPair n) :
      (if K.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
        K.multiplicity uv.1.1 uv.1.2) =
        K.multiplicity uv.1.1 uv.1.2 := by
    by_cases hz : K.multiplicity uv.1.1 uv.1.2 = 0 <;> simp [hz]
  simp_rw [hloop_zero, hnonloop_zero]
  have hsum := nonloopCellPair_sum_eq_nested
    (n := n) (fun u v => K.multiplicity u v)
  unfold mckayWormaldMultigraphEdgeCount
  rw [hsum]

theorem prescribedPairingEdgeOccurrence_card_add_singleEdge
    {n : ℕ} (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) (hij : i < j)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card (prescribedPairingEdgeOccurrence q H) =
      mckayWormaldMultigraphEdgeCount H +
        if H.multiplicity i j = 0 then 0 else 1 := by
  change Fintype.card
      ((Σ v : Fin n, {x : mckayWormaldLoopPairOccurrence k q.1 v //
        H.multiplicity (x.1.1).1 (q.1.1 x.1.1).1 ≠ 0}) ⊕
        (Σ uv : mckayWormaldNonloopCellPair n,
          {x : mckayWormaldCellPairFiber k q.1 uv.1.1 uv.1.2 //
            H.multiplicity x.1.1 (q.1.1 x.1).1 ≠ 0})) = _
  simp only [Fintype.card_sum, Fintype.card_sigma]
  let uv₀ : mckayWormaldNonloopCellPair n := ⟨(i, j), hij⟩
  have hloop_card (v : Fin n) :
      Fintype.card {x : mckayWormaldLoopPairOccurrence k q.1 v //
        H.multiplicity (x.1.1).1 (q.1.1 x.1.1).1 ≠ 0} =
        if H.multiplicity v v = 0 then 0 else
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity v v := by
    have hpred (x : mckayWormaldLoopPairOccurrence k q.1 v) :
        (H.multiplicity (x.1.1).1 (q.1.1 x.1.1).1 ≠ 0) ↔
          H.multiplicity v v ≠ 0 := by
      simp [x.1.2.1, x.1.2.2]
    have hcardPred :
        Fintype.card {x : mckayWormaldLoopPairOccurrence k q.1 v //
          H.multiplicity (x.1.1).1 (q.1.1 x.1.1).1 ≠ 0} =
        Fintype.card {x : mckayWormaldLoopPairOccurrence k q.1 v //
          H.multiplicity v v ≠ 0} := by
      apply Fintype.card_congr
      exact
        { toFun := fun x => ⟨x.1, (hpred x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (hpred x.1).mpr x.2⟩
          left_inv := by intro x; exact Subtype.ext rfl
          right_inv := by intro x; exact Subtype.ext rfl }
    rw [hcardPred]
    have hhalf := mckayWormaldLoopPairOccurrence_card_mul_two k q.1 v
    have hexact := q.2.1 v v (L.loop v)
    have hcell :
        mckayWormaldCellMultiplicity k q.1 v v =
          2 * (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity v v := by
      simpa [mckayWormaldRequiredCellMultiplicity] using hexact
    have hcard :
        Fintype.card (mckayWormaldLoopPairOccurrence k q.1 v) =
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity v v := by
      omega
    by_cases hz : H.multiplicity v v = 0
    · simp [hz]
    · simp [hz, hcard]
  have hsingle (uv : mckayWormaldNonloopCellPair n) :
      (closeSwitchingSingleEdge i j).multiplicity uv.1.1 uv.1.2 =
        if uv = uv₀ then 1 else 0 := by
    by_cases huv : uv = uv₀
    · subst uv
      simp [uv₀, closeSwitchingSingleEdge]
      rfl
    · have hnot :
          ¬ ((uv.1.1 = i ∧ uv.1.2 = j) ∨ (uv.1.1 = j ∧ uv.1.2 = i)) := by
        intro h
        rcases h with h | h
        · apply huv
          apply Subtype.ext
          apply Prod.ext h.1 h.2
        · have hji : ¬ j < i := not_lt_of_ge (le_of_lt hij)
          exact hji (by simpa [h.1, h.2] using uv.2)
      simp [closeSwitchingSingleEdge, hnot, huv, uv₀]
  have hnonloop_card (uv : mckayWormaldNonloopCellPair n) :
      Fintype.card {x : mckayWormaldCellPairFiber k q.1 uv.1.1 uv.1.2 //
        H.multiplicity x.1.1 (q.1.1 x.1).1 ≠ 0} =
        if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
            uv.1.1 uv.1.2 := by
    have hpred (x : mckayWormaldCellPairFiber k q.1 uv.1.1 uv.1.2) :
        (H.multiplicity x.1.1 (q.1.1 x.1).1 ≠ 0) ↔
          H.multiplicity uv.1.1 uv.1.2 ≠ 0 := by
      simp [x.2.1, x.2.2]
    have hcardPred :
        Fintype.card {x : mckayWormaldCellPairFiber k q.1 uv.1.1 uv.1.2 //
          H.multiplicity x.1.1 (q.1.1 x.1).1 ≠ 0} =
        Fintype.card {x : mckayWormaldCellPairFiber k q.1 uv.1.1 uv.1.2 //
          H.multiplicity uv.1.1 uv.1.2 ≠ 0} := by
      apply Fintype.card_congr
      exact
        { toFun := fun x => ⟨x.1, (hpred x.1).mp x.2⟩
          invFun := fun x => ⟨x.1, (hpred x.1).mpr x.2⟩
          left_inv := by intro x; exact Subtype.ext rfl
          right_inv := by intro x; exact Subtype.ext rfl }
    rw [hcardPred]
    by_cases hz : H.multiplicity uv.1.1 uv.1.2 = 0
    · simp [hz]
    · have hKpos :
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
            uv.1.1 uv.1.2 ≠ 0 := by
        simp only [mckayWormaldMultigraphAdd]
        omega
      have hadj := hKsupport hKpos
      have hexact := q.2.1 uv.1.1 uv.1.2 hadj
      have hne : uv.1.1 ≠ uv.1.2 := ne_of_lt uv.2
      have hcell :
          mckayWormaldCellMultiplicity k q.1 uv.1.1 uv.1.2 =
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
              uv.1.1 uv.1.2 := by
        simpa [mckayWormaldRequiredCellMultiplicity, hne] using hexact
      have hcard :
          Fintype.card (mckayWormaldCellPairFiber k q.1 uv.1.1 uv.1.2) =
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
              uv.1.1 uv.1.2 := by
        simpa [mckayWormaldCellMultiplicity] using hcell
      simp [hz, hcard]
  have hloop_single (v : Fin n) :
      (closeSwitchingSingleEdge i j).multiplicity v v = 0 := by
    have hnot : ¬ ((v = i ∧ v = j) ∨ (v = j ∧ v = i)) := by
      intro h
      rcases h with h | h
      · exact hij.ne (h.1.symm.trans h.2)
      · exact hij.ne' (h.1.symm.trans h.2)
    simp [closeSwitchingSingleEdge, hnot]
  have hloop_sum :
      (∑ v : Fin n, (if H.multiplicity v v = 0 then 0 else
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity v v)) =
        ∑ v : Fin n, H.multiplicity v v := by
    apply Finset.sum_congr rfl
    intro v hv
    by_cases hz : H.multiplicity v v = 0
    · simp [hz]
    · simp only [hz, ↓reduceIte, mckayWormaldMultigraphAdd, hloop_single v, Nat.add_zero]
  have hnonloop_sum :
      (∑ uv : mckayWormaldNonloopCellPair n,
        (if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
            uv.1.1 uv.1.2)) =
        (∑ uv : mckayWormaldNonloopCellPair n,
          H.multiplicity uv.1.1 uv.1.2) +
          if H.multiplicity i j = 0 then 0 else 1 := by
    have hpoint (uv : mckayWormaldNonloopCellPair n) :
        (if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
            uv.1.1 uv.1.2) =
          H.multiplicity uv.1.1 uv.1.2 +
            if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
              (if uv = uv₀ then 1 else 0) := by
      by_cases hz : H.multiplicity uv.1.1 uv.1.2 = 0
      · simp [hz]
      · simp only [hz, ↓reduceIte, mckayWormaldMultigraphAdd, hsingle uv]
    rw [show (∑ uv : mckayWormaldNonloopCellPair n,
        (if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
            uv.1.1 uv.1.2)) =
        ∑ uv : mckayWormaldNonloopCellPair n,
          (H.multiplicity uv.1.1 uv.1.2 +
            if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
              (if uv = uv₀ then 1 else 0)) by
      apply Finset.sum_congr rfl
      intro uv huv
      exact hpoint uv]
    rw [Finset.sum_add_distrib]
    have hindicator :
        (∑ uv : mckayWormaldNonloopCellPair n,
          if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
            if uv = uv₀ then 1 else 0) =
          if H.multiplicity i j = 0 then 0 else 1 := by
      by_cases hz : H.multiplicity i j = 0
      · simp only [hz, ↓reduceIte]
        apply Fintype.sum_eq_zero
        intro uv
        by_cases heq : uv = uv₀
        · subst uv
          simp [hz, uv₀]
        · simp [heq]
      · have hpoint' (uv : mckayWormaldNonloopCellPair n) :
            (if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
              if uv = uv₀ then 1 else 0) =
              if uv = uv₀ then 1 else 0 := by
          by_cases heq : uv = uv₀
          · subst uv
            simp [hz, uv₀]
          · simp [heq]
        rw [show (∑ uv : mckayWormaldNonloopCellPair n,
            if H.multiplicity uv.1.1 uv.1.2 = 0 then 0 else
              if uv = uv₀ then 1 else 0) =
            ∑ uv : mckayWormaldNonloopCellPair n,
              if uv = uv₀ then 1 else 0 by
          apply Finset.sum_congr rfl
          intro uv huv
          exact hpoint' uv]
        rw [Fintype.sum_ite_eq'
          uv₀ (fun _ => 1)]
        simp [hz]
    rw [hindicator]
  simp_rw [hloop_card, hnonloop_card]
  rw [hloop_sum, hnonloop_sum]
  unfold mckayWormaldMultigraphEdgeCount
  rw [nonloopCellPair_sum_eq_nested]
  omega

/-- The edges of `p` whose cell pair has zero `R`-multiplicity. -/
def unprescribedPairingEdgeOccurrence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
  (p : mckayWormaldGraphClass L K k) (R : MckayWormaldMultigraph (Fin n)) :=
  (Σ v : Fin n, {x : mckayWormaldLoopPairOccurrence k p.1 v //
    ¬ R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0}) ⊕
    (Σ uv : mckayWormaldNonloopCellPair n,
      {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
        ¬ R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0})

noncomputable instance unprescribedPairingEdgeOccurrenceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L K k) (R : MckayWormaldMultigraph (Fin n)) :
    Fintype (unprescribedPairingEdgeOccurrence p R) := by
  unfold unprescribedPairingEdgeOccurrence
  infer_instance

theorem unprescribed_add_prescribed_card_eq_edgeOccurrence_card
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L K k) (R : MckayWormaldMultigraph (Fin n)) :
    Fintype.card (unprescribedPairingEdgeOccurrence p R) +
        Fintype.card (prescribedPairingEdgeOccurrence p R) =
      Fintype.card (mckayWormaldPairingEdgeOccurrence p.1) := by
  change Fintype.card
      ((Σ v : Fin n, {x : mckayWormaldLoopPairOccurrence k p.1 v //
        ¬ R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0}) ⊕
        (Σ uv : mckayWormaldNonloopCellPair n,
          {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
            ¬ R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0})) +
      Fintype.card
        ((Σ v : Fin n, {x : mckayWormaldLoopPairOccurrence k p.1 v //
          R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0}) ⊕
          (Σ uv : mckayWormaldNonloopCellPair n,
            {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
              R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0})) =
      Fintype.card
        ((Σ v : Fin n, mckayWormaldLoopPairOccurrence k p.1 v) ⊕
          (Σ uv : mckayWormaldNonloopCellPair n,
            mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2))
  simp only [Fintype.card_sum, Fintype.card_sigma]
  have hloop (v : Fin n) :
      Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
        ¬ R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0} +
        Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
          R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0} =
      Fintype.card (mckayWormaldLoopPairOccurrence k p.1 v) := by
    rw [Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le
      (fun x : mckayWormaldLoopPairOccurrence k p.1 v =>
        R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0))
  have hnonloop (uv : mckayWormaldNonloopCellPair n) :
      Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
        ¬ R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0} +
        Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
          R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0} =
      Fintype.card (mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2) := by
    rw [Fintype.card_subtype_compl]
    exact Nat.sub_add_cancel (Fintype.card_subtype_le
      (fun x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 =>
        R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0))
  have hloop_sum :
      (∑ v : Fin n,
        Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
          ¬ R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0}) +
          ∑ v : Fin n,
            Fintype.card {x : mckayWormaldLoopPairOccurrence k p.1 v //
              R.multiplicity (x.1.1).1 (p.1.1 x.1.1).1 ≠ 0} =
        ∑ v : Fin n, Fintype.card (mckayWormaldLoopPairOccurrence k p.1 v) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro v hv
    exact hloop v
  have hnonloop_sum :
      (∑ uv : mckayWormaldNonloopCellPair n,
        Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
          ¬ R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0}) +
          ∑ uv : mckayWormaldNonloopCellPair n,
            Fintype.card {x : mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2 //
              R.multiplicity x.1.1 (p.1.1 x.1).1 ≠ 0} =
        ∑ uv : mckayWormaldNonloopCellPair n,
          Fintype.card (mckayWormaldCellPairFiber k p.1 uv.1.1 uv.1.2) := by
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro uv huv
    exact hnonloop uv
  omega

/-- The edges of a target pairing `q ∈ 𝒞(L, H + ij; k)` not prescribed by `H + ij`; the outside
edge of a reverse switching is chosen among them. -/
def closeSwitchingTargetOutsideChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :=
  unprescribedPairingEdgeOccurrence q
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))

/-- A representative endpoint of an unprescribed edge occurrence. -/
def mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {K R : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {p : mckayWormaldGraphClass L K k} :
    unprescribedPairingEdgeOccurrence p R → mckayWormaldPort k
  | Sum.inl ⟨_, x⟩ => x.1.1.1
  | Sum.inr ⟨_, x⟩ => x.1.1

/-- A port whose cell pair has zero `R`-multiplicity determines an unprescribed edge occurrence,
up to the two orientations of the pairing edge. This is the choice of outside edge in the
injection proving McKay (1985) Lemma 3.4. -/
theorem mckayWormaldUnprescribedPairingEdgeOccurrence_exists_sourcePoint_eq_or_mate
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K R : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L K k)
    (x : mckayWormaldPort k)
    (hzero : R.multiplicity x.1 (p.1.1 x).1 = 0) :
    ∃ a : unprescribedPairingEdgeOccurrence p R,
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = x ∨
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = p.1.1 x := by
  classical
  by_cases hcell : x.1 = (p.1.1 x).1
  · have hzero_loop : R.multiplicity x.1 x.1 = 0 := by
      simpa [hcell] using hzero
    let f : mckayWormaldCellPairFiber k p.1 x.1 x.1 ≃
        mckayWormaldCellPairFiber k p.1 x.1 x.1 :=
      mckayWormaldCellPairFiberEquiv k p.1 x.1 x.1
    let a : mckayWormaldCellPairFiber k p.1 x.1 x.1 :=
      ⟨x, rfl, hcell.symm⟩
    have hfree : ∀ y : mckayWormaldCellPairFiber k p.1 x.1 x.1, f y ≠ y := by
      intro y h
      apply p.1.property.2 y.1
      exact congrArg Subtype.val h
    have hinv : Function.Involutive f := by
      intro y
      exact (mckayWormaldCellPairFiberEquiv k p.1 x.1 x.1).left_inv y
    by_cases hlt :
        Fintype.equivFin (mckayWormaldCellPairFiber k p.1 x.1 x.1) a <
          Fintype.equivFin (mckayWormaldCellPairFiber k p.1 x.1 x.1) (f a)
    · refine ⟨Sum.inl ⟨x.1, ⟨a, hlt⟩, ?_⟩, ?_⟩
      · simpa [not_ne_iff, a.2.1, a.2.2] using hzero_loop
      · exact Or.inl rfl
    · have hgt :
          Fintype.equivFin (mckayWormaldCellPairFiber k p.1 x.1 x.1) (f a) <
            Fintype.equivFin (mckayWormaldCellPairFiber k p.1 x.1 x.1) a :=
        (lt_or_gt_of_ne (mckayWormaldOrbit_order_ne f hfree a)).resolve_left hlt
      have hgt' :
          Fintype.equivFin (mckayWormaldCellPairFiber k p.1 x.1 x.1) (f a) <
            Fintype.equivFin (mckayWormaldCellPairFiber k p.1 x.1 x.1) (f (f a)) := by
        simpa [hinv a] using hgt
      refine ⟨Sum.inl ⟨x.1, ⟨f a, hgt'⟩, ?_⟩, ?_⟩
      · simpa [not_ne_iff, (f a).2.1, (f a).2.2] using hzero_loop
      · right
        change (f a).1 = p.1.1 x
        change p.1.1 x = p.1.1 x
        rfl
  · by_cases hlt : x.1 < (p.1.1 x).1
    · refine ⟨Sum.inr ⟨⟨(x.1, (p.1.1 x).1), hlt⟩,
        ⟨x, rfl, rfl⟩, ?_⟩, ?_⟩
      · simpa [not_ne_iff] using hzero
      · exact Or.inl rfl
    · have hle : (p.1.1 x).1 ≤ x.1 := le_of_not_gt hlt
      have hne : (p.1.1 x).1 ≠ x.1 := by
        intro h
        exact hcell h.symm
      have hgt : (p.1.1 x).1 < x.1 := lt_of_le_of_ne hle hne
      refine ⟨Sum.inr ⟨⟨((p.1.1 x).1, x.1), hgt⟩, ⟨p.1.1 x, rfl,
        congrArg (fun z : mckayWormaldPort k => z.1) (p.1.property.1 x)⟩, ?_⟩, ?_⟩
      · intro hR
        apply hR
        have hdouble : p.1.1 (p.1.1 x) = x := p.1.property.1 x
        have hzero' : R.multiplicity (p.1.1 x).1 x.1 = 0 := by
          rw [R.multiplicity_comm]
          exact hzero
        simpa [hdouble] using hzero'
      · exact Or.inr rfl

theorem mckayWormaldUnprescribedPairingEdgeOccurrence_multiplicity_eq_zero
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K R : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {p : mckayWormaldGraphClass L K k}
    (a : unprescribedPairingEdgeOccurrence p R) :
    R.multiplicity
        (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
        (p.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)).1 = 0 := by
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    have hzero : R.multiplicity v v = 0 := by
      by_contra h
      apply x.2
      simpa [x.1.1.2.1, x.1.1.2.2] using h
    simpa [mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint,
      x.1.1.2.1, x.1.1.2.2] using hzero
  · rcases a with ⟨uv, x⟩
    have hzero : R.multiplicity uv.1.1 uv.1.2 = 0 := by
      by_contra h
      apply x.2
      simpa [x.1.2.1, x.1.2.2] using h
    simpa [mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint,
      x.1.2.1, x.1.2.2] using hzero

theorem mckayWormaldUnprescribedPairingEdgeOccurrence_cellMultiplicity_pos
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K R : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {p : mckayWormaldGraphClass L K k}
    (a : unprescribedPairingEdgeOccurrence p R) :
    0 < mckayWormaldCellMultiplicity k p.1
        (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
        (p.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)).1 := by
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    have hpos :=
      mckayWormaldPairingEdgeOccurrence_cellMultiplicity_pos
        (p := p.1) (Sum.inl ⟨v, x.1⟩)
    rw [mckayWormaldPairingEdgeOccurrenceCellPair_eq_point_pair
      (p := p.1) (Sum.inl ⟨v, x.1⟩)] at hpos
    simpa [mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint,
      mckayWormaldPairingEdgeOccurrenceSourcePoint] using hpos
  · rcases a with ⟨uv, x⟩
    have hpos :=
      mckayWormaldPairingEdgeOccurrence_cellMultiplicity_pos
        (p := p.1) (Sum.inr ⟨uv, x.1⟩)
    rw [mckayWormaldPairingEdgeOccurrenceCellPair_eq_point_pair
      (p := p.1) (Sum.inr ⟨uv, x.1⟩)] at hpos
    simpa [mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint,
      mckayWormaldPairingEdgeOccurrenceSourcePoint] using hpos

theorem mckayWormaldUnprescribedPairingEdgeOccurrence_cell_ne
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {p : mckayWormaldGraphClass L K k}
    (a : unprescribedPairingEdgeOccurrence p K) :
    (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1 ≠
      (p.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)).1 := by
  intro hcell
  have hzero :=
    mckayWormaldUnprescribedPairingEdgeOccurrence_multiplicity_eq_zero
      (p := p) a
  have hpos := mckayWormaldUnprescribedPairingEdgeOccurrence_cellMultiplicity_pos
    (p := p) a
  have hclass := p.2.1
    (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
    (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
    (L.loop _)
  rw [← hcell] at hzero hpos
  have hzero' : K.multiplicity
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1 = 0 := hzero
  have hpos' : 0 < mckayWormaldCellMultiplicity k p.1
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1 := hpos
  have hzeroCell : mckayWormaldCellMultiplicity k p.1
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1 = 0 := by
    simpa [mckayWormaldRequiredCellMultiplicity, hzero'] using hclass
  omega

theorem mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint_injective
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K R : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (p : mckayWormaldGraphClass L K k) :
    Function.Injective
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
        (p := p) (R := R)) := by
  let toOccurrence :
      unprescribedPairingEdgeOccurrence p R →
        mckayWormaldPairingEdgeOccurrence p.1
    | Sum.inl ⟨v, x⟩ => Sum.inl ⟨v, x.1⟩
    | Sum.inr ⟨uv, x⟩ => Sum.inr ⟨uv, x.1⟩
  have hsource (a : unprescribedPairingEdgeOccurrence p R) :
      mckayWormaldPairingEdgeOccurrenceSourcePoint (toOccurrence a) =
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a := by
    rcases a with a | a <;> rfl
  intro a b hab
  have hab' :
      mckayWormaldPairingEdgeOccurrenceSourcePoint (toOccurrence a) =
        mckayWormaldPairingEdgeOccurrenceSourcePoint (toOccurrence b) := by
    calc
      _ = mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a := hsource a
      _ = mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint b := hab
      _ = _ := (hsource b).symm
  have hOcc := mckayWormaldPairingEdgeOccurrenceSourcePoint_injective p.1 hab'
  rcases a with a | a <;> rcases b with b | b
  · rcases a with ⟨v, x⟩
    rcases b with ⟨w, y⟩
    have hOcc' := Sum.inl.inj hOcc
    have hSigma := Sigma.ext_iff.mp hOcc'
    have hvw : v = w := hSigma.1
    subst w
    have hxy : x.1 = y.1 := eq_of_heq hSigma.2
    have hxy' : x = y := Subtype.ext hxy
    apply congrArg Sum.inl
    exact Sigma.ext rfl (heq_of_eq hxy')
  · cases hOcc
  · cases hOcc
  · rcases a with ⟨uv, x⟩
    rcases b with ⟨uw, y⟩
    have hOcc' := Sum.inr.inj hOcc
    have hSigma := Sigma.ext_iff.mp hOcc'
    have huv : uv = uw := hSigma.1
    subst uw
    have hxy : x.1 = y.1 := eq_of_heq hSigma.2
    have hxy' : x = y := Subtype.ext hxy
    apply congrArg Sum.inr
    exact Sigma.ext rfl (heq_of_eq hxy')

theorem mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint_ne_mate
    {n : ℕ} {L : MckayWormaldSupportGraph (Fin n)}
    {K R : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {p : mckayWormaldGraphClass L K k}
    (a : unprescribedPairingEdgeOccurrence p R) :
    mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a ≠
      p.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a) := by
  rcases a with a | a
  · rcases a with ⟨v, x⟩
    intro h
    have hne :=
      mckayWormaldLowerOrbit_val_ne_f
        (fun y : mckayWormaldCellPairFiber k p.1 v v =>
          mckayWormaldCellPairFiberEquiv k p.1 v v y)
        (fun y => (mckayWormaldCellPairFiberEquiv k p.1 v v).left_inv y)
        x.1 x.1
    apply hne
    apply Subtype.ext
    exact h
  · rcases a with ⟨uv, x⟩
    intro h
    have hsource : x.1.1 = p.1.1 x.1.1 := by
      simpa [mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint] using h
    have hcell : uv.1.1 = uv.1.2 := by
      calc
        uv.1.1 = x.1.1.1 := x.1.2.1.symm
        _ = (p.1.1 x.1.1).1 :=
          congrArg (fun z : mckayWormaldPort k => z.1) hsource
        _ = uv.1.2 := x.1.2.2
    exact (ne_of_lt uv.2) hcell

noncomputable instance closeSwitchingTargetOutsideChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    Fintype (closeSwitchingTargetOutsideChoice i j q) := by
  unfold closeSwitchingTargetOutsideChoice
  infer_instance

theorem closeSwitchingTargetOutsideChoice_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card (closeSwitchingTargetOutsideChoice i j q) =
      Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) := by
  change Fintype.card (unprescribedPairingEdgeOccurrence q
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) = _
  have hpart := unprescribed_add_prescribed_card_eq_edgeOccurrence_card q
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))
  have hpres := prescribedPairingEdgeOccurrence_card q hKsupport
  rw [hpres] at hpart
  omega

/-- The ports of cell `i` paired into cell `j` in the target pairing `q`; a reverse switching
chooses its `ij` edge among them. -/
def closeSwitchingTargetAddedEdgeChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :=
  mckayWormaldCellPairFiber k q.1 i j

noncomputable instance closeSwitchingTargetAddedEdgeChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    Fintype (closeSwitchingTargetAddedEdgeChoice q) := by
  unfold closeSwitchingTargetAddedEdgeChoice
  infer_instance

theorem closeSwitchingTargetAddedEdgeChoice_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n) (hij : i < j)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card (closeSwitchingTargetAddedEdgeChoice q) = H.multiplicity i j + 1 := by
  have hpos :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity i j ≠ 0 := by
    simp only [mckayWormaldMultigraphAdd]
    simp [closeSwitchingSingleEdge, hij.ne]
  have hadj := hKsupport hpos
  have hexact := q.2.1 i j hadj
  have hne : i ≠ j := ne_of_lt hij
  change Fintype.card (mckayWormaldCellPairFiber k q.1 i j) = _
  simpa [mckayWormaldCellMultiplicity, mckayWormaldRequiredCellMultiplicity, hne,
    mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij.ne] using hexact

/-- The data of a reverse switching from `q ∈ 𝒞(L, H + ij; k)`: an `ij` edge, an unprescribed
edge, and an orientation of the latter. -/
def closeSwitchingTargetChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :=
  closeSwitchingTargetAddedEdgeChoice q ×
    (closeSwitchingTargetOutsideChoice i j q × Fin 2)

noncomputable instance closeSwitchingTargetChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    Fintype (closeSwitchingTargetChoice q) := by
  unfold closeSwitchingTargetChoice
  infer_instance

theorem closeSwitchingTargetChoice_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n) (hij : i < j)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card (closeSwitchingTargetChoice q) =
      (H.multiplicity i j + 1) *
        (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) * 2 := by
  change Fintype.card (closeSwitchingTargetAddedEdgeChoice q ×
      (closeSwitchingTargetOutsideChoice i j q × Fin 2)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
    closeSwitchingTargetAddedEdgeChoice_card i j hij q hKsupport,
    closeSwitchingTargetOutsideChoice_card i j q hKsupport]
  simp [mul_assoc]

/-- The target pairing of an incidence, extracted from its existential field with
`Classical.choose`; used to map incidences to the target-side data of Lemma 3.4. -/
noncomputable def mckayWormaldCloseSwitchingIncidenceTargetPairing {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k :=
  Classical.choose (Classical.choose_spec z.2)

theorem mckayWormaldCloseSwitchingIncidenceTargetPairing_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1 =
      closeSwitchingOnMap z.1.1.1 (closeSwitchingPointMap z.1)
        (Classical.choose z.2)
        (closeSwitchingPointMap_oldPairLaw z.1) := by
  exact Classical.choose_spec (Classical.choose_spec z.2)

/-- The `ij` edge created by the switching in the target pairing, represented by the endpoint
`P 0` in cell `i`. -/
noncomputable def mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    closeSwitchingTargetAddedEdgeChoice
      (mckayWormaldCloseSwitchingIncidenceTargetPairing z) := by
  let P := closeSwitchingPointMap z.1
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingPointMap_oldPairLaw z.1
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.1.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.1.2.2.1.2
  have hqP0 :
      (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (P 0) = P 2 := by
    rw [mckayWormaldCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 0) =
          closeSwitchingMateOnMap z.1.1.1 P (P 0) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 0)
      _ = P (closeSwitchingNewIndex 0) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 0
      _ = P 2 := by rfl
  refine ⟨P 0, hP0, ?_⟩
  rw [hqP0, hP2]

theorem mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice z).1 =
      (closeSwitchingPointMap z.1 0) := by
  rfl

/-- The outside pair `(P 1, P 3)` of an incidence, as an unprescribed edge of the target pairing. -/
noncomputable def mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    closeSwitchingTargetOutsideChoice i j
      (mckayWormaldCloseSwitchingIncidenceTargetPairing z) := by
  let P := closeSwitchingPointMap z.1
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingPointMap_oldPairLaw z.1
  have hqP1 :
      (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (P 1) = P 3 := by
    rw [mckayWormaldCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap z.1.1.1 P (P 1) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 1)
      _ = P (closeSwitchingNewIndex 1) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 1
      _ = P 3 := by rfl
  have hzeroK :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
          (P 1).1 (P 3).1 = 0 := by
    simpa [P] using
      (mckayWormaldCloseSwitchingIncidence_target_outside_multiplicity_eq_zero
        hij hKsupport z)
  have hzero :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
          (P 1).1
          ((mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (P 1)).1 = 0 := by
    rw [hqP1]
    exact hzeroK
  simpa [closeSwitchingTargetOutsideChoice] using
    (Classical.choose
      (mckayWormaldUnprescribedPairingEdgeOccurrence_exists_sourcePoint_eq_or_mate
        (p := mckayWormaldCloseSwitchingIncidenceTargetPairing z)
        (x := P 1) hzero))

theorem mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
        (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z) =
        closeSwitchingPointMap z.1 1 ∨
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z) =
        (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1
          (closeSwitchingPointMap z.1 1) := by
  let P := closeSwitchingPointMap z.1
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingPointMap_oldPairLaw z.1
  have hqP1 :
      (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (P 1) = P 3 := by
    rw [mckayWormaldCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap z.1.1.1 P (P 1) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 1)
      _ = P (closeSwitchingNewIndex 1) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 1
      _ = P 3 := by rfl
  have hzeroK :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
          (P 1).1 (P 3).1 = 0 := by
    simpa [P] using
      (mckayWormaldCloseSwitchingIncidence_target_outside_multiplicity_eq_zero
        hij hKsupport z)
  have hzero :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
          (P 1).1
          ((mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (P 1)).1 = 0 := by
    rw [hqP1]
    exact hzeroK
  have hspec :=
    Classical.choose_spec
      (mckayWormaldUnprescribedPairingEdgeOccurrence_exists_sourcePoint_eq_or_mate
        (p := mckayWormaldCloseSwitchingIncidenceTargetPairing z)
        (x := P 1) hzero)
  simpa [mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence, P,
    closeSwitchingTargetOutsideChoice] using hspec

/-- The orientation of the outside edge: `0` if its representative endpoint is `P 1`, otherwise
`1`. -/
noncomputable def mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) : Fin 2 :=
  if mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
      (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z) =
      closeSwitchingPointMap z.1 1 then 0 else 1

/-- The data of a reverse switching that removes one loop at `i` from `q`: a loop edge at `i`, an
unprescribed edge with an orientation, and an orientation of the loop edge. -/
def mckayWormaldLoopCloseSwitchingTargetChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :=
  mckayWormaldLoopPairOccurrence k q.1 i ×
    ((closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2)

noncomputable instance mckayWormaldLoopCloseSwitchingTargetChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    Fintype (mckayWormaldLoopCloseSwitchingTargetChoice i q) := by
  unfold mckayWormaldLoopCloseSwitchingTargetChoice
  infer_instance

theorem mckayWormaldLoopCloseSwitchingTargetOutsideChoice_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L) :
    Fintype.card (closeSwitchingTargetOutsideChoice i i q) =
      Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) := by
  change Fintype.card (unprescribedPairingEdgeOccurrence q
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) = _
  have hpart := unprescribed_add_prescribed_card_eq_edgeOccurrence_card q
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))
  have hpres := prescribedPairingEdgeOccurrence_card q hKsupport
  rw [hpres] at hpart
  omega

theorem mckayWormaldLoopCloseSwitchingTargetChoice_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L) :
    Fintype.card (mckayWormaldLoopCloseSwitchingTargetChoice i q) =
      (H.multiplicity i i + 1) *
        (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) * 2 * 2 := by
  have hloop_cell := q.2.1 i i (L.loop i)
  have hloop_half := mckayWormaldLoopPairOccurrence_card_mul_two k q.1 i
  have hloop_add :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity i i =
        H.multiplicity i i + 1 := by
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge]
  have hloop_card :
      Fintype.card (mckayWormaldLoopPairOccurrence k q.1 i) =
        H.multiplicity i i + 1 := by
    simp only [mckayWormaldRequiredCellMultiplicity, ite_true] at hloop_cell
    rw [hloop_add] at hloop_cell
    rw [hloop_cell] at hloop_half
    omega
  have houtside :
      Fintype.card (closeSwitchingTargetOutsideChoice i i q) =
        Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) := by
    exact mckayWormaldLoopCloseSwitchingTargetOutsideChoice_card q hKsupport
  change Fintype.card
      (mckayWormaldLoopPairOccurrence k q.1 i ×
        ((closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2)) = _
  rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_prod,
    Fintype.card_fin,
    hloop_card, houtside]
  ring

/-- A loop edge at `i` as an ordered pair of ports, in the orientation given by `b`. -/
def mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) (b : Fin 2) :
    mckayWormaldPort k × mckayWormaldPort k :=
  if b = 0 then (e.1.1, q.1.1 e.1.1) else (q.1.1 e.1.1, e.1.1)

lemma mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) (b : Fin 2) :
    q.1.1 (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q e b).1 =
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q e b).2 := by
  by_cases hb : b = 0
  · unfold mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair
    rw [ite_eq_left hb]
  · unfold mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair
    rw [ite_eq_right hb]
    exact q.1.property.1 _

lemma mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate_symm {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) (b : Fin 2) :
    q.1.1 (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q e b).2 =
      (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q e b).1 := by
  by_cases hb : b = 0
  · unfold mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair
    rw [ite_eq_left hb]
    exact q.1.property.1 _
  · unfold mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair
    rw [ite_eq_right hb]

lemma mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    Function.Injective
      (fun z : mckayWormaldLoopPairOccurrence k q.1 i × Fin 2 =>
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2) := by
  have hinv : Function.Involutive
      (fun x : mckayWormaldCellPairFiber k q.1 i i =>
        (mckayWormaldCellPairFiberEquiv k q.1 i i) x) := by
    intro x
    exact (mckayWormaldCellPairFiberEquiv k q.1 i i).left_inv x
  have hne (e f : mckayWormaldLoopPairOccurrence k q.1 i) :
      e.1 ≠ (mckayWormaldCellPairFiberEquiv k q.1 i i) f.1 := by
    exact mckayWormaldLowerOrbit_val_ne_f
      (fun x : mckayWormaldCellPairFiber k q.1 i i =>
        (mckayWormaldCellPairFiberEquiv k q.1 i i) x) hinv e f
  intro x y hxy
  rcases x with ⟨e, b⟩
  rcases y with ⟨f, d⟩
  fin_cases b <;> fin_cases d
  · have hport : e.1.1 = f.1.1 := by
      simpa [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair] using
        congrArg (fun r : mckayWormaldPort k × mckayWormaldPort k => r.1) hxy
    have hef : e = f := by
      apply Subtype.ext
      apply Subtype.ext
      exact hport
    subst f
    rfl
  · have hport : e.1.1 = q.1.1 f.1.1 := by
      simpa [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair] using
        congrArg (fun r : mckayWormaldPort k × mckayWormaldPort k => r.1) hxy
    have hfiber : e.1 = (mckayWormaldCellPairFiberEquiv k q.1 i i) f.1 := by
      apply Subtype.ext
      change e.1.1 = q.1.1 f.1.1
      exact hport
    exact False.elim (hne e f hfiber)
  · have hport : e.1.1 = q.1.1 f.1.1 := by
      simpa [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair] using
        congrArg (fun r : mckayWormaldPort k × mckayWormaldPort k => r.2) hxy
    have hfiber : e.1 = (mckayWormaldCellPairFiberEquiv k q.1 i i) f.1 := by
      apply Subtype.ext
      change e.1.1 = q.1.1 f.1.1
      exact hport
    exact False.elim (hne e f hfiber)
  · have hport : e.1.1 = f.1.1 := by
      simpa [mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair] using
        congrArg (fun r : mckayWormaldPort k × mckayWormaldPort k => r.2) hxy
    have hef : e = f := by
      apply Subtype.ext
      apply Subtype.ext
      exact hport
    subst f
    rfl

/-- An unprescribed edge as the pair of its representative endpoint and that endpoint's mate. -/
def closeSwitchingTargetOutsideEndpointPair {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    closeSwitchingTargetOutsideChoice i j q →
      mckayWormaldPort k × mckayWormaldPort k := fun a =>
  (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a,
    q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a))

lemma closeSwitchingTargetOutsideEndpointPair_multiplicity_eq_zero {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (a : closeSwitchingTargetOutsideChoice i j q) :
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
        (closeSwitchingTargetOutsideEndpointPair q a).1.1
        (closeSwitchingTargetOutsideEndpointPair q a).2.1 = 0 := by
    simpa [closeSwitchingTargetOutsideEndpointPair] using
    (mckayWormaldUnprescribedPairingEdgeOccurrence_multiplicity_eq_zero
      (p := q) (R := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) a)

lemma closeSwitchingTargetOutsideEndpointPair_disjoint_from_added {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (e : closeSwitchingTargetAddedEdgeChoice q)
    (a : closeSwitchingTargetOutsideChoice i j q)
    (hKij : (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity
      i j ≠ 0) :
    e.1 ≠ (closeSwitchingTargetOutsideEndpointPair q a).1 ∧
      e.1 ≠ (closeSwitchingTargetOutsideEndpointPair q a).2 ∧
      q.1.1 e.1 ≠ (closeSwitchingTargetOutsideEndpointPair q a).1 ∧
      q.1.1 e.1 ≠ (closeSwitchingTargetOutsideEndpointPair q a).2 := by
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)
  let A := closeSwitchingTargetOutsideEndpointPair q a
  have hzero : K.multiplicity A.1.1 A.2.1 = 0 := by
    simpa [K, A, closeSwitchingTargetOutsideEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_multiplicity_eq_zero q a)
  have hKij' : K.multiplicity i j ≠ 0 := by
    simpa [K] using hKij
  have hmateA : q.1.1 A.2 = A.1 := by
    change q.1.1 (q.1.1 A.1) = A.1
    exact q.1.property.1 _
  have hfirst : e.1 ≠ A.1 := by
    intro h
    have hz : K.multiplicity i j = 0 := by
      have hz' := hzero
      have hA1 : A.1 = e.1 := h.symm
      have hA1cell : A.1.1 = e.1.1 :=
        congrArg (fun z : mckayWormaldPort k => z.1) hA1
      have hA2cell : (q.1.1 A.1).1 = (q.1.1 e.1).1 :=
        congrArg (fun z : mckayWormaldPort k => z.1)
          (congrArg q.1.1 hA1)
      change K.multiplicity A.1.1 (q.1.1 A.1).1 = 0 at hz'
      rw [hA1cell, hA2cell] at hz'
      simpa [e.2.1, e.2.2] using hz'
    exact hKij' hz
  have hsecond : e.1 ≠ A.2 := by
    intro h
    have hz : K.multiplicity j i = 0 := by
      have hz' := hzero
      have hA2 : A.2 = e.1 := h.symm
      have hA1 : A.1 = q.1.1 e.1 := by
        calc
          A.1 = q.1.1 A.2 := hmateA.symm
          _ = q.1.1 e.1 := congrArg q.1.1 hA2
      have hA1cell : A.1.1 = (q.1.1 e.1).1 :=
        congrArg (fun z : mckayWormaldPort k => z.1) hA1
      have hA2cell : (q.1.1 A.1).1 = e.1.1 := by
        calc
          (q.1.1 A.1).1 = (q.1.1 (q.1.1 e.1)).1 :=
            congrArg (fun z : mckayWormaldPort k => z.1)
              (congrArg q.1.1 hA1)
          _ = e.1.1 := congrArg (fun z : mckayWormaldPort k => z.1)
            (q.1.property.1 _)
      change K.multiplicity A.1.1 (q.1.1 A.1).1 = 0 at hz'
      rw [hA1cell, hA2cell] at hz'
      simpa [e.2.1, e.2.2] using hz'
    apply hKij'
    rw [K.multiplicity_comm]
    exact hz
  have hthird : q.1.1 e.1 ≠ A.1 := by
    intro h
    apply hsecond
    calc
      e.1 = q.1.1 (q.1.1 e.1) := (q.1.property.1 _).symm
      _ = q.1.1 A.1 := congrArg q.1.1 h
      _ = A.2 := rfl
  have hfourth : q.1.1 e.1 ≠ A.2 := by
    intro h
    apply hfirst
    calc
      e.1 = q.1.1 (q.1.1 e.1) := (q.1.property.1 _).symm
      _ = q.1.1 A.2 := congrArg q.1.1 h
      _ = A.1 := hmateA
  exact ⟨hfirst, hsecond, hthird, hfourth⟩

/-- The pair `closeSwitchingTargetOutsideEndpointPair q a`, reversed when `b = 1`. -/
def closeSwitchingTargetOrientedEndpointPair {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (a : closeSwitchingTargetOutsideChoice i j q) (b : Fin 2) :
    mckayWormaldPort k × mckayWormaldPort k :=
  if b = 0 then closeSwitchingTargetOutsideEndpointPair q a
  else (closeSwitchingTargetOutsideEndpointPair q a).swap

theorem mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientedEndpointPair_eq_pointMap
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    closeSwitchingTargetOrientedEndpointPair
        (mckayWormaldCloseSwitchingIncidenceTargetPairing z)
        (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z)
        (mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z) =
      (closeSwitchingPointMap z.1 1, closeSwitchingPointMap z.1 3) := by
  let P := closeSwitchingPointMap z.1
  let q := mckayWormaldCloseSwitchingIncidenceTargetPairing z
  let a := mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z
  let b := mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z
  have hP : Function.Injective P := by
    simpa [P] using Classical.choose z.2
  have hold : ∀ t, z.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingPointMap_oldPairLaw z.1
  have hqP1 : q.1.1 (P 1) = P 3 := by
    rw [mckayWormaldCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap z.1.1.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap z.1.1.1 P (P 1) :=
        closeSwitchingOnMap_apply z.1.1.1 P hP hold (P 1)
      _ = P (closeSwitchingNewIndex 1) :=
        closeSwitchingMateOnMap_apply z.1.1.1 P hP 1
      _ = P 3 := by rfl
  have ha :=
    mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence_spec
      hij hKsupport z
  have hspec :
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = P 1 ∨
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a =
          q.1.1 (P 1) := by
    simpa [a, P, q] using ha
  change closeSwitchingTargetOrientedEndpointPair q a b = (P 1, P 3)
  by_cases hs :
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a = P 1
  · have hb : b = 0 := by
      simp [b, mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation, a, P, hs]
    simp only [closeSwitchingTargetOrientedEndpointPair, ite_eq_left hb]
    change
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a,
        q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)) =
        (P 1, P 3)
    rw [hs, hqP1]
  · have ha2 :
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a =
          q.1.1 (P 1) := hspec.resolve_left hs
    have hqq : q.1.1 (q.1.1 (P 1)) = P 1 := q.1.property.1 _
    have hb : b ≠ 0 := by
      simp [b, mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation, a, P, hs]
    simp only [closeSwitchingTargetOrientedEndpointPair, hb]
    change
      (q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a),
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a) =
        (P 1, P 3)
    rw [ha2, hqq, hqP1]

theorem closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    Function.Injective
      (fun z : closeSwitchingTargetOutsideChoice i j q × Fin 2 =>
        (closeSwitchingTargetOrientedEndpointPair q z.1 z.2).1) := by
  let toOccurrence :
      closeSwitchingTargetOutsideChoice i j q →
        mckayWormaldPairingEdgeOccurrence q.1
    | Sum.inl ⟨v, x⟩ => Sum.inl ⟨v, x.1⟩
    | Sum.inr ⟨uv, x⟩ => Sum.inr ⟨uv, x.1⟩
  have hsource (a : closeSwitchingTargetOutsideChoice i j q) :
      mckayWormaldPairingEdgeOccurrenceSourcePoint (toOccurrence a) =
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a := by
    rcases a with a | a <;> rfl
  have hsource_inj :
      Function.Injective
        (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (p := q) (R := mckayWormaldMultigraphAdd H
            (closeSwitchingSingleEdge i j))) :=
    mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint_injective q
  have hne (a b : closeSwitchingTargetOutsideChoice i j q) :
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a ≠
        q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint b) := by
    intro hab
    apply (mckayWormaldPairingEdgeOccurrenceSourcePoint_ne_mate
      (p := q.1) (toOccurrence a) (toOccurrence b))
    calc
      mckayWormaldPairingEdgeOccurrenceSourcePoint (toOccurrence a) =
          mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a := hsource a
      _ = q.1.1
          (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint b) := hab
      _ = q.1.1
          (mckayWormaldPairingEdgeOccurrenceSourcePoint (toOccurrence b)) :=
        congrArg q.1.1 (hsource b).symm
  intro x y hxy
  rcases x with ⟨a, b⟩
  rcases y with ⟨a', b'⟩
  fin_cases b <;> fin_cases b'
  · have haa' :=
      hsource_inj (show
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a =
          mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a' by
        simpa [closeSwitchingTargetOrientedEndpointPair,
          closeSwitchingTargetOutsideEndpointPair] using hxy)
    subst a'
    rfl
  · exfalso
    apply hne a a'
    simpa [closeSwitchingTargetOrientedEndpointPair,
      closeSwitchingTargetOutsideEndpointPair] using hxy
  · exfalso
    apply hne a' a
    simpa [closeSwitchingTargetOrientedEndpointPair,
      closeSwitchingTargetOutsideEndpointPair] using hxy.symm
  · have hq :
      q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a) =
        q.1.1 (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a') := by
      simpa [closeSwitchingTargetOrientedEndpointPair,
        closeSwitchingTargetOutsideEndpointPair] using hxy
    have hsource' :
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a =
          mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a' :=
      (Function.Involutive.injective q.1.property.1) hq
    have haa' := hsource_inj hsource'
    subst a'
    rfl

lemma closeSwitchingTargetOutsideEndpointPair_mate {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (a : closeSwitchingTargetOutsideChoice i j q) :
    q.1.1 (closeSwitchingTargetOutsideEndpointPair q a).1 =
      (closeSwitchingTargetOutsideEndpointPair q a).2 := by
  rfl

lemma closeSwitchingTargetOutsideEndpointPair_mate_symm {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (a : closeSwitchingTargetOutsideChoice i j q) :
    q.1.1 (closeSwitchingTargetOutsideEndpointPair q a).2 =
      (closeSwitchingTargetOutsideEndpointPair q a).1 := by
  calc
    q.1.1 (closeSwitchingTargetOutsideEndpointPair q a).2 =
        q.1.1 (q.1.1 (closeSwitchingTargetOutsideEndpointPair q a).1) := by
      rw [closeSwitchingTargetOutsideEndpointPair_mate q a]
    _ = (closeSwitchingTargetOutsideEndpointPair q a).1 := q.1.property.1 _

lemma closeSwitchingTargetOrientedEndpointPair_mate {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (a : closeSwitchingTargetOutsideChoice i j q) (b : Fin 2) :
    q.1.1 (closeSwitchingTargetOrientedEndpointPair q a b).1 =
      (closeSwitchingTargetOrientedEndpointPair q a b).2 := by
  by_cases hb : b = 0
  · unfold closeSwitchingTargetOrientedEndpointPair
    rw [ite_eq_left hb]
    exact closeSwitchingTargetOutsideEndpointPair_mate q a
  · unfold closeSwitchingTargetOrientedEndpointPair
    rw [ite_eq_right hb]
    change q.1.1 (closeSwitchingTargetOutsideEndpointPair q a).2 =
      (closeSwitchingTargetOutsideEndpointPair q a).1
    exact closeSwitchingTargetOutsideEndpointPair_mate_symm q a

lemma closeSwitchingTargetOrientedEndpointPair_mate_symm {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (a : closeSwitchingTargetOutsideChoice i j q) (b : Fin 2) :
    q.1.1 (closeSwitchingTargetOrientedEndpointPair q a b).2 =
      (closeSwitchingTargetOrientedEndpointPair q a b).1 := by
  by_cases hb : b = 0
  · unfold closeSwitchingTargetOrientedEndpointPair
    rw [ite_eq_left hb]
    exact closeSwitchingTargetOutsideEndpointPair_mate_symm q a
  · unfold closeSwitchingTargetOrientedEndpointPair
    rw [ite_eq_right hb]
    change q.1.1 (closeSwitchingTargetOutsideEndpointPair q a).1 =
      (closeSwitchingTargetOutsideEndpointPair q a).2
    exact closeSwitchingTargetOutsideEndpointPair_mate q a

/-- The target-side data of an incidence used for McKay (1985) Lemma 3.4: the target pairing,
its new `ij` edge, and the outside edge with its orientation. -/
noncomputable def mckayWormaldCloseSwitchingIncidenceTargetChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingIncidence L H k i j) :
    Σ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
      closeSwitchingTargetChoice q :=
  ⟨mckayWormaldCloseSwitchingIncidenceTargetPairing z,
    ⟨mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice z,
      ⟨mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z,
        mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z⟩⟩⟩

theorem mckayWormaldCloseSwitchingIncidenceTargetChoice_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Function.Injective (fun z : mckayWormaldCloseSwitchingIncidence L H k i j =>
      mckayWormaldCloseSwitchingIncidenceTargetChoice hij hKsupport z) := by
  intro z w h
  have hSigma := Sigma.ext_iff.mp h
  let hq : mckayWormaldCloseSwitchingIncidenceTargetPairing z =
      mckayWormaldCloseSwitchingIncidenceTargetPairing w := hSigma.1
  let xz : closeSwitchingTargetChoice
      (mckayWormaldCloseSwitchingIncidenceTargetPairing z) :=
    ⟨mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice z,
      ⟨mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z,
        mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z⟩⟩
  let xw : closeSwitchingTargetChoice
      (mckayWormaldCloseSwitchingIncidenceTargetPairing w) :=
    ⟨mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice w,
      ⟨mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport w,
        mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport w⟩⟩
  let hchoiceCast :
      cast (congrArg closeSwitchingTargetChoice hq)
          xz = xw := by
    apply eq_of_heq
    exact (cast_heq_iff_heq (congrArg closeSwitchingTargetChoice hq) _ _).2 hSigma.2
  clear_value hchoiceCast hq
  clear hSigma
  have hcast_fields {q r : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k}
      (e : q = r) (x : closeSwitchingTargetChoice q) :
      (cast (congrArg closeSwitchingTargetChoice e) x).1.1 = x.1.1 ∧
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
            (cast (congrArg closeSwitchingTargetChoice e) x).2.1 =
          mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint x.2.1 ∧
        (cast (congrArg closeSwitchingTargetChoice e) x).2.2 = x.2.2 := by
    cases e
    have hx : cast (congrArg closeSwitchingTargetChoice (rfl : q = q)) x = x :=
      eq_of_heq ((cast_heq_iff_heq _ _ _).2 HEq.rfl)
    rw [hx]
    exact ⟨rfl, rfl, rfl⟩
  have he :
      (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice z).1 =
        (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice w).1 := by
    have he' := congrArg
      (fun x : closeSwitchingTargetChoice
          (mckayWormaldCloseSwitchingIncidenceTargetPairing w) => x.1.1) hchoiceCast
    calc
      (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice z).1 =
          (cast (congrArg closeSwitchingTargetChoice hq) xz).1.1 :=
        (hcast_fields hq xz).1.symm
      _ = xw.1.1 := he'
      _ = (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice w).1 := rfl
  have ha :
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z) =
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport w) := by
    have ha' := congrArg
      (fun x : closeSwitchingTargetChoice
          (mckayWormaldCloseSwitchingIncidenceTargetPairing w) =>
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint x.2.1) hchoiceCast
    calc
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z) =
          mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
            (cast (congrArg closeSwitchingTargetChoice hq) xz).2.1 :=
        (hcast_fields hq xz).2.1.symm
      _ = mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint xw.2.1 := ha'
      _ = mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport w) := rfl
  have hb :
      mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z =
        mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport w := by
    have hb' := congrArg
      (fun x : closeSwitchingTargetChoice
          (mckayWormaldCloseSwitchingIncidenceTargetPairing w) => x.2.2) hchoiceCast
    calc
      mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z =
          (cast (congrArg closeSwitchingTargetChoice hq) xz).2.2 :=
        (hcast_fields hq xz).2.2.symm
      _ = xw.2.2 := hb'
      _ = mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport w := rfl
  let Pz := closeSwitchingPointMap z.1
  let Pw := closeSwitchingPointMap w.1
  have hP0 : Pz 0 = Pw 0 := by
    calc
      Pz 0 =
          (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice z).1 := by
        symm
        simpa [Pz] using
          (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice_spec
            z)
      _ =
          (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice w).1 :=
        he
      _ = Pw 0 := by
        simpa [Pw] using
          (mckayWormaldCloseSwitchingIncidenceTargetAddedEdgeChoice_spec
            w)
  have htarget : (Pz 1, Pz 3) = (Pw 1, Pw 3) := by
    calc
      (Pz 1, Pz 3) =
          closeSwitchingTargetOrientedEndpointPair
            (mckayWormaldCloseSwitchingIncidenceTargetPairing z)
            (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z)
            (mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z) := by
        symm
        simpa [Pz] using
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientedEndpointPair_eq_pointMap
            hij hKsupport z)
      _ =
          closeSwitchingTargetOrientedEndpointPair
            (mckayWormaldCloseSwitchingIncidenceTargetPairing w)
            (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport w)
            (mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport w) := by
        let Sz := mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport z)
        let Sw := mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOccurrence hij hKsupport w)
        have hSz : Sz = Sw := by
          simpa [Sz, Sw] using ha
        have hqSz :
            (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 Sz =
              (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 Sw := by
          calc
            (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 Sz =
                (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 Sz := by
              exact congrArg
                (fun q : mckayWormaldGraphClass L
                    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k =>
                  q.1.1 Sz) hq
            _ = (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 Sw :=
              congrArg (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 hSz
        by_cases hbz :
            mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport z = 0
        · have hbw :
              mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport w = 0 := by
            rw [← hb]
            exact hbz
          simp only [closeSwitchingTargetOrientedEndpointPair, ite_eq_left hbz, ite_eq_left hbw]
          change (Sz,
              (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 Sz) =
            (Sw, (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 Sw)
          exact Prod.ext hSz hqSz
        · have hbw :
              mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientation hij hKsupport w ≠ 0 := by
            intro hbw
            apply hbz
            rw [hb]
            exact hbw
          simp only [closeSwitchingTargetOrientedEndpointPair, ite_eq_right hbz, ite_eq_right hbw]
          change ((mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 Sz, Sz) =
            ((mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 Sw, Sw)
          exact Prod.ext hqSz hSz
      _ = (Pw 1, Pw 3) := by
        simpa [Pw] using
          (mckayWormaldCloseSwitchingIncidenceTargetOutsideOrientedEndpointPair_eq_pointMap
            hij hKsupport w)
  have hP1 : Pz 1 = Pw 1 := congrArg Prod.fst htarget
  have hP3 : Pz 3 = Pw 3 := congrArg Prod.snd htarget
  have hqP0 (x : mckayWormaldCloseSwitchingIncidence L H k i j) :
      (mckayWormaldCloseSwitchingIncidenceTargetPairing x).1.1
          (closeSwitchingPointMap x.1 0) = closeSwitchingPointMap x.1 2 := by
    let P := closeSwitchingPointMap x.1
    have hP : Function.Injective P := by
      simpa [P] using Classical.choose x.2
    have hold : ∀ t, x.1.1.1.1 (P t) = P (closeSwitchingOldIndex t) := by
      simpa [P] using closeSwitchingPointMap_oldPairLaw x.1
    rw [mckayWormaldCloseSwitchingIncidenceTargetPairing_spec]
    calc
      (closeSwitchingOnMap x.1.1.1 P hP hold).1 (P 0) =
          closeSwitchingMateOnMap x.1.1.1 P (P 0) :=
        closeSwitchingOnMap_apply x.1.1.1 P hP hold (P 0)
      _ = P (closeSwitchingNewIndex 0) :=
        closeSwitchingMateOnMap_apply x.1.1.1 P hP 0
      _ = P 2 := by rfl
  have hP2 : Pz 2 = Pw 2 := by
    calc
      Pz 2 =
          (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (Pz 0) := by
        simpa [Pz] using (hqP0 z).symm
      _ =
          (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 (Pw 0) := by
        calc
          (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1.1 (Pz 0) =
              (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 (Pz 0) := by
            exact congrArg
              (fun q : mckayWormaldGraphClass L
                  (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k =>
                q.1.1 (Pz 0)) hq
          _ = (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 (Pw 0) :=
            congrArg (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1.1 hP0
      _ = Pw 2 := by
        simpa [Pw] using hqP0 w
  have hP : Pz = Pw := by
    funext t
    fin_cases t
    · exact hP0
    · exact hP1
    · exact hP2
    · exact hP3
  have hPz : Function.Injective Pz := by
    simpa [Pz] using Classical.choose z.2
  have holdz : ∀ t, z.1.1.1.1 (Pz t) = Pz (closeSwitchingOldIndex t) := by
    simpa [Pz] using closeSwitchingPointMap_oldPairLaw z.1
  obtain ⟨hPz', holdz', hqz⟩ :=
    closeSwitchingOnMap_swap_inverse z.1.1.1 Pz hPz holdz
  have hforwardz :
      closeSwitchingOnMap z.1.1.1 Pz hPz holdz =
        (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1 := by
    symm
    simpa [Pz] using
      (mckayWormaldCloseSwitchingIncidenceTargetPairing_spec z)
  have hsourcez :
      z.1.1.1 =
        closeSwitchingOnMap
          (closeSwitchingOnMap z.1.1.1 Pz hPz holdz)
          (closeSwitchingSwapEndpoints Pz) hPz' holdz' := hqz
  have hPw : Function.Injective Pw := by
    simpa [Pw] using Classical.choose w.2
  have holdw : ∀ t, w.1.1.1.1 (Pw t) = Pw (closeSwitchingOldIndex t) := by
    simpa [Pw] using closeSwitchingPointMap_oldPairLaw w.1
  obtain ⟨hPw', holdw', hqw⟩ :=
    closeSwitchingOnMap_swap_inverse w.1.1.1 Pw hPw holdw
  have hforwardw :
      closeSwitchingOnMap w.1.1.1 Pw hPw holdw =
        (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1 := by
    symm
    simpa [Pw] using
      (mckayWormaldCloseSwitchingIncidenceTargetPairing_spec w)
  have hsourcew :
      w.1.1.1 =
        closeSwitchingOnMap
          (closeSwitchingOnMap w.1.1.1 Pw hPw holdw)
          (closeSwitchingSwapEndpoints Pw) hPw' holdw' := hqw
  have hclose_congr
      {q r : FinitePairingOn (mckayWormaldPort k)}
      {P Q : Fin 4 → mckayWormaldPort k}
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
      closeSwitchingOnMap z.1.1.1 Pz hPz holdz =
        closeSwitchingOnMap w.1.1.1 Pw hPw holdw := by
    calc
      closeSwitchingOnMap z.1.1.1 Pz hPz holdz =
          (mckayWormaldCloseSwitchingIncidenceTargetPairing z).1 := hforwardz
      _ = (mckayWormaldCloseSwitchingIncidenceTargetPairing w).1 :=
        congrArg Subtype.val hq
      _ = closeSwitchingOnMap w.1.1.1 Pw hPw holdw := hforwardw.symm
  have houter :
      closeSwitchingOnMap
          (closeSwitchingOnMap z.1.1.1 Pz hPz holdz)
          (closeSwitchingSwapEndpoints Pz) hPz' holdz' =
        closeSwitchingOnMap
          (closeSwitchingOnMap w.1.1.1 Pw hPw holdw)
          (closeSwitchingSwapEndpoints Pw) hPw' holdw' := by
    have hPswap : closeSwitchingSwapEndpoints Pz = closeSwitchingSwapEndpoints Pw :=
      congrArg (fun P : Fin 4 → mckayWormaldPort k => closeSwitchingSwapEndpoints P) hP
    exact hclose_congr
      (q := closeSwitchingOnMap z.1.1.1 Pz hPz holdz)
      (r := closeSwitchingOnMap w.1.1.1 Pw hPw holdw)
      (P := closeSwitchingSwapEndpoints Pz)
      (Q := closeSwitchingSwapEndpoints Pw)
      (hqP := hPz') (hqold := holdz') (hrQ := hPw') (hrold := holdw')
      hinner hPswap
  have hsourcePairing : z.1.1.1 = w.1.1.1 := by
    calc
      z.1.1.1 =
          closeSwitchingOnMap
            (closeSwitchingOnMap z.1.1.1 Pz hPz holdz)
            (closeSwitchingSwapEndpoints Pz) hPz' holdz' := hsourcez
      _ =
          closeSwitchingOnMap
            (closeSwitchingOnMap w.1.1.1 Pw hPw holdw)
            (closeSwitchingSwapEndpoints Pw) hPw' holdw' := houter
      _ = w.1.1.1 := hsourcew.symm
  have hp : z.1.1 = w.1.1 := by
    apply Subtype.ext
    exact hsourcePairing
  have hres_transport {p r : mckayWormaldGraphClass L H k}
      (e : p = r)
      (x : mckayWormaldResidualCellPortFiber p i ×
        mckayWormaldResidualCellPortFiber p j)
      (y : mckayWormaldResidualCellPortFiber r i ×
        mckayWormaldResidualCellPortFiber r j)
      (hx : x.1.1.1 = y.1.1.1) (hy : x.2.1.1 = y.2.1.1) :
      HEq x y := by
    cases e
    apply heq_of_eq
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      exact hx
    · apply Subtype.ext
      apply Subtype.ext
      exact hy
  have hres : HEq z.1.2 w.1.2 := by
    apply hres_transport hp
    · simpa [Pz, Pw, closeSwitchingPointMap] using hP0
    · simpa [Pz, Pw, closeSwitchingPointMap] using hP2
  apply Subtype.ext
  exact Sigma.ext hp hres

/-- The cardinality of the target-side data of McKay (1985) Lemma 3.4, non-loop case. -/
theorem mckayWormaldCloseSwitchingIncidenceTargetChoice_sigma_card {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card (Σ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
      closeSwitchingTargetChoice q) =
      (H.multiplicity i j + 1) *
        Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) *
        (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) * 2 := by
  classical
  rw [Fintype.card_sigma]
  have hocc (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
      Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) =
        Fintype.card (mckayWormaldPort k) / 2 := by
    have h := pairingEdgeOccurrence_card_mul_two q.1
    omega
  calc
    (∑ q : mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
        Fintype.card (closeSwitchingTargetChoice q)) =
        ∑ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
          ((H.multiplicity i j + 1) *
            (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
              mckayWormaldMultigraphEdgeCount
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) * 2) := by
      apply Finset.sum_congr rfl
      intro q hq
      exact closeSwitchingTargetChoice_card i j hij q hKsupport
    _ = ∑ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
          ((H.multiplicity i j + 1) *
            (Fintype.card (mckayWormaldPort k) / 2 -
              mckayWormaldMultigraphEdgeCount
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) * 2) := by
      apply Finset.sum_congr rfl
      intro q hq
      rw [hocc q]
    _ = (H.multiplicity i j + 1) *
          Fintype.card (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) *
          (Fintype.card (mckayWormaldPort k) / 2 -
            mckayWormaldMultigraphEdgeCount
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) * 2 := by
      rw [Finset.sum_const, Finset.card_univ]
      ring

/-- McKay (1985) Lemma 3.4, non-loop case: `M ≤ 2 (μ_H(ij) + 1) (e(G) - e(H) - 1) N₂`, where `M`
is the number of incidences, `e(G)` half the number of ports and `N₂ = |𝒞(L, H + ij; k)|`. -/
theorem mckayWormaldCloseSwitchingIncidence_card_le_lemma34 {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) ≤
      2 * (H.multiplicity i j + 1) *
        (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount H - 1) *
        Fintype.card (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) := by
  calc
    Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) ≤
        Fintype.card (Σ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k,
          closeSwitchingTargetChoice q) :=
      Fintype.card_le_of_injective
        (fun z => mckayWormaldCloseSwitchingIncidenceTargetChoice
          hij hKsupport z)
        (mckayWormaldCloseSwitchingIncidenceTargetChoice_injective
          hij hKsupport)
    _ = (H.multiplicity i j + 1) *
          Fintype.card (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) *
          (Fintype.card (mckayWormaldPort k) / 2 -
            mckayWormaldMultigraphEdgeCount
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) * 2 :=
      mckayWormaldCloseSwitchingIncidenceTargetChoice_sigma_card hij hKsupport
    _ = 2 * (H.multiplicity i j + 1) *
          (Fintype.card (mckayWormaldPort k) / 2 -
            mckayWormaldMultigraphEdgeCount H - 1) *
          Fintype.card (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) := by
      rw [mckayWormaldMultigraphEdgeCount_add,
        mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hij,
        Nat.sub_add_eq]
      ring

/-- The four endpoints of a reverse loop switching: the oriented loop edge at `i`, then the
oriented outside edge. -/
def mckayWormaldLoopCloseSwitchingTargetPointMap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetChoice i q) :
    Fin 4 → mckayWormaldPort k :=
  ![(mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2.2).1,
    (mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1 z.2.2).2,
    (closeSwitchingTargetOrientedEndpointPair q z.2.1.1 z.2.1.2).1,
    (closeSwitchingTargetOrientedEndpointPair q z.2.1.1 z.2.1.2).2]

lemma mckayWormaldLoopCloseSwitchingTargetPointMap_oldPairLaw {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetChoice i q) :
    ∀ t, q.1.1
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z t) =
      mckayWormaldLoopCloseSwitchingTargetPointMap q z
        (closeSwitchingOldIndex t) := by
  intro t
  fin_cases t
  · exact mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate q z.1 z.2.2
  · exact mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_mate_symm q z.1 z.2.2
  · change q.1.1
        (closeSwitchingTargetOrientedEndpointPair q z.2.1.1 z.2.1.2).1 =
      (closeSwitchingTargetOrientedEndpointPair q z.2.1.1 z.2.1.2).2
    exact closeSwitchingTargetOrientedEndpointPair_mate q z.2.1.1 z.2.1.2
  · change q.1.1
        (closeSwitchingTargetOrientedEndpointPair q z.2.1.1 z.2.1.2).2 =
      (closeSwitchingTargetOrientedEndpointPair q z.2.1.1 z.2.1.2).1
    exact closeSwitchingTargetOrientedEndpointPair_mate_symm q z.2.1.1 z.2.1.2

theorem mckayWormaldLoopCloseSwitchingTargetPointMap_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetChoice i q) :
    Function.Injective (mckayWormaldLoopCloseSwitchingTargetPointMap q z) := by
  let P := mckayWormaldLoopCloseSwitchingTargetPointMap q z
  let e : closeSwitchingTargetAddedEdgeChoice q := z.1.1
  let a : closeSwitchingTargetOutsideChoice i i q := z.2.1.1
  let A := closeSwitchingTargetOutsideEndpointPair q a
  have hKii :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)).multiplicity i i ≠ 0 := by
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge]
  have hdisj := closeSwitchingTargetOutsideEndpointPair_disjoint_from_added
    q e a hKii
  have houtside : A.1 ≠ A.2 := by
    simpa [A, a, closeSwitchingTargetOutsideEndpointPair] using
      (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint_ne_mate
        (p := q) (R := mckayWormaldMultigraphAdd H
          (closeSwitchingSingleEdge i i)) a)
  have hP01 : P 0 ≠ P 1 := by
    by_cases hc : z.2.2 = 0
    · simpa [P, e, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using
        (q.1.property.2 e.1).symm
    · simpa [P, e, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using
        (q.1.property.2 e.1)
  have hP23 : P 2 ≠ P 3 := by
    by_cases hb : z.2.1.2 = 0
    · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using houtside
    · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using houtside.symm
  have hP02 : P 0 ≠ P 2 := by
    by_cases hb : z.2.1.2 = 0
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.1
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.1
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.1
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.2
  have hP03 : P 0 ≠ P 3 := by
    by_cases hb : z.2.1.2 = 0
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.1
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.2
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.1
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.1
  have hP12 : P 1 ≠ P 2 := by
    by_cases hb : z.2.1.2 = 0
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.1
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.1
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.2
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.1
  have hP13 : P 1 ≠ P 3 := by
    by_cases hb : z.2.1.2 = 0
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.2
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.1
    · by_cases hc : z.2.2 = 0
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.2.2.1
      · simpa [P, e, a, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair,
          closeSwitchingTargetOrientedEndpointPair, hb, hc] using hdisj.1
  intro x y hxy
  fin_cases x <;> fin_cases y
  · rfl
  · exact False.elim (hP01 hxy)
  · exact False.elim (hP02 hxy)
  · exact False.elim (hP03 hxy)
  · exact False.elim (hP01 hxy.symm)
  · rfl
  · exact False.elim (hP12 hxy)
  · exact False.elim (hP13 hxy)
  · exact False.elim (hP02 hxy.symm)
  · exact False.elim (hP12 hxy.symm)
  · rfl
  · exact False.elim (hP23 hxy)
  · exact False.elim (hP03 hxy.symm)
  · exact False.elim (hP13 hxy.symm)
  · exact False.elim (hP23 hxy.symm)
  · rfl

/-- The reverse loop switchings from `q` that are safe: the four endpoints are distinct, the two
outside cells differ from `i` and from each other, and both new pairs `(P 0, P 2)` and
`(P 1, P 3)` are outside `L` and absent from `q`. -/
def mckayWormaldLoopCloseSwitchingTargetSafeChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :=
  {z : mckayWormaldLoopCloseSwitchingTargetChoice i q //
    Function.Injective (mckayWormaldLoopCloseSwitchingTargetPointMap q z) ∧
      (mckayWormaldLoopCloseSwitchingTargetPointMap q z 2).1 ≠ i ∧
      (mckayWormaldLoopCloseSwitchingTargetPointMap q z 3).1 ≠ i ∧
      (mckayWormaldLoopCloseSwitchingTargetPointMap q z 2).1 ≠
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 3).1 ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 0).1
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 2).1 ∧
      ¬ L.Adj
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 1).1
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 3).1 ∧
      mckayWormaldCellMultiplicity k q.1
          (mckayWormaldLoopCloseSwitchingTargetPointMap q z 0).1
          (mckayWormaldLoopCloseSwitchingTargetPointMap q z 2).1 = 0 ∧
      mckayWormaldCellMultiplicity k q.1
          (mckayWormaldLoopCloseSwitchingTargetPointMap q z 1).1
          (mckayWormaldLoopCloseSwitchingTargetPointMap q z 3).1 = 0}

noncomputable instance mckayWormaldLoopCloseSwitchingTargetSafeChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    Fintype (mckayWormaldLoopCloseSwitchingTargetSafeChoice q) := by
  unfold mckayWormaldLoopCloseSwitchingTargetSafeChoice
  infer_instance

theorem mckayWormaldLoopCloseSwitchingTargetCellCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) :
    Fintype.card
        {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
          (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = i ∨
          (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = i} ≤
      4 * mckayWormaldDegreeMaximum k := by
  let Z := (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩
  change Fintype.card {z : Z // (P z 2).1 = i ∨ (P z 3).1 = i} ≤
    4 * mckayWormaldDegreeMaximum k
  have hP2_injective : Function.Injective (fun z : Z => (P z 2, z.2)) := by
    intro z w h
    change (P z 2, z.2) = (P w 2, w.2) at h
    have hport : P z 2 = P w 2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.1) h
    have hc : z.2 = w.2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.2) h
    have hz : z.1 = w.1 := by
      apply closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective q
      exact hport
    exact Prod.ext (by simp [hz]) hc
  have hP3mate (z : Z) : q.1.1 (P z 3) = P z 2 := by
    change q.1.1
        (closeSwitchingTargetOrientedEndpointPair q z.1.1 z.1.2).2 =
      (closeSwitchingTargetOrientedEndpointPair q z.1.1 z.1.2).1
    exact closeSwitchingTargetOrientedEndpointPair_mate_symm q z.1.1 z.1.2
  have hP3_injective : Function.Injective (fun z : Z => (P z 3, z.2)) := by
    intro z w h
    change (P z 3, z.2) = (P w 3, w.2) at h
    have hport : P z 3 = P w 3 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.1) h
    have hc : z.2 = w.2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.2) h
    apply hP2_injective
    apply Prod.ext
    · calc
        P z 2 = q.1.1 (P z 3) := (hP3mate z).symm
        _ = q.1.1 (P w 3) := congrArg q.1.1 hport
        _ = P w 2 := hP3mate w
    · exact hc
  let f2 : {z : Z // (P z 2).1 = i} →
      Fin 2 × {y : mckayWormaldPort k // y.1 = i} := fun z =>
    ⟨z.1.2, ⟨P z.1 2, z.2⟩⟩
  let f3 : {z : Z // (P z 3).1 = i} →
      Fin 2 × {y : mckayWormaldPort k // y.1 = i} := fun z =>
    ⟨z.1.2, ⟨P z.1 3, z.2⟩⟩
  have hf2 : Function.Injective f2 := by
    intro z w h
    apply Subtype.ext
    apply hP2_injective
    apply Prod.ext
    · exact congrArg (fun r : Fin 2 × {y : mckayWormaldPort k // y.1 = i} => r.2.1) h
    · exact congrArg Prod.fst h
  have hf3 : Function.Injective f3 := by
    intro z w h
    apply Subtype.ext
    apply hP3_injective
    apply Prod.ext
    · exact congrArg (fun r : Fin 2 × {y : mckayWormaldPort k // y.1 = i} => r.2.1) h
    · exact congrArg Prod.fst h
  have hcell : Fintype.card {y : mckayWormaldPort k // y.1 = i} = k i := by
    simpa using (Fintype.card_congr (mckayWormaldPortCellEquiv k i)).symm
  have h2 : Fintype.card {z : Z // (P z 2).1 = i} ≤ 2 * k i := by
    calc
      Fintype.card {z : Z // (P z 2).1 = i} ≤
          Fintype.card (Fin 2 × {y : mckayWormaldPort k // y.1 = i}) :=
        Fintype.card_le_of_injective f2 hf2
      _ = 2 * k i := by
        rw [Fintype.card_prod, Fintype.card_fin, hcell]
  have h3 : Fintype.card {z : Z // (P z 3).1 = i} ≤ 2 * k i := by
    calc
      Fintype.card {z : Z // (P z 3).1 = i} ≤
          Fintype.card (Fin 2 × {y : mckayWormaldPort k // y.1 = i}) :=
        Fintype.card_le_of_injective f3 hf3
      _ = 2 * k i := by
        rw [Fintype.card_prod, Fintype.card_fin, hcell]
  calc
    Fintype.card {z : Z // (P z 2).1 = i ∨ (P z 3).1 = i} ≤
        Fintype.card {z : Z // (P z 2).1 = i} +
          Fintype.card {z : Z // (P z 3).1 = i} :=
      Fintype.card_subtype_or _ _
    _ ≤ 2 * k i + 2 * k i := Nat.add_le_add h2 h3
    _ ≤ 4 * mckayWormaldDegreeMaximum k := by
      have hki := mckayWormaldDegree_le_maximum k i
      omega

theorem mckayWormaldLoopCloseSwitchingTargetSupportCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) :
    Fintype.card
        {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
          L.Adj
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∨
          L.Adj
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1} ≤
      4 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L := by
  let Z := (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩
  change Fintype.card {z : Z //
      L.Adj (P z 0).1 (P z 2).1 ∨ L.Adj (P z 1).1 (P z 3).1} ≤
    4 * mckayWormaldDegreeMaximum k *
      mckayWormaldSupportDegreeMaximum L
  have hP0 (z : Z) : (P z 0).1 = i := by
    by_cases hc : z.2 = 0
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.1
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.2
  have hP1 (z : Z) : (P z 1).1 = i := by
    by_cases hc : z.2 = 0
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.2
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.1
  have hP2_injective : Function.Injective (fun z : Z => (P z 2, z.2)) := by
    intro z w h
    change (P z 2, z.2) = (P w 2, w.2) at h
    have hport : P z 2 = P w 2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.1) h
    have hc : z.2 = w.2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.2) h
    have hz : z.1 = w.1 := by
      apply closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective q
      exact hport
    exact Prod.ext (by simp [hz]) hc
  have hP3mate (z : Z) : q.1.1 (P z 3) = P z 2 := by
    change q.1.1
        (closeSwitchingTargetOrientedEndpointPair q z.1.1 z.1.2).2 =
      (closeSwitchingTargetOrientedEndpointPair q z.1.1 z.1.2).1
    exact closeSwitchingTargetOrientedEndpointPair_mate_symm q z.1.1 z.1.2
  have hP3_injective : Function.Injective (fun z : Z => (P z 3, z.2)) := by
    intro z w h
    change (P z 3, z.2) = (P w 3, w.2) at h
    have hport : P z 3 = P w 3 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.1) h
    have hc : z.2 = w.2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.2) h
    apply hP2_injective
    apply Prod.ext
    · calc
        P z 2 = q.1.1 (P z 3) := (hP3mate z).symm
        _ = q.1.1 (P w 3) := congrArg q.1.1 hport
        _ = P w 2 := hP3mate w
    · exact hc
  let N := {u : Fin n // L.Adj i u}
  let X : N → Type := fun u =>
    {x : mckayWormaldPort k // x.1 = u.1}
  let f2 : {z : Z // L.Adj i (P z 2).1} →
      Fin 2 × (Σ u : N, X u) := fun z =>
    ⟨z.1.2, ⟨⟨(P z.1 2).1, z.2⟩, ⟨P z.1 2, rfl⟩⟩⟩
  let f3 : {z : Z // L.Adj i (P z 3).1} →
      Fin 2 × (Σ u : N, X u) := fun z =>
    ⟨z.1.2, ⟨⟨(P z.1 3).1, z.2⟩, ⟨P z.1 3, rfl⟩⟩⟩
  have hf2 : Function.Injective f2 := by
    intro z w h
    apply Subtype.ext
    apply hP2_injective
    apply Prod.ext
    · exact congrArg (fun r : Fin 2 × (Σ u : N, X u) => r.2.2.1) h
    · exact congrArg Prod.fst h
  have hf3 : Function.Injective f3 := by
    intro z w h
    apply Subtype.ext
    apply hP3_injective
    apply Prod.ext
    · exact congrArg (fun r : Fin 2 × (Σ u : N, X u) => r.2.2.1) h
    · exact congrArg Prod.fst h
  have hX (u : N) : Fintype.card (X u) = k u.1 := by
    simpa [X] using
      (Fintype.card_congr (mckayWormaldPortCellEquiv k u.1)).symm
  have hN : Fintype.card N ≤ mckayWormaldSupportDegreeMaximum L := by
    have hdegree := mckayWormaldSupportDegree_le_maximum L i
    have hdegree' : Fintype.card N + 1 ≤
        mckayWormaldSupportDegreeMaximum L := by
      simpa [N, mckayWormaldSupportDegree] using hdegree
    omega
  have hA2 : Fintype.card {z : Z // L.Adj i (P z 2).1} ≤
      2 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L := by
    calc
      Fintype.card {z : Z // L.Adj i (P z 2).1} ≤
          Fintype.card (Fin 2 × (Σ u : N, X u)) :=
        Fintype.card_le_of_injective f2 hf2
      _ = 2 * ∑ u : N, Fintype.card (X u) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
      _ ≤ 2 * ∑ u : N, mckayWormaldDegreeMaximum k := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro u hu
        rw [hX u]
        exact mckayWormaldDegree_le_maximum k u.1
      _ = 2 * (Fintype.card N * mckayWormaldDegreeMaximum k) := by
        simp
      _ ≤ 2 * (mckayWormaldSupportDegreeMaximum L *
          mckayWormaldDegreeMaximum k) := by
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hN)
      _ = 2 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L := by ring
  have hA3 : Fintype.card {z : Z // L.Adj i (P z 3).1} ≤
      2 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L := by
    calc
      Fintype.card {z : Z // L.Adj i (P z 3).1} ≤
          Fintype.card (Fin 2 × (Σ u : N, X u)) :=
        Fintype.card_le_of_injective f3 hf3
      _ = 2 * ∑ u : N, Fintype.card (X u) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
      _ ≤ 2 * ∑ u : N, mckayWormaldDegreeMaximum k := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro u hu
        rw [hX u]
        exact mckayWormaldDegree_le_maximum k u.1
      _ = 2 * (Fintype.card N * mckayWormaldDegreeMaximum k) := by
        simp
      _ ≤ 2 * (mckayWormaldSupportDegreeMaximum L *
          mckayWormaldDegreeMaximum k) := by
        exact Nat.mul_le_mul_left 2 (Nat.mul_le_mul_right _ hN)
      _ = 2 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L := by ring
  have hA2' : Fintype.card {z : Z //
      L.Adj (P z 0).1 (P z 2).1} ≤
      2 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L := by
    simpa [hP0] using hA2
  have hA3' : Fintype.card {z : Z //
      L.Adj (P z 1).1 (P z 3).1} ≤
      2 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L := by
    simpa [hP1] using hA3
  calc
    Fintype.card {z : Z //
        L.Adj (P z 0).1 (P z 2).1 ∨ L.Adj (P z 1).1 (P z 3).1} ≤
        Fintype.card {z : Z // L.Adj (P z 0).1 (P z 2).1} +
          Fintype.card {z : Z // L.Adj (P z 1).1 (P z 3).1} :=
      Fintype.card_subtype_or _ _
    _ ≤ 2 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L +
        2 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L :=
      Nat.add_le_add hA2' hA3'
    _ = 4 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L := by ring

theorem mckayWormaldLoopCloseSwitchingTargetPreexistingCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) :
    Fintype.card
        {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
          mckayWormaldCellMultiplicity k q.1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ 0 ∨
          mckayWormaldCellMultiplicity k q.1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ 0} ≤
      4 * (mckayWormaldDegreeMaximum k) ^ 2 := by
  let Z := (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩
  let M0 : Z → Prop := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 0).1 (P z 2).1 ≠ 0
  let M1 : Z → Prop := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 1).1 (P z 3).1 ≠ 0
  change Fintype.card {z : Z // M0 z ∨ M1 z} ≤
    4 * (mckayWormaldDegreeMaximum k) ^ 2
  have hP2_injective : Function.Injective (fun z : Z => (P z 2, z.2)) := by
    intro z w h
    change (P z 2, z.2) = (P w 2, w.2) at h
    have hport : P z 2 = P w 2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.1) h
    have hc : z.2 = w.2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.2) h
    have hz : z.1 = w.1 := by
      apply closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective q
      exact hport
    exact Prod.ext (by simp [hz]) hc
  have hP3mate (z : Z) : q.1.1 (P z 3) = P z 2 := by
    change q.1.1
        (closeSwitchingTargetOrientedEndpointPair q z.1.1 z.1.2).2 =
      (closeSwitchingTargetOrientedEndpointPair q z.1.1 z.1.2).1
    exact closeSwitchingTargetOrientedEndpointPair_mate_symm q z.1.1 z.1.2
  have hP3_injective : Function.Injective (fun z : Z => (P z 3, z.2)) := by
    intro z w h
    change (P z 3, z.2) = (P w 3, w.2) at h
    have hport : P z 3 = P w 3 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.1) h
    have hc : z.2 = w.2 :=
      congrArg (fun r : mckayWormaldPort k × Fin 2 => r.2) h
    apply hP2_injective
    apply Prod.ext
    · calc
        P z 2 = q.1.1 (P z 3) := (hP3mate z).symm
        _ = q.1.1 (P w 3) := congrArg q.1.1 hport
        _ = P w 2 := hP3mate w
    · exact hc
  let Y := {y : mckayWormaldPort k // y.1 = i}
  let W : Y → Type := fun y =>
    {x : mckayWormaldPort k // x.1 = (q.1.1 y.1).1}
  let f0 : {z : Z // M0 z} → Fin 2 × (Σ y : Y, W y) := fun z => by
    have hP0 : (P z.1 0).1 = i := by
      by_cases hc : z.1.2 = 0
      · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.1
      · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.2
    have hmult :
        mckayWormaldCellMultiplicity k q.1 (P z.1 0).1 (P z.1 2).1 ≠ 0 := by
      simpa [M0] using z.2
    rw [hP0] at hmult
    have hpos : 0 < Fintype.card
        (mckayWormaldCellPairFiber k q.1 i (P z.1 2).1) := by
      simpa [M0, mckayWormaldCellMultiplicity] using Nat.pos_of_ne_zero hmult
    let w : mckayWormaldCellPairFiber k q.1 i (P z.1 2).1 :=
      Classical.choice (Fintype.card_pos_iff.mp hpos)
    refine ⟨z.1.2, ⟨⟨w.1, w.2.1⟩, ⟨P z.1 2, ?_⟩⟩⟩
    simpa using w.2.2.symm
  let f1 : {z : Z // M1 z} → Fin 2 × (Σ y : Y, W y) := fun z => by
    have hP1 : (P z.1 1).1 = i := by
      by_cases hc : z.1.2 = 0
      · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.2
      · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
          mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using e.1.2.1
    have hmult :
        mckayWormaldCellMultiplicity k q.1 (P z.1 1).1 (P z.1 3).1 ≠ 0 := by
      simpa [M1] using z.2
    rw [hP1] at hmult
    have hpos : 0 < Fintype.card
        (mckayWormaldCellPairFiber k q.1 i (P z.1 3).1) := by
      simpa [M1, mckayWormaldCellMultiplicity] using Nat.pos_of_ne_zero hmult
    let w : mckayWormaldCellPairFiber k q.1 i (P z.1 3).1 :=
      Classical.choice (Fintype.card_pos_iff.mp hpos)
    refine ⟨z.1.2, ⟨⟨w.1, w.2.1⟩, ⟨P z.1 3, ?_⟩⟩⟩
    simpa using w.2.2.symm
  have hf0 : Function.Injective f0 := by
    intro z w h
    apply Subtype.ext
    apply hP2_injective
    apply Prod.ext
    · simpa [f0] using
        congrArg (fun r : Fin 2 × (Σ y : Y, W y) => r.2.2.1) h
    · exact congrArg Prod.fst h
  have hf1 : Function.Injective f1 := by
    intro z w h
    apply Subtype.ext
    apply hP3_injective
    apply Prod.ext
    · simpa [f1] using
        congrArg (fun r : Fin 2 × (Σ y : Y, W y) => r.2.2.1) h
    · exact congrArg Prod.fst h
  have hY : Fintype.card Y = k i := by
    simpa [Y] using (Fintype.card_congr (mckayWormaldPortCellEquiv k i)).symm
  have hW (y : Y) : Fintype.card (W y) = k (q.1.1 y.1).1 := by
    simpa [W] using
      (Fintype.card_congr
        (mckayWormaldPortCellEquiv k (q.1.1 y.1).1)).symm
  have hki : k i ≤ mckayWormaldDegreeMaximum k :=
    mckayWormaldDegree_le_maximum k i
  have hA0 : Fintype.card {z : Z // M0 z} ≤
      2 * (mckayWormaldDegreeMaximum k) ^ 2 := by
    calc
      Fintype.card {z : Z // M0 z} ≤
          Fintype.card (Fin 2 × (Σ y : Y, W y)) :=
        Fintype.card_le_of_injective f0 hf0
      _ = 2 * ∑ y : Y, Fintype.card (W y) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
      _ ≤ 2 * ∑ y : Y, mckayWormaldDegreeMaximum k := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro y hy
        rw [hW y]
        exact mckayWormaldDegree_le_maximum k (q.1.1 y.1).1
      _ = 2 * (Fintype.card Y * mckayWormaldDegreeMaximum k) := by
        simp
      _ = 2 * (k i * mckayWormaldDegreeMaximum k) := by
        rw [hY]
      _ ≤ 2 * (mckayWormaldDegreeMaximum k) ^ 2 := by
        simpa [pow_two] using
          (Nat.mul_le_mul_left 2
            (Nat.mul_le_mul_right (mckayWormaldDegreeMaximum k) hki))
  have hA1 : Fintype.card {z : Z // M1 z} ≤
      2 * (mckayWormaldDegreeMaximum k) ^ 2 := by
    calc
      Fintype.card {z : Z // M1 z} ≤
          Fintype.card (Fin 2 × (Σ y : Y, W y)) :=
        Fintype.card_le_of_injective f1 hf1
      _ = 2 * ∑ y : Y, Fintype.card (W y) := by
        rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_sigma]
      _ ≤ 2 * ∑ y : Y, mckayWormaldDegreeMaximum k := by
        apply Nat.mul_le_mul_left
        apply Finset.sum_le_sum
        intro y hy
        rw [hW y]
        exact mckayWormaldDegree_le_maximum k (q.1.1 y.1).1
      _ = 2 * (Fintype.card Y * mckayWormaldDegreeMaximum k) := by
        simp
      _ = 2 * (k i * mckayWormaldDegreeMaximum k) := by
        rw [hY]
      _ ≤ 2 * (mckayWormaldDegreeMaximum k) ^ 2 := by
        simpa [pow_two] using
          (Nat.mul_le_mul_left 2
            (Nat.mul_le_mul_right (mckayWormaldDegreeMaximum k) hki))
  calc
    Fintype.card {z : Z // M0 z ∨ M1 z} ≤
        Fintype.card {z : Z // M0 z} + Fintype.card {z : Z // M1 z} :=
      Fintype.card_subtype_or _ _
    _ ≤ 2 * (mckayWormaldDegreeMaximum k) ^ 2 +
          2 * (mckayWormaldDegreeMaximum k) ^ 2 := Nat.add_le_add hA0 hA1
    _ = 4 * (mckayWormaldDegreeMaximum k) ^ 2 := by ring

set_option maxHeartbeats 1000000 in
theorem mckayWormaldLoopCloseSwitchingTargetSafeOutsideChoice_card_ge {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (e : mckayWormaldLoopPairOccurrence k q.1 i) :
    4 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) -
        (4 * mckayWormaldDegreeMaximum k +
          4 * (mckayWormaldDegreeMaximum k) ^ 2 +
          4 * mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L) ≤
      Fintype.card
        {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
          Function.Injective
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩) ∧
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ i ∧
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ i ∧
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
            ¬ L.Adj
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
            mckayWormaldCellMultiplicity k q.1
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
            mckayWormaldCellMultiplicity k q.1
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
  let Z := (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩
  let E : Z → Prop := fun z =>
    (P z 2).1 = i ∨ (P z 3).1 = i
  let S : Z → Prop := fun z =>
    L.Adj (P z 0).1 (P z 2).1 ∨ L.Adj (P z 1).1 (P z 3).1
  let C : Z → Prop := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 0).1 (P z 2).1 ≠ 0 ∨
      mckayWormaldCellMultiplicity k q.1 (P z 1).1 (P z 3).1 ≠ 0
  let Safe : Z → Prop := fun z =>
    Function.Injective (P z) ∧
      (P z 2).1 ≠ i ∧
      (P z 3).1 ≠ i ∧
      (P z 2).1 ≠ (P z 3).1 ∧
      ¬ L.Adj (P z 0).1 (P z 2).1 ∧
      ¬ L.Adj (P z 1).1 (P z 3).1 ∧
      mckayWormaldCellMultiplicity k q.1 (P z 0).1 (P z 2).1 = 0 ∧
      mckayWormaldCellMultiplicity k q.1 (P z 1).1 (P z 3).1 = 0
  change 4 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) -
        (4 * mckayWormaldDegreeMaximum k +
          4 * (mckayWormaldDegreeMaximum k) ^ 2 +
          4 * mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L) ≤
      Fintype.card {z : Z // Safe z}
  have hI (z : Z) : Function.Injective (P z) := by
    simpa [P] using
      (mckayWormaldLoopCloseSwitchingTargetPointMap_injective q ⟨e, z⟩)
  have hP23 (z : Z) : (P z 2).1 ≠ (P z 3).1 := by
    rcases z with ⟨⟨a, b⟩, c⟩
    fin_cases b
    · change
        (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1 ≠
          (q.1.1
            (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)).1
      exact mckayWormaldUnprescribedPairingEdgeOccurrence_cell_ne
        (p := q) a
    · change
        (q.1.1
            (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a)).1 ≠
          (mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint a).1
      exact (mckayWormaldUnprescribedPairingEdgeOccurrence_cell_ne
        (p := q) a).symm
  have hU (z : Z) (hz : ¬ Safe z) : E z ∨ S z ∨ C z := by
    by_cases hE : E z
    · exact Or.inl hE
    by_cases hS : S z
    · exact Or.inr (Or.inl hS)
    by_cases hC : C z
    · exact Or.inr (Or.inr hC)
    exfalso
    apply hz
    refine ⟨hI z, ?_, ?_, hP23 z, ?_, ?_, ?_, ?_⟩
    · intro h
      exact hE (Or.inl h)
    · intro h
      exact hE (Or.inr h)
    · intro h
      exact hS (Or.inl h)
    · intro h
      exact hS (Or.inr h)
    · exact not_ne_iff.mp (fun h => hC (Or.inl h))
    · exact not_ne_iff.mp (fun h => hC (Or.inr h))
  let U : Z → Prop := fun z => ¬ Safe z
  let f : {z : Z // U z} → {z : Z // E z ∨ S z ∨ C z} := fun z =>
    ⟨z.1, hU z.1 z.2⟩
  have hf : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    exact congrArg (fun r : {z : Z // E z ∨ S z ∨ C z} => r.1) h
  have hunion : Fintype.card {z : Z // E z ∨ S z ∨ C z} ≤
      Fintype.card {z : Z // E z} +
        Fintype.card {z : Z // S z} +
          Fintype.card {z : Z // C z} := by
    calc
      Fintype.card {z : Z // E z ∨ S z ∨ C z} ≤
          Fintype.card {z : Z // E z ∨ S z} +
            Fintype.card {z : Z // C z} := by
        simpa [or_assoc] using
          (Fintype.card_subtype_or (fun z : Z => E z ∨ S z) C)
      _ ≤ (Fintype.card {z : Z // E z} +
            Fintype.card {z : Z // S z}) +
          Fintype.card {z : Z // C z} := by
        exact Nat.add_le_add_right (Fintype.card_subtype_or E S) _
      _ = Fintype.card {z : Z // E z} +
          Fintype.card {z : Z // S z} +
            Fintype.card {z : Z // C z} := by ring
  have hE : Fintype.card {z : Z // E z} ≤
    4 * mckayWormaldDegreeMaximum k := by
    simpa [Z, E, P] using
      (mckayWormaldLoopCloseSwitchingTargetCellCollision_card_le q e)
  have hS : Fintype.card {z : Z // S z} ≤
      4 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L := by
    simpa [Z, S, P] using
      (mckayWormaldLoopCloseSwitchingTargetSupportCollision_card_le q e)
  have hC : Fintype.card {z : Z // C z} ≤
      4 * (mckayWormaldDegreeMaximum k) ^ 2 := by
    simpa [Z, C, P] using
      (mckayWormaldLoopCloseSwitchingTargetPreexistingCollision_card_le q e)
  have hunsafe : Fintype.card {z : Z // U z} ≤
      4 * mckayWormaldDegreeMaximum k +
        4 * (mckayWormaldDegreeMaximum k) ^ 2 +
        4 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L := by
    calc
      Fintype.card {z : Z // U z} ≤
          Fintype.card {z : Z // E z ∨ S z ∨ C z} :=
        Fintype.card_le_of_injective f hf
      _ ≤ Fintype.card {z : Z // E z} +
          Fintype.card {z : Z // S z} +
            Fintype.card {z : Z // C z} := hunion
      _ ≤ 4 * mckayWormaldDegreeMaximum k +
          4 * (mckayWormaldDegreeMaximum k) ^ 2 +
          4 * mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L := by
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using
          (Nat.add_le_add (Nat.add_le_add hE hS) hC)
  have hZ : Fintype.card Z =
      4 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) := by
    change Fintype.card
      ((closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2) = _
    rw [Fintype.card_prod, Fintype.card_prod, Fintype.card_fin,
      mckayWormaldLoopCloseSwitchingTargetOutsideChoice_card q
        hKsupport]
    ring
  have hcomp : Fintype.card {z : Z // U z} =
      Fintype.card Z - Fintype.card {z : Z // Safe z} := by
    change Fintype.card {z : Z // ¬ Safe z} =
      Fintype.card Z - Fintype.card {z : Z // Safe z}
    exact Fintype.card_subtype_compl (α := Z) (fun z : Z => Safe z)
  have hsafe_le : Fintype.card {z : Z // Safe z} ≤ Fintype.card Z :=
    Fintype.card_subtype_le _
  have hreverse : Fintype.card Z - Fintype.card {z : Z // U z} =
      Fintype.card {z : Z // Safe z} := by
    omega
  calc
    4 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) -
          (4 * mckayWormaldDegreeMaximum k +
            4 * (mckayWormaldDegreeMaximum k) ^ 2 +
            4 * mckayWormaldDegreeMaximum k *
              mckayWormaldSupportDegreeMaximum L) =
        Fintype.card Z -
          (4 * mckayWormaldDegreeMaximum k +
            4 * (mckayWormaldDegreeMaximum k) ^ 2 +
            4 * mckayWormaldDegreeMaximum k *
              mckayWormaldSupportDegreeMaximum L) := by
      rw [hZ]
    _ ≤ Fintype.card Z - Fintype.card {z : Z // U z} :=
      Nat.sub_le_sub_left hunsafe _
    _ = Fintype.card {z : Z // Safe z} := hreverse

theorem mckayWormaldLoopCloseSwitchingTargetSafeChoice_card_ge_sum {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    (Fintype.card (mckayWormaldLoopPairOccurrence k q.1 i) *
      (4 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) -
        (4 * mckayWormaldDegreeMaximum k +
          4 * (mckayWormaldDegreeMaximum k) ^ 2 +
          4 * mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L))) ≤
      Fintype.card (mckayWormaldLoopCloseSwitchingTargetSafeChoice q) := by
  classical
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)
  let c :=
    4 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
      mckayWormaldMultigraphEdgeCount K) -
      (4 * mckayWormaldDegreeMaximum k +
        4 * (mckayWormaldDegreeMaximum k) ^ 2 +
        4 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L)
  let T :=
    Σ e : mckayWormaldLoopPairOccurrence k q.1 i,
      {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
        Function.Injective
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩) ∧
          (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ i ∧
          (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ i ∧
          (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
          ¬ L.Adj
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
          ¬ L.Adj
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
            (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
          mckayWormaldCellMultiplicity k q.1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
          mckayWormaldCellMultiplicity k q.1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0}
  let : Fintype T := by
    dsimp [T]
    infer_instance
  let f : T → mckayWormaldLoopCloseSwitchingTargetSafeChoice q := fun z =>
    ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  have hf : Function.Injective f := by
    intro a b h
    rcases a with ⟨e, a⟩
    rcases b with ⟨e', b⟩
    have hchoice :
        (⟨e, a.1⟩ : mckayWormaldLoopCloseSwitchingTargetChoice i q) =
          ⟨e', b.1⟩ := congrArg Subtype.val h
    have he : e = e' := congrArg Prod.fst hchoice
    subst e'
    have hz : a.1 = b.1 := congrArg Prod.snd hchoice
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hz))
  have hcardT :
      Fintype.card T =
        ∑ e : mckayWormaldLoopPairOccurrence k q.1 i,
          Fintype.card
            {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
              Function.Injective
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩) ∧
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ i ∧
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ i ∧
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
                ¬ L.Adj
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
                ¬ L.Adj
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
                mckayWormaldCellMultiplicity k q.1
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
                mckayWormaldCellMultiplicity k q.1
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
    dsimp [T]
    rw [Fintype.card_sigma]
  have hsafe (e : mckayWormaldLoopPairOccurrence k q.1 i) :
      c ≤
        Fintype.card
          {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
            Function.Injective
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩) ∧
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ i ∧
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ i ∧
              (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
              ¬ L.Adj
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
              mckayWormaldCellMultiplicity k q.1
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
              mckayWormaldCellMultiplicity k q.1
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
    simpa [c, K] using
      (mckayWormaldLoopCloseSwitchingTargetSafeOutsideChoice_card_ge
        hKsupport q e)
  have hmain :
      (∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
        Fintype.card (mckayWormaldLoopCloseSwitchingTargetSafeChoice q) := by
    calc
      (∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
          ∑ e : mckayWormaldLoopPairOccurrence k q.1 i,
            Fintype.card
              {z : (closeSwitchingTargetOutsideChoice i i q × Fin 2) × Fin 2 //
                Function.Injective
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩) ∧
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ i ∧
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ i ∧
                  (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
                  ¬ L.Adj
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
                  ¬ L.Adj
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                    (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
                  mckayWormaldCellMultiplicity k q.1
                      (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                      (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
                  mckayWormaldCellMultiplicity k q.1
                      (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                      (mckayWormaldLoopCloseSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
        exact Finset.sum_le_sum (s := (Finset.univ :
          Finset (mckayWormaldLoopPairOccurrence k q.1 i)))
          (fun e _ => hsafe e)
      _ = Fintype.card T := hcardT.symm
      _ ≤ Fintype.card (mckayWormaldLoopCloseSwitchingTargetSafeChoice q) :=
        Fintype.card_le_of_injective f hf
  simpa [c, K, Finset.sum_const, mul_assoc] using hmain


/-- The four switching endpoints of a loop source choice `(p, x, y)`: `x`, `p x`, `y`, `p y`,
where `x` and `y` are distinct residual ports of cell `i`. -/
def mckayWormaldLoopCloseSwitchingSourcePointMap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :
    Fin 4 → mckayWormaldPort k :=
  ![z.2.1.1.1.1, z.1.1.1 z.2.1.1.1.1,
    z.2.1.2.1.1, z.1.1.1 z.2.1.2.1.1]

lemma mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :
    ∀ t, z.1.1.1 (mckayWormaldLoopCloseSwitchingSourcePointMap z t) =
      mckayWormaldLoopCloseSwitchingSourcePointMap z (closeSwitchingOldIndex t) := by
  intro t
  fin_cases t
  · rfl
  · exact z.1.1.2.1 _
  · rfl
  · exact z.1.1.2.1 _

/-- The incidences of the close-switching that adds a loop at `i`: loop source choices whose four
endpoints are distinct and whose switched pairing lies in `𝒞(L, H + ii; k)`. -/
def mckayWormaldLoopCloseSwitchingIncidence {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :=
  {z : mckayWormaldLoopCloseSwitchingSourceChoice L H k i //
    ∃ hP : Function.Injective (mckayWormaldLoopCloseSwitchingSourcePointMap z),
      ∃ q : mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k,
        q.1 = closeSwitchingOnMap z.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap z) hP
          (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw z)}

noncomputable instance mckayWormaldLoopCloseSwitchingIncidenceFintype {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) :
    Fintype (mckayWormaldLoopCloseSwitchingIncidence L H k i) := by
  unfold mckayWormaldLoopCloseSwitchingIncidence
  infer_instance

/-- A safe reverse loop switching from `q` gives a loop incidence. -/
def mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetSafeChoice q) :
    mckayWormaldLoopCloseSwitchingIncidence L H k i := by
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)
  let P := mckayWormaldLoopCloseSwitchingTargetPointMap q z.1
  have hcells := z.2.1
  have hP2 := z.2.2.1
  have hP3 := z.2.2.2.1
  have hP23 := z.2.2.2.2.1
  have hnewL0 := z.2.2.2.2.2.1
  have hnewL1 := z.2.2.2.2.2.2.1
  have hnewzero0 := z.2.2.2.2.2.2.2.1
  have hnewzero1 := z.2.2.2.2.2.2.2.2
  have hP : Function.Injective P := hcells
  have hP0 : (P 0).1 = i := by
    by_cases hc : z.1.2.2 = 0
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using
        z.1.1.1.2.1
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using
        z.1.1.1.2.2
  have hP1 : (P 1).1 = i := by
    by_cases hc : z.1.2.2 = 0
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using
        z.1.1.1.2.2
    · simpa [P, mckayWormaldLoopCloseSwitchingTargetPointMap,
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair, hc] using
        z.1.1.1.2.1
  have hold : ∀ t, q.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingTargetPointMap_oldPairLaw q z.1
  have hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v := by
    intro u v hnot
    have hsingle : ¬ (u = i ∧ v = i) := by
      intro h
      apply hnot
      rcases h with ⟨hu, hv⟩
      exact Or.inl ⟨hu.trans hP0.symm, hv.trans hP1.symm⟩
    simp [K, mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, hsingle]
  have hKoldZero : K.multiplicity (P 2).1 (P 3).1 = 0 := by
    let A := closeSwitchingTargetOutsideEndpointPair q z.1.2.1.1
    have hzero : K.multiplicity A.1.1 A.2.1 = 0 := by
      simpa [K, A, closeSwitchingTargetOutsideEndpointPair] using
        (closeSwitchingTargetOutsideEndpointPair_multiplicity_eq_zero
          q z.1.2.1.1)
    by_cases hb : z.1.2.1.2 = 0
    · simpa [P, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using hzero
    · calc
        K.multiplicity (P 2).1 (P 3).1 = K.multiplicity A.2.1 A.1.1 := by
          simp [P, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
            closeSwitchingTargetOrientedEndpointPair, hb]
        _ = K.multiplicity A.1.1 A.2.1 := K.multiplicity_comm _ _
        _ = 0 := hzero
  have hKoldPositive :
      0 < mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 := by
    let A := closeSwitchingTargetOutsideEndpointPair q z.1.2.1.1
    have hpos0 : 0 < mckayWormaldCellMultiplicity k q.1 A.1.1 A.2.1 := by
      have hpos :=
        mckayWormaldUnprescribedPairingEdgeOccurrence_cellMultiplicity_pos
          (p := q) z.1.2.1.1
      simpa [A, closeSwitchingTargetOutsideEndpointPair,
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint,
        mckayWormaldPairingEdgeOccurrenceSourcePoint] using hpos
    by_cases hb : z.1.2.1.2 = 0
    · simpa [P, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using hpos0
    · have hpos1 : 0 < mckayWormaldCellMultiplicity k q.1 A.2.1 A.1.1 := by
        rw [mckayWormaldCellMultiplicity_comm k q.1]
        exact hpos0
      simpa [P, A, mckayWormaldLoopCloseSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using hpos1
  have holdL : ¬ L.Adj (P 2).1 (P 3).1 := by
    intro hL
    have hqexact := q.2.1 (P 2).1 (P 3).1 hL
    have hqzero :
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 = 0 := by
      calc
        mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 =
            mckayWormaldRequiredCellMultiplicity K (P 2).1 (P 3).1 := hqexact
        _ = K.multiplicity (P 2).1 (P 3).1 := by
          by_cases h : (P 2).1 = (P 3).1
          · exact False.elim (hP23 h)
          · simp [mckayWormaldRequiredCellMultiplicity, h]
        _ = 0 := hKoldZero
    exact (Nat.ne_of_gt hKoldPositive) hqzero
  have hreq_loop :
      mckayWormaldRequiredCellMultiplicity K i i =
        mckayWormaldRequiredCellMultiplicity H i i + 2 := by
    simp [K, mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge]
    omega
  let pH :=
    mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_safe_cells
      L H K i q P hP hold hP0 hP1 hP2 hP3 hP23 hnewL0 hnewL1
      hnewzero0 hnewzero1 holdL hKoldPositive hreq_loop hKrequired
  have hr0 : pH.1.1 (P 0) = P 2 := by
    change (closeSwitchingOnMap q.1 P hP hold).1 (P 0) = P 2
    calc
      (closeSwitchingOnMap q.1 P hP hold).1 (P 0) =
          closeSwitchingMateOnMap q.1 P (P 0) :=
        closeSwitchingOnMap_apply q.1 P hP hold (P 0)
      _ = P 2 := closeSwitchingMateOnMap_apply q.1 P hP 0
  have hr1 : pH.1.1 (P 1) = P 3 := by
    change (closeSwitchingOnMap q.1 P hP hold).1 (P 1) = P 3
    calc
      (closeSwitchingOnMap q.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap q.1 P (P 1) :=
        closeSwitchingOnMap_apply q.1 P hP hold (P 1)
      _ = P 3 := closeSwitchingMateOnMap_apply q.1 P hP 1
  have hHzero0 : H.multiplicity i (P 2).1 = 0 := by
    by_contra h
    apply hnewL0
    rw [hP0]
    exact hHsupport h
  have hHzero1 : H.multiplicity i (P 3).1 = 0 := by
    by_contra h
    apply hnewL1
    rw [hP1]
    exact hHsupport h
  have hres0 : H.multiplicity i (pH.1.1 (P 0)).1 = 0 := by
    rw [hr0]
    exact hHzero0
  have hres1 : H.multiplicity i (pH.1.1 (P 1)).1 = 0 := by
    rw [hr1]
    exact hHzero1
  let x0 : mckayWormaldResidualCellPortFiber pH i :=
    ⟨⟨P 0, hP0⟩, hres0⟩
  let x1 : mckayWormaldResidualCellPortFiber pH i :=
    ⟨⟨P 1, hP1⟩, hres1⟩
  have hP01 : P 0 ≠ P 1 := by
    intro h
    exact (by decide : (0 : Fin 4) ≠ 1) (hP h)
  have hxy : x0 ≠ x1 := by
    intro h
    apply hP01
    exact congrArg
      (fun x : mckayWormaldResidualCellPortFiber pH i => x.1.1) h
  let xy : mckayWormaldLoopCloseSwitchingSourcePair pH i :=
    ⟨(x0, x1), hxy⟩
  let s : mckayWormaldLoopCloseSwitchingSourceChoice L H k i :=
    ⟨pH, xy⟩
  have hmap :
      mckayWormaldLoopCloseSwitchingSourcePointMap s =
        closeSwitchingSwapEndpoints P := by
    funext t
    fin_cases t
    · rfl
    · exact hr0
    · rfl
    · exact hr1
  have hsP : Function.Injective
      (mckayWormaldLoopCloseSwitchingSourcePointMap s) := by
    rw [hmap]
    exact closeSwitchingSwapEndpoints_injective P hP
  let hinv := closeSwitchingOnMap_swap_inverse q.1 P hP hold
  let hP' := Classical.choose hinv
  have hinv' := Classical.choose_spec hinv
  let hold' := Classical.choose hinv'
  have hq := Classical.choose_spec hinv'
  have hpair :
      closeSwitchingOnMap (closeSwitchingOnMap q.1 P hP hold)
          (closeSwitchingSwapEndpoints P) hP' hold' =
        closeSwitchingOnMap s.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap s) hsP
          (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw s) := by
    apply Subtype.ext
    change closeSwitchingMateOnMap
        (closeSwitchingOnMap q.1 P hP hold) (closeSwitchingSwapEndpoints P) =
      closeSwitchingMateOnMap s.1.1
        (mckayWormaldLoopCloseSwitchingSourcePointMap s)
    rw [hmap]
    rfl
  refine ⟨s, ?_⟩
  refine ⟨hsP, q, ?_⟩
  exact hq.trans hpair

theorem mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_pointMap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetSafeChoice q) :
    mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
          hHsupport q z).1 =
      closeSwitchingSwapEndpoints
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z.1) := by
  rcases z with ⟨z, hz⟩
  have hP : Function.Injective
      (mckayWormaldLoopCloseSwitchingTargetPointMap q z) := hz.1
  funext t
  fin_cases t
  · rfl
  · unfold mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
    unfold mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    change closeSwitchingMateOnMap q.1
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z)
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 0) =
      mckayWormaldLoopCloseSwitchingTargetPointMap q z 2
    exact closeSwitchingMateOnMap_apply q.1
      (mckayWormaldLoopCloseSwitchingTargetPointMap q z) hP 0
  · rfl
  · unfold mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
    unfold mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    change closeSwitchingMateOnMap q.1
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z)
        (mckayWormaldLoopCloseSwitchingTargetPointMap q z 1) =
      mckayWormaldLoopCloseSwitchingTargetPointMap q z 3
    exact closeSwitchingMateOnMap_apply q.1
      (mckayWormaldLoopCloseSwitchingTargetPointMap q z) hP 1

theorem mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_target_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k)
    (z : mckayWormaldLoopCloseSwitchingTargetSafeChoice q) :
    ∃ hP : Function.Injective
        (mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport q z).1),
      q.1 =
        closeSwitchingOnMap
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport q z).1.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport q z).1)
          hP
          (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport q z).1) := by
  let P := mckayWormaldLoopCloseSwitchingTargetPointMap q z.1
  have hP : Function.Injective P := z.2.1
  have hold : ∀ t, q.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using mckayWormaldLoopCloseSwitchingTargetPointMap_oldPairLaw q z.1
  have htarget :
      mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport q z).1 =
        closeSwitchingSwapEndpoints P := by
    simpa [P] using
      mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_pointMap
        hHsupport q z
  have hsP : Function.Injective
      (mckayWormaldLoopCloseSwitchingSourcePointMap
        (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
          hHsupport q z).1) := by
    rw [htarget]
    exact closeSwitchingSwapEndpoints_injective P hP
  have hsourcePairing :
      (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
          hHsupport q z).1.1.1 =
        closeSwitchingOnMap q.1 P hP hold := by
    unfold mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
    unfold mckayWormaldLoopCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    rfl
  let hinv := closeSwitchingOnMap_swap_inverse q.1 P hP hold
  let hP' := Classical.choose hinv
  have hinv' := Classical.choose_spec hinv
  let hold' := Classical.choose hinv'
  have hq := Classical.choose_spec hinv'
  refine ⟨hsP, ?_⟩
  have hpair :
      closeSwitchingOnMap (closeSwitchingOnMap q.1 P hP hold)
          (closeSwitchingSwapEndpoints P) hP' hold' =
        closeSwitchingOnMap
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport q z).1.1.1
          (mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport q z).1) hsP
          (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport q z).1) := by
    simp [hsourcePairing, htarget]
  exact hq.trans hpair

theorem mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) :
    Function.Injective (fun z : mckayWormaldLoopCloseSwitchingTargetSafeChoice q =>
      mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence hHsupport q z) := by
  intro z w h
  have hs :
      (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
          hHsupport q z).1 =
        (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
          hHsupport q w).1 :=
    congrArg Subtype.val h
  have hsource :
      mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport q z).1 =
        mckayWormaldLoopCloseSwitchingSourcePointMap
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport q w).1 :=
    congrArg mckayWormaldLoopCloseSwitchingSourcePointMap hs
  have htargetMap :
      closeSwitchingSwapEndpoints
          (mckayWormaldLoopCloseSwitchingTargetPointMap q z.1) =
        closeSwitchingSwapEndpoints
          (mckayWormaldLoopCloseSwitchingTargetPointMap q w.1) :=
    (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_pointMap
      hHsupport q z).symm.trans
      (hsource.trans
        (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_pointMap
          hHsupport q w))
  have hP0 :
      mckayWormaldLoopCloseSwitchingTargetPointMap q z.1 0 =
        mckayWormaldLoopCloseSwitchingTargetPointMap q w.1 0 := by
    have h := congrFun htargetMap 0
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using h
  have hP1 :
      mckayWormaldLoopCloseSwitchingTargetPointMap q z.1 1 =
        mckayWormaldLoopCloseSwitchingTargetPointMap q w.1 1 := by
    calc
      mckayWormaldLoopCloseSwitchingTargetPointMap q z.1 1 =
          q.1.1 (mckayWormaldLoopCloseSwitchingTargetPointMap q z.1 0) := by
        simpa [closeSwitchingOldIndex] using
          (mckayWormaldLoopCloseSwitchingTargetPointMap_oldPairLaw q z.1 0).symm
      _ = q.1.1 (mckayWormaldLoopCloseSwitchingTargetPointMap q w.1 0) :=
        congrArg q.1.1 hP0
      _ = mckayWormaldLoopCloseSwitchingTargetPointMap q w.1 1 := by
        simpa [closeSwitchingOldIndex] using
          mckayWormaldLoopCloseSwitchingTargetPointMap_oldPairLaw q w.1 0
  have hloop :
      mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q z.1.1 z.1.2.2 =
        mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair q w.1.1 w.1.2.2 := by
    apply Prod.ext
    · simpa [mckayWormaldLoopCloseSwitchingTargetPointMap] using hP0
    · simpa [mckayWormaldLoopCloseSwitchingTargetPointMap] using hP1
  have hloop_choice :
      (z.1.1, z.1.2.2) = (w.1.1, w.1.2.2) :=
    mckayWormaldLoopCloseSwitchingTargetOrientedLoopPair_injective q hloop
  have he : z.1.1 = w.1.1 :=
    congrArg
      (fun r : mckayWormaldLoopPairOccurrence k q.1 i × Fin 2 => r.1)
      hloop_choice
  have hc : z.1.2.2 = w.1.2.2 :=
    congrArg
      (fun r : mckayWormaldLoopPairOccurrence k q.1 i × Fin 2 => r.2)
      hloop_choice
  have hP2 :
      mckayWormaldLoopCloseSwitchingTargetPointMap q z.1 2 =
        mckayWormaldLoopCloseSwitchingTargetPointMap q w.1 2 := by
    have h := congrFun htargetMap 1
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using h
  have horiented :
      (closeSwitchingTargetOrientedEndpointPair q z.1.2.1.1 z.1.2.1.2).1 =
        (closeSwitchingTargetOrientedEndpointPair q w.1.2.1.1 w.1.2.1.2).1 := by
    simpa [mckayWormaldLoopCloseSwitchingTargetPointMap, he] using hP2
  have hout : z.1.2.1 = w.1.2.1 := by
    exact closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective
      q horiented
  have hchoice : z.1 = w.1 := by
    apply Prod.ext
    · exact he
    · apply Prod.ext
      · exact hout
      · exact hc
  exact Subtype.ext hchoice

/-- The lower bound on loop incidences: `N₂ (μ_H(ii) + 1) S ≤ M`, where `N₂ = |𝒞(L, H + ii; k)|`
and `S` is the loop safe-choice count. -/
theorem mckayWormaldLoopCloseSwitchingIncidence_card_ge {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L) :
    Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) *
        (H.multiplicity i i + 1) *
        (4 * (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) -
          (4 * mckayWormaldDegreeMaximum k +
            4 * (mckayWormaldDegreeMaximum k) ^ 2 +
            4 * mckayWormaldDegreeMaximum k *
              mckayWormaldSupportDegreeMaximum L)) ≤
      Fintype.card (mckayWormaldLoopCloseSwitchingIncidence L H k i) := by
  classical
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)
  let G := mckayWormaldGraphClass L K k
  let S := Σ q : G, mckayWormaldLoopCloseSwitchingTargetSafeChoice q
  let c :=
    4 * (Fintype.card (mckayWormaldPort k) / 2 -
      mckayWormaldMultigraphEdgeCount K) -
      (4 * mckayWormaldDegreeMaximum k +
        4 * (mckayWormaldDegreeMaximum k) ^ 2 +
        4 * mckayWormaldDegreeMaximum k *
          mckayWormaldSupportDegreeMaximum L)
  let : Fintype G := by
    dsimp [G, K]
    infer_instance
  let : Fintype S := by
    dsimp [S]
    infer_instance
  let f : S → mckayWormaldLoopCloseSwitchingIncidence L H k i := fun z =>
    mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
      hHsupport z.1 z.2
  have hf : Function.Injective f := by
    intro x y h
    rcases x with ⟨qx, x⟩
    rcases y with ⟨qy, y⟩
    change mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
        hHsupport qx x =
      mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
        hHsupport qy y at h
    have hs :
        (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport qx x).1 =
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport qy y).1 :=
      congrArg Subtype.val h
    obtain ⟨hPx, hxq⟩ :=
      mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_target_spec
        hHsupport qx x
    obtain ⟨hPy, hyq⟩ :=
      mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_target_spec
        hHsupport qy y
    have hsPairing :
        (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport qx x).1.1.1 =
          (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
            hHsupport qy y).1.1.1 :=
      congrArg (fun s : mckayWormaldLoopCloseSwitchingSourceChoice L H k i =>
        s.1.1) hs
    have hsMap :
        mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport qx x).1 =
          mckayWormaldLoopCloseSwitchingSourcePointMap
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport qy y).1 :=
      congrArg (fun s : mckayWormaldLoopCloseSwitchingSourceChoice L H k i =>
        mckayWormaldLoopCloseSwitchingSourcePointMap s) hs
    have hswitch :
        closeSwitchingOnMap
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport qx x).1.1.1
            (mckayWormaldLoopCloseSwitchingSourcePointMap
              (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
                hHsupport qx x).1)
            hPx
            (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw
              (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
                hHsupport qx x).1) =
          closeSwitchingOnMap
            (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
              hHsupport qy y).1.1.1
            (mckayWormaldLoopCloseSwitchingSourcePointMap
              (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
                hHsupport qy y).1)
            hPy
            (mckayWormaldLoopCloseSwitchingSourcePointMap_oldPairLaw
              (mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence
                hHsupport qy y).1) := by
      simp [hsPairing, hsMap]
    have hq : qx = qy := by
      apply Subtype.ext
      exact hxq.trans (hswitch.trans hyq.symm)
    cases hq
    have hxy : x = y := by
      apply mckayWormaldLoopCloseSwitchingTargetSafeChoice_incidence_injective
        hHsupport qx
      exact h
    cases hxy
    rfl
  have hloop (q : G) :
      Fintype.card (mckayWormaldLoopPairOccurrence k q.1 i) =
        H.multiplicity i i + 1 := by
    have hloop_cell := q.2.1 i i (L.loop i)
    have hloop_half := mckayWormaldLoopPairOccurrence_card_mul_two k q.1 i
    have hloop_add : K.multiplicity i i = H.multiplicity i i + 1 := by
      simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge]
    simp only [mckayWormaldRequiredCellMultiplicity, ite_true] at hloop_cell
    rw [hloop_add] at hloop_cell
    rw [hloop_cell] at hloop_half
    omega
  have hocc (q : G) :
      Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) =
        Fintype.card (mckayWormaldPort k) / 2 := by
    have h := pairingEdgeOccurrence_card_mul_two q.1
    omega
  have hsafe (q : G) :
      (∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
        Fintype.card (mckayWormaldLoopCloseSwitchingTargetSafeChoice q) := by
    simpa [c, K, hocc q] using
      (mckayWormaldLoopCloseSwitchingTargetSafeChoice_card_ge_sum
        hKsupport q)
  have hS :
      (∑ q : G, ∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
        Fintype.card S := by
    change (∑ q : G, ∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
      Fintype.card (Σ q : G, mckayWormaldLoopCloseSwitchingTargetSafeChoice q)
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum (s := (Finset.univ : Finset G))
      (fun q _ => hsafe q)
  have hmain :
      (∑ q : G, ∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
        Fintype.card (mckayWormaldLoopCloseSwitchingIncidence L H k i) := by
    calc
      (∑ q : G, ∑ e : mckayWormaldLoopPairOccurrence k q.1 i, c) ≤
          Fintype.card S := hS
      _ ≤ Fintype.card (mckayWormaldLoopCloseSwitchingIncidence L H k i) :=
        Fintype.card_le_of_injective f hf
  simpa [G, K, c, hloop, hocc, Finset.sum_const, mul_assoc] using hmain

/-- McKay (1985) Lemma 3.1 for a loop at `i`, with ordered pairs of ports:
`M ≤ (k_i - h_i) (k_i - h_i - 1) N₁`, where `N₁ = |𝒞(L, H; k)|`. -/
theorem mckayWormaldLoopCloseSwitchingIncidence_card_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card (mckayWormaldLoopCloseSwitchingIncidence L H k i) ≤
      Fintype.card (mckayWormaldGraphClass L H k) *
        (k i - mckayWormaldMultigraphDegree H i) *
        (k i - mckayWormaldMultigraphDegree H i - 1) := by
  calc
    Fintype.card (mckayWormaldLoopCloseSwitchingIncidence L H k i) ≤
        Fintype.card (mckayWormaldLoopCloseSwitchingSourceChoice L H k i) :=
      Fintype.card_subtype_le _
    _ = Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) :=
      mckayWormaldLoopCloseSwitchingSourceChoice_card L H k i hHsupport

/-- The factor `4 (e(G) - e(H + ii)) - 4 (k_max + k_max² + k_max l_max)` in the loop incidence
lower bound `mckayWormaldLoopCloseSwitchingIncidence_card_ge`; `e(G)` is half the number of
ports. -/
def mckayWormaldLoopCloseSwitchingSafeChoiceCount {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) : ℕ :=
  4 * (Fintype.card (mckayWormaldPort k) / 2 -
    mckayWormaldMultigraphEdgeCount
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i))) -
    (4 * mckayWormaldDegreeMaximum k +
      4 * (mckayWormaldDegreeMaximum k) ^ 2 +
      4 * mckayWormaldDegreeMaximum k *
        mckayWormaldSupportDegreeMaximum L)

/-- With `2M` ports and `e(H) + 1 + k_max + k_max² + k_max l_max ≤ M`, the loop safe-choice count
equals `4 (M - e(H) - (1 + k_max + k_max² + k_max l_max))`. -/
theorem mckayWormaldLoopCloseSwitchingSafeChoiceCount_eq_of_range {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i : Fin n) (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hbound :
      mckayWormaldMultigraphEdgeCount H +
          (1 + mckayWormaldDegreeMaximum k +
            (mckayWormaldDegreeMaximum k) ^ 2 +
            mckayWormaldDegreeMaximum k *
              mckayWormaldSupportDegreeMaximum L) ≤ M) :
    mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i =
      4 * (M - mckayWormaldMultigraphEdgeCount H -
        (1 + mckayWormaldDegreeMaximum k +
          (mckayWormaldDegreeMaximum k) ^ 2 +
          mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L)) := by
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
  rw [mckayWormaldLoopCloseSwitchingSafeChoiceCount, hport,
    mckayWormaldMultigraphEdgeCount_add, hsingle]
  have hhalf : 2 * M / 2 = M := by omega
  rw [hhalf]
  have hcollision :
      4 * mckayWormaldDegreeMaximum k +
          4 * (mckayWormaldDegreeMaximum k) ^ 2 +
          4 * mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L =
        4 * (mckayWormaldDegreeMaximum k +
          (mckayWormaldDegreeMaximum k) ^ 2 +
          mckayWormaldDegreeMaximum k *
            mckayWormaldSupportDegreeMaximum L) := by
    ring
  rw [hcollision]
  omega

set_option maxHeartbeats 1000000 in
/-- Upper ratio bound for adding one loop at `i`:
`|𝒞(L, H + ii; k)| / |𝒞(L, H; k)| ≤ (k_i - h_i) (k_i - h_i - 1) / ((μ_H(ii) + 1) S)`, where `S` is
`mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i`. It combines the two loop incidence
bounds. -/
theorem mckayWormaldGraphClass_add_singleLoop_ratio_le
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    {i : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) L)
    (hden : 0 < mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
      (((k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) /
        (((H.multiplicity i i + 1 : ℕ) : ℝ) *
          (mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i : ℝ)) := by
  have hupper :=
    mckayWormaldLoopCloseSwitchingIncidence_card_le
      L H k i hHsupport
  have hlower :=
    mckayWormaldLoopCloseSwitchingIncidence_card_ge
      (k := k) hHsupport hKsupport
  have hcomp :
      Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) *
          (H.multiplicity i i + 1) *
            mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i ≤
        Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) := by
    simpa [mckayWormaldLoopCloseSwitchingSafeChoiceCount, mul_assoc] using
      le_trans hlower hupper
  have hcardR :
      (0 : ℝ) <
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  have hdenR : (0 : ℝ) <
      ((H.multiplicity i i + 1 : ℕ) : ℝ) *
        (mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i : ℝ) := by
    positivity
  have hcompR :
      (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) *
          ((H.multiplicity i i + 1 : ℕ) : ℝ) *
            (mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i : ℝ) ≤
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
          (((k i - mckayWormaldMultigraphDegree H i) : ℕ) : ℝ) *
          (((k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) := by
    exact_mod_cast hcomp
  apply (div_le_div_iff₀ hcardR hdenR).2
  calc
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) *
        (((H.multiplicity i i + 1 : ℕ) : ℝ) *
          (mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i : ℝ)) =
      (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i i)) k) : ℝ) *
        ((H.multiplicity i i + 1 : ℕ) : ℝ) *
          (mckayWormaldLoopCloseSwitchingSafeChoiceCount L H k i : ℝ) := by
            ring
    _ ≤
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
          (((k i - mckayWormaldMultigraphDegree H i) : ℕ) : ℝ) *
          (((k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) := hcompR
    _ =
        (((k i - mckayWormaldMultigraphDegree H i) *
          (k i - mckayWormaldMultigraphDegree H i - 1) : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
      push_cast
      ring

/-- The four endpoints of a reverse switching: the chosen `ij` edge as a port of cell `i` and its
mate, then the oriented outside edge. -/
def closeSwitchingTargetPointMap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (z : closeSwitchingTargetChoice q) : Fin 4 → mckayWormaldPort k :=
  ![z.1.1, q.1.1 z.1.1,
    (closeSwitchingTargetOrientedEndpointPair q z.2.1 z.2.2).1,
    (closeSwitchingTargetOrientedEndpointPair q z.2.1 z.2.2).2]

lemma closeSwitchingTargetPointMap_oldPairLaw {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (z : closeSwitchingTargetChoice q) :
    ∀ t, q.1.1 (closeSwitchingTargetPointMap q z t) =
      closeSwitchingTargetPointMap q z (closeSwitchingOldIndex t) := by
  intro t
  fin_cases t
  · rfl
  · exact q.1.property.1 _
  · change q.1.1 (closeSwitchingTargetOrientedEndpointPair q z.2.1 z.2.2).1 =
      (closeSwitchingTargetOrientedEndpointPair q z.2.1 z.2.2).2
    exact closeSwitchingTargetOrientedEndpointPair_mate q z.2.1 z.2.2
  · change q.1.1 (closeSwitchingTargetOrientedEndpointPair q z.2.1 z.2.2).2 =
      (closeSwitchingTargetOrientedEndpointPair q z.2.1 z.2.2).1
    exact closeSwitchingTargetOrientedEndpointPair_mate_symm q z.2.1 z.2.2

theorem closeSwitchingTargetEndpointCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (e : closeSwitchingTargetAddedEdgeChoice q) :
    Fintype.card
        {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
          ¬ Function.Injective (fun t : Fin 4 =>
            (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1)} ≤
      4 * (mckayWormaldDegreeMaximum k - 1) := by
  let Z := closeSwitchingTargetOutsideChoice i j q × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    closeSwitchingTargetPointMap q ⟨e, z⟩
  change Fintype.card {z : Z //
      ¬ Function.Injective (fun t : Fin 4 => (P z t).1)} ≤
    4 * (mckayWormaldDegreeMaximum k - 1)
  have hP0 (z : Z) : (P z 0).1 = i := by
    simpa [P, closeSwitchingTargetPointMap] using e.2.1
  have hP1 (z : Z) : (P z 1).1 = j := by
    simpa [P, closeSwitchingTargetPointMap] using e.2.2
  have hKij :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity i j ≠ 0 := by
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hP01 (z : Z) : (P z 0).1 ≠ (P z 1).1 := by
    intro h
    apply (ne_of_lt hij)
    calc
      i = (P z 0).1 := (hP0 z).symm
      _ = (P z 1).1 := h
      _ = j := hP1 z
  have hcell_ne (a : closeSwitchingTargetOutsideChoice i j q) :
      (closeSwitchingTargetOutsideEndpointPair q a).1.1 ≠
        (closeSwitchingTargetOutsideEndpointPair q a).2.1 := by
    simpa [closeSwitchingTargetOutsideEndpointPair,
      mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint] using
      (mckayWormaldUnprescribedPairingEdgeOccurrence_cell_ne (p := q) a)
  have hP23 (z : Z) : (P z 2).1 ≠ (P z 3).1 := by
    rcases z with ⟨a, b⟩
    fin_cases b
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      hcell_ne a
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (hcell_ne a).symm
  have hP2ne0 (z : Z) : e.1 ≠ P z 2 := by
    rcases z with ⟨a, b⟩
    fin_cases b
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).1
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).2.1
  have hP3ne0 (z : Z) : e.1 ≠ P z 3 := by
    rcases z with ⟨a, b⟩
    fin_cases b
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).2.1
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).1
  have hP2ne1 (z : Z) : q.1.1 e.1 ≠ P z 2 := by
    rcases z with ⟨a, b⟩
    fin_cases b
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).2.2.1
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).2.2.2
  have hP3ne1 (z : Z) : q.1.1 e.1 ≠ P z 3 := by
    rcases z with ⟨a, b⟩
    fin_cases b
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).2.2.2
    · simpa [P, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair] using
      (closeSwitchingTargetOutsideEndpointPair_disjoint_from_added q e a hKij).2.2.1
  have hP2_injective : Function.Injective (fun z : Z => P z 2) := by
    simpa [P, closeSwitchingTargetPointMap] using
      (closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective q)
  have hP3mate (z : Z) : q.1.1 (P z 3) = P z 2 := by
    simpa [P, closeSwitchingTargetPointMap] using
      (closeSwitchingTargetOrientedEndpointPair_mate_symm q z.1 z.2)
  have hP3_injective : Function.Injective (fun z : Z => P z 3) := by
    intro z w h
    apply hP2_injective
    calc
      P z 2 = q.1.1 (P z 3) := (hP3mate z).symm
      _ = q.1.1 (P w 3) := congrArg q.1.1 h
      _ = P w 2 := hP3mate w
  let B0 : Z → Prop := fun z => (P z 2).1 = (P z 0).1
  let B1 : Z → Prop := fun z => (P z 3).1 = (P z 0).1
  let B2 : Z → Prop := fun z => (P z 2).1 = (P z 1).1
  let B3 : Z → Prop := fun z => (P z 3).1 = (P z 1).1
  have hbad (z : Z)
      (hz : ¬ Function.Injective (fun t : Fin 4 => (P z t).1)) :
      B0 z ∨ B1 z ∨ B2 z ∨ B3 z := by
    obtain ⟨a, b, hab, hne⟩ :=
      Function.not_injective_iff.mp hz
    fin_cases a <;> fin_cases b
    · exact False.elim (hne rfl)
    · exact False.elim (hP01 z (by simpa using hab))
    · exact Or.inl (by simpa [B0] using hab.symm)
    · exact Or.inr (Or.inl (by simpa [B1] using hab.symm))
    · exact False.elim (hP01 z (by simpa using hab.symm))
    · exact False.elim (hne rfl)
    · exact Or.inr (Or.inr (Or.inl (by simpa [B2] using hab.symm)))
    · exact Or.inr (Or.inr (Or.inr (by simpa [B3] using hab.symm)))
    · exact Or.inl (by simpa [B0] using hab)
    · exact Or.inr (Or.inr (Or.inl (by simpa [B2] using hab)))
    · exact False.elim (hne rfl)
    · exact False.elim (hP23 z (by simpa using hab))
    · exact Or.inr (Or.inl (by simpa [B1] using hab))
    · exact Or.inr (Or.inr (Or.inr (by simpa [B3] using hab)))
    · exact False.elim (hP23 z (by simpa using hab.symm))
    · exact False.elim (hne rfl)
  let f0 : {z : Z // B0 z} →
      {y : mckayWormaldPort k // y.1 = i ∧ y ≠ e.1} := fun z =>
    ⟨P z.1 2, by
      refine ⟨?_, ?_⟩
      · have hz : (P z.1 2).1 = (P z.1 0).1 := by
          simpa [B0] using z.2
        exact hz.trans (hP0 z.1)
      · intro h
        exact hP2ne0 z.1 h.symm⟩
  let f1 : {z : Z // B1 z} →
      {y : mckayWormaldPort k // y.1 = i ∧ y ≠ e.1} := fun z =>
    ⟨P z.1 3, by
      refine ⟨?_, ?_⟩
      · have hz : (P z.1 3).1 = (P z.1 0).1 := by
          simpa [B1] using z.2
        exact hz.trans (hP0 z.1)
      · intro h
        exact hP3ne0 z.1 h.symm⟩
  let f2 : {z : Z // B2 z} →
      {y : mckayWormaldPort k // y.1 = j ∧ y ≠ q.1.1 e.1} := fun z =>
    ⟨P z.1 2, by
      refine ⟨?_, ?_⟩
      · have hz : (P z.1 2).1 = (P z.1 1).1 := by
          simpa [B2] using z.2
        exact hz.trans (hP1 z.1)
      · intro h
        exact hP2ne1 z.1 h.symm⟩
  let f3 : {z : Z // B3 z} →
      {y : mckayWormaldPort k // y.1 = j ∧ y ≠ q.1.1 e.1} := fun z =>
    ⟨P z.1 3, by
      refine ⟨?_, ?_⟩
      · have hz : (P z.1 3).1 = (P z.1 1).1 := by
          simpa [B3] using z.2
        exact hz.trans (hP1 z.1)
      · intro h
        exact hP3ne1 z.1 h.symm⟩
  have hf0 : Function.Injective f0 := by
    intro z w h
    apply Subtype.ext
    apply hP2_injective
    exact congrArg Subtype.val h
  have hf1 : Function.Injective f1 := by
    intro z w h
    apply Subtype.ext
    apply hP3_injective
    exact congrArg Subtype.val h
  have hf2 : Function.Injective f2 := by
    intro z w h
    apply Subtype.ext
    apply hP2_injective
    exact congrArg Subtype.val h
  have hf3 : Function.Injective f3 := by
    intro z w h
    apply Subtype.ext
    apply hP3_injective
    exact congrArg Subtype.val h
  have hB0 : Fintype.card {z : Z // B0 z} ≤ k i - 1 := by
    calc
      Fintype.card {z : Z // B0 z} ≤
          Fintype.card {y : mckayWormaldPort k // y.1 = i ∧ y ≠ e.1} :=
        Fintype.card_le_of_injective f0 hf0
      _ = k i - 1 := mckayWormaldPortCell_card_ne k i e.1 e.2.1
  have hB1 : Fintype.card {z : Z // B1 z} ≤ k i - 1 := by
    calc
      Fintype.card {z : Z // B1 z} ≤
          Fintype.card {y : mckayWormaldPort k // y.1 = i ∧ y ≠ e.1} :=
        Fintype.card_le_of_injective f1 hf1
      _ = k i - 1 := mckayWormaldPortCell_card_ne k i e.1 e.2.1
  have hB2 : Fintype.card {z : Z // B2 z} ≤ k j - 1 := by
    calc
      Fintype.card {z : Z // B2 z} ≤
          Fintype.card {y : mckayWormaldPort k //
            y.1 = j ∧ y ≠ q.1.1 e.1} :=
        Fintype.card_le_of_injective f2 hf2
      _ = k j - 1 := mckayWormaldPortCell_card_ne k j (q.1.1 e.1) e.2.2
  have hB3 : Fintype.card {z : Z // B3 z} ≤ k j - 1 := by
    calc
      Fintype.card {z : Z // B3 z} ≤
          Fintype.card {y : mckayWormaldPort k //
            y.1 = j ∧ y ≠ q.1.1 e.1} :=
        Fintype.card_le_of_injective f3 hf3
      _ = k j - 1 := mckayWormaldPortCell_card_ne k j (q.1.1 e.1) e.2.2
  have hki : k i - 1 ≤ mckayWormaldDegreeMaximum k - 1 :=
    Nat.sub_le_sub_right (mckayWormaldDegree_le_maximum k i) 1
  have hkj : k j - 1 ≤ mckayWormaldDegreeMaximum k - 1 :=
    Nat.sub_le_sub_right (mckayWormaldDegree_le_maximum k j) 1
  have hbad_le :
      Fintype.card {z : Z //
          ¬ Function.Injective (fun t : Fin 4 => (P z t).1)} ≤
        Fintype.card {z : Z // B0 z ∨ B1 z ∨ B2 z ∨ B3 z} := by
    apply Fintype.card_subtype_mono
    intro z hz
    exact hbad z hz
  have h01 : Fintype.card {z : Z // B0 z ∨ B1 z} ≤
      Fintype.card {z : Z // B0 z} + Fintype.card {z : Z // B1 z} :=
    Fintype.card_subtype_or B0 B1
  have h012 : Fintype.card {z : Z // B0 z ∨ B1 z ∨ B2 z} ≤
      Fintype.card {z : Z // B0 z} + Fintype.card {z : Z // B1 z} +
        Fintype.card {z : Z // B2 z} := by
    have h := Fintype.card_subtype_or (fun z : Z => B0 z ∨ B1 z) B2
    have h' : Fintype.card {z : Z // (B0 z ∨ B1 z) ∨ B2 z} ≤
        Fintype.card {z : Z // B0 z} + Fintype.card {z : Z // B1 z} +
          Fintype.card {z : Z // B2 z} := by
      omega
    simpa [or_assoc] using h'
  have h0123 : Fintype.card {z : Z // B0 z ∨ B1 z ∨ B2 z ∨ B3 z} ≤
      Fintype.card {z : Z // B0 z} + Fintype.card {z : Z // B1 z} +
        Fintype.card {z : Z // B2 z} + Fintype.card {z : Z // B3 z} := by
    have h := Fintype.card_subtype_or
      (fun z : Z => B0 z ∨ B1 z ∨ B2 z) B3
    have h' : Fintype.card {z : Z // (B0 z ∨ B1 z ∨ B2 z) ∨ B3 z} ≤
        Fintype.card {z : Z // B0 z} + Fintype.card {z : Z // B1 z} +
          Fintype.card {z : Z // B2 z} + Fintype.card {z : Z // B3 z} := by
      omega
    simpa [or_assoc] using h'
  omega

theorem closeSwitchingTargetPreexistingCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (e : closeSwitchingTargetAddedEdgeChoice q) :
    Fintype.card
        {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
          (Function.Injective (fun t : Fin 4 =>
              (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
            mckayWormaldCellMultiplicity k q.1
                (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ≠ 0) ∨
          (Function.Injective (fun t : Fin 4 =>
              (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
            mckayWormaldCellMultiplicity k q.1
                (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ≠ 0)} ≤
      2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 := by
  let Z := closeSwitchingTargetOutsideChoice i j q × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    closeSwitchingTargetPointMap q ⟨e, z⟩
  let A0 : Z → Prop := fun z =>
    Function.Injective (fun t : Fin 4 => (P z t).1) ∧
      mckayWormaldCellMultiplicity k q.1 (P z 0).1 (P z 2).1 ≠ 0
  let A1 : Z → Prop := fun z =>
    Function.Injective (fun t : Fin 4 => (P z t).1) ∧
      mckayWormaldCellMultiplicity k q.1 (P z 1).1 (P z 3).1 ≠ 0
  change Fintype.card {z : Z // A0 z ∨ A1 z} ≤
    2 * (mckayWormaldDegreeMaximum k - 1) ^ 2
  have hP0 (z : Z) : (P z 0).1 = i := by
    simpa [P, closeSwitchingTargetPointMap] using e.2.1
  have hP1 (z : Z) : (P z 1).1 = j := by
    simpa [P, closeSwitchingTargetPointMap] using e.2.2
  have hP2_injective : Function.Injective (fun z : Z => P z 2) := by
    simpa [P, closeSwitchingTargetPointMap] using
      (closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective q)
  have hP3mate (z : Z) : q.1.1 (P z 3) = P z 2 := by
    simpa [P, closeSwitchingTargetPointMap] using
      (closeSwitchingTargetOrientedEndpointPair_mate_symm q z.1 z.2)
  have hP3_injective : Function.Injective (fun z : Z => P z 3) := by
    intro z w h
    apply hP2_injective
    calc
      P z 2 = q.1.1 (P z 3) := (hP3mate z).symm
      _ = q.1.1 (P w 3) := congrArg q.1.1 h
      _ = P w 2 := hP3mate w
  have hki : k i - 1 ≤ mckayWormaldDegreeMaximum k - 1 :=
    Nat.sub_le_sub_right (mckayWormaldDegree_le_maximum k i) 1
  have hkj : k j - 1 ≤ mckayWormaldDegreeMaximum k - 1 :=
    Nat.sub_le_sub_right (mckayWormaldDegree_le_maximum k j) 1
  let Y0 := {y : mckayWormaldPort k // y.1 = i ∧ y ≠ e.1}
  let W0 : Y0 → Type := fun y =>
    {x : mckayWormaldPort k // x.1 = (q.1.1 y.1).1 ∧ x ≠ q.1.1 y.1}
  let f0 : {z : Z // A0 z} → Σ y : Y0, W0 y := fun z => by
    have hzcell : Function.Injective (fun t : Fin 4 => (P z.1 t).1) := z.2.1
    have hmult := z.2.2
    rw [hP0 z.1] at hmult
    have hpos : 0 < Fintype.card
        (mckayWormaldCellPairFiber k q.1 i (P z.1 2).1) := by
      simpa [mckayWormaldCellMultiplicity] using Nat.pos_of_ne_zero hmult
    let w : mckayWormaldCellPairFiber k q.1 i (P z.1 2).1 :=
      Classical.choice (Fintype.card_pos_iff.mp hpos)
    have hyne : w.1 ≠ e.1 := by
      intro h
      have hcell12 : (P z.1 1).1 = (P z.1 2).1 := by
        calc
          (P z.1 1).1 = (q.1.1 e.1).1 := by
            simp [P, closeSwitchingTargetPointMap]
          _ = (q.1.1 w.1).1 :=
            congrArg (fun x : mckayWormaldPort k => (q.1.1 x).1) h.symm
          _ = (P z.1 2).1 := w.2.2
      have hidx : (1 : Fin 4) = 2 := hzcell hcell12
      exact (by decide : (1 : Fin 4) ≠ 2) hidx
    have hqP2 : q.1.1 (P z.1 2) = P z.1 3 := by
      calc
        q.1.1 (P z.1 2) = q.1.1 (q.1.1 (P z.1 3)) :=
          congrArg q.1.1 (hP3mate z.1).symm
        _ = P z.1 3 := q.1.property.1 _
    have hxne : P z.1 2 ≠ q.1.1 w.1 := by
      intro h
      have hp3w : P z.1 3 = w.1 := by
        calc
          P z.1 3 = q.1.1 (P z.1 2) := (hqP2).symm
          _ = q.1.1 (q.1.1 w.1) := congrArg q.1.1 h
          _ = w.1 := q.1.property.1 _
      have hcell30 : (P z.1 3).1 = (P z.1 0).1 := by
        calc
          (P z.1 3).1 = w.1.1 :=
            congrArg (fun x : mckayWormaldPort k => x.1) hp3w
          _ = i := w.2.1
          _ = (P z.1 0).1 := (hP0 z.1).symm
      have hidx : (3 : Fin 4) = 0 := hzcell hcell30
      exact (by decide : (3 : Fin 4) ≠ 0) hidx
    refine ⟨⟨w.1, w.2.1, hyne⟩, ⟨P z.1 2, ?_, ?_⟩⟩
    · simpa using w.2.2.symm
    · simpa using hxne
  have hf0 : Function.Injective f0 := by
    intro z w h
    have hP : P z.1 2 = P w.1 2 := by
      simpa [f0] using
        congrArg (fun r : (Σ y : Y0, W0 y) => r.2.1) h
    apply Subtype.ext
    apply hP2_injective
    exact hP
  have hY0 : Fintype.card Y0 = k i - 1 := by
    simpa [Y0] using mckayWormaldPortCell_card_ne k i e.1 e.2.1
  have hW0 (y : Y0) : Fintype.card (W0 y) = k (q.1.1 y.1).1 - 1 := by
    simpa [W0] using
      mckayWormaldPortCell_card_ne k (q.1.1 y.1).1 (q.1.1 y.1) rfl
  have hA0 : Fintype.card {z : Z // A0 z} ≤
      (mckayWormaldDegreeMaximum k - 1) ^ 2 := by
    calc
      Fintype.card {z : Z // A0 z} ≤ Fintype.card (Σ y : Y0, W0 y) :=
        Fintype.card_le_of_injective f0 hf0
      _ = ∑ y : Y0, Fintype.card (W0 y) := by
        rw [Fintype.card_sigma]
      _ ≤ ∑ y : Y0, (mckayWormaldDegreeMaximum k - 1) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [hW0 y]
        exact Nat.sub_le_sub_right
          (mckayWormaldDegree_le_maximum k (q.1.1 y.1).1) 1
      _ = Fintype.card Y0 * (mckayWormaldDegreeMaximum k - 1) := by
        simp
      _ = (k i - 1) * (mckayWormaldDegreeMaximum k - 1) := by
        rw [hY0]
      _ ≤ (mckayWormaldDegreeMaximum k - 1) ^ 2 := by
        simpa [pow_two] using
          (Nat.mul_le_mul_right (mckayWormaldDegreeMaximum k - 1) hki)
  let Y1 := {y : mckayWormaldPort k // y.1 = j ∧ y ≠ q.1.1 e.1}
  let W1 : Y1 → Type := fun y =>
    {x : mckayWormaldPort k // x.1 = (q.1.1 y.1).1 ∧ x ≠ q.1.1 y.1}
  let f1 : {z : Z // A1 z} → Σ y : Y1, W1 y := fun z => by
    have hzcell : Function.Injective (fun t : Fin 4 => (P z.1 t).1) := z.2.1
    have hmult := z.2.2
    rw [hP1 z.1] at hmult
    have hpos : 0 < Fintype.card
        (mckayWormaldCellPairFiber k q.1 j (P z.1 3).1) := by
      simpa [mckayWormaldCellMultiplicity] using Nat.pos_of_ne_zero hmult
    let w : mckayWormaldCellPairFiber k q.1 j (P z.1 3).1 :=
      Classical.choice (Fintype.card_pos_iff.mp hpos)
    have hyne : w.1 ≠ q.1.1 e.1 := by
      intro h
      have hqwe : (q.1.1 w.1).1 = e.1.1 := by
        calc
          (q.1.1 w.1).1 = (q.1.1 (q.1.1 e.1)).1 :=
            congrArg (fun x : mckayWormaldPort k => (q.1.1 x).1) h
          _ = e.1.1 :=
            congrArg (fun x : mckayWormaldPort k => x.1) (q.1.property.1 e.1)
      have hcell03 : (P z.1 0).1 = (P z.1 3).1 := by
        calc
          (P z.1 0).1 = e.1.1 := by
            simp [P, closeSwitchingTargetPointMap]
          _ = (q.1.1 w.1).1 := hqwe.symm
          _ = (P z.1 3).1 := w.2.2
      have hidx : (0 : Fin 4) = 3 := hzcell hcell03
      exact (by decide : (0 : Fin 4) ≠ 3) hidx
    have hxne : P z.1 3 ≠ q.1.1 w.1 := by
      intro h
      have hqP3w : q.1.1 (P z.1 3) = w.1 := by
        calc
          q.1.1 (P z.1 3) = q.1.1 (q.1.1 w.1) := congrArg q.1.1 h
          _ = w.1 := q.1.property.1 _
      have hwP2 : w.1 = P z.1 2 := hqP3w.symm.trans (hP3mate z.1)
      have hcell21 : (P z.1 2).1 = (P z.1 1).1 := by
        calc
          (P z.1 2).1 = w.1.1 :=
            congrArg (fun x : mckayWormaldPort k => x.1) hwP2.symm
          _ = j := w.2.1
          _ = (P z.1 1).1 := (hP1 z.1).symm
      have hidx : (2 : Fin 4) = 1 := hzcell hcell21
      exact (by decide : (2 : Fin 4) ≠ 1) hidx
    refine ⟨⟨w.1, w.2.1, hyne⟩, ⟨P z.1 3, ?_, ?_⟩⟩
    · simpa using w.2.2.symm
    · simpa using hxne
  have hf1 : Function.Injective f1 := by
    intro z w h
    have hP : P z.1 3 = P w.1 3 := by
      simpa [f1] using
        congrArg (fun r : (Σ y : Y1, W1 y) => r.2.1) h
    apply Subtype.ext
    apply hP3_injective
    exact hP
  have hY1 : Fintype.card Y1 = k j - 1 := by
    simpa [Y1] using
      mckayWormaldPortCell_card_ne k j (q.1.1 e.1) e.2.2
  have hW1 (y : Y1) : Fintype.card (W1 y) = k (q.1.1 y.1).1 - 1 := by
    simpa [W1] using
      mckayWormaldPortCell_card_ne k (q.1.1 y.1).1 (q.1.1 y.1) rfl
  have hA1 : Fintype.card {z : Z // A1 z} ≤
      (mckayWormaldDegreeMaximum k - 1) ^ 2 := by
    calc
      Fintype.card {z : Z // A1 z} ≤ Fintype.card (Σ y : Y1, W1 y) :=
        Fintype.card_le_of_injective f1 hf1
      _ = ∑ y : Y1, Fintype.card (W1 y) := by
        rw [Fintype.card_sigma]
      _ ≤ ∑ y : Y1, (mckayWormaldDegreeMaximum k - 1) := by
        apply Finset.sum_le_sum
        intro y hy
        rw [hW1 y]
        exact Nat.sub_le_sub_right
          (mckayWormaldDegree_le_maximum k (q.1.1 y.1).1) 1
      _ = Fintype.card Y1 * (mckayWormaldDegreeMaximum k - 1) := by
        simp
      _ = (k j - 1) * (mckayWormaldDegreeMaximum k - 1) := by
        rw [hY1]
      _ ≤ (mckayWormaldDegreeMaximum k - 1) ^ 2 := by
        simpa [pow_two] using
          (Nat.mul_le_mul_right (mckayWormaldDegreeMaximum k - 1) hkj)
  calc
    Fintype.card {z : Z // A0 z ∨ A1 z} ≤
        Fintype.card {z : Z // A0 z} + Fintype.card {z : Z // A1 z} :=
      Fintype.card_subtype_or A0 A1
    _ ≤ (mckayWormaldDegreeMaximum k - 1) ^ 2 +
        (mckayWormaldDegreeMaximum k - 1) ^ 2 := Nat.add_le_add hA0 hA1
    _ = 2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 := by ring

theorem closeSwitchingTargetSupportCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (e : closeSwitchingTargetAddedEdgeChoice q) :
    Fintype.card
        {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
          (Function.Injective (fun t : Fin 4 =>
              (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
            L.Adj
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1) ∨
          (Function.Injective (fun t : Fin 4 =>
              (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
            L.Adj
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1)} ≤
      2 * mckayWormaldDegreeMaximum k *
        (mckayWormaldSupportDegreeMaximum L - 3) := by
  let Z := closeSwitchingTargetOutsideChoice i j q × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    closeSwitchingTargetPointMap q ⟨e, z⟩
  let A0 : Z → Prop := fun z =>
    Function.Injective (fun t : Fin 4 => (P z t).1) ∧
      L.Adj (P z 0).1 (P z 2).1
  let A1 : Z → Prop := fun z =>
    Function.Injective (fun t : Fin 4 => (P z t).1) ∧
      L.Adj (P z 1).1 (P z 3).1
  change Fintype.card {z : Z // A0 z ∨ A1 z} ≤
    2 * mckayWormaldDegreeMaximum k *
      (mckayWormaldSupportDegreeMaximum L - 3)
  have hP0 (z : Z) : (P z 0).1 = i := by
    simpa [P, closeSwitchingTargetPointMap] using e.2.1
  have hP1 (z : Z) : (P z 1).1 = j := by
    simpa [P, closeSwitchingTargetPointMap] using e.2.2
  have hP2_injective : Function.Injective (fun z : Z => P z 2) := by
    simpa [P, closeSwitchingTargetPointMap] using
      (closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective q)
  have hP3mate (z : Z) : q.1.1 (P z 3) = P z 2 := by
    simpa [P, closeSwitchingTargetPointMap] using
      (closeSwitchingTargetOrientedEndpointPair_mate_symm q z.1 z.2)
  have hP3_injective : Function.Injective (fun z : Z => P z 3) := by
    intro z w h
    apply hP2_injective
    calc
      P z 2 = q.1.1 (P z 3) := (hP3mate z).symm
      _ = q.1.1 (P w 3) := congrArg q.1.1 h
      _ = P w 2 := hP3mate w
  have hKij :
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)).multiplicity i j ≠ 0 := by
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hLij : L.Adj i j := hKsupport hKij
  have hLji : L.Adj j i := (L.adj_comm i j).mp hLij
  have hsupport_excluding (v w : Fin n) (hvw : v ≠ w)
      (hvwL : L.Adj v w) :
      Fintype.card
          {u : {x : Fin n // L.Adj v x} //
            ¬ (u = ⟨v, L.loop v⟩ ∨ u = ⟨w, hvwL⟩)} ≤
        mckayWormaldSupportDegreeMaximum L - 3 := by
    let N := {x : Fin n // L.Adj v x}
    let u0 : N := ⟨v, L.loop v⟩
    let u1 : N := ⟨w, hvwL⟩
    change Fintype.card {u : N // ¬ (u = u0 ∨ u = u1)} ≤
      mckayWormaldSupportDegreeMaximum L - 3
    have hu01 : u0 ≠ u1 := by
      intro h
      apply hvw
      exact congrArg Subtype.val h
    have hsub : Fintype.card {u : N // u = u0 ∨ u = u1} ≤
        Fintype.card N :=
      Fintype.card_subtype_le _
    have hN2 : 2 ≤ Fintype.card N := by
      rw [Fintype.card_subtype_eq_or_eq_of_ne hu01] at hsub
      exact hsub
    have hcomp : Fintype.card {u : N // ¬ (u = u0 ∨ u = u1)} =
        Fintype.card N - 2 := by
      rw [Fintype.card_subtype_compl (fun u : N => u = u0 ∨ u = u1)]
      rw [Fintype.card_subtype_eq_or_eq_of_ne hu01]
    have hdegree : Fintype.card N + 1 ≤
        mckayWormaldSupportDegreeMaximum L := by
      simpa [N, mckayWormaldSupportDegree] using
        (mckayWormaldSupportDegree_le_maximum L v)
    rw [hcomp]
    omega
  have hS0 :
      Fintype.card
          {u : {x : Fin n // L.Adj i x} //
            ¬ (u = ⟨i, L.loop i⟩ ∨ u = ⟨j, hLij⟩)} ≤
        mckayWormaldSupportDegreeMaximum L - 3 := by
    exact hsupport_excluding i j (ne_of_lt hij) hLij
  let S0 := {u : {x : Fin n // L.Adj i x} //
    ¬ (u = ⟨i, L.loop i⟩ ∨ u = ⟨j, hLij⟩)}
  let X0 : S0 → Type := fun u =>
    {x : mckayWormaldPort k // x.1 = u.1.1}
  let f0 : {z : Z // A0 z} → Σ u : S0, X0 u := fun z => by
    have hzcell : Function.Injective (fun t : Fin 4 => (P z.1 t).1) := z.2.1
    have hadj : L.Adj i (P z.1 2).1 := by
      simpa [hP0 z.1] using z.2.2
    have hne_i : (P z.1 2).1 ≠ i := by
      intro h
      have hidx : (2 : Fin 4) = 0 := hzcell (by
        calc
          (P z.1 2).1 = i := h
          _ = (P z.1 0).1 := (hP0 z.1).symm)
      exact (by decide : (2 : Fin 4) ≠ 0) hidx
    have hne_j : (P z.1 2).1 ≠ j := by
      intro h
      have hidx : (2 : Fin 4) = 1 := hzcell (by
        calc
          (P z.1 2).1 = j := h
          _ = (P z.1 1).1 := (hP1 z.1).symm)
      exact (by decide : (2 : Fin 4) ≠ 1) hidx
    let u : {x : Fin n // L.Adj i x} := ⟨(P z.1 2).1, hadj⟩
    have hu : ¬ (u = ⟨i, L.loop i⟩ ∨ u = ⟨j, hLij⟩) := by
      intro h
      rcases h with h | h
      · apply hne_i
        simpa [u] using congrArg Subtype.val h
      · apply hne_j
        simpa [u] using congrArg Subtype.val h
    refine ⟨⟨u, hu⟩, ⟨P z.1 2, ?_⟩⟩
    rfl
  have hf0 : Function.Injective f0 := by
    intro z w h
    have hP : P z.1 2 = P w.1 2 := by
      simpa [f0] using
        congrArg (fun r : (Σ u : S0, X0 u) => r.2.1) h
    apply Subtype.ext
    apply hP2_injective
    exact hP
  have hX0 (u : S0) : Fintype.card (X0 u) = k u.1.1 := by
    simpa [X0] using
      (Fintype.card_congr (mckayWormaldPortCellEquiv k u.1.1)).symm
  have hA0 : Fintype.card {z : Z // A0 z} ≤
      mckayWormaldDegreeMaximum k *
        (mckayWormaldSupportDegreeMaximum L - 3) := by
    calc
      Fintype.card {z : Z // A0 z} ≤ Fintype.card (Σ u : S0, X0 u) :=
        Fintype.card_le_of_injective f0 hf0
      _ = ∑ u : S0, Fintype.card (X0 u) := by
        rw [Fintype.card_sigma]
      _ ≤ ∑ u : S0, mckayWormaldDegreeMaximum k := by
        apply Finset.sum_le_sum
        intro u hu
        rw [hX0 u]
        exact mckayWormaldDegree_le_maximum k u.1.1
      _ = Fintype.card S0 * mckayWormaldDegreeMaximum k := by
        simp
      _ ≤ (mckayWormaldSupportDegreeMaximum L - 3) *
          mckayWormaldDegreeMaximum k :=
        Nat.mul_le_mul_right _ hS0
      _ = mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) := by ring
  have hS1 :
      Fintype.card
          {u : {x : Fin n // L.Adj j x} //
            ¬ (u = ⟨j, L.loop j⟩ ∨ u = ⟨i, hLji⟩)} ≤
        mckayWormaldSupportDegreeMaximum L - 3 := by
    exact hsupport_excluding j i (ne_of_gt hij) hLji
  let S1 := {u : {x : Fin n // L.Adj j x} //
    ¬ (u = ⟨j, L.loop j⟩ ∨ u = ⟨i, hLji⟩)}
  let X1 : S1 → Type := fun u =>
    {x : mckayWormaldPort k // x.1 = u.1.1}
  let f1 : {z : Z // A1 z} → Σ u : S1, X1 u := fun z => by
    have hzcell : Function.Injective (fun t : Fin 4 => (P z.1 t).1) := z.2.1
    have hadj : L.Adj j (P z.1 3).1 := by
      simpa [hP1 z.1] using z.2.2
    have hne_j : (P z.1 3).1 ≠ j := by
      intro h
      have hidx : (3 : Fin 4) = 1 := hzcell (by
        calc
          (P z.1 3).1 = j := h
          _ = (P z.1 1).1 := (hP1 z.1).symm)
      exact (by decide : (3 : Fin 4) ≠ 1) hidx
    have hne_i : (P z.1 3).1 ≠ i := by
      intro h
      have hidx : (3 : Fin 4) = 0 := hzcell (by
        calc
          (P z.1 3).1 = i := h
          _ = (P z.1 0).1 := (hP0 z.1).symm)
      exact (by decide : (3 : Fin 4) ≠ 0) hidx
    let u : {x : Fin n // L.Adj j x} := ⟨(P z.1 3).1, hadj⟩
    have hu : ¬ (u = ⟨j, L.loop j⟩ ∨ u = ⟨i, hLji⟩) := by
      intro h
      rcases h with h | h
      · apply hne_j
        simpa [u] using congrArg Subtype.val h
      · apply hne_i
        simpa [u] using congrArg Subtype.val h
    refine ⟨⟨u, hu⟩, ⟨P z.1 3, ?_⟩⟩
    rfl
  have hf1 : Function.Injective f1 := by
    intro z w h
    have hP : P z.1 3 = P w.1 3 := by
      simpa [f1] using
        congrArg (fun r : (Σ u : S1, X1 u) => r.2.1) h
    apply Subtype.ext
    apply hP3_injective
    exact hP
  have hX1 (u : S1) : Fintype.card (X1 u) = k u.1.1 := by
    simpa [X1] using
      (Fintype.card_congr (mckayWormaldPortCellEquiv k u.1.1)).symm
  have hA1 : Fintype.card {z : Z // A1 z} ≤
      mckayWormaldDegreeMaximum k *
        (mckayWormaldSupportDegreeMaximum L - 3) := by
    calc
      Fintype.card {z : Z // A1 z} ≤ Fintype.card (Σ u : S1, X1 u) :=
        Fintype.card_le_of_injective f1 hf1
      _ = ∑ u : S1, Fintype.card (X1 u) := by
        rw [Fintype.card_sigma]
      _ ≤ ∑ u : S1, mckayWormaldDegreeMaximum k := by
        apply Finset.sum_le_sum
        intro u hu
        rw [hX1 u]
        exact mckayWormaldDegree_le_maximum k u.1.1
      _ = Fintype.card S1 * mckayWormaldDegreeMaximum k := by
        simp
      _ ≤ (mckayWormaldSupportDegreeMaximum L - 3) *
          mckayWormaldDegreeMaximum k :=
        Nat.mul_le_mul_right _ hS1
      _ = mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) := by ring
  calc
    Fintype.card {z : Z // A0 z ∨ A1 z} ≤
        Fintype.card {z : Z // A0 z} + Fintype.card {z : Z // A1 z} :=
      Fintype.card_subtype_or A0 A1
    _ ≤ mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) +
        mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) :=
      Nat.add_le_add hA0 hA1
    _ = 2 * mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) := by ring

theorem closeSwitchingTargetUnsafeCollision_card_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (e : closeSwitchingTargetAddedEdgeChoice q) :
    Fintype.card
        {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
          ¬ (Function.Injective (fun t : Fin 4 =>
              (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
            ¬ L.Adj
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
            ¬ L.Adj
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
            mckayWormaldCellMultiplicity k q.1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
            mckayWormaldCellMultiplicity k q.1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0)} ≤
      4 * (mckayWormaldDegreeMaximum k - 1) +
        2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
        2 * mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) := by
  let Z := closeSwitchingTargetOutsideChoice i j q × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    closeSwitchingTargetPointMap q ⟨e, z⟩
  let I : Z → Prop := fun z =>
    Function.Injective (fun t : Fin 4 => (P z t).1)
  let L0 : Z → Prop := fun z => L.Adj (P z 0).1 (P z 2).1
  let L1 : Z → Prop := fun z => L.Adj (P z 1).1 (P z 3).1
  let M0 : Z → ℕ := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 0).1 (P z 2).1
  let M1 : Z → ℕ := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 1).1 (P z 3).1
  let E : Z → Prop := fun z => ¬ I z
  let C : Z → Prop := fun z =>
    (I z ∧ M0 z ≠ 0) ∨ (I z ∧ M1 z ≠ 0)
  let S : Z → Prop := fun z =>
    (I z ∧ L0 z) ∨ (I z ∧ L1 z)
  let U : Z → Prop := fun z =>
    ¬ (I z ∧ ¬ L0 z ∧ ¬ L1 z ∧ M0 z = 0 ∧ M1 z = 0)
  change Fintype.card {z : Z // U z} ≤
    4 * (mckayWormaldDegreeMaximum k - 1) +
      2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
      2 * mckayWormaldDegreeMaximum k *
        (mckayWormaldSupportDegreeMaximum L - 3)
  have hU (z : Z) (hz : U z) : E z ∨ C z ∨ S z := by
    by_cases hI : I z
    · by_cases hM0 : M0 z = 0
      · by_cases hM1 : M1 z = 0
        · by_cases hL0 : L0 z
          · exact Or.inr (Or.inr (Or.inl ⟨hI, hL0⟩))
          · by_cases hL1 : L1 z
            · exact Or.inr (Or.inr (Or.inr ⟨hI, hL1⟩))
            · exact False.elim (hz ⟨hI, hL0, hL1, hM0, hM1⟩)
        · exact Or.inr (Or.inl (Or.inr ⟨hI, hM1⟩))
      · exact Or.inr (Or.inl (Or.inl ⟨hI, hM0⟩))
    · exact Or.inl hI
  let f : {z : Z // U z} → {z : Z // E z ∨ C z ∨ S z} := fun z =>
    ⟨z.1, hU z.1 z.2⟩
  have hf : Function.Injective f := by
    intro z w h
    apply Subtype.ext
    change z.1 = w.1
    exact congrArg (fun r : {z : Z // E z ∨ C z ∨ S z} => r.1) h
  have hunion :
      Fintype.card {z : Z // E z ∨ C z ∨ S z} ≤
        Fintype.card {z : Z // E z} + Fintype.card {z : Z // C z} +
          Fintype.card {z : Z // S z} := by
    calc
      Fintype.card {z : Z // E z ∨ C z ∨ S z} ≤
          Fintype.card {z : Z // E z ∨ C z} +
            Fintype.card {z : Z // S z} := by
        simpa [or_assoc] using
          (Fintype.card_subtype_or (fun z : Z => E z ∨ C z) S)
      _ ≤ (Fintype.card {z : Z // E z} + Fintype.card {z : Z // C z}) +
            Fintype.card {z : Z // S z} := by
        exact Nat.add_le_add_right (Fintype.card_subtype_or E C) _
  have hE : Fintype.card {z : Z // E z} ≤
      4 * (mckayWormaldDegreeMaximum k - 1) := by
    simpa [Z, E, I, P] using
      (closeSwitchingTargetEndpointCollision_card_le hij q e)
  have hC : Fintype.card {z : Z // C z} ≤
      2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 := by
    simpa [Z, C, I, M0, M1, P] using
      (closeSwitchingTargetPreexistingCollision_card_le q e)
  have hS : Fintype.card {z : Z // S z} ≤
      2 * mckayWormaldDegreeMaximum k *
        (mckayWormaldSupportDegreeMaximum L - 3) := by
    simpa [Z, S, I, L0, L1, P] using
      (closeSwitchingTargetSupportCollision_card_le hij hKsupport q e)
  calc
    Fintype.card {z : Z // U z} ≤
        Fintype.card {z : Z // E z ∨ C z ∨ S z} :=
      Fintype.card_le_of_injective f hf
    _ ≤ Fintype.card {z : Z // E z} + Fintype.card {z : Z // C z} +
          Fintype.card {z : Z // S z} := hunion
    _ ≤ 4 * (mckayWormaldDegreeMaximum k - 1) +
          2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
          2 * mckayWormaldDegreeMaximum k *
            (mckayWormaldSupportDegreeMaximum L - 3) := by
      exact Nat.add_le_add (Nat.add_le_add hE hC) hS

theorem closeSwitchingTargetSafeOutsideChoice_card_ge {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (e : closeSwitchingTargetAddedEdgeChoice q) :
    2 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
        (4 * (mckayWormaldDegreeMaximum k - 1) +
          2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
          2 * mckayWormaldDegreeMaximum k *
            (mckayWormaldSupportDegreeMaximum L - 3)) ≤
      Fintype.card
        {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
          Function.Injective (fun t : Fin 4 =>
              (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
            ¬ L.Adj
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
            ¬ L.Adj
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
            mckayWormaldCellMultiplicity k q.1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
            mckayWormaldCellMultiplicity k q.1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
              (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
  let Z := closeSwitchingTargetOutsideChoice i j q × Fin 2
  let P : Z → Fin 4 → mckayWormaldPort k := fun z =>
    closeSwitchingTargetPointMap q ⟨e, z⟩
  let I : Z → Prop := fun z =>
    Function.Injective (fun t : Fin 4 => (P z t).1)
  let L0 : Z → Prop := fun z => L.Adj (P z 0).1 (P z 2).1
  let L1 : Z → Prop := fun z => L.Adj (P z 1).1 (P z 3).1
  let M0 : Z → ℕ := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 0).1 (P z 2).1
  let M1 : Z → ℕ := fun z =>
    mckayWormaldCellMultiplicity k q.1 (P z 1).1 (P z 3).1
  let Safe : Z → Prop := fun z =>
    I z ∧ ¬ L0 z ∧ ¬ L1 z ∧ M0 z = 0 ∧ M1 z = 0
  let U : Z → Prop := fun z => ¬ Safe z
  change 2 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
        (4 * (mckayWormaldDegreeMaximum k - 1) +
          2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
          2 * mckayWormaldDegreeMaximum k *
            (mckayWormaldSupportDegreeMaximum L - 3)) ≤
      Fintype.card {z : Z // Safe z}
  have hZ : Fintype.card Z =
      2 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) := by
    change Fintype.card
      (closeSwitchingTargetOutsideChoice i j q × Fin 2) = _
    rw [Fintype.card_prod, Fintype.card_fin,
      closeSwitchingTargetOutsideChoice_card i j q hKsupport]
    ring
  have hU : Fintype.card {z : Z // U z} ≤
      4 * (mckayWormaldDegreeMaximum k - 1) +
        2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
        2 * mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3) := by
    simpa [Z, U, Safe, I, L0, L1, M0, M1, P] using
      (closeSwitchingTargetUnsafeCollision_card_le hij hKsupport q e)
  have hcomp : Fintype.card {z : Z // U z} =
      Fintype.card Z - Fintype.card {z : Z // Safe z} := by
    simpa [U, Safe] using
      (Fintype.card_subtype_compl (α := Z) (fun z : Z => Safe z))
  have hsafe_le : Fintype.card {z : Z // Safe z} ≤ Fintype.card Z :=
    Fintype.card_subtype_le _
  have hreverse : Fintype.card Z - Fintype.card {z : Z // U z} =
      Fintype.card {z : Z // Safe z} := by
    omega
  calc
    2 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
          (4 * (mckayWormaldDegreeMaximum k - 1) +
            2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
            2 * mckayWormaldDegreeMaximum k *
              (mckayWormaldSupportDegreeMaximum L - 3)) =
        Fintype.card Z -
          (4 * (mckayWormaldDegreeMaximum k - 1) +
            2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
            2 * mckayWormaldDegreeMaximum k *
              (mckayWormaldSupportDegreeMaximum L - 3)) := by
      rw [hZ]
    _ ≤ Fintype.card Z - Fintype.card {z : Z // U z} :=
      Nat.sub_le_sub_left hU _
    _ = Fintype.card {z : Z // Safe z} := hreverse

/-- The reverse switchings from `q` that are safe: the four endpoints lie in distinct cells and
both new pairs `(P 0, P 2)` and `(P 1, P 3)` are outside `L` and absent from `q`. -/
def closeSwitchingTargetSafeChoice {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :=
  {z : closeSwitchingTargetChoice q //
    Function.Injective (fun t =>
        (closeSwitchingTargetPointMap q z t).1) ∧
      ¬ L.Adj (closeSwitchingTargetPointMap q z 0).1
        (closeSwitchingTargetPointMap q z 2).1 ∧
      ¬ L.Adj (closeSwitchingTargetPointMap q z 1).1
        (closeSwitchingTargetPointMap q z 3).1 ∧
      mckayWormaldCellMultiplicity k q.1
          (closeSwitchingTargetPointMap q z 0).1
          (closeSwitchingTargetPointMap q z 2).1 = 0 ∧
      mckayWormaldCellMultiplicity k q.1
          (closeSwitchingTargetPointMap q z 1).1
          (closeSwitchingTargetPointMap q z 3).1 = 0}

noncomputable instance closeSwitchingTargetSafeChoiceFintype {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    Fintype (closeSwitchingTargetSafeChoice i j q) := by
  unfold closeSwitchingTargetSafeChoice
  infer_instance

theorem closeSwitchingTargetSafeChoice_card_ge_sum {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    (Fintype.card (closeSwitchingTargetAddedEdgeChoice q) *
      (2 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
        mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
        (4 * (mckayWormaldDegreeMaximum k - 1) +
          2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
          2 * mckayWormaldDegreeMaximum k *
            (mckayWormaldSupportDegreeMaximum L - 3)))) ≤
      Fintype.card (closeSwitchingTargetSafeChoice i j q) := by
  classical
  let T :=
    Σ e : closeSwitchingTargetAddedEdgeChoice q,
      {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
        Function.Injective (fun t : Fin 4 =>
            (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
          ¬ L.Adj
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
          ¬ L.Adj
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
          mckayWormaldCellMultiplicity k q.1
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
          mckayWormaldCellMultiplicity k q.1
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
            (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0}
  let : Fintype T := by
    dsimp [T]
    infer_instance
  let f : T → closeSwitchingTargetSafeChoice i j q := fun z =>
    ⟨⟨z.1, z.2.1⟩, z.2.2⟩
  have hf : Function.Injective f := by
    intro a b h
    rcases a with ⟨e, a⟩
    rcases b with ⟨e', b⟩
    have hchoice :
        (⟨e, a.1⟩ : closeSwitchingTargetChoice q) =
          ⟨e', b.1⟩ := congrArg Subtype.val h
    have he : e = e' := congrArg Prod.fst hchoice
    subst e'
    have hz : a.1 = b.1 := congrArg Prod.snd hchoice
    exact Sigma.ext rfl (heq_of_eq (Subtype.ext hz))
  have hcardT :
      Fintype.card T =
        ∑ e : closeSwitchingTargetAddedEdgeChoice q,
          Fintype.card
            {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
              Function.Injective (fun t : Fin 4 =>
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
                ¬ L.Adj
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
                ¬ L.Adj
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
                mckayWormaldCellMultiplicity k q.1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
                mckayWormaldCellMultiplicity k q.1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
    dsimp [T]
    rw [Fintype.card_sigma]
  let c :=
    2 * (Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) -
      mckayWormaldMultigraphEdgeCount
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
      (4 * (mckayWormaldDegreeMaximum k - 1) +
        2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
        2 * mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3))
  have hsum :
      (∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
        Fintype.card (closeSwitchingTargetSafeChoice i j q) := by
    calc
      (∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
        ∑ e : closeSwitchingTargetAddedEdgeChoice q,
          Fintype.card
            {z : closeSwitchingTargetOutsideChoice i j q × Fin 2 //
              Function.Injective (fun t : Fin 4 =>
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ t).1) ∧
                ¬ L.Adj
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 ∧
                ¬ L.Adj
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 ∧
                mckayWormaldCellMultiplicity k q.1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 0).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 2).1 = 0 ∧
                mckayWormaldCellMultiplicity k q.1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 1).1
                  (closeSwitchingTargetPointMap q ⟨e, z⟩ 3).1 = 0} := by
        exact Finset.sum_le_sum (s := (Finset.univ :
          Finset (closeSwitchingTargetAddedEdgeChoice q)))
          (fun e _ => closeSwitchingTargetSafeOutsideChoice_card_ge
            hij hKsupport q e)
      _ = Fintype.card T := hcardT.symm
      _ ≤ Fintype.card (closeSwitchingTargetSafeChoice i j q) :=
        Fintype.card_le_of_injective f hf
  simpa [c, Finset.sum_const, mul_assoc] using hsum

/-- A safe reverse switching from `q ∈ 𝒞(L, H + ij; k)` gives a close-switching incidence. -/
def closeSwitchingTargetSafeChoice_incidence {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n) (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (z : closeSwitchingTargetSafeChoice i j q) :
    mckayWormaldCloseSwitchingIncidence L H k i j := by
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)
  let P := closeSwitchingTargetPointMap q z.1
  have hcells := z.2.1
  have hnewL0 := z.2.2.1
  have hnewL1 := z.2.2.2.1
  have hnewzero0 := z.2.2.2.2.1
  have hnewzero1 := z.2.2.2.2.2
  have hcellsP : Function.Injective (fun t => (P t).1) := by
    simpa [P] using hcells
  have hP : Function.Injective P := by
    intro a b hab
    apply hcellsP
    exact congrArg (fun x : mckayWormaldPort k => x.1) hab
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingTargetPointMap] using z.1.1.2.1
  have hP1 : (P 1).1 = j := by
    simpa [P, closeSwitchingTargetPointMap] using z.1.1.2.2
  have hnewL0P : ¬ L.Adj (P 0).1 (P 2).1 := by
    simpa [P] using hnewL0
  have hnewL1P : ¬ L.Adj (P 1).1 (P 3).1 := by
    simpa [P] using hnewL1
  have hnewzero0P :
      mckayWormaldCellMultiplicity k q.1 (P 0).1 (P 2).1 = 0 := by
    simpa [P] using hnewzero0
  have hnewzero1P :
      mckayWormaldCellMultiplicity k q.1 (P 1).1 (P 3).1 = 0 := by
    simpa [P] using hnewzero1
  have hold : ∀ t, q.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingTargetPointMap_oldPairLaw q z.1
  have hKij : K.multiplicity i j ≠ 0 := by
    simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hreq_ij :
      mckayWormaldRequiredCellMultiplicity K i j =
        mckayWormaldRequiredCellMultiplicity H i j + 1 := by
    simp [K, mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, ne_of_lt hij]
  have hKrequired : ∀ {u v : Fin n},
      ¬ closeSwitchingCellPairAffected P u v →
        mckayWormaldRequiredCellMultiplicity K u v =
          mckayWormaldRequiredCellMultiplicity H u v := by
    intro u v hnot
    have hsingle : ¬ ((u = i ∧ v = j) ∨ (u = j ∧ v = i)) := by
      intro h
      apply hnot
      rcases h with h | h
      · rcases h with ⟨hu, hv⟩
        exact Or.inl ⟨hu.trans hP0.symm, hv.trans hP1.symm⟩
      · rcases h with ⟨hu, hv⟩
        exact Or.inr (Or.inl ⟨hu.trans hP1.symm, hv.trans hP0.symm⟩)
    simp [K, mckayWormaldRequiredCellMultiplicity, mckayWormaldMultigraphAdd,
      closeSwitchingSingleEdge, hsingle]
  have hKsupport' : mckayWormaldMultigraphSupportedBy K L := by
    simpa [K] using hKsupport
  let A := closeSwitchingTargetOutsideEndpointPair q z.1.2.1
  have hKoldZero : K.multiplicity (P 2).1 (P 3).1 = 0 := by
    have hzero : K.multiplicity A.1.1 A.2.1 = 0 := by
      simpa [A] using
        (closeSwitchingTargetOutsideEndpointPair_multiplicity_eq_zero
          q z.1.2.1)
    by_cases hb : z.1.2.2 = 0
    · simpa [P, A, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using hzero
    · calc
        K.multiplicity (P 2).1 (P 3).1 = K.multiplicity A.2.1 A.1.1 := by
          simp [P, A, closeSwitchingTargetPointMap,
            closeSwitchingTargetOrientedEndpointPair, hb]
        _ = K.multiplicity A.1.1 A.2.1 := K.multiplicity_comm _ _
        _ = 0 := hzero
  have hKoldPositive :
      0 < mckayWormaldCellMultiplicity k q.1 (P 2).1 (P 3).1 := by
    have hpos0 : 0 < mckayWormaldCellMultiplicity k q.1 A.1.1 A.2.1 := by
      have hpos :=
        mckayWormaldUnprescribedPairingEdgeOccurrence_cellMultiplicity_pos
          (p := q) z.1.2.1
      simpa [A, closeSwitchingTargetOutsideEndpointPair,
        mckayWormaldUnprescribedPairingEdgeOccurrenceSourcePoint,
        mckayWormaldPairingEdgeOccurrenceSourcePoint] using hpos
    by_cases hb : z.1.2.2 = 0
    · simpa [P, A, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using hpos0
    · have hpos1 : 0 < mckayWormaldCellMultiplicity k q.1 A.2.1 A.1.1 := by
        rw [mckayWormaldCellMultiplicity_comm k q.1]
        exact hpos0
      simpa [P, A, closeSwitchingTargetPointMap,
        closeSwitchingTargetOrientedEndpointPair, hb] using hpos1
  let pH :=
    mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_safe_cells
      L H K i j q P hP hold hcellsP hP0 hP1 hnewL0P hnewL1P
      hnewzero0P hnewzero1P hKoldPositive hKoldZero hKij hreq_ij hKrequired
      hKsupport'
  have hr0 : pH.1.1 (P 0) = P 2 := by
    change (closeSwitchingOnMap q.1 P hP hold).1 (P 0) = P 2
    calc
      (closeSwitchingOnMap q.1 P hP hold).1 (P 0) =
          closeSwitchingMateOnMap q.1 P (P 0) :=
        closeSwitchingOnMap_apply q.1 P hP hold (P 0)
      _ = P 2 := closeSwitchingMateOnMap_apply q.1 P hP 0
  have hr1 : pH.1.1 (P 1) = P 3 := by
    change (closeSwitchingOnMap q.1 P hP hold).1 (P 1) = P 3
    calc
      (closeSwitchingOnMap q.1 P hP hold).1 (P 1) =
          closeSwitchingMateOnMap q.1 P (P 1) :=
        closeSwitchingOnMap_apply q.1 P hP hold (P 1)
      _ = P 3 := closeSwitchingMateOnMap_apply q.1 P hP 1
  have hHzero0 : H.multiplicity i (P 2).1 = 0 := by
    by_contra h
    apply hnewL0P
    simpa [hP0] using hHsupport h
  have hHzero1 : H.multiplicity j (P 3).1 = 0 := by
    by_contra h
    apply hnewL1P
    simpa [hP1] using hHsupport h
  have hres0 : H.multiplicity i (pH.1.1 (P 0)).1 = 0 := by
    rw [hr0]
    exact hHzero0
  have hres1 : H.multiplicity j (pH.1.1 (P 1)).1 = 0 := by
    rw [hr1]
    exact hHzero1
  let x0 : mckayWormaldResidualCellPortFiber pH i :=
    ⟨⟨P 0, hP0⟩, hres0⟩
  let x1 : mckayWormaldResidualCellPortFiber pH j :=
    ⟨⟨P 1, hP1⟩, hres1⟩
  let s : mckayWormaldCloseSwitchingSourceChoice L H k i j :=
    ⟨pH, x0, x1⟩
  have hmap : closeSwitchingPointMap s = closeSwitchingSwapEndpoints P := by
    funext t
    fin_cases t
    · rfl
    · exact hr0
    · rfl
    · exact hr1
  have hsP : Function.Injective (closeSwitchingPointMap s) := by
    rw [hmap]
    exact closeSwitchingSwapEndpoints_injective P hP
  have hinv := closeSwitchingOnMap_swap_inverse q.1 P hP hold
  let hP' := Classical.choose hinv
  have hinv' := Classical.choose_spec hinv
  let hold' := Classical.choose hinv'
  have hq := Classical.choose_spec hinv'
  refine ⟨s, ?_⟩
  refine ⟨hsP, q, ?_⟩
  have hpair :
      closeSwitchingOnMap (closeSwitchingOnMap q.1 P hP hold)
          (closeSwitchingSwapEndpoints P) hP' hold' =
        closeSwitchingOnMap s.1.1 (closeSwitchingPointMap s) hsP
          (closeSwitchingPointMap_oldPairLaw s) := by
    apply Subtype.ext
    change closeSwitchingMateOnMap
        (closeSwitchingOnMap q.1 P hP hold) (closeSwitchingSwapEndpoints P) =
      closeSwitchingMateOnMap s.1.1 (closeSwitchingPointMap s)
    rw [hmap]
    rfl
  exact hq.trans hpair

theorem closeSwitchingTargetSafeChoice_incidence_pointMap {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n) (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (z : closeSwitchingTargetSafeChoice i j q) :
    closeSwitchingPointMap
        (closeSwitchingTargetSafeChoice_incidence i j hij hHsupport hKsupport q z).1 =
      closeSwitchingSwapEndpoints (closeSwitchingTargetPointMap q z.1) := by
  rcases z with ⟨z, hz⟩
  have hP : Function.Injective (closeSwitchingTargetPointMap q z) := by
    intro a b hab
    apply hz.1
    exact congrArg (fun x : mckayWormaldPort k => x.1) hab
  funext t
  fin_cases t
  · rfl
  · unfold closeSwitchingTargetSafeChoice_incidence
    unfold mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    change closeSwitchingMateOnMap q.1
        (closeSwitchingTargetPointMap q z)
        (closeSwitchingTargetPointMap q z 0) =
      closeSwitchingTargetPointMap q z 2
    exact closeSwitchingMateOnMap_apply q.1
      (closeSwitchingTargetPointMap q z) hP 0
  · rfl
  · unfold closeSwitchingTargetSafeChoice_incidence
    unfold mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    change closeSwitchingMateOnMap q.1
        (closeSwitchingTargetPointMap q z)
        (closeSwitchingTargetPointMap q z 1) =
      closeSwitchingTargetPointMap q z 3
    exact closeSwitchingMateOnMap_apply q.1
      (closeSwitchingTargetPointMap q z) hP 1

theorem closeSwitchingTargetSafeChoice_incidence_target_spec {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n) (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k)
    (z : closeSwitchingTargetSafeChoice i j q) :
    ∃ hP : Function.Injective
        (closeSwitchingPointMap
          (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport q z).1),
      q.1 =
        closeSwitchingOnMap
          (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport q z).1.1.1
          (closeSwitchingPointMap
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport q z).1)
          hP
          (closeSwitchingPointMap_oldPairLaw
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport q z).1) := by
  let P := closeSwitchingTargetPointMap q z.1
  have hP : Function.Injective P := by
    intro a b hab
    apply z.2.1
    exact congrArg (fun x : mckayWormaldPort k => x.1) hab
  have hold : ∀ t, q.1.1 (P t) = P (closeSwitchingOldIndex t) := by
    simpa [P] using closeSwitchingTargetPointMap_oldPairLaw q z.1
  have htarget :
      closeSwitchingPointMap
          (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport q z).1 =
        closeSwitchingSwapEndpoints P := by
    simpa [P] using
      (closeSwitchingTargetSafeChoice_incidence_pointMap
        i j hij hHsupport hKsupport q z)
  have hsP : Function.Injective
      (closeSwitchingPointMap
        (closeSwitchingTargetSafeChoice_incidence
          i j hij hHsupport hKsupport q z).1) := by
    rw [htarget]
    exact closeSwitchingSwapEndpoints_injective P hP
  have hsourcePairing :
      (closeSwitchingTargetSafeChoice_incidence
          i j hij hHsupport hKsupport q z).1.1.1 =
        closeSwitchingOnMap q.1 P hP hold := by
    unfold closeSwitchingTargetSafeChoice_incidence
    unfold mckayWormaldCloseSwitchingOnMap_mem_graphClass_of_safe_cells
    rfl
  obtain ⟨hP', ⟨hold', hq⟩⟩ :=
    closeSwitchingOnMap_swap_inverse q.1 P hP hold
  refine ⟨hsP, ?_⟩
  have hpair :
      closeSwitchingOnMap (closeSwitchingOnMap q.1 P hP hold)
          (closeSwitchingSwapEndpoints P) hP' hold' =
        closeSwitchingOnMap
          (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport q z).1.1.1
          (closeSwitchingPointMap
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport q z).1)
          hsP
          (closeSwitchingPointMap_oldPairLaw
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport q z).1) := by
    simp [hsourcePairing, htarget]
  exact hq.trans hpair

theorem closeSwitchingTargetSafeChoice_incidence_injective {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    (i j : Fin n) (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (q : mckayWormaldGraphClass L
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) :
    Function.Injective (fun z : closeSwitchingTargetSafeChoice i j q =>
      closeSwitchingTargetSafeChoice_incidence i j hij hHsupport hKsupport q z) := by
  intro z w h
  have hs :
      (closeSwitchingTargetSafeChoice_incidence i j hij hHsupport hKsupport q z).1 =
        (closeSwitchingTargetSafeChoice_incidence i j hij hHsupport hKsupport q w).1 :=
    congrArg Subtype.val h
  have hsource :
      closeSwitchingPointMap
          (closeSwitchingTargetSafeChoice_incidence i j hij hHsupport hKsupport q z).1 =
        closeSwitchingPointMap
          (closeSwitchingTargetSafeChoice_incidence i j hij hHsupport hKsupport q w).1 :=
    congrArg closeSwitchingPointMap hs
  have htargetMap :
    closeSwitchingSwapEndpoints (closeSwitchingTargetPointMap q z.1) =
        closeSwitchingSwapEndpoints (closeSwitchingTargetPointMap q w.1) :=
    (closeSwitchingTargetSafeChoice_incidence_pointMap
      i j hij hHsupport hKsupport q z).symm.trans
      (hsource.trans (closeSwitchingTargetSafeChoice_incidence_pointMap
        i j hij hHsupport hKsupport q w))
  have hP0 :
      closeSwitchingTargetPointMap q z.1 0 =
        closeSwitchingTargetPointMap q w.1 0 := by
    have h := congrFun htargetMap 0
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using h
  have he : z.1.1 = w.1.1 := by
    apply Subtype.ext
    simpa [closeSwitchingTargetPointMap] using hP0
  have hP2 :
      closeSwitchingTargetPointMap q z.1 2 =
        closeSwitchingTargetPointMap q w.1 2 := by
    have h := congrFun htargetMap 1
    simpa [closeSwitchingSwapEndpoints, closeSwitchingSwapIndex] using h
  have horiented :
      (closeSwitchingTargetOrientedEndpointPair q z.1.2.1 z.1.2.2).1 =
        (closeSwitchingTargetOrientedEndpointPair q w.1.2.1 w.1.2.2).1 := by
    simpa [closeSwitchingTargetPointMap, he] using hP2
  have hout : z.1.2 = w.1.2 := by
    exact closeSwitchingTargetOrientedEndpointPair_sourcePoint_injective
      q horiented
  have hchoice : z.1 = w.1 := by
    exact Prod.ext he hout
  exact Subtype.ext hchoice

/-- McKay (1985) Lemma 3.2 before simplification:
`(μ_H(ij) + 1) (2 (e(G) - e(H + ij)) - c) N₂ ≤ M`, where
`c = 4 (k_max - 1) + 2 (k_max - 1)² + 2 k_max (l_max - 3)` bounds the excluded cases,
`N₂ = |𝒞(L, H + ij; k)|` and `M` is the number of incidences. -/
theorem mckayWormaldCloseSwitchingIncidence_card_ge {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) *
        (H.multiplicity i j + 1) *
        (2 * (Fintype.card (mckayWormaldPort k) / 2 -
          mckayWormaldMultigraphEdgeCount
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
          (4 * (mckayWormaldDegreeMaximum k - 1) +
            2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
            2 * mckayWormaldDegreeMaximum k *
              (mckayWormaldSupportDegreeMaximum L - 3))) ≤
      Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) := by
  classical
  let K := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)
  let G := mckayWormaldGraphClass L K k
  let S := Σ q : G, closeSwitchingTargetSafeChoice i j q
  let c :=
    2 * (Fintype.card (mckayWormaldPort k) / 2 -
      mckayWormaldMultigraphEdgeCount K) -
      (4 * (mckayWormaldDegreeMaximum k - 1) +
        2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
        2 * mckayWormaldDegreeMaximum k *
          (mckayWormaldSupportDegreeMaximum L - 3))
  let : Fintype G := by
    dsimp [G, K]
    infer_instance
  let : Fintype S := by
    dsimp [S]
    infer_instance
  let f : S → mckayWormaldCloseSwitchingIncidence L H k i j := fun z =>
    closeSwitchingTargetSafeChoice_incidence
      i j hij hHsupport hKsupport z.1 z.2
  have hf : Function.Injective f := by
    intro x y h
    rcases x with ⟨qx, x⟩
    rcases y with ⟨qy, y⟩
    change closeSwitchingTargetSafeChoice_incidence
        i j hij hHsupport hKsupport qx x =
      closeSwitchingTargetSafeChoice_incidence
        i j hij hHsupport hKsupport qy y at h
    have hs :
        (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport qx x).1 =
          (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport qy y).1 :=
      congrArg Subtype.val h
    obtain ⟨hPx, hxq⟩ :=
      closeSwitchingTargetSafeChoice_incidence_target_spec
        i j hij hHsupport hKsupport qx x
    obtain ⟨hPy, hyq⟩ :=
      closeSwitchingTargetSafeChoice_incidence_target_spec
        i j hij hHsupport hKsupport qy y
    have hsPairing :
        (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport qx x).1.1.1 =
          (closeSwitchingTargetSafeChoice_incidence
            i j hij hHsupport hKsupport qy y).1.1.1 :=
      congrArg (fun s : mckayWormaldCloseSwitchingSourceChoice L H k i j =>
        s.1.1) hs
    have hsMap :
        closeSwitchingPointMap
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport qx x).1 =
          closeSwitchingPointMap
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport qy y).1 :=
      congrArg (fun s : mckayWormaldCloseSwitchingSourceChoice L H k i j =>
        closeSwitchingPointMap s) hs
    have hswitch :
        closeSwitchingOnMap
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport qx x).1.1.1
            (closeSwitchingPointMap
              (closeSwitchingTargetSafeChoice_incidence
                i j hij hHsupport hKsupport qx x).1)
            hPx
            (closeSwitchingPointMap_oldPairLaw
              (closeSwitchingTargetSafeChoice_incidence
                i j hij hHsupport hKsupport qx x).1) =
          closeSwitchingOnMap
            (closeSwitchingTargetSafeChoice_incidence
              i j hij hHsupport hKsupport qy y).1.1.1
            (closeSwitchingPointMap
              (closeSwitchingTargetSafeChoice_incidence
                i j hij hHsupport hKsupport qy y).1)
            hPy
            (closeSwitchingPointMap_oldPairLaw
              (closeSwitchingTargetSafeChoice_incidence
                i j hij hHsupport hKsupport qy y).1) := by
      simp [hsPairing, hsMap]
    have hq : qx = qy := by
      apply Subtype.ext
      exact hxq.trans (hswitch.trans hyq.symm)
    cases hq
    have hxy : x = y := by
      apply closeSwitchingTargetSafeChoice_incidence_injective
        i j hij hHsupport hKsupport qx
      exact h
    cases hxy
    rfl
  have hocc (q : G) :
      Fintype.card (mckayWormaldPairingEdgeOccurrence q.1) =
        Fintype.card (mckayWormaldPort k) / 2 := by
    have h := pairingEdgeOccurrence_card_mul_two q.1
    omega
  have hadd (q : G) :
      Fintype.card (closeSwitchingTargetAddedEdgeChoice q) =
        H.multiplicity i j + 1 := by
    exact closeSwitchingTargetAddedEdgeChoice_card i j hij q hKsupport
  have hsafe (q : G) :
      (∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
        Fintype.card (closeSwitchingTargetSafeChoice i j q) := by
    simpa [c, K, hocc q, Finset.sum_const, mul_assoc] using
      (closeSwitchingTargetSafeChoice_card_ge_sum hij hKsupport q)
  have hS :
      (∑ q : G, ∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
        Fintype.card S := by
    change (∑ q : G, ∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
      Fintype.card (Σ q : G, closeSwitchingTargetSafeChoice i j q)
    rw [Fintype.card_sigma]
    exact Finset.sum_le_sum (s := (Finset.univ : Finset G))
      (fun q _ => hsafe q)
  have hmain :
      (∑ q : G, ∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
        Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) := by
    calc
      (∑ q : G, ∑ e : closeSwitchingTargetAddedEdgeChoice q, c) ≤
          Fintype.card S := hS
      _ ≤ Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) :=
        Fintype.card_le_of_injective f hf
  simpa [G, K, c, hadd, Finset.sum_const, mul_assoc] using hmain

/-- The factor `2 (e(G) - e(H + ij)) - c` in McKay (1985) Lemma 3.2, with `c` as in
`mckayWormaldCloseSwitchingIncidence_card_ge`. -/
def mckayWormaldCloseSwitchingSafeChoiceCount {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) : ℕ :=
  2 * (Fintype.card (mckayWormaldPort k) / 2 -
    mckayWormaldMultigraphEdgeCount
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j))) -
    (4 * (mckayWormaldDegreeMaximum k - 1) +
      2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
      2 * mckayWormaldDegreeMaximum k *
        (mckayWormaldSupportDegreeMaximum L - 3))

/-- If `k_max ≥ 1`, `l_max ≥ 3` and `e(H) + Δ ≤ M` (with `2M` ports), the non-loop safe-choice
count equals `2 (M - e(H) - Δ)`, the factor in McKay (1985) Lemma 3.2. -/
theorem mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (i j : Fin n) (M : ℕ) (hij : i < j)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hell : 3 ≤ mckayWormaldSupportDegreeMaximum L)
    (hbound :
      mckayWormaldMultigraphEdgeCount H +
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3) ≤ M) :
    mckayWormaldCloseSwitchingSafeChoiceCount L H k i j =
      2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3)) := by
  have hsingle :
      mckayWormaldMultigraphEdgeCount (closeSwitchingSingleEdge i j) = 1 :=
    mckayWormaldMultigraphEdgeCount_closeSwitchingSingleEdge_of_lt hij
  have hhalf : Fintype.card (mckayWormaldPort k) / 2 = M := by
    rw [hport]
    omega
  rw [mckayWormaldCloseSwitchingSafeChoiceCount, hhalf,
    mckayWormaldMultigraphEdgeCount_add, hsingle]
  have hcollision :
      4 * (mckayWormaldDegreeMaximum k - 1) +
          2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
          2 * mckayWormaldDegreeMaximum k *
            (mckayWormaldSupportDegreeMaximum L - 3) =
        2 * (mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3) - 1) := by
    have hsum :
        mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3 =
          mckayWormaldDegreeMaximum k +
            (mckayWormaldSupportDegreeMaximum L - 3) := by
      omega
    rw [hsum]
    have hfactor :
        1 ≤ mckayWormaldDegreeMaximum k +
          (mckayWormaldSupportDegreeMaximum L - 3) := by
      omega
    have hprod :
        1 ≤ mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            (mckayWormaldSupportDegreeMaximum L - 3)) := by
      simpa using Nat.mul_le_mul hg hfactor
    have hprod' :
        mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              (mckayWormaldSupportDegreeMaximum L - 3)) - 1 + 1 =
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              (mckayWormaldSupportDegreeMaximum L - 3)) :=
      Nat.sub_add_cancel hprod
    have hg' : mckayWormaldDegreeMaximum k - 1 + 1 =
        mckayWormaldDegreeMaximum k := Nat.sub_add_cancel hg
    have hell' : mckayWormaldSupportDegreeMaximum L - 3 + 3 =
        mckayWormaldSupportDegreeMaximum L := Nat.sub_add_cancel hell
    nlinarith
  rw [hcollision]
  have hdelta :
      1 ≤ mckayWormaldDegreeMaximum k *
        (mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L - 3) := by
    have hfactor :
        1 ≤ mckayWormaldDegreeMaximum k +
          mckayWormaldSupportDegreeMaximum L - 3 := by
      omega
    simpa using Nat.mul_le_mul hg hfactor
  omega

set_option maxHeartbeats 1000000 in
/-- Upper ratio bound for adding one non-loop edge `ij`, from McKay (1985) Lemmas 3.1 and 3.2:
`|𝒞(L, H + ij; k)| / |𝒞(L, H; k)| ≤ (k_i - h_i) (k_j - h_j) / ((μ_H(ij) + 1) S)`, where
`S = mckayWormaldCloseSwitchingSafeChoiceCount L H k i j`. Iterated over the edges of `J` it gives
Theorem 3.3. -/
theorem mckayWormaldGraphClass_add_singleEdge_ratio_le
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (hden : 0 < mckayWormaldCloseSwitchingSafeChoiceCount L H k i j)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
      (((k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (((H.multiplicity i j + 1 : ℕ) : ℝ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount L H k i j : ℝ)) := by
  have hL : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, ne_of_lt hij]
  have hupper :=
    mckayWormaldCloseSwitchingIncidence_card_le
      L H k i j hHsupport
  have hlower :=
    mckayWormaldCloseSwitchingIncidence_card_ge
      (k := k) hij hHsupport hKsupport
  have hcomp :
      Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) *
          (H.multiplicity i j + 1) *
            mckayWormaldCloseSwitchingSafeChoiceCount L H k i j ≤
        Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) := by
    simpa [mckayWormaldCloseSwitchingSafeChoiceCount, mul_assoc] using
      le_trans hlower hupper
  have hcardR :
      (0 : ℝ) <
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  have hdenR : (0 : ℝ) <
      ((H.multiplicity i j + 1 : ℕ) : ℝ) *
        (mckayWormaldCloseSwitchingSafeChoiceCount L H k i j : ℝ) := by
    positivity
  have hcompR :
      (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) *
          ((H.multiplicity i j + 1 : ℕ) : ℝ) *
            (mckayWormaldCloseSwitchingSafeChoiceCount L H k i j : ℝ) ≤
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
          (((k i - mckayWormaldMultigraphDegree H i) : ℕ) : ℝ) *
          (((k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) := by
    exact_mod_cast hcomp
  apply (div_le_div_iff₀ hcardR hdenR).2
  calc
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) *
        (((H.multiplicity i j + 1 : ℕ) : ℝ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount L H k i j : ℝ)) =
      (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) *
        ((H.multiplicity i j + 1 : ℕ) : ℝ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount L H k i j : ℝ) := by
            ring
    _ ≤
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
          (((k i - mckayWormaldMultigraphDegree H i) : ℕ) : ℝ) *
          (((k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) := hcompR
    _ =
        (((k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
      push_cast
      ring

set_option maxHeartbeats 1000000 in
/-- The same bound with McKay's denominator `(μ_H(ij) + 1) · 2 (M - e(H) - Δ)`, where `2M` is the
number of ports. -/
theorem mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hell : 3 ≤ mckayWormaldSupportDegreeMaximum L)
    (hbound :
      mckayWormaldMultigraphEdgeCount H +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum L - 3) + 1 ≤ M)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) ≤
      (((k i - mckayWormaldMultigraphDegree H i) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (((H.multiplicity i j + 1 : ℕ) : ℝ) *
          ((2 * (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldDegreeMaximum k *
              (mckayWormaldDegreeMaximum k +
                mckayWormaldSupportDegreeMaximum L - 3)) : ℕ) : ℝ)) := by
  have hbound' :
      mckayWormaldMultigraphEdgeCount H +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum L - 3) ≤ M := by
    omega
  have hsafe :=
    mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
      L H k i j M hij hport hg hell hbound'
  have hremaining :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 3) := by
    omega
  have hden :
      0 < mckayWormaldCloseSwitchingSafeChoiceCount L H k i j := by
    rw [hsafe]
    omega
  have hratio := mckayWormaldGraphClass_add_singleEdge_ratio_le
    hij hHsupport hKsupport hden hcard
  simpa [hsafe] using hratio

/-- The collision scale `Δ = k_max (k_max + l_max - 3)` of McKay (1985) Lemma 3.2. -/
def mckayWormaldCloseSwitchingDelta {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ) : ℕ :=
  mckayWormaldDegreeMaximum k *
    (mckayWormaldDegreeMaximum k +
      mckayWormaldSupportDegreeMaximum L - 3)

/-- The collision scale `Δ' = k_max (k_max + l_max - 1) + 2` of McKay (1985) Lemma 3.5. -/
def mckayWormaldCloseSwitchingDeltaPrime {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (k : Fin n → ℕ) : ℕ :=
  mckayWormaldDegreeMaximum k *
    (mckayWormaldDegreeMaximum k +
      mckayWormaldSupportDegreeMaximum L - 1) + 2

/-- The support graph `L` together with the edges `iy` and `jy`; used for the failure case of
Lemma 3.5 in which the two mates lie in a common cell `y`. -/
def mckayWormaldCloseSwitchingCellSupport {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (i y j : Fin n) : MckayWormaldSupportGraph (Fin n) where
  Adj u v := L.Adj u v ∨
    ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
    ((u = j ∧ v = y) ∨ (u = y ∧ v = j))
  adj_comm := by
    intro u v
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl ((L.adj_comm u v).mp h)
      · rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · intro h
      rcases h with h | h | h
      · exact Or.inl ((L.adj_comm v u).mp h)
      · rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
  loop := by
    intro v
    exact Or.inl (L.loop v)

/-- The support graph `L` together with the edges `iy` and `jy'`; used for the failure case of
Lemma 3.5 in which the cells `y`, `y'` of the two mates are adjacent in `L`. -/
def mckayWormaldCloseSwitchingTwoEdgeSupport {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (i y j y' : Fin n) : MckayWormaldSupportGraph (Fin n) where
  Adj u v := L.Adj u v ∨
    ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
    ((u = j ∧ v = y') ∨ (u = y' ∧ v = j))
  adj_comm := by
    intro u v
    constructor
    · intro h
      rcases h with h | h | h
      · exact Or.inl ((L.adj_comm u v).mp h)
      · rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
    · intro h
      rcases h with h | h | h
      · exact Or.inl ((L.adj_comm v u).mp h)
      · rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩))
  loop := by
    intro v
    exact Or.inl (L.loop v)

lemma mckayWormaldCloseSwitchingTwoEdgeSupport_left_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j y' : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge i y)
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') := by
  intro u v huv
  by_cases hpair : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
  · exact Or.inr (Or.inl hpair)
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingTwoEdgeSupport_right_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j y' : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge j y')
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') := by
  intro u v huv
  by_cases hpair : (u = j ∧ v = y') ∨ (u = y' ∧ v = j)
  · exact Or.inr (Or.inr hpair)
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingTwoEdgeSupport_twoEdge_profile_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (i y j y' : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
        (closeSwitchingSingleEdge j y'))
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') := by
  intro u v huv
  simp only [mckayWormaldMultigraphAdd] at huv
  by_cases hH : H.multiplicity u v = 0
  · by_cases h1 : (closeSwitchingSingleEdge i y).multiplicity u v = 0
    · have h2 : (closeSwitchingSingleEdge j y').multiplicity u v ≠ 0 := by
        intro h2
        apply huv
        simp [hH, h1, h2]
      exact mckayWormaldCloseSwitchingTwoEdgeSupport_right_edge_supported
        L i y j y' h2
    · exact mckayWormaldCloseSwitchingTwoEdgeSupport_left_edge_supported
        L i y j y' h1
  · exact Or.inl (hHsupport hH)

lemma mckayWormaldCloseSwitchingTwoEdgeSupport_degree_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j y' v : Fin n) :
    mckayWormaldSupportDegree
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') v ≤
      mckayWormaldSupportDegree L v + 2 := by
  let old : Finset (Fin n) := Finset.univ.filter (fun w => L.Adj v w)
  let first : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = i ∧ w = y) ∨ (v = y ∧ w = i))
  let second : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = j ∧ w = y') ∨ (v = y' ∧ w = j))
  have hnew :
      Fintype.card
          {w : Fin n //
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y').Adj v w} =
        (old ∪ first ∪ second).card := by
    let e :
        {w : Fin n //
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y').Adj v w} ≃
          (↑(Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = j ∧ w = y') ∨ (v = y' ∧ w = j)))) : Type) :=
      { toFun := fun x =>
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [mckayWormaldCloseSwitchingTwoEdgeSupport] using x.2⟩⟩
        invFun := fun x =>
          ⟨x.1, by
            have hx := x.2
            change x.1 ∈ Finset.univ.filter
              (fun w => L.Adj v w ∨
                ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
                ((v = j ∧ w = y') ∨ (v = y' ∧ w = j))) at hx
            exact (Finset.mem_filter.mp hx).2⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun w => Subtype.ext rfl }
    have hfilter :
        Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = j ∧ w = y') ∨ (v = y' ∧ w = j))) =
          old ∪ first ∪ second := by
      ext w
      simp [old, first, second, Finset.mem_union]
    rw [Fintype.card_congr e, Fintype.card_coe, hfilter]
  have hfirst : first.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    rcases (by simpa [first] using hu) with hu | hu <;>
      rcases (by simpa [first] using hw) with hw | hw <;>
      simp_all
  have hsecond : second.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    rcases (by simpa [second] using hu) with hu | hu <;>
      rcases (by simpa [second] using hw) with hw | hw <;>
      simp_all
  have hold :
      Fintype.card {w : Fin n // L.Adj v w} = old.card := by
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
  have hunion : (old ∪ first ∪ second).card ≤ old.card + 2 := by
    calc
      (old ∪ first ∪ second).card ≤ (old ∪ first).card + second.card :=
        Finset.card_union_le _ _
      _ ≤ (old.card + first.card) + second.card := by
        gcongr
        exact Finset.card_union_le _ _
      _ ≤ old.card + 2 := by omega
  unfold mckayWormaldSupportDegree
  rw [hnew, hold]
  omega

lemma mckayWormaldCloseSwitchingTwoEdgeSupport_degreeMaximum_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j y' : Fin n) :
    mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
  refine Finset.sup_le ?_
  intro v hv
  have hdeg := mckayWormaldCloseSwitchingTwoEdgeSupport_degree_le L i y j y' v
  have hmax := mckayWormaldSupportDegree_le_maximum L v
  exact hdeg.trans (Nat.add_le_add_right hmax 2)

lemma mckayWormaldCloseSwitchingTwoEdgeSupport_degreeMaximum_ge_three {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j y' : Fin n)
    (hiy : i ≠ y) :
    3 ≤ mckayWormaldSupportDegreeMaximum
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') := by
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y'
  let f : Fin 2 → {w : Fin n // V.Adj y w} := fun t =>
    if t = 0 then
      ⟨y, by exact V.loop y⟩
    else
      ⟨i, by
        change L.Adj y i ∨
          ((y = i ∧ i = y) ∨ (y = y ∧ i = i)) ∨
          ((y = j ∧ i = y') ∨ (y = y' ∧ i = j))
        exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hcard : 2 ≤ Fintype.card {w : Fin n // V.Adj y w} := by
    have hle := Fintype.card_le_of_injective f hf
    simpa using hle
  have hdeg : 3 ≤ mckayWormaldSupportDegree V y := by
    simp only [mckayWormaldSupportDegree]
    omega
  exact hdeg.trans (mckayWormaldSupportDegree_le_maximum V y)

/-- After removing the loop, the support neighbours of `y` number at most `l_max - 2`. -/
lemma mckayWormaldSupportNeighbor_card_le_sub_two {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (y : Fin n) :
    Fintype.card
        {u : {x : Fin n // L.Adj y x} //
          u ≠ ⟨y, L.loop y⟩} ≤
      mckayWormaldSupportDegreeMaximum L - 2 := by
  let N := {x : Fin n // L.Adj y x}
  let u0 : N := ⟨y, L.loop y⟩
  change Fintype.card {u : N // u ≠ u0} ≤
    mckayWormaldSupportDegreeMaximum L - 2
  have hcomp := Fintype.card_subtype_compl (α := N) (fun u : N => u = u0)
  rw [Fintype.card_subtype_eq u0] at hcomp
  have hdegree : Fintype.card N + 1 ≤
      mckayWormaldSupportDegreeMaximum L := by
    simpa [N, mckayWormaldSupportDegree] using
      (mckayWormaldSupportDegree_le_maximum L y)
  rw [hcomp]
  omega

lemma mckayWormaldCloseSwitchingCellSupport_degree_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j v : Fin n) :
    mckayWormaldSupportDegree
        (mckayWormaldCloseSwitchingCellSupport L i y j) v ≤
      mckayWormaldSupportDegree L v + 2 := by
  let old : Finset (Fin n) := Finset.univ.filter (fun w => L.Adj v w)
  let first : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = i ∧ w = y) ∨ (v = y ∧ w = i))
  let second : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = j ∧ w = y) ∨ (v = y ∧ w = j))
  have hnew :
      Fintype.card
          {w : Fin n //
            (mckayWormaldCloseSwitchingCellSupport L i y j).Adj v w} =
        (old ∪ first ∪ second).card := by
    let e :
        {w : Fin n //
            (mckayWormaldCloseSwitchingCellSupport L i y j).Adj v w} ≃
          (↑(Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = j ∧ w = y) ∨ (v = y ∧ w = j)))) : Type) :=
      { toFun := fun x =>
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [mckayWormaldCloseSwitchingCellSupport] using x.2⟩⟩
        invFun := fun x =>
          ⟨x.1, by
            have hx := x.2
            change x.1 ∈ Finset.univ.filter
              (fun w => L.Adj v w ∨
                ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
                ((v = j ∧ w = y) ∨ (v = y ∧ w = j))) at hx
            exact (Finset.mem_filter.mp hx).2⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun w => Subtype.ext rfl }
    have hfilter :
        Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = j ∧ w = y) ∨ (v = y ∧ w = j))) =
          old ∪ first ∪ second := by
      ext w
      simp [old, first, second, Finset.mem_union]
    rw [Fintype.card_congr e, Fintype.card_coe, hfilter]
  have hfirst : first.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    rcases (by simpa [first] using hu) with hu | hu <;>
      rcases (by simpa [first] using hw) with hw | hw <;>
      simp_all
  have hsecond : second.card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro u hu w hw
    rcases (by simpa [second] using hu) with hu | hu <;>
      rcases (by simpa [second] using hw) with hw | hw <;>
      simp_all
  have hold :
      Fintype.card {w : Fin n // L.Adj v w} = old.card := by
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
  have hunion : (old ∪ first ∪ second).card ≤ old.card + 2 := by
    calc
      (old ∪ first ∪ second).card ≤ (old ∪ first).card + second.card :=
        Finset.card_union_le _ _
      _ ≤ (old.card + first.card) + second.card := by
        gcongr
        exact Finset.card_union_le _ _
      _ ≤ old.card + 2 := by omega
  unfold mckayWormaldSupportDegree
  rw [hnew, hold]
  omega

lemma mckayWormaldCloseSwitchingCellSupport_degreeMaximum_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j : Fin n) :
    mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingCellSupport L i y j) ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
  refine Finset.sup_le ?_
  intro v hv
  have hdeg := mckayWormaldCloseSwitchingCellSupport_degree_le L i y j v
  have hmax := mckayWormaldSupportDegree_le_maximum L v
  exact hdeg.trans (Nat.add_le_add_right hmax 2)

/-- If `i ≠ y`, the support graph `mckayWormaldCloseSwitchingCellSupport L i y j` has maximum
degree at least `3`. -/
lemma mckayWormaldCloseSwitchingCellSupport_degreeMaximum_ge_three {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j : Fin n)
    (hiy : i ≠ y) :
    3 ≤ mckayWormaldSupportDegreeMaximum
      (mckayWormaldCloseSwitchingCellSupport L i y j) := by
  let V := mckayWormaldCloseSwitchingCellSupport L i y j
  let f : Fin 2 → {w : Fin n // V.Adj y w} := fun t =>
    if t = 0 then
      ⟨y, by exact V.loop y⟩
    else
      ⟨i, by
        change L.Adj y i ∨
          ((y = i ∧ i = y) ∨ (y = y ∧ i = i)) ∨
          ((y = j ∧ i = y) ∨ (y = y ∧ i = j))
        exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hcard : 2 ≤ Fintype.card {w : Fin n // V.Adj y w} := by
    have hle := Fintype.card_le_of_injective f hf
    simpa using hle
  have hdeg : 3 ≤ mckayWormaldSupportDegree V y := by
    simp only [mckayWormaldSupportDegree]
    omega
  exact hdeg.trans (mckayWormaldSupportDegree_le_maximum V y)

/-- A conditioned two-edge profile still has a positive close-switching denominator under the
hypotheses of McKay (1985) Lemma 3.5. -/
theorem mckayWormaldCloseSwitchingConditionedSafeChoiceCount_pos {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (M : ℕ) (i y j : Fin n)
    (hiy : i ≠ y) (hjy : j ≠ y)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    0 < mckayWormaldCloseSwitchingSafeChoiceCount
      (mckayWormaldCloseSwitchingCellSupport L i y j)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y := by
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
  have hsingleI := hsingle_edge_count i y hiy
  have hsingleJ := hsingle_edge_count j y hjy
  have htotal :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge j y)) =
        mckayWormaldMultigraphEdgeCount H + 2 := by
    rw [mckayWormaldMultigraphEdgeCount_add,
      mckayWormaldMultigraphEdgeCount_add, hsingleI, hsingleJ]
  have hhalf : Fintype.card (mckayWormaldPort k) / 2 = M := by
    rw [hport]
    omega
  have hVmax :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldCloseSwitchingCellSupport L i y j) ≤
        mckayWormaldSupportDegreeMaximum L + 2 :=
    mckayWormaldCloseSwitchingCellSupport_degreeMaximum_le L i y j
  have hVlower :
      3 ≤ mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingCellSupport L i y j) :=
    mckayWormaldCloseSwitchingCellSupport_degreeMaximum_ge_three L i y j hiy
  have hglobal' :
      mckayWormaldMultigraphEdgeCount H +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum L - 1) + 2 < M := by
    unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
    omega
  unfold mckayWormaldCloseSwitchingSafeChoiceCount
  rw [hhalf, htotal]
  have hcollision :
      4 * (mckayWormaldDegreeMaximum k - 1) +
          2 * (mckayWormaldDegreeMaximum k - 1) ^ 2 +
          2 * mckayWormaldDegreeMaximum k *
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) =
        2 * (mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) - 1) := by
    have hsum :
        mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3 =
          mckayWormaldDegreeMaximum k +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) := by
      omega
    rw [hsum]
    have hfactor :
        1 ≤ mckayWormaldDegreeMaximum k +
          (mckayWormaldSupportDegreeMaximum
            (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) := by
      omega
    have hprod :
        1 ≤ mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            (mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3)) := by
      simpa using Nat.mul_le_mul hg hfactor
    have hprod' :
        mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              (mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingCellSupport L i y j) - 3)) - 1 + 1 =
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              (mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingCellSupport L i y j) - 3)) :=
      Nat.sub_add_cancel hprod
    have hg' : mckayWormaldDegreeMaximum k - 1 + 1 =
        mckayWormaldDegreeMaximum k := Nat.sub_add_cancel hg
    have hVlower' :
        mckayWormaldSupportDegreeMaximum
            (mckayWormaldCloseSwitchingCellSupport L i y j) - 3 + 3 =
          mckayWormaldSupportDegreeMaximum
            (mckayWormaldCloseSwitchingCellSupport L i y j) :=
      Nat.sub_add_cancel hVlower
    nlinarith
  rw [hcollision]
  have hprod_le :
      mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) ≤
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 1) := by
    apply Nat.mul_le_mul_left
    omega
  have hrange :
      mckayWormaldMultigraphEdgeCount H + 2 +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) < M := by
    omega
  omega

/-- The conditioned safe-choice count is at least the denominator of McKay (1985) Lemma 3.5. -/
theorem mckayWormaldCloseSwitchingConditionedSafeChoiceCount_ge_global_denominator
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (M : ℕ) (i y j : Fin n)
    (hiy : i ≠ y) (hjy : j ≠ y)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k) ≤
      mckayWormaldCloseSwitchingSafeChoiceCount
        (mckayWormaldCloseSwitchingCellSupport L i y j)
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y := by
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
  have hsingleI := hsingle_edge_count i y hiy
  have hVmax :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldCloseSwitchingCellSupport L i y j) ≤
        mckayWormaldSupportDegreeMaximum L + 2 :=
    mckayWormaldCloseSwitchingCellSupport_degreeMaximum_le L i y j
  have hVlower :
      3 ≤ mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingCellSupport L i y j) :=
    mckayWormaldCloseSwitchingCellSupport_degreeMaximum_ge_three L i y j hiy
  have hprod :
      mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) ≤
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 1) := by
    apply Nat.mul_le_mul_left
    omega
  have hbound :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) ≤ M := by
    unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
    rw [mckayWormaldMultigraphEdgeCount_add, hsingleI]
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
  have harg :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) ≤
        mckayWormaldMultigraphEdgeCount H +
          mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    rw [mckayWormaldMultigraphEdgeCount_add, hsingleI]
    omega
  have hmain :
      M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k ≤
        M - (mckayWormaldMultigraphEdgeCount H + 1) -
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingCellSupport L i y j) - 3) := by
    rw [Nat.sub_sub, Nat.sub_sub]
    apply Nat.sub_le_sub_left
    simpa [mckayWormaldMultigraphEdgeCount_add, hsingleI] using harg
  rcases lt_or_gt_of_ne hjy with hjlt | hylt
  · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
      (mckayWormaldCloseSwitchingCellSupport L i y j)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y M
      hjlt hport hg hVlower hbound
    rw [hsafe, mckayWormaldMultigraphEdgeCount_add, hsingleI]
    exact Nat.mul_le_mul_left 2 hmain
  · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
      (mckayWormaldCloseSwitchingCellSupport L i y j)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k y j M
      hylt hport hg hVlower hbound
    have hsafe' :
        mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y =
          mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k y j := by
      unfold mckayWormaldCloseSwitchingSafeChoiceCount
      rw [hedge_comm y j]
    rw [hsafe', hsafe, mckayWormaldMultigraphEdgeCount_add, hsingleI]
    exact Nat.mul_le_mul_left 2 hmain

lemma mckayWormaldCloseSwitchingCellSupport_left_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge i y)
      (mckayWormaldCloseSwitchingCellSupport L i y j) := by
  intro u v huv
  by_cases hpair : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
  · exact Or.inr (Or.inl hpair)
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingCellSupport_right_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y j : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge j y)
      (mckayWormaldCloseSwitchingCellSupport L i y j) := by
  intro u v huv
  by_cases hpair : (u = j ∧ v = y) ∨ (u = y ∧ v = j)
  · exact Or.inr (Or.inr hpair)
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingCellSupport_twoEdge_profile_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (i y j : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
        (closeSwitchingSingleEdge j y))
      (mckayWormaldCloseSwitchingCellSupport L i y j) := by
  intro u v huv
  simp only [mckayWormaldMultigraphAdd] at huv
  by_cases hH : H.multiplicity u v = 0
  · by_cases h1 : (closeSwitchingSingleEdge i y).multiplicity u v = 0
    · have h2 : (closeSwitchingSingleEdge j y).multiplicity u v ≠ 0 := by
        intro h2
        apply huv
        simp [hH, h1, h2]
      exact mckayWormaldCloseSwitchingCellSupport_right_edge_supported L i y j h2
    · exact mckayWormaldCloseSwitchingCellSupport_left_edge_supported L i y j h1
  · exact Or.inl (hHsupport hH)

/-- The conditioned one-edge ratio for a common-cell collision case. -/
theorem mckayWormaldCloseSwitchingConditionedCommonCellRatio_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hjy : ¬ L.Adj j y)
    (hcardB : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingCellSupport L i y j)
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k)) :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingCellSupport L i y j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge j y)) k) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) ≤
      (((k j - mckayWormaldMultigraphDegree
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) j) *
        (k y - mckayWormaldMultigraphDegree
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) y) : ℕ) : ℝ) /
        (((mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)).multiplicity j y + 1 : ℕ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y : ℝ)) := by
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hjy' : j ≠ y := by
    intro h
    apply hjy
    simpa [h] using L.loop j
  let V := mckayWormaldCloseSwitchingCellSupport L i y j
  let B := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y)
  have hBsupport : mckayWormaldMultigraphSupportedBy B V := by
    intro u v huv
    change H.multiplicity u v + (closeSwitchingSingleEdge i y).multiplicity u v ≠ 0 at huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = j ∧ v = y) ∨ (u = y ∧ v = j))
    by_cases hH : H.multiplicity u v = 0
    · have hI : (closeSwitchingSingleEdge i y).multiplicity u v ≠ 0 := by
        intro hI
        apply huv
        simp [hH, hI]
      exact mckayWormaldCloseSwitchingCellSupport_left_edge_supported L i y j hI
    · exact Or.inl (hHsupport hH)
  have hKsupport : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingCellSupport_twoEdge_profile_supported
        L H i y j hHsupport)
  have hsafe :=
    mckayWormaldCloseSwitchingConditionedSafeChoiceCount_pos
      L H k M i y j hiy' hjy' hport hg hglobal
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
  have hsafe_comm :
      mckayWormaldCloseSwitchingSafeChoiceCount V B k y j =
        mckayWormaldCloseSwitchingSafeChoiceCount V B k j y := by
    unfold mckayWormaldCloseSwitchingSafeChoiceCount
    rw [hedge_comm y j]
  have hBcomm : B.multiplicity y j = B.multiplicity j y :=
    B.multiplicity_comm y j
  rcases lt_or_gt_of_ne hjy' with hjlt | hylt
  · have hratio :=
      mckayWormaldGraphClass_add_singleEdge_ratio_le
        (L := V) (H := B) (k := k) hjlt hBsupport hKsupport hsafe hcardB
    simpa [V, B, K] using hratio
  · have hsafe' : 0 < mckayWormaldCloseSwitchingSafeChoiceCount V B k y j := by
      rw [hsafe_comm]
      exact hsafe
    have hKsupport' :
        mckayWormaldMultigraphSupportedBy
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y j)) V := by
      rw [hedge_comm y j]
      exact hKsupport
    have hratio :=
      mckayWormaldGraphClass_add_singleEdge_ratio_le
        (L := V) (H := B) (k := k) hylt hBsupport hKsupport' hsafe' hcardB
    rw [hsafe_comm, hBcomm] at hratio
    simpa [V, B, K, hedge_comm, mul_comm, mul_left_comm, mul_assoc] using hratio

/-- A conditioned base pairing with the residual `i-y` condition lies in the original graph
class. This is used to count the denominators in the common-cell failure case. -/
theorem mckayWormaldCloseSwitchingConditionedBaseClass_exists {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (y : {y : Fin n // ¬ L.Adj i y ∧ ¬ L.Adj j y})
    (q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k) :
    ∃ p : mckayWormaldGraphClass L H k, p.1 = q.1 := by
  have hiy : i ≠ y.1 := by
    intro h
    apply y.2.1
    simpa [h] using L.loop i
  have hjy : j ≠ y.1 := by
    intro h
    apply y.2.2
    simpa [h] using L.loop j
  have hij' : i ≠ j := ne_of_lt hij
  have hzeroI : H.multiplicity i y.1 = 0 := by
    by_contra hne
    exact y.2.1 (hHsupport hne)
  have hzeroJ : H.multiplicity j y.1 = 0 := by
    by_contra hne
    exact y.2.2 (hHsupport hne)
  refine ⟨⟨q.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    have hq := q.2.1 u v (Or.inl huv)
    by_cases hp :
        (u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)
    · rcases hp with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact False.elim (y.2.1 huv)
      · subst u
        subst v
        exact False.elim (y.2.1 ((L.adj_comm i y.1).mpr huv))
    · simpa [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hp, hiy, hiy.symm,
        hjy, hjy.symm, hij', hij'.symm] using hq
  · intro u v huv
    by_cases hV :
        (mckayWormaldCloseSwitchingCellSupport L i y.1 j).Adj u v
    · change L.Adj u v ∨
          ((u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)) ∨
          ((u = j ∧ v = y.1) ∨ (u = y.1 ∧ v = j)) at hV
      rcases hV with hL | hI | hJ
      · exact False.elim (huv hL)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 i y.1
            (by
              change L.Adj i y.1 ∨
                ((i = i ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = i)) ∨
                ((i = j ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = j))
              exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroI,
            hiy, hiy.symm] at hq'
          omega
        · subst u
          subst v
          have hzero : H.multiplicity y.1 i = 0 := by
            rw [H.multiplicity_comm]
            exact hzeroI
          have hq' := q.2.1 y.1 i
            (by
              change L.Adj y.1 i ∨
                ((y.1 = i ∧ i = y.1) ∨ (y.1 = y.1 ∧ i = i)) ∨
                ((y.1 = j ∧ i = y.1) ∨ (y.1 = y.1 ∧ i = j))
              exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
            hiy, hiy.symm] at hq'
          omega
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 j y.1
            (by
              change L.Adj j y.1 ∨
                ((j = i ∧ y.1 = y.1) ∨ (j = y.1 ∧ y.1 = i)) ∨
                ((j = j ∧ y.1 = y.1) ∨ (j = y.1 ∧ y.1 = j))
              exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroJ,
            hiy.symm, hjy, hij'.symm] at hq'
          omega
        · subst u
          subst v
          have hzero : H.multiplicity y.1 j = 0 := by
            rw [H.multiplicity_comm]
            exact hzeroJ
          have hq' := q.2.1 y.1 j
            (by
              change L.Adj y.1 j ∨
                ((y.1 = i ∧ j = y.1) ∨ (y.1 = y.1 ∧ j = i)) ∨
                ((y.1 = j ∧ j = y.1) ∨ (y.1 = y.1 ∧ j = j))
              exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
            hiy.symm, hjy, hij'.symm] at hq'
          omega
    · exact q.2.2 u v hV

/-- A source choice whose two mates share a cell lies in the conditioned graph class used for the
common-cell failure case of McKay (1985) Lemma 3.5. -/
theorem mckayWormaldCloseSwitchingSourceCellCollision_targetClass_mem {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j)
    (hy1 : (closeSwitchingPointMap z 1).1 = y)
    (hy3 : (closeSwitchingPointMap z 3).1 = y) :
    ∃ q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingCellSupport L i y j)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
        (closeSwitchingSingleEdge j y)) k,
      q.1 = z.1.1 := by
  let P := closeSwitchingPointMap z
  let K := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
    (closeSwitchingSingleEdge j y)
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.2.2.1.2
  have hnot01 : ¬ L.Adj i y := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1
    change ¬ L.Adj i (P 1).1 at hnot
    rw [hy1] at hnot
    exact hnot
  have hnot23 : ¬ L.Adj j y := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 j z.2.2
    change ¬ L.Adj j (P 3).1 at hnot
    rw [hy3] at hnot
    exact hnot
  have hiy : i ≠ y := by
    intro h
    apply hnot01
    simpa [h] using L.loop i
  have hjy : j ≠ y := by
    intro h
    apply hnot23
    simpa [h] using L.loop j
  have hHiy : H.multiplicity i y = 0 := by
    by_contra h
    exact hnot01 (hHsupport h)
  have hHjy : H.multiplicity j y = 0 := by
    by_contra h
    exact hnot23 (hHsupport h)
  have hposI :
      0 < mckayWormaldCellMultiplicity k z.1.1 i y := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 0, hP0, ?_⟩⟩
    simpa [P, hy1]
  have hposJ :
      0 < mckayWormaldCellMultiplicity k z.1.1 j y := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 2, hP2, ?_⟩⟩
    simpa [P, hy3]
  have hleI :
      mckayWormaldCellMultiplicity k z.1.1 i y ≤ 1 :=
    z.1.2.2 i y hnot01
  have hleJ :
      mckayWormaldCellMultiplicity k z.1.1 j y ≤ 1 :=
    z.1.2.2 j y hnot23
  have hcellI :
      mckayWormaldCellMultiplicity k z.1.1 i y =
        mckayWormaldRequiredCellMultiplicity K i y := by
    have hmult :
        mckayWormaldCellMultiplicity k z.1.1 i y = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 i y = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K i y := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hHiy,
          ne_of_lt hij]
  have hcellJ :
      mckayWormaldCellMultiplicity k z.1.1 j y =
        mckayWormaldRequiredCellMultiplicity K j y := by
    have hmult :
        mckayWormaldCellMultiplicity k z.1.1 j y = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 j y = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K j y := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hjy, hHjy,
          (ne_of_lt hij).symm]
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
      mckayWormaldCellMultiplicity k z.1.1 y j =
        mckayWormaldRequiredCellMultiplicity K y j := by
    calc
      mckayWormaldCellMultiplicity k z.1.1 y j =
          mckayWormaldCellMultiplicity k z.1.1 j y :=
        mckayWormaldCellMultiplicity_comm k z.1.1 y j
      _ = mckayWormaldRequiredCellMultiplicity K j y := hcellJ
      _ = mckayWormaldRequiredCellMultiplicity K y j := by
        simp [mckayWormaldRequiredCellMultiplicity, hjy, hjy.symm,
          K.multiplicity_comm]
  refine ⟨⟨z.1.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = j ∧ v = y) ∨ (u = y ∧ v = j)) at huv
    rcases huv with hL | hI | hJ
    · have hKI :
          K.multiplicity u v = H.multiplicity u v := by
        by_cases hI' : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
        · rcases hI' with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact False.elim (hnot01 (by simpa [hu, hv] using hL))
          · exact False.elim (hnot01
              ((L.adj_comm i y).mpr (by simpa [hu, hv] using hL)))
        · by_cases hJ' : (u = j ∧ v = y) ∨ (u = y ∧ v = j)
          · rcases hJ' with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact False.elim (hnot23 (by simpa [hu, hv] using hL))
            · exact False.elim (hnot23
                ((L.adj_comm j y).mpr (by simpa [hu, hv] using hL)))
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
    change ¬ (L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = j ∧ v = y) ∨ (u = y ∧ v = j))) at huv
    apply z.1.2.2 u v
    intro hL
    exact huv (Or.inl hL)

/-- The support graph `L` together with the path `iy`, `yy'`, `y'j`; used for the failure case of
Lemma 3.5 in which `yy'` is already an edge of the source pairing. -/
def mckayWormaldCloseSwitchingPreexistingSupport {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (i y y' j : Fin n) : MckayWormaldSupportGraph (Fin n) where
  Adj u v := L.Adj u v ∨
    ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
    ((u = y ∧ v = y') ∨ (u = y' ∧ v = y)) ∨
    ((u = j ∧ v = y') ∨ (u = y' ∧ v = j))
  adj_comm := by
    intro u v
    constructor
    · intro h
      rcases h with h | h | h | h
      · exact Or.inl ((L.adj_comm u v).mp h)
      · rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩)))
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩)))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
    · intro h
      rcases h with h | h | h | h
      · exact Or.inl ((L.adj_comm v u).mp h)
      · rcases h with h | h
        · exact Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩))
        · exact Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inl (Or.inr ⟨h.2, h.1⟩)))
        · exact Or.inr (Or.inr (Or.inl (Or.inl ⟨h.2, h.1⟩)))
      · rcases h with h | h
        · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨h.2, h.1⟩)))
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h.2, h.1⟩)))
  loop := by
    intro v
    exact Or.inl (L.loop v)

lemma mckayWormaldCloseSwitchingPreexistingSupport_first_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' j : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge i y)
      (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) := by
  intro u v huv
  by_cases hpair : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
  · exact Or.inr (Or.inl hpair)
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingPreexistingSupport_middle_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' j : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge y y')
      (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) := by
  intro u v huv
  by_cases hpair : (u = y ∧ v = y') ∨ (u = y' ∧ v = y)
  · exact Or.inr (Or.inr (Or.inl hpair))
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingPreexistingSupport_last_edge_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' j : Fin n) :
    mckayWormaldMultigraphSupportedBy
      (closeSwitchingSingleEdge j y')
      (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) := by
  intro u v huv
  by_cases hpair : (u = j ∧ v = y') ∨ (u = y' ∧ v = j)
  · exact Or.inr (Or.inr (Or.inr hpair))
  · simp [closeSwitchingSingleEdge, hpair] at huv

lemma mckayWormaldCloseSwitchingPreexistingSupport_threeEdge_profile_supported {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (i y y' j : Fin n)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge y y'))
        (closeSwitchingSingleEdge j y'))
      (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) := by
  intro u v huv
  simp only [mckayWormaldMultigraphAdd] at huv
  by_cases hH : H.multiplicity u v = 0
  · by_cases h1 : (closeSwitchingSingleEdge i y).multiplicity u v = 0
    · by_cases h2 : (closeSwitchingSingleEdge y y').multiplicity u v = 0
      · have h3 : (closeSwitchingSingleEdge j y').multiplicity u v ≠ 0 := by
          intro h3
          apply huv
          simp [hH, h1, h2, h3]
        exact mckayWormaldCloseSwitchingPreexistingSupport_last_edge_supported
          L i y y' j h3
      · exact mckayWormaldCloseSwitchingPreexistingSupport_middle_edge_supported
          L i y y' j h2
    · exact mckayWormaldCloseSwitchingPreexistingSupport_first_edge_supported
        L i y y' j h1
  · exact Or.inl (hHsupport hH)

/-- A source-path support raises the support degree by at most two when its four cells are
distinct. -/
lemma mckayWormaldCloseSwitchingPreexistingSupport_degree_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' j v : Fin n)
    (hij : i ≠ j) (hiy : i ≠ y) (hiyy' : y ≠ y') (hiy' : i ≠ y')
    (hjy : j ≠ y) (hjy' : j ≠ y') :
    mckayWormaldSupportDegree
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) v ≤
      mckayWormaldSupportDegree L v + 2 := by
  let old : Finset (Fin n) := Finset.univ.filter (fun w => L.Adj v w)
  let first : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = i ∧ w = y) ∨ (v = y ∧ w = i))
  let middle : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = y ∧ w = y') ∨ (v = y' ∧ w = y))
  let last : Finset (Fin n) := Finset.univ.filter
    (fun w => (v = j ∧ w = y') ∨ (v = y' ∧ w = j))
  have hnew :
      Fintype.card {w : Fin n //
          (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j).Adj v w} =
        (old ∪ first ∪ middle ∪ last).card := by
    let e :
        {w : Fin n //
            (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j).Adj v w} ≃
          (↑(Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = y ∧ w = y') ∨ (v = y' ∧ w = y)) ∨
              ((v = j ∧ w = y') ∨ (v = y' ∧ w = j)))) : Type) :=
      { toFun := fun x =>
          ⟨x.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
            simpa [mckayWormaldCloseSwitchingPreexistingSupport] using x.2⟩⟩
        invFun := fun x =>
          ⟨x.1, by
            have hx := x.2
            change x.1 ∈ Finset.univ.filter
              (fun w => L.Adj v w ∨
                ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
                ((v = y ∧ w = y') ∨ (v = y' ∧ w = y)) ∨
                ((v = j ∧ w = y') ∨ (v = y' ∧ w = j))) at hx
            exact (Finset.mem_filter.mp hx).2⟩
        left_inv := fun w => Subtype.ext rfl
        right_inv := fun w => Subtype.ext rfl }
    have hfilter :
        Finset.univ.filter
            (fun w => L.Adj v w ∨
              ((v = i ∧ w = y) ∨ (v = y ∧ w = i)) ∨
              ((v = y ∧ w = y') ∨ (v = y' ∧ w = y)) ∨
              ((v = j ∧ w = y') ∨ (v = y' ∧ w = j))) =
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
    rcases hu with ⟨hvj, huy'⟩ | ⟨hvy', huy⟩ <;>
      rcases hw with ⟨hwj, hwy'⟩ | ⟨hwy', hwj⟩ <;>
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
      have hlast0 : last = ∅ := by
        ext w
        simp [last, hvi, hij, hiy']
      have h : (old ∪ first ∪ middle ∪ last).card ≤ old.card + first.card := by
        simpa [hmiddle0, hlast0] using hunion_general
      omega
    · by_cases hvy : v = y
      · have hlast0 : last = ∅ := by
          ext w
          simp [last, hvy, hjy.symm, hiyy']
        have h : (old ∪ first ∪ middle ∪ last).card ≤
            old.card + first.card + middle.card := by
          simpa [hlast0] using hunion_general
        omega
      · by_cases hvy' : v = y'
        · have hfirst0 : first = ∅ := by
            ext w
            simp [first, hvy', hiy'.symm, hiyy'.symm]
          have h : (old ∪ first ∪ middle ∪ last).card ≤
              old.card + middle.card + last.card := by
            simpa [hfirst0] using hunion_general
          omega
        · by_cases hvj : v = j
          · have hfirst0 : first = ∅ := by
              ext w
              simp [first, hvj, hij.symm, hjy]
            have hmiddle0 : middle = ∅ := by
              ext w
              simp [middle, hvj, hjy, hjy']
            have h : (old ∪ first ∪ middle ∪ last).card ≤ old.card + last.card := by
              simpa [hfirst0, hmiddle0] using hunion_general
            omega
          · have hfirst0 : first = ∅ := by
              ext w
              simp [first, hvi, hvy]
            have hmiddle0 : middle = ∅ := by
              ext w
              simp [middle, hvy, hvy']
            have hlast0 : last = ∅ := by
              ext w
              simp [last, hvj, hvy']
            have h : (old ∪ first ∪ middle ∪ last).card ≤ old.card := by
              simp [hfirst0, hmiddle0, hlast0]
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

lemma mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_le {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' j : Fin n)
    (hij : i ≠ j) (hiy : i ≠ y) (hiyy' : y ≠ y') (hiy' : i ≠ y')
    (hjy : j ≠ y) (hjy' : j ≠ y') :
    mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
  refine Finset.sup_le ?_
  intro v hv
  exact (mckayWormaldCloseSwitchingPreexistingSupport_degree_le
    L i y y' j v hij hiy hiyy' hiy' hjy hjy').trans
      (Nat.add_le_add_right (mckayWormaldSupportDegree_le_maximum L v) 2)

lemma mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_ge_three {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n)) (i y y' j : Fin n)
    (hiy : i ≠ y) :
    3 ≤ mckayWormaldSupportDegreeMaximum
      (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j) := by
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y y' j
  let f : Fin 2 → {w : Fin n // V.Adj y w} := fun t =>
    if t = 0 then
      ⟨y, by exact V.loop y⟩
    else
      ⟨i, by
        change L.Adj y i ∨
          ((y = i ∧ i = y) ∨ (y = y ∧ i = i)) ∨
          ((y = y ∧ i = y') ∨ (y = y' ∧ i = y)) ∨
          ((y = j ∧ i = y') ∨ (y = y' ∧ i = j))
        exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))⟩
  have hf : Function.Injective f := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp_all [f]
  have hcard : 2 ≤ Fintype.card {w : Fin n // V.Adj y w} := by
    have hle := Fintype.card_le_of_injective f hf
    simpa using hle
  have hdeg : 3 ≤ mckayWormaldSupportDegree V y := by
    simp only [mckayWormaldSupportDegree]
    omega
  exact hdeg.trans (mckayWormaldSupportDegree_le_maximum V y)

set_option maxHeartbeats 1000000 in
/-- The conditional ratio bound for the failure case where `yy'` is an edge outside `L`. -/
theorem mckayWormaldCloseSwitchingPreexistingRatio_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hiyy' : ¬ L.Adj y y') (hjy' : ¬ L.Adj j y')
    (hcardB : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge y y')) k)) :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge y y'))
          (closeSwitchingSingleEdge j y')) k) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
              (closeSwitchingSingleEdge y y')) k) : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        ((2 : ℝ) *
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) := by
  have hij' : i ≠ j := ne_of_lt hij
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hyy' : y ≠ y' := by
    intro h
    apply hiyy'
    simpa [h] using L.loop y
  have hjy'' : j ≠ y' := by
    intro h
    apply hjy'
    simpa [h] using L.loop j
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiy'' : i ≠ y' := by
    intro h
    apply hjy'
    exact (L.adj_comm j y').mpr (by simpa [h] using hLij)
  have hjy : j ≠ y := by
    intro h
    apply hiy
    simpa [h] using hLij
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y y' j
  let B := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
    (closeSwitchingSingleEdge y y')
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y')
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
          L i y y' j hY
      · exact mckayWormaldCloseSwitchingPreexistingSupport_first_edge_supported
          L i y y' j hI
    · exact Or.inl (hHsupport hH)
  have hKsupportV : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_threeEdge_profile_supported
        L H i y y' j hHsupport)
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
  have hsingleI := hsingle_edge_count i y hiy'
  have hsingleY := hsingle_edge_count y y' hyy'
  have hBedge : mckayWormaldMultigraphEdgeCount B =
      mckayWormaldMultigraphEdgeCount H + 2 := by
    dsimp [B]
    rw [mckayWormaldMultigraphEdgeCount_add,
      mckayWormaldMultigraphEdgeCount_add, hsingleI, hsingleY]
  have hVmax : mckayWormaldSupportDegreeMaximum V ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
    simpa [V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_le
        L i y y' j hij' hiy' hyy' hiy'' hjy hjy'')
  have hVlower : 3 ≤ mckayWormaldSupportDegreeMaximum V := by
    simpa [V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_ge_three
        L i y y' j hiy')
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
  have hcardB' : 0 < Fintype.card (mckayWormaldGraphClass V B k) := by
    simpa [V, B] using hcardB
  have hratio :
      (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
          (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
        (((k j - mckayWormaldMultigraphDegree B j) *
            (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
          (((B.multiplicity j y' + 1 : ℕ) : ℝ) *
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
    rcases lt_or_gt_of_ne hjy'' with hjlt | hylt
    · have hratio' :=
        mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
          (L := V) (H := B) (k := k) hjlt hBsupport hKsupportV M hport hg
          hVlower hbound hcardB'
      simpa [V, B, K] using hratio'
    · have hKsupport' : mckayWormaldMultigraphSupportedBy
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' j)) V := by
        rw [hedge_comm y' j]
        exact hKsupportV
      have hratio' :=
        mckayWormaldGraphClass_add_singleEdge_normalized_ratio_le
          (L := V) (H := B) (k := k) hylt hBsupport hKsupport' M hport hg
          hVlower hbound hcardB'
      have hBcomm : B.multiplicity y' j = B.multiplicity j y' :=
        B.multiplicity_comm y' j
      rw [hBcomm] at hratio'
      simpa [V, B, K, hedge_comm, mul_comm, mul_left_comm, mul_assoc] using hratio'
  obtain ⟨qB⟩ := Fintype.card_pos_iff.mp hcardB'
  have hdegreeBj := mckayWormaldGraphClass_degree_le hBsupport qB j
  have hdegreeBy' := mckayWormaldGraphClass_degree_le hBsupport qB y'
  have hdegBj_ge : mckayWormaldMultigraphDegree H j ≤
      mckayWormaldMultigraphDegree B j := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add, mckayWormaldMultigraphDegree_add]
    omega
  have hsingleY_at_y' :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge y y') y' = 1 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hyy', hyy'.symm]
  have hdegBy'_lower : 1 ≤ mckayWormaldMultigraphDegree B y' := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add, mckayWormaldMultigraphDegree_add,
      hsingleY_at_y']
    omega
  have hresj : k j - mckayWormaldMultigraphDegree B j ≤
      k j - mckayWormaldMultigraphDegree H j := by
    omega
  have hresY' : k y' - mckayWormaldMultigraphDegree B y' ≤
      mckayWormaldDegreeMaximum k - 1 := by
    have hky' := mckayWormaldDegree_le_maximum k y'
    omega
  have hnum :
      (k j - mckayWormaldMultigraphDegree B j) *
          (k y' - mckayWormaldMultigraphDegree B y') ≤
        (k j - mckayWormaldMultigraphDegree H j) *
          (mckayWormaldDegreeMaximum k - 1) := by
    calc
      _ ≤ (k j - mckayWormaldMultigraphDegree H j) *
          (k y' - mckayWormaldMultigraphDegree B y') :=
        Nat.mul_le_mul_right _ hresj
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
      ((B.multiplicity j y' + 1 : ℕ) : ℝ) *
        ((2 * (M - mckayWormaldMultigraphEdgeCount B -
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ) := by
    positivity
  have hnumR :
      (((k j - mckayWormaldMultigraphDegree B j) *
        (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) ≤
        (((k j - mckayWormaldMultigraphDegree H j) *
          (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) := by
    exact_mod_cast hnum
  have hnum_nonneg : 0 ≤
      (((k j - mckayWormaldMultigraphDegree H j) *
        (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) := by
    exact_mod_cast (Nat.zero_le _)
  have hfactorR : (1 : ℝ) ≤ ((B.multiplicity j y' + 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 1 ≤ B.multiplicity j y' + 1 by omega)
  have hden_ge :
      ((2 * (M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k) : ℕ) : ℝ) ≤
        ((B.multiplicity j y' + 1 : ℕ) : ℝ) *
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
        (((k j - mckayWormaldMultigraphDegree H j) *
          (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
          ((2 * (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k) : ℕ) : ℝ) := by
    calc
      _ ≤ (((k j - mckayWormaldMultigraphDegree B j) *
          (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
            (((B.multiplicity j y' + 1 : ℕ) : ℝ) *
              ((2 * (M - mckayWormaldMultigraphEdgeCount B -
                mckayWormaldDegreeMaximum k *
                  (mckayWormaldDegreeMaximum k +
                    mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ)) := hratio
      _ ≤ (((k j - mckayWormaldMultigraphDegree H j) *
          (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
            (((B.multiplicity j y' + 1 : ℕ) : ℝ) *
              ((2 * (M - mckayWormaldMultigraphEdgeCount B -
                mckayWormaldDegreeMaximum k *
                  (mckayWormaldDegreeMaximum k +
                    mckayWormaldSupportDegreeMaximum V - 3)) : ℕ) : ℝ)) := by
        apply (div_le_div_iff₀ hdenR hdenR).2
        exact mul_le_mul_of_nonneg_right hnumR (le_of_lt hdenR)
      _ ≤ _ := div_le_div_of_nonneg_left hnum_nonneg hDposR hden_ge
  simpa [V, B, K, Nat.cast_mul, Nat.cast_ofNat, mul_comm, mul_left_comm, mul_assoc]
    using hratio'

/-- A source choice whose mate cells are adjacent in `L` lies in the corresponding two-edge
conditioned class. -/
theorem mckayWormaldCloseSwitchingSourceSupportCollision_targetClass_mem {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j)
    (hy1 : (closeSwitchingPointMap z 1).1 = y)
    (hy3 : (closeSwitchingPointMap z 3).1 = y')
    (hLyy' : L.Adj y y') :
    ∃ q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
        (closeSwitchingSingleEdge j y')) k,
      q.1 = z.1.1 := by
  let P := closeSwitchingPointMap z
  let K := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
    (closeSwitchingSingleEdge j y')
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y'
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.2.2.1.2
  have hnot01 : ¬ L.Adj i y := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1
    change ¬ L.Adj i (P 1).1 at hnot
    rw [hy1] at hnot
    exact hnot
  have hnot23 : ¬ L.Adj j y' := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 j z.2.2
    change ¬ L.Adj j (P 3).1 at hnot
    rw [hy3] at hnot
    exact hnot
  have hiy : i ≠ y := by
    intro h
    apply hnot01
    simpa [h] using L.loop i
  have hjy' : j ≠ y' := by
    intro h
    apply hnot23
    simpa [h] using L.loop j
  have hij' : i ≠ j := ne_of_lt hij
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiyj : y ≠ j := by
    intro h
    apply hnot01
    simpa [h] using hLij
  have hy'i : y' ≠ i := by
    intro h
    have hLyi : L.Adj y i := by simpa [h] using hLyy'
    exact hnot01 ((L.adj_comm i y).mpr hLyi)
  have hnotJatIY : ¬ ((i = j ∧ y = y') ∨ (i = y' ∧ y = j)) := by
    intro h
    rcases h with h | h
    · exact hij' h.1
    · exact hy'i h.1.symm
  have hnotIatJY : ¬ ((j = i ∧ y' = y) ∨ (j = y ∧ y' = i)) := by
    intro h
    rcases h with h | h
    · exact hij' h.1.symm
    · exact hiyj h.1.symm
  have hHiy : H.multiplicity i y = 0 := by
    by_contra h
    exact hnot01 (hHsupport h)
  have hHjy' : H.multiplicity j y' = 0 := by
    by_contra h
    exact hnot23 (hHsupport h)
  have hposI : 0 < mckayWormaldCellMultiplicity k z.1.1 i y := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 0, hP0, ?_⟩⟩
    simpa [P, hy1]
  have hposJ : 0 < mckayWormaldCellMultiplicity k z.1.1 j y' := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 2, hP2, ?_⟩⟩
    simpa [P, hy3]
  have hleI : mckayWormaldCellMultiplicity k z.1.1 i y ≤ 1 :=
    z.1.2.2 i y hnot01
  have hleJ : mckayWormaldCellMultiplicity k z.1.1 j y' ≤ 1 :=
    z.1.2.2 j y' hnot23
  have hcellI :
      mckayWormaldCellMultiplicity k z.1.1 i y =
        mckayWormaldRequiredCellMultiplicity K i y := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 i y = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 i y = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K i y := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hHiy,
              hij', hiyj]
  have hcellJ :
      mckayWormaldCellMultiplicity k z.1.1 j y' =
        mckayWormaldRequiredCellMultiplicity K j y' := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 j y' = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 j y' = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K j y' := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hjy', hHjy',
          hij'.symm, hy'i]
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
      mckayWormaldCellMultiplicity k z.1.1 y' j =
        mckayWormaldRequiredCellMultiplicity K y' j := by
    calc
      mckayWormaldCellMultiplicity k z.1.1 y' j =
          mckayWormaldCellMultiplicity k z.1.1 j y' :=
        mckayWormaldCellMultiplicity_comm k z.1.1 y' j
      _ = mckayWormaldRequiredCellMultiplicity K j y' := hcellJ
      _ = mckayWormaldRequiredCellMultiplicity K y' j := by
        simp [mckayWormaldRequiredCellMultiplicity, hjy', hjy'.symm,
          K.multiplicity_comm]
  refine ⟨⟨z.1.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = j ∧ v = y') ∨ (u = y' ∧ v = j)) at huv
    rcases huv with hL | hI | hJ
    · have hKI : K.multiplicity u v = H.multiplicity u v := by
        by_cases hI' : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
        · rcases hI' with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact False.elim (hnot01 (by simpa [hu, hv] using hL))
          · exact False.elim (hnot01
              ((L.adj_comm i y).mpr (by simpa [hu, hv] using hL)))
        · by_cases hJ' : (u = j ∧ v = y') ∨ (u = y' ∧ v = j)
          · rcases hJ' with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact False.elim (hnot23 (by simpa [hu, hv] using hL))
            · exact False.elim (hnot23
                ((L.adj_comm j y').mpr (by simpa [hu, hv] using hL)))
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
          ((u = j ∧ v = y') ∨ (u = y' ∧ v = j)) at hV
      rcases hV with hL | hI | hJ
      · exact False.elim (huv (Or.inl hL))
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqI : mckayWormaldRequiredCellMultiplicity K i y = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy,
              hiy, hij', hiyj]
          exact (hcellI.trans hreqI).le
        · subst u
          subst v
          have hreqI : mckayWormaldRequiredCellMultiplicity K i y = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy,
              hiy, hij', hiyj]
          have hreqIrev : mckayWormaldRequiredCellMultiplicity K y i = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity,
              hiy, hiy.symm, K.multiplicity_comm] using hreqI
          exact (hcellIrev.trans hreqIrev).le
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqJ : mckayWormaldRequiredCellMultiplicity K j y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHjy',
              hjy', hij'.symm, hy'i]
          exact (hcellJ.trans hreqJ).le
        · subst u
          subst v
          have hreqJ : mckayWormaldRequiredCellMultiplicity K j y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHjy',
              hjy', hij'.symm, hy'i]
          have hreqJrev : mckayWormaldRequiredCellMultiplicity K y' j = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity,
              hjy', hjy'.symm, K.multiplicity_comm] using hreqJ
          exact (hcellJrev.trans hreqJrev).le
    · apply z.1.2.2 u v
      intro hL
      exact hV (Or.inl hL)

/-- A source choice whose mate cells are already joined by an edge outside `L` lies in the
corresponding three-edge conditioned class. -/
theorem mckayWormaldCloseSwitchingSourcePreexistingCollision_targetClass_mem {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j)
    (hy1 : (closeSwitchingPointMap z 1).1 = y)
    (hy3 : (closeSwitchingPointMap z 3).1 = y')
    (hnotLyy' : ¬ L.Adj y y')
    (hpre : mckayWormaldCellMultiplicity k z.1.1 y y' ≠ 0) :
    ∃ q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge y y'))
        (closeSwitchingSingleEdge j y')) k,
      q.1 = z.1.1 := by
  let P := closeSwitchingPointMap z
  let K := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
      (closeSwitchingSingleEdge y y'))
    (closeSwitchingSingleEdge j y')
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y y' j
  have hP0 : (P 0).1 = i := by
    simpa [P, closeSwitchingPointMap] using z.2.1.1.2
  have hP2 : (P 2).1 = j := by
    simpa [P, closeSwitchingPointMap] using z.2.2.1.2
  have hnot01 : ¬ L.Adj i y := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 i z.2.1
    change ¬ L.Adj i (P 1).1 at hnot
    rw [hy1] at hnot
    exact hnot
  have hnot23 : ¬ L.Adj j y' := by
    have hnot := mckayWormaldResidualCellPortFiber_not_adj z.1 j z.2.2
    change ¬ L.Adj j (P 3).1 at hnot
    rw [hy3] at hnot
    exact hnot
  have hiy : i ≠ y := by
    intro h
    apply hnot01
    simpa [h] using L.loop i
  have hjy' : j ≠ y' := by
    intro h
    apply hnot23
    simpa [h] using L.loop j
  have hyy' : y ≠ y' := by
    intro h
    apply hnotLyy'
    simpa [h] using L.loop y
  have hij' : i ≠ j := ne_of_lt hij
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiyj : y ≠ j := by
    intro h
    apply hnot01
    simpa [h] using hLij
  have hiy' : i ≠ y' := by
    intro h
    apply hnot23
    exact (L.adj_comm j y').mpr (by simpa [h] using hLij)
  have hjy : j ≠ y := by
    intro h
    apply hnot01
    simpa [h] using hLij
  have hHiy : H.multiplicity i y = 0 := by
    by_contra hne
    exact hnot01 (hHsupport hne)
  have hHyy' : H.multiplicity y y' = 0 := by
    by_contra hne
    exact hnotLyy' (hHsupport hne)
  have hHjy' : H.multiplicity j y' = 0 := by
    by_contra hne
    exact hnot23 (hHsupport hne)
  have hposI : 0 < mckayWormaldCellMultiplicity k z.1.1 i y := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 0, hP0, ?_⟩⟩
    simpa [P, hy1]
  have hposJ : 0 < mckayWormaldCellMultiplicity k z.1.1 j y' := by
    apply Fintype.card_pos_iff.mpr
    refine ⟨⟨P 2, hP2, ?_⟩⟩
    simpa [P, hy3]
  have hposM : 0 < mckayWormaldCellMultiplicity k z.1.1 y y' :=
    Nat.pos_of_ne_zero hpre
  have hleI : mckayWormaldCellMultiplicity k z.1.1 i y ≤ 1 :=
    z.1.2.2 i y hnot01
  have hleJ : mckayWormaldCellMultiplicity k z.1.1 j y' ≤ 1 :=
    z.1.2.2 j y' hnot23
  have hleM : mckayWormaldCellMultiplicity k z.1.1 y y' ≤ 1 :=
    z.1.2.2 y y' hnotLyy'
  have hnotM_at_I : ¬ ((i = y ∧ y = y') ∨ (i = y' ∧ y = i)) := by
    intro h
    rcases h with h | h
    · exact hiy h.1
    · exact hiy' h.1
  have hnotM_at_J : ¬ ((j = y ∧ y' = y') ∨ (j = y' ∧ y' = y)) := by
    intro h
    rcases h with h | h
    · exact hjy h.1
    · exact hjy' h.1
  have hnotJatIY : ¬ ((i = j ∧ y = y') ∨ (i = y' ∧ y = j)) := by
    intro h
    rcases h with h | h
    · exact hij' h.1
    · exact hiy' h.1
  have hnotIatJY : ¬ ((j = i ∧ y' = y) ∨ (j = y ∧ y' = i)) := by
    intro h
    rcases h with h | h
    · exact hij' h.1.symm
    · exact hjy h.1
  have hcellI :
      mckayWormaldCellMultiplicity k z.1.1 i y =
        mckayWormaldRequiredCellMultiplicity K i y := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 i y = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 i y = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K i y := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hiy, hHiy,
          hij', hiy', hiyj]
  have hcellM :
      mckayWormaldCellMultiplicity k z.1.1 y y' =
        mckayWormaldRequiredCellMultiplicity K y y' := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 y y' = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 y y' = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K y y' := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hyy', hyy'.symm,
          hHyy', hiy.symm, hiy'.symm, hiyj]
  have hcellJ :
      mckayWormaldCellMultiplicity k z.1.1 j y' =
        mckayWormaldRequiredCellMultiplicity K j y' := by
    have hmult : mckayWormaldCellMultiplicity k z.1.1 j y' = 1 := by
      omega
    calc
      mckayWormaldCellMultiplicity k z.1.1 j y' = 1 := hmult
      _ = mckayWormaldRequiredCellMultiplicity K j y' := by
        simp [K, mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hjy', hHjy',
          hij'.symm, hiy'.symm, hjy]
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
  have hcellMrev :
      mckayWormaldCellMultiplicity k z.1.1 y' y =
        mckayWormaldRequiredCellMultiplicity K y' y := by
    calc
      mckayWormaldCellMultiplicity k z.1.1 y' y =
          mckayWormaldCellMultiplicity k z.1.1 y y' :=
        mckayWormaldCellMultiplicity_comm k z.1.1 y' y
      _ = mckayWormaldRequiredCellMultiplicity K y y' := hcellM
      _ = mckayWormaldRequiredCellMultiplicity K y' y := by
        simp [mckayWormaldRequiredCellMultiplicity, hyy', hyy'.symm,
          K.multiplicity_comm]
  have hcellJrev :
      mckayWormaldCellMultiplicity k z.1.1 y' j =
        mckayWormaldRequiredCellMultiplicity K y' j := by
    calc
      mckayWormaldCellMultiplicity k z.1.1 y' j =
          mckayWormaldCellMultiplicity k z.1.1 j y' :=
        mckayWormaldCellMultiplicity_comm k z.1.1 y' j
      _ = mckayWormaldRequiredCellMultiplicity K j y' := hcellJ
      _ = mckayWormaldRequiredCellMultiplicity K y' j := by
        simp [mckayWormaldRequiredCellMultiplicity, hjy', hjy'.symm,
          K.multiplicity_comm]
  refine ⟨⟨z.1.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = y ∧ v = y') ∨ (u = y' ∧ v = y)) ∨
      ((u = j ∧ v = y') ∨ (u = y' ∧ v = j)) at huv
    rcases huv with hL | hI | hM | hJ
    · have hKI : K.multiplicity u v = H.multiplicity u v := by
        by_cases hI' : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
        · rcases hI' with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · exact False.elim (hnot01 (by simpa [hu, hv] using hL))
          · exact False.elim (hnot01
              ((L.adj_comm i y).mpr (by simpa [hu, hv] using hL)))
        · by_cases hM' : (u = y ∧ v = y') ∨ (u = y' ∧ v = y)
          · rcases hM' with ⟨hu, hv⟩ | ⟨hu, hv⟩
            · exact False.elim (hnotLyy' (by simpa [hu, hv] using hL))
            · exact False.elim (hnotLyy'
                ((L.adj_comm y y').mpr (by simpa [hu, hv] using hL)))
          · by_cases hJ' : (u = j ∧ v = y') ∨ (u = y' ∧ v = j)
            · rcases hJ' with ⟨hu, hv⟩ | ⟨hu, hv⟩
              · exact False.elim (hnot23 (by simpa [hu, hv] using hL))
              · exact False.elim (hnot23
                  ((L.adj_comm j y').mpr (by simpa [hu, hv] using hL)))
            · simp [K, mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
                hI', hM', hJ']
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
    · rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        exact hcellM
      · subst u
        subst v
        exact hcellMrev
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
          ((u = y ∧ v = y') ∨ (u = y' ∧ v = y)) ∨
          ((u = j ∧ v = y') ∨ (u = y' ∧ v = j)) at hV
      rcases hV with hL | hI | hM | hJ
      · exact False.elim (huv (Or.inl hL))
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqI : mckayWormaldRequiredCellMultiplicity K i y = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy,
              hiy, hij', hiy', hiyj]
          exact (hcellI.trans hreqI).le
        · subst u
          subst v
          have hreqI : mckayWormaldRequiredCellMultiplicity K i y = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy,
              hiy, hij', hiy', hiyj]
          have hreqIrev : mckayWormaldRequiredCellMultiplicity K y i = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity,
              hiy, hiy.symm, K.multiplicity_comm] using hreqI
          exact (hcellIrev.trans hreqIrev).le
      · rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqM : mckayWormaldRequiredCellMultiplicity K y y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHyy',
              hyy', hyy'.symm, hiy.symm, hiy'.symm, hiyj]
          exact (hcellM.trans hreqM).le
        · subst u
          subst v
          have hreqM : mckayWormaldRequiredCellMultiplicity K y y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHyy',
              hyy', hyy'.symm, hiy.symm, hiy'.symm, hiyj]
          have hreqMrev : mckayWormaldRequiredCellMultiplicity K y' y = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity,
              hyy', hyy'.symm, K.multiplicity_comm] using hreqM
          exact (hcellMrev.trans hreqMrev).le
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hreqJ : mckayWormaldRequiredCellMultiplicity K j y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHjy',
              hjy', hij'.symm, hiy'.symm, hjy]
          exact (hcellJ.trans hreqJ).le
        · subst u
          subst v
          have hreqJ : mckayWormaldRequiredCellMultiplicity K j y' = 1 := by
            simp [K, mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHjy',
              hjy', hij'.symm, hiy'.symm, hjy]
          have hreqJrev : mckayWormaldRequiredCellMultiplicity K y' j = 1 := by
            simpa [mckayWormaldRequiredCellMultiplicity,
              hjy', hjy'.symm, K.multiplicity_comm] using hreqJ
          exact (hcellJrev.trans hreqJrev).le
    · apply z.1.2.2 u v
      intro hL
      exact hV (Or.inl hL)

/-- A two-edge conditioned base pairing can be transported back to the original graph class. -/
theorem mckayWormaldCloseSwitchingSupportConditionedBaseClass_exists {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (hiy : ¬ L.Adj i y) (hjy' : ¬ L.Adj j y')
    (hLyy' : L.Adj y y')
    (q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) :
    ∃ p : mckayWormaldGraphClass L H k, p.1 = q.1 := by
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hjy'' : j ≠ y' := by
    intro h
    apply hjy'
    simpa [h] using L.loop j
  have hij' : i ≠ j := ne_of_lt hij
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiyj : y ≠ j := by
    intro h
    apply hiy
    simpa [h] using hLij
  have hy'i : y' ≠ i := by
    intro h
    apply hiy
    exact (L.adj_comm i y).mpr (by simpa [h] using hLyy')
  have hzeroI : H.multiplicity i y = 0 := by
    by_contra hne
    exact hiy (hHsupport hne)
  have hzeroJ : H.multiplicity j y' = 0 := by
    by_contra hne
    exact hjy' (hHsupport hne)
  have hnotIatJY :
      ¬ ((j = i ∧ y' = y) ∨ (j = y ∧ y' = i)) := by
    intro h
    rcases h with h | h
    · exact hij' h.1.symm
    · exact hiyj h.1.symm
  have hnotIatJYrev :
      ¬ ((y' = i ∧ j = y) ∨ (y' = y ∧ j = i)) := by
    intro h
    rcases h with h | h
    · exact hy'i h.1
    · exact hij' h.2.symm
  refine ⟨⟨q.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    have hq := q.2.1 u v (by
      change L.Adj u v ∨
        ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
        ((u = j ∧ v = y') ∨ (u = y' ∧ v = j))
      exact Or.inl huv)
    have hB :
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)).multiplicity u v =
          H.multiplicity u v := by
      by_cases hI : (u = i ∧ v = y) ∨ (u = y ∧ v = i)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · exact False.elim (hiy (by simpa [hu, hv] using huv))
        · exact False.elim (hiy ((L.adj_comm i y).mpr (by simpa [hu, hv] using huv)))
      · simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hI]
    have hreq :
        mckayWormaldRequiredCellMultiplicity H u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) u v := by
      simp [mckayWormaldRequiredCellMultiplicity, hB]
    calc
      mckayWormaldCellMultiplicity k q.1 u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) u v := hq
      _ = mckayWormaldRequiredCellMultiplicity H u v := hreq.symm
  · intro u v huv
    by_cases hV :
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y').Adj u v
    · change L.Adj u v ∨
          ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
          ((u = j ∧ v = y') ∨ (u = y' ∧ v = j)) at hV
      rcases hV with hL | hI | hJ
      · exact False.elim (huv hL)
      · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 i y (by
            change L.Adj i y ∨
              ((i = i ∧ y = y) ∨ (i = y ∧ y = i)) ∨
              ((i = j ∧ y = y') ∨ (i = y' ∧ y = j))
            exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroI,
            hiy', hiy'.symm] at hq'
          omega
        · subst u
          subst v
          have hzero : H.multiplicity y i = 0 := by
            rw [H.multiplicity_comm]
            exact hzeroI
          have hq' := q.2.1 y i (by
            change L.Adj y i ∨
              ((y = i ∧ i = y) ∨ (y = y ∧ i = i)) ∨
              ((y = j ∧ i = y') ∨ (y = y' ∧ i = j))
            exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
            hiy', hiy'.symm] at hq'
          omega
      · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 j y' (by
            change L.Adj j y' ∨
              ((j = i ∧ y' = y) ∨ (j = y ∧ y' = i)) ∨
              ((j = j ∧ y' = y') ∨ (j = y' ∧ y' = j))
            exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzeroJ,
            hjy'', hnotIatJY] at hq'
          omega
        · subst u
          subst v
          have hzero : H.multiplicity y' j = 0 := by
            rw [H.multiplicity_comm]
            exact hzeroJ
          have hq' := q.2.1 y' j (by
            change L.Adj y' j ∨
              ((y' = i ∧ j = y) ∨ (y' = y ∧ j = i)) ∨
              ((y' = j ∧ j = y') ∨ (y' = y' ∧ j = j))
            exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
            hnotIatJYrev] at hq'
          omega
    · exact q.2.2 u v hV

/-- The two-edge conditioned denominator is at least the denominator of McKay (1985)
Lemma 3.5. -/
theorem mckayWormaldCloseSwitchingTwoEdgeSafeChoiceCount_ge_global_denominator
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H : MckayWormaldMultigraph (Fin n)) (k : Fin n → ℕ)
    (M : ℕ) (i y j y' : Fin n)
    (hiy : i ≠ y) (hjy' : j ≠ y')
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    2 * (M - mckayWormaldMultigraphEdgeCount H -
      mckayWormaldCloseSwitchingDeltaPrime L k) ≤
      mckayWormaldCloseSwitchingSafeChoiceCount
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y' := by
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
  have hsingleI := hsingle_edge_count i y hiy
  have hVmax :
      mckayWormaldSupportDegreeMaximum
          (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') ≤
        mckayWormaldSupportDegreeMaximum L + 2 :=
    mckayWormaldCloseSwitchingTwoEdgeSupport_degreeMaximum_le L i y j y'
  have hVlower :
      3 ≤ mckayWormaldSupportDegreeMaximum
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') :=
    mckayWormaldCloseSwitchingTwoEdgeSupport_degreeMaximum_ge_three L i y j y' hiy
  have hprod :
      mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum
              (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') - 3) ≤
        mckayWormaldDegreeMaximum k *
          (mckayWormaldDegreeMaximum k +
            mckayWormaldSupportDegreeMaximum L - 1) := by
    apply Nat.mul_le_mul_left
    omega
  have hbound :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') - 3) ≤ M := by
    unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
    rw [mckayWormaldMultigraphEdgeCount_add, hsingleI]
    omega
  have harg :
      mckayWormaldMultigraphEdgeCount
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) +
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') - 3) ≤
        mckayWormaldMultigraphEdgeCount H +
          mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    rw [mckayWormaldMultigraphEdgeCount_add, hsingleI]
    omega
  have hmain :
      M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k ≤
        M - (mckayWormaldMultigraphEdgeCount H + 1) -
          mckayWormaldDegreeMaximum k *
            (mckayWormaldDegreeMaximum k +
              mckayWormaldSupportDegreeMaximum
                (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y') - 3) := by
    rw [Nat.sub_sub, Nat.sub_sub]
    apply Nat.sub_le_sub_left
    simpa [mckayWormaldMultigraphEdgeCount_add, hsingleI] using harg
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
  rcases lt_or_gt_of_ne hjy' with hjlt | hylt
  · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y' M
      hjlt hport hg hVlower hbound
    rw [hsafe, mckayWormaldMultigraphEdgeCount_add, hsingleI]
    exact Nat.mul_le_mul_left 2 hmain
  · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k y' j M
      hylt hport hg hVlower hbound
    have hsafe' :
        mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y' =
          mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k y' j := by
      unfold mckayWormaldCloseSwitchingSafeChoiceCount
      rw [hedge_comm y' j]
    rw [hsafe', hsafe, mckayWormaldMultigraphEdgeCount_add, hsingleI]
    exact Nat.mul_le_mul_left 2 hmain

/-- The conditioned one-edge ratio for the off-diagonal support case. -/
theorem mckayWormaldCloseSwitchingTwoEdgeRatio_le {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n}
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hjy' : ¬ L.Adj j y')
    (hcardB : 0 < Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k)) :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge j y')) k) : ℝ) /
        (Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) ≤
      (((k j - mckayWormaldMultigraphDegree
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) j) *
        (k y' - mckayWormaldMultigraphDegree
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) y') : ℕ) : ℝ) /
        (((mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)).multiplicity j y' + 1 : ℕ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k j y' : ℝ)) := by
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hjy'' : j ≠ y' := by
    intro h
    apply hjy'
    simpa [h] using L.loop j
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y'
  let B := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y')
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
        L i y j y' hI
    · exact Or.inl (hHsupport hH)
  have hKsupport : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingTwoEdgeSupport_twoEdge_profile_supported
        L H i y j y' hHsupport)
  have hsafe_lower :=
    mckayWormaldCloseSwitchingTwoEdgeSafeChoiceCount_ge_global_denominator
      L H k M i y j y' hiy' hjy'' hport hg hglobal
  have hDpos :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hsafe : 0 <
      mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' := by
    have hsafe_lower' :
        2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k) ≤
          mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' := by
      simpa [V, B] using hsafe_lower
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
  have hBcomm : B.multiplicity y' j = B.multiplicity j y' :=
    B.multiplicity_comm y' j
  rcases lt_or_gt_of_ne hjy'' with hjlt | hylt
  · have hratio :=
      mckayWormaldGraphClass_add_singleEdge_ratio_le
        (L := V) (H := B) (k := k) hjlt hBsupport hKsupport hsafe hcardB
    simpa [V, B, K] using hratio
  · have hsafe' : 0 <
        mckayWormaldCloseSwitchingSafeChoiceCount V B k y' j := by
      unfold mckayWormaldCloseSwitchingSafeChoiceCount
      rw [hedge_comm y' j]
      exact hsafe
    have hKsupport' :
        mckayWormaldMultigraphSupportedBy
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' j)) V := by
      rw [hedge_comm y' j]
      exact hKsupport
    have hratio :=
      mckayWormaldGraphClass_add_singleEdge_ratio_le
        (L := V) (H := B) (k := k) hylt hBsupport hKsupport' hsafe' hcardB
    have hsafe_comm :
        mckayWormaldCloseSwitchingSafeChoiceCount V B k y' j =
          mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' := by
      unfold mckayWormaldCloseSwitchingSafeChoiceCount
      rw [hedge_comm y' j]
    rw [hsafe_comm, hBcomm] at hratio
    simpa [V, B, K, hedge_comm, mul_comm, mul_left_comm, mul_assoc] using hratio

/-- A positive reverse-switching count supplies the base class needed by the one-edge ratio. -/
theorem mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {a b : Fin n} (hab : a < b)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge a b)) L)
    (hden : 0 < mckayWormaldCloseSwitchingSafeChoiceCount L H k a b)
    (hcardK : 0 < Fintype.card
      (mckayWormaldGraphClass L
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge a b)) k)) :
    0 < Fintype.card (mckayWormaldGraphClass L H k) := by
  have hinc := mckayWormaldCloseSwitchingIncidence_card_ge
    (k := k) hab hHsupport hKsupport
  have hprod :
      0 <
        Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge a b)) k) *
          (H.multiplicity a b + 1) *
          mckayWormaldCloseSwitchingSafeChoiceCount L H k a b := by
    exact Nat.mul_pos (Nat.mul_pos hcardK (by omega)) hden
  have hprod_le :
      Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge a b)) k) *
          (H.multiplicity a b + 1) *
          mckayWormaldCloseSwitchingSafeChoiceCount L H k a b ≤
        Fintype.card (mckayWormaldCloseSwitchingIncidence L H k a b) := by
    simpa [mckayWormaldCloseSwitchingSafeChoiceCount] using hinc
  have hincpos :
      0 < Fintype.card (mckayWormaldCloseSwitchingIncidence L H k a b) :=
    lt_of_lt_of_le hprod hprod_le
  obtain ⟨z, hz⟩ := Fintype.card_pos_iff.mp hincpos
  let p : mckayWormaldGraphClass L H k := z.1
  exact Fintype.card_pos_iff.mpr ⟨p⟩

/-- The bound for one fixed pair of mate cells `y`, `y'` in the support-collision failure case of
McKay (1985) Lemma 3.5. With `V = mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y'`, `2M` ports
and `e(H) + Δ' < M`:
`|𝒞(V, H + iy + jy'; k)| ≤ k_max (k_j - h_j) / (2 (M - e(H) - Δ')) · |𝒞(V, H + iy; k)|`. -/
theorem mckayWormaldCloseSwitchingTwoEdge_card_le_source_bound {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hjy' : ¬ L.Adj j y') :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge j y')) k) : ℝ) ≤
      (((mckayWormaldDegreeMaximum k *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
      (Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) := by
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hjy'' : j ≠ y' := by
    intro h
    apply hjy'
    simpa [h] using L.loop j
  have hij' : i ≠ j := ne_of_lt hij
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiyj : y ≠ j := by
    intro h
    apply hiy
    simpa [h] using hLij
  let V := mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y'
  let B := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y')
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
        L i y j y' hI
    · exact Or.inl (hHsupport hH)
  have hKsupportV : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingTwoEdgeSupport_twoEdge_profile_supported
        L H i y j y' hHsupport)
  have hsingle_j :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge i y) j = 0 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    have hjy : j ≠ y := Ne.symm hiyj
    simp [hjy, hij'.symm]
  have hdegBj :
      mckayWormaldMultigraphDegree B j =
        mckayWormaldMultigraphDegree H j := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add, hsingle_j]
    omega
  have hsafe_lower :=
    mckayWormaldCloseSwitchingTwoEdgeSafeChoiceCount_ge_global_denominator
      L H k M i y j y' hiy' hjy'' hport hg hglobal
  have hDpos :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hsafe_pos : 0 <
      mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' := by
    have hsafe_lower' :
        2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k) ≤
          mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' := by
      simpa [V, B] using hsafe_lower
    omega
  by_cases hK : 0 < Fintype.card (mckayWormaldGraphClass V K k)
  · have hK' : 0 < Fintype.card
        (mckayWormaldGraphClass V
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y')) k) := by
      simpa [K] using hK
    have hB : 0 < Fintype.card (mckayWormaldGraphClass V B k) := by
      rcases lt_or_gt_of_ne hjy'' with hjlt | hylt
      · exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hjlt hBsupport hKsupportV hsafe_pos hK'
      · have hsafe_pos' : 0 <
            mckayWormaldCloseSwitchingSafeChoiceCount V B k y' j := by
          unfold mckayWormaldCloseSwitchingSafeChoiceCount
          have hedge_comm : closeSwitchingSingleEdge y' j =
              closeSwitchingSingleEdge j y' := by
            have hmult (u v : Fin n) :
                (closeSwitchingSingleEdge y' j).multiplicity u v =
                  (closeSwitchingSingleEdge j y').multiplicity u v := by
              simp [closeSwitchingSingleEdge, or_comm]
            cases hA : closeSwitchingSingleEdge y' j with
            | mk m hm =>
              cases hB : closeSwitchingSingleEdge j y' with
              | mk m' hm' =>
                simp only [hA, hB] at hmult ⊢
                have hm_eq : m = m' := by
                  funext u v
                  exact hmult u v
                subst m'
                rfl
          rw [hedge_comm]
          exact hsafe_pos
        have hKsupport' :
            mckayWormaldMultigraphSupportedBy
              (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' j)) V := by
          have hedge_comm : closeSwitchingSingleEdge y' j =
              closeSwitchingSingleEdge j y' := by
            have hmult (u v : Fin n) :
                (closeSwitchingSingleEdge y' j).multiplicity u v =
                  (closeSwitchingSingleEdge j y').multiplicity u v := by
              simp [closeSwitchingSingleEdge, or_comm]
            cases hA : closeSwitchingSingleEdge y' j with
            | mk m hm =>
              cases hB : closeSwitchingSingleEdge j y' with
              | mk m' hm' =>
                simp only [hA, hB] at hmult ⊢
                have hm_eq : m = m' := by
                  funext u v
                  exact hmult u v
                subst m'
                rfl
          rw [hedge_comm]
          exact hKsupportV
        have hK'' : 0 < Fintype.card
            (mckayWormaldGraphClass V
              (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' j)) k) := by
          have hedge_comm : closeSwitchingSingleEdge y' j =
              closeSwitchingSingleEdge j y' := by
            have hmult (u v : Fin n) :
                (closeSwitchingSingleEdge y' j).multiplicity u v =
                  (closeSwitchingSingleEdge j y').multiplicity u v := by
              simp [closeSwitchingSingleEdge, or_comm]
            cases hA : closeSwitchingSingleEdge y' j with
            | mk m hm =>
              cases hB : closeSwitchingSingleEdge j y' with
              | mk m' hm' =>
                simp only [hA, hB] at hmult ⊢
                have hm_eq : m = m' := by
                  funext u v
                  exact hmult u v
                subst m'
                rfl
          rw [hedge_comm]
          exact hK'
        exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hylt hBsupport hKsupport' hsafe_pos' hK''
    obtain ⟨qB⟩ := Fintype.card_pos_iff.mp hB
    have hdegreeBj := mckayWormaldGraphClass_degree_le hBsupport qB j
    have hdegreeBy' := mckayWormaldGraphClass_degree_le hBsupport qB y'
    have hresY' : k y' - mckayWormaldMultigraphDegree B y' ≤
        mckayWormaldDegreeMaximum k := by
      have hky' := mckayWormaldDegree_le_maximum k y'
      omega
    have hnum :
        (k j - mckayWormaldMultigraphDegree B j) *
            (k y' - mckayWormaldMultigraphDegree B y') ≤
          (k j - mckayWormaldMultigraphDegree H j) *
            mckayWormaldDegreeMaximum k := by
      rw [hdegBj]
      exact Nat.mul_le_mul_left _ hresY'
    have hratio :=
      mckayWormaldCloseSwitchingTwoEdgeRatio_le
        (L := L) (H := H) (k := k) hHsupport M hport hg hglobal hiy hjy' (by
          simpa [V, B] using hB)
    have hcardBR : (0 : ℝ) < (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast hB
    have hsafeR :
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ) := by
      simpa [V, B] using (show
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          (mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y j y')
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            k j y' : ℝ) by
        exact_mod_cast hsafe_lower)
    have hsafeRpos : 0 <
        (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ) := by
      exact lt_of_lt_of_le (by positivity) hsafeR
    have hfactorR :
        (1 : ℝ) ≤ ((B.multiplicity j y' + 1 : ℕ) : ℝ) := by
      exact_mod_cast (show 1 ≤ B.multiplicity j y' + 1 by omega)
    have hdenR : 0 <
        ((B.multiplicity j y' + 1 : ℕ) : ℝ) *
          (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ) := by
      positivity
    have hden_ge :
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          ((B.multiplicity j y' + 1 : ℕ) : ℝ) *
            (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ) := by
      calc
        _ ≤ (1 : ℝ) *
            (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ) := by
          simpa using hsafeR
        _ ≤ _ := mul_le_mul_of_nonneg_right hfactorR (le_of_lt hsafeRpos)
    have hnumR' :
        (((k j - mckayWormaldMultigraphDegree B j) *
            (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) ≤
          (((k j - mckayWormaldMultigraphDegree H j) *
            mckayWormaldDegreeMaximum k : ℕ) : ℝ) := by
      exact_mod_cast hnum
    have hnumBound_nonneg : 0 ≤
        (((k j - mckayWormaldMultigraphDegree H j) *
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
          (((k j - mckayWormaldMultigraphDegree H j) *
            mckayWormaldDegreeMaximum k : ℕ) : ℝ) /
            ((2 : ℝ) *
              (M - mckayWormaldMultigraphEdgeCount H -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) := by
      have hratioV :
          (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
            (((k j - mckayWormaldMultigraphDegree B j) *
              (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
              (((B.multiplicity j y' + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ)) := by
        simpa only [V, B, K] using hratio
      calc
        _ ≤ (((k j - mckayWormaldMultigraphDegree B j) *
            (k y' - mckayWormaldMultigraphDegree B y') : ℕ) : ℝ) /
              (((B.multiplicity j y' + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ)) := hratioV
        _ ≤ (((k j - mckayWormaldMultigraphDegree H j) *
            mckayWormaldDegreeMaximum k : ℕ) : ℝ) /
              (((B.multiplicity j y' + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' : ℝ)) := by
          apply (div_le_div_iff₀ hdenR hdenR).2
          exact mul_le_mul_of_nonneg_right hnumR' (le_of_lt hdenR)
        _ ≤ _ := div_le_div_of_nonneg_left hnumBound_nonneg hDposR hden_ge
    have hfinal := (div_le_iff₀ hcardBR).mp hratio'
    simpa only [V, B, K, mul_assoc, mul_comm, mul_left_comm] using hfinal
  · have hKzero : Fintype.card (mckayWormaldGraphClass V K k) = 0 := by
      omega
    rw [show Fintype.card (mckayWormaldGraphClass V K k) = 0 by exact hKzero]
    have hcard_nonneg : 0 ≤
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hnum_nonneg : 0 ≤
        ((mckayWormaldDegreeMaximum k *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hDposR : 0 < (2 : ℝ) *
        (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
      have hDposR' : (0 : ℝ) <
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        exact_mod_cast hDpos
      positivity
    have hnonneg : 0 ≤
        (((mckayWormaldDegreeMaximum k *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
          (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact mul_nonneg
        (div_nonneg hnum_nonneg (le_of_lt hDposR)) hcard_nonneg
    simpa only [Nat.cast_zero] using hnonneg

/-- The second failure case in the proof of McKay (1985) Lemma 3.5: the cells of the mates `P 1`
and `P 3` are adjacent in `L`. -/
def mckayWormaldCloseSwitchingSourceSupportCollision {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) : Prop :=
  L.Adj (closeSwitchingPointMap z 1).1 (closeSwitchingPointMap z 3).1

/-- Reindex the off-diagonal support-collision case by its ordered mate cells.  The
condition `y' ≠ y` keeps the common-cell diagonal in its own case. -/
theorem mckayWormaldCloseSwitchingSourceSupportCollision_card_le_restrictedConditionedClasses
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceSupportCollision z ∧
            (closeSwitchingPointMap z 1).1 ≠
              (closeSwitchingPointMap z 3).1} ≤
      Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj j y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1)
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                (closeSwitchingSingleEdge j y'.1)) k) := by
  let S := {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
    mckayWormaldCloseSwitchingSourceSupportCollision z ∧
      (closeSwitchingPointMap z 1).1 ≠ (closeSwitchingPointMap z 3).1}
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj j y'}
  let yOf : S → Y := fun z =>
    ⟨(closeSwitchingPointMap z.1 1).1,
      mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1⟩
  let y'Of : (z : S) → Y' (yOf z) := fun z =>
    ⟨(closeSwitchingPointMap z.1 3).1, by
      constructor
      · simpa [yOf, mckayWormaldCloseSwitchingSourceSupportCollision] using z.2.1
      · constructor
        · simpa [yOf] using (Ne.symm z.2.2)
        · exact mckayWormaldResidualCellPortFiber_not_adj z.1.1 j z.1.2.2⟩
  have hmem (z : S) :
      ∃ q : mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingTwoEdgeSupport L i (yOf z).1 j (y'Of z).1)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i (yOf z).1))
            (closeSwitchingSingleEdge j (y'Of z).1)) k,
        q.1 = z.1.1.1 := by
    apply mckayWormaldCloseSwitchingSourceSupportCollision_targetClass_mem
      hij hHsupport hKsupport z.1
    · rfl
    · rfl
    · exact (y'Of z).2.1
  let f : S →
      (Σ y : Y,
        Σ y' : Y' y,
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
              (closeSwitchingSingleEdge j y'.1)) k) :=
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
  have hnotI : ¬ L.Adj i (closeSwitchingPointMap ⟨pz, xz⟩ 1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1
  have hnotJ : ¬ L.Adj j (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz j xz.2
  have hY1w :
      (closeSwitchingPointMap ⟨pz, xw⟩ 1).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).1.1 := by
    calc
      (closeSwitchingPointMap ⟨pz, xw⟩ 1).1 =
          (f ⟨⟨pz, xw⟩, hw⟩).1.1 := rfl
      _ = (f ⟨⟨pz, xz⟩, hz⟩).1.1 := hfst.symm
  have hY3z :
      (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 := rfl
  have hY3w :
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 := by
    calc
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
          (f ⟨⟨pz, xw⟩, hw⟩).2.1.1 := rfl
      _ = (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 := hthird.symm
  have hcellI :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf] using hnotI
  have hcellJ :
      mckayWormaldCellMultiplicity k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 ≤ 1 := by
    apply pz.2.2 j _
    simpa [f, yOf, y'Of] using hnotJ
  let hxI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xz.1.1.1, ⟨xz.1.1.2, by
      rfl⟩⟩
  let hyI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xw.1.1.1, ⟨xw.1.1.2, by
      simpa [f, yOf, closeSwitchingPointMap] using hfst.symm⟩⟩
  have hxyI : hxI = hyI :=
    (Fintype.card_le_one_iff.mp hcellI) hxI hyI
  have hportI : (xz.1.1).1 = (xw.1.1).1 := by
    calc
      (xz.1.1).1 = hxI.1 := rfl
      _ = hyI.1 := congrArg (fun x => x.1) hxyI
      _ = (xw.1.1).1 := rfl
  let hxJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xz.2.1.1, ⟨xz.2.1.2, by simpa [hY3z]⟩⟩
  let hyJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xw.2.1.1, ⟨xw.2.1.2, by simpa [hY3w]⟩⟩
  have hxyJ : hxJ = hyJ :=
    (Fintype.card_le_one_iff.mp hcellJ) hxJ hyJ
  have hportJ : (xz.2.1).1 = (xw.2.1).1 := by
    calc
      (xz.2.1).1 = hxJ.1 := rfl
      _ = hyJ.1 := congrArg (fun x => x.1) hxyJ
      _ = (xw.2.1).1 := rfl
  apply Subtype.ext
  apply congrArg (fun r :
      mckayWormaldResidualCellPortFiber pz i ×
        mckayWormaldResidualCellPortFiber pz j =>
      (⟨pz, r⟩ : mckayWormaldCloseSwitchingSourceChoice L H k i j))
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact hportI
  · apply Subtype.ext
    apply Subtype.ext
    exact hportJ

/-- Charge the ordered two-edge base classes to a source residual `i`-port and a
loop-removed support neighbor. -/
theorem mckayWormaldCloseSwitchingSupportConditionedBaseClasses_card_le_sourceResidual_i_mul_supportNeighbors
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj j y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1)
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k) ≤
      (mckayWormaldSupportDegreeMaximum L - 2) *
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj j y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k
  let A := Σ y : Y, Σ y' : Y' y, B y y'
  have hchoice (y : Y) (y' : Y' y) (q : B y y') :
      ∃ p : mckayWormaldGraphClass L H k,
        ∃ x : mckayWormaldResidualCellPortFiber p i,
          p.1 = q.1 ∧ (p.1.1 x.1.1).1 = y.1 := by
    obtain ⟨p, hp⟩ :=
      mckayWormaldCloseSwitchingSupportConditionedBaseClass_exists
        (y := y.1) (y' := y'.1) hij hHsupport hKsupport y.2 y'.2.2.2 y'.2.1
        (by simpa [B] using q)
    have hiy : i ≠ y.1 := by
      intro h
      apply y.2
      simpa [h] using L.loop i
    have hzero : H.multiplicity i y.1 = 0 := by
      by_contra hne
      exact y.2 (hHsupport hne)
    have hsupportI :
        (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1).Adj i y.1 := by
      simp [mckayWormaldCloseSwitchingTwoEdgeSupport]
    have hqI := q.2.1 i y.1 (by
      simpa [B] using hsupportI)
    have hcell : mckayWormaldCellMultiplicity k q.1 i y.1 = 1 := by
      simpa [B, mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
        hiy, hiy.symm] using hqI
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

/-- Sum the fixed off-diagonal support-case bounds over the ordered source carrier. -/
theorem mckayWormaldCloseSwitchingSourceSupportCollision_card_le_supportRow {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceSupportCollision z ∧
          (closeSwitchingPointMap z 1).1 ≠
            (closeSwitchingPointMap z 3).1} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        ((mckayWormaldSupportDegreeMaximum L - 2 : ℕ) : ℝ) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // L.Adj y.1 y' ∧ y' ≠ y.1 ∧ ¬ L.Adj j y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k
  let K : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingTwoEdgeSupport L i y.1 j y'.1)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge j y'.1)) k
  have hcollNat :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourceSupportCollision z ∧
              (closeSwitchingPointMap z 1).1 ≠
                (closeSwitchingPointMap z 3).1} ≤
        Fintype.card (Σ y : Y, Σ y' : Y' y, K y y') := by
    simpa only [Y, Y', K] using
      (mckayWormaldCloseSwitchingSourceSupportCollision_card_le_restrictedConditionedClasses
        hij hHsupport hKsupport)
  have hcollNat' :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourceSupportCollision z ∧
              (closeSwitchingPointMap z 1).1 ≠
                (closeSwitchingPointMap z 3).1} ≤
        ∑ y : Y, ∑ y' : Y' y, Fintype.card (K y y') := by
    simpa only [Fintype.card_sigma] using hcollNat
  let coeff : ℝ :=
    (((mckayWormaldDegreeMaximum k *
        (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)))
  have hfixed (y : Y) (y' : Y' y) :
      (Fintype.card (K y y') : ℝ) ≤ coeff * (Fintype.card (B y y') : ℝ) := by
    simpa only [B, K, coeff] using
      (mckayWormaldCloseSwitchingTwoEdge_card_le_source_bound
        (y := y.1) (y' := y'.1) hij hHsupport hKsupport M hport hg hglobal
        y.2 y'.2.2.2)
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
      (mckayWormaldCloseSwitchingSupportConditionedBaseClasses_card_le_sourceResidual_i_mul_supportNeighbors
        hij hHsupport hKsupport)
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
    · have hDposR :
          (0 : ℝ) < 2 *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        have hDposR' : (0 : ℝ) <
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
          exact_mod_cast hDpos
        positivity
      exact le_of_lt hDposR
  have hmain :
      (Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceSupportCollision z ∧
            (closeSwitchingPointMap z 1).1 ≠
              (closeSwitchingPointMap z 3).1} : ℝ) ≤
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
  simpa only [coeff, mul_assoc] using hmain

/-- The first failure case in the proof of McKay (1985) Lemma 3.5: the mates `P 1` and `P 3` lie in
the same cell (`y = y'` in the paper). -/
def mckayWormaldCloseSwitchingSourceCellCollision {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) : Prop :=
  (closeSwitchingPointMap z 1).1 = (closeSwitchingPointMap z 3).1

/-- Bound the common-cell collision case by the conditioned graph classes.  The map retains the
source pairing and records its common cell; it is injective because the source edges are outside
the old support and hence have multiplicity at most one. -/
theorem mckayWormaldCloseSwitchingSourceCellCollision_card_le_conditionedClasses {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceCellCollision z} ≤
      Fintype.card
        (Σ y : Fin n,
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
              (closeSwitchingSingleEdge j y)) k) := by
  let f :
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z} →
      (Σ y : Fin n,
        mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingCellSupport L i y j)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge j y)) k) :=
    fun z =>
      ⟨(closeSwitchingPointMap z.1 1).1,
        Classical.choose
          (mckayWormaldCloseSwitchingSourceCellCollision_targetClass_mem
            hij hHsupport z.1 rfl z.2.symm)⟩
  have hfval (z :
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z}) :
      (f z).2.1 = z.1.1.1 := by
    dsimp [f]
    exact Classical.choose_spec
      (mckayWormaldCloseSwitchingSourceCellCollision_targetClass_mem
        hij hHsupport z.1 rfl z.2.symm)
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨pz, xz⟩, hz⟩ ⟨⟨pw, xw⟩, hw⟩ hzw
  have hfst :
      (f ⟨⟨pz, xz⟩, hz⟩).1 = (f ⟨⟨pw, xw⟩, hw⟩).1 :=
    congrArg (fun t : (Σ y : Fin n,
      mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingCellSupport L i y j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge j y)) k) => t.1) hzw
  have hpq :
      (f ⟨⟨pz, xz⟩, hz⟩).2.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).2.1 :=
    congrArg (fun t : (Σ y : Fin n,
      mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingCellSupport L i y j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge j y)) k) => t.2.1) hzw
  have hp : pz.1 = pw.1 := by
    calc
      pz.1 = (f ⟨⟨pz, xz⟩, hz⟩).2.1 :=
        (hfval ⟨⟨pz, xz⟩, hz⟩).symm
      _ = (f ⟨⟨pw, xw⟩, hw⟩).2.1 := hpq
      _ = pw.1 := hfval ⟨⟨pw, xw⟩, hw⟩
  have hpgraph : pz = pw := Subtype.ext hp
  cases hpgraph
  have hnotI : ¬ L.Adj i (closeSwitchingPointMap ⟨pz, xz⟩ 1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1
  have hnotJ : ¬ L.Adj j (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz j xz.2
  have hnotJ1 : ¬ L.Adj j (closeSwitchingPointMap ⟨pz, xz⟩ 1).1 := by
    rw [← hz] at hnotJ
    exact hnotJ
  have hcellI :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f] using hnotI
  have hcellJ :
      mckayWormaldCellMultiplicity k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).1 ≤ 1 := by
    apply pz.2.2 j _
    simpa [f] using hnotJ1
  let hxI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1 :=
    ⟨xz.1.1.1, ⟨xz.1.1.2, by
      simp [f, closeSwitchingPointMap]⟩⟩
  let hyI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1 :=
    ⟨xw.1.1.1, ⟨xw.1.1.2, by
      simpa [f, closeSwitchingPointMap] using hfst.symm⟩⟩
  have hzJcell :
      (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).1 := by
    simpa [f] using hz.symm
  have hwJcell :
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).1 := by
    calc
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
          (closeSwitchingPointMap ⟨pz, xw⟩ 1).1 := hw.symm
      _ = (f ⟨⟨pz, xw⟩, hw⟩).1 := rfl
      _ = (f ⟨⟨pz, xz⟩, hz⟩).1 := hfst.symm
  let hxJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).1 :=
    ⟨xz.2.1.1, ⟨xz.2.1.2, hzJcell⟩⟩
  let hyJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).1 :=
    ⟨xw.2.1.1, ⟨xw.2.1.2, hwJcell⟩⟩
  have hxyI : hxI = hyI :=
    (Fintype.card_le_one_iff.mp hcellI) hxI hyI
  have hxyJ : hxJ = hyJ :=
    (Fintype.card_le_one_iff.mp hcellJ) hxJ hyJ
  have hportI : (xz.1.1).1 = (xw.1.1).1 := by
    calc
      (xz.1.1).1 = hxI.1 := rfl
      _ = hyI.1 := congrArg (fun x => x.1) hxyI
      _ = (xw.1.1).1 := rfl
  have hportJ : (xz.2.1).1 = (xw.2.1).1 := by
    calc
      (xz.2.1).1 = hxJ.1 := rfl
      _ = hyJ.1 := congrArg (fun x => x.1) hxyJ
      _ = (xw.2.1).1 := rfl
  apply Subtype.ext
  apply congrArg (fun r :
      mckayWormaldResidualCellPortFiber pz i ×
        mckayWormaldResidualCellPortFiber pz j =>
      (⟨pz, r⟩ : mckayWormaldCloseSwitchingSourceChoice L H k i j))
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact hportI
  · apply Subtype.ext
    apply Subtype.ext
    exact hportJ

/-- The common-cell reindex with the non-adjacency condition on the source choice retained. -/
theorem mckayWormaldCloseSwitchingSourceCellCollision_card_le_restrictedConditionedClasses
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceCellCollision z} ≤
      Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y ∧ ¬ L.Adj j y},
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
              (closeSwitchingSingleEdge j y.1)) k) := by
  let Y := {y : Fin n // ¬ L.Adj i y ∧ ¬ L.Adj j y}
  let yOf :
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z} → Y :=
    fun z =>
      ⟨(closeSwitchingPointMap z.1 1).1, by
        constructor
        · exact mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1
        · have hnot :=
            mckayWormaldResidualCellPortFiber_not_adj z.1.1 j z.1.2.2
          change ¬ L.Adj j (closeSwitchingPointMap z.1 3).1 at hnot
          rw [← z.2] at hnot
          exact hnot⟩
  have hmem (z :
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z}) :
      ∃ q : mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingCellSupport L i (yOf z).1 j)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H
              (closeSwitchingSingleEdge i (yOf z).1))
            (closeSwitchingSingleEdge j (yOf z).1)) k,
        q.1 = z.1.1.1 := by
    apply mckayWormaldCloseSwitchingSourceCellCollision_targetClass_mem
      hij hHsupport z.1
    · rfl
    · dsimp [yOf]
      exact z.2.symm
  let f :
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z} →
      (Σ y : Y,
        mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
            (closeSwitchingSingleEdge j y.1)) k) :=
    fun z => ⟨yOf z, Classical.choose (hmem z)⟩
  have hfval (z :
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z}) :
      (f z).2.1 = z.1.1.1 := by
    dsimp [f]
    exact Classical.choose_spec (hmem z)
  apply Fintype.card_le_of_injective f
  rintro ⟨⟨pz, xz⟩, hz⟩ ⟨⟨pw, xw⟩, hw⟩ hzw
  have hfst :
      (f ⟨⟨pz, xz⟩, hz⟩).1.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).1.1 :=
    congrArg (fun t => (t.1 : Fin n)) hzw
  have hpq :
      (f ⟨⟨pz, xz⟩, hz⟩).2.1 =
        (f ⟨⟨pw, xw⟩, hw⟩).2.1 :=
    congrArg (fun t => t.2.1) hzw
  have hp : pz.1 = pw.1 := by
    calc
      pz.1 = (f ⟨⟨pz, xz⟩, hz⟩).2.1 :=
        (hfval ⟨⟨pz, xz⟩, hz⟩).symm
      _ = (f ⟨⟨pw, xw⟩, hw⟩).2.1 := hpq
      _ = pw.1 := hfval ⟨⟨pw, xw⟩, hw⟩
  have hpgraph : pz = pw := Subtype.ext hp
  cases hpgraph
  have hnotI : ¬ L.Adj i (closeSwitchingPointMap ⟨pz, xz⟩ 1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1
  have hnotJ : ¬ L.Adj j (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz j xz.2
  have hnotJ1 : ¬ L.Adj j (closeSwitchingPointMap ⟨pz, xz⟩ 1).1 := by
    rw [← hz] at hnotJ
    exact hnotJ
  have hcellI :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf] using hnotI
  have hcellJ :
      mckayWormaldCellMultiplicity k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 ≤ 1 := by
    apply pz.2.2 j _
    simpa [f, yOf] using hnotJ1
  let hxI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xz.1.1.1, ⟨xz.1.1.2, by
      change (pz.1.1 xz.1.1.1).1 =
        (yOf ⟨⟨pz, xz⟩, hz⟩).1
      rfl⟩⟩
  let hyI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xw.1.1.1, ⟨xw.1.1.2, by
      change (pz.1.1 xw.1.1.1).1 =
        (yOf ⟨⟨pz, xz⟩, hz⟩).1
      simpa [f, yOf, closeSwitchingPointMap] using hfst.symm⟩⟩
  have hzJcell :
      (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).1.1 := by
    simpa [f, yOf] using hz.symm
  have hwJcell :
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).1.1 := by
    calc
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
          (closeSwitchingPointMap ⟨pz, xw⟩ 1).1 := hw.symm
      _ = (f ⟨⟨pz, xw⟩, hw⟩).1.1 := by
        simp [f, yOf]
      _ = (f ⟨⟨pz, xz⟩, hz⟩).1.1 := hfst.symm
  let hxJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xz.2.1.1, ⟨xz.2.1.2, hzJcell⟩⟩
  let hyJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xw.2.1.1, ⟨xw.2.1.2, hwJcell⟩⟩
  have hxyI : hxI = hyI :=
    (Fintype.card_le_one_iff.mp hcellI) hxI hyI
  have hxyJ : hxJ = hyJ :=
    (Fintype.card_le_one_iff.mp hcellJ) hxJ hyJ
  have hportI : (xz.1.1).1 = (xw.1.1).1 := by
    calc
      (xz.1.1).1 = hxI.1 := rfl
      _ = hyI.1 := congrArg (fun x => x.1) hxyI
      _ = (xw.1.1).1 := rfl
  have hportJ : (xz.2.1).1 = (xw.2.1).1 := by
    calc
      (xz.2.1).1 = hxJ.1 := rfl
      _ = hyJ.1 := congrArg (fun x => x.1) hxyJ
      _ = (xw.2.1).1 := rfl
  apply Subtype.ext
  apply congrArg (fun r :
      mckayWormaldResidualCellPortFiber pz i ×
        mckayWormaldResidualCellPortFiber pz j =>
      (⟨pz, r⟩ : mckayWormaldCloseSwitchingSourceChoice L H k i j))
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact hportI
  · apply Subtype.ext
    apply Subtype.ext
    exact hportJ

/-- The restricted conditioned base classes inject into one source residual endpoint. -/
theorem mckayWormaldCloseSwitchingConditionedBaseClasses_card_le_sourceResidual_i
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L) :
    Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y ∧ ¬ L.Adj j y},
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k) ≤
      Fintype.card
        (Σ p : mckayWormaldGraphClass L H k,
          mckayWormaldResidualCellPortFiber p i) := by
  let Y := {y : Fin n // ¬ L.Adj i y ∧ ¬ L.Adj j y}
  let B : Y → Type := fun y =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k
  have hchoice (y : Y) (q : B y) :
      ∃ p : mckayWormaldGraphClass L H k,
        p.1 = q.1 ∧
          ∃ x : mckayWormaldResidualCellPortFiber p i,
            (p.1.1 x.1.1).1 = y.1 := by
    obtain ⟨p, hp⟩ :=
      mckayWormaldCloseSwitchingConditionedBaseClass_exists
        hij hHsupport y q
    have hiy : i ≠ y.1 := by
      intro h
      apply y.2.1
      simpa [h] using L.loop i
    have hzero : H.multiplicity i y.1 = 0 := by
      by_contra hne
      exact y.2.1 (hHsupport hne)
    have hqI := q.2.1 i y.1 (by
      change L.Adj i y.1 ∨
        ((i = i ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = i)) ∨
        ((i = j ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = j))
      exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
    have hcell : mckayWormaldCellMultiplicity k q.1 i y.1 = 1 := by
      simpa [mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
        hiy, hiy.symm] using hqI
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
    have hcell' : (p.1.1 r0.1).1 = y.1 := by
      rw [hp]
      exact hxqcell
    refine ⟨p, hp, ?_⟩
    exact ⟨⟨r0, hres⟩, hcell'⟩
  let f :
      (Σ y : Y, B y) →
        (Σ p : mckayWormaldGraphClass L H k,
          mckayWormaldResidualCellPortFiber p i) :=
    fun z =>
      let p := Classical.choose (hchoice z.1 z.2)
      ⟨p, Classical.choose (Classical.choose_spec (hchoice z.1 z.2)).2⟩
  have hf_pair (z : Σ y : Y, B y) :
      (f z).1.1 = z.2.1 := by
    dsimp [f]
    exact (Classical.choose_spec (hchoice z.1 z.2)).1
  have hf_cell (z : Σ y : Y, B y) :
      ((f z).1.1.1 ((f z).2.1).1).1 = z.1.1 := by
    dsimp [f]
    exact Classical.choose_spec ((Classical.choose_spec (hchoice z.1 z.2)).2)
  apply Fintype.card_le_of_injective f
  rintro ⟨yz, qz⟩ ⟨yw, qw⟩ hzw
  have hycell : yz.1 = yw.1 := by
    calc
      yz.1 = ((f ⟨yz, qz⟩).1.1.1 ((f ⟨yz, qz⟩).2.1).1).1 :=
        (hf_cell ⟨yz, qz⟩).symm
      _ = ((f ⟨yw, qw⟩).1.1.1 ((f ⟨yw, qw⟩).2.1).1).1 := congrArg
        (fun t : Σ p : mckayWormaldGraphClass L H k,
          mckayWormaldResidualCellPortFiber p i =>
            (t.1.1.1 t.2.1.1).1) hzw
      _ = yw.1 := hf_cell ⟨yw, qw⟩
  have hy : yz = yw := Subtype.ext hycell
  have hp : (f ⟨yz, qz⟩).1 = (f ⟨yw, qw⟩).1 := congrArg
    (fun t => t.1) hzw
  have hqpair : qz.1 = qw.1 := by
    calc
      qz.1 = (f ⟨yz, qz⟩).1.1 :=
        (hf_pair ⟨yz, qz⟩).symm
      _ = (f ⟨yw, qw⟩).1.1 := congrArg Subtype.val hp
      _ = qw.1 := hf_pair ⟨yw, qw⟩
  cases hy
  refine Sigma.ext rfl ?_
  apply heq_of_eq
  apply Subtype.ext hqpair

/-- The bound for one fixed common mate cell `y` in the common-cell failure case of McKay (1985)
Lemma 3.5. With `V = mckayWormaldCloseSwitchingCellSupport L i y j`, `2M` ports and
`e(H) + Δ' < M`:
`|𝒞(V, H + iy + jy; k)| ≤ (k_max - 1) (k_j - h_j) / (2 (M - e(H) - Δ')) · |𝒞(V, H + iy; k)|`. -/
theorem mckayWormaldCloseSwitchingConditionedCommonCell_card_le_source_bound {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hjy : ¬ L.Adj j y) :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingCellSupport L i y j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
          (closeSwitchingSingleEdge j y)) k) : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
      (Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingCellSupport L i y j)
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) := by
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hjy' : j ≠ y := by
    intro h
    apply hjy
    simpa [h] using L.loop j
  have hij' : i ≠ j := ne_of_lt hij
  let V := mckayWormaldCloseSwitchingCellSupport L i y j
  let B := mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y)
  have hBsupport : mckayWormaldMultigraphSupportedBy B V := by
    intro u v huv
    change H.multiplicity u v + (closeSwitchingSingleEdge i y).multiplicity u v ≠ 0 at huv
    change L.Adj u v ∨
      ((u = i ∧ v = y) ∨ (u = y ∧ v = i)) ∨
      ((u = j ∧ v = y) ∨ (u = y ∧ v = j))
    by_cases hH : H.multiplicity u v = 0
    · have hI : (closeSwitchingSingleEdge i y).multiplicity u v ≠ 0 := by
        intro hI
        apply huv
        simp [hH, hI]
      exact mckayWormaldCloseSwitchingCellSupport_left_edge_supported L i y j hI
    · exact Or.inl (hHsupport hH)
  have hKsupport : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingCellSupport_twoEdge_profile_supported
        L H i y j hHsupport)
  have hsingle_y :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge i y) y = 1 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hiy', hiy'.symm]
  have hsingle_j :
      mckayWormaldMultigraphDegree (closeSwitchingSingleEdge i y) j = 0 := by
    unfold mckayWormaldMultigraphDegree closeSwitchingSingleEdge
    simp [hij'.symm, hjy']
  have hdegBj :
      mckayWormaldMultigraphDegree B j =
        mckayWormaldMultigraphDegree H j := by
    dsimp [B]
    rw [mckayWormaldMultigraphDegree_add, hsingle_j]
    omega
  have hHzero : H.multiplicity j y = 0 := by
    by_contra h
    exact hjy (hHsupport h)
  have hmultB : B.multiplicity j y = 0 := by
    dsimp [B]
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge,
      hHzero, hjy', hij'.symm]
  have hDpos :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hsafe_lower :=
    mckayWormaldCloseSwitchingConditionedSafeChoiceCount_ge_global_denominator
      L H k M i y j hiy' hjy' hport hg hglobal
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
      0 < mckayWormaldCloseSwitchingSafeChoiceCount V B k j y := by
    have hsafe_lower' :
        2 * (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k) ≤
          mckayWormaldCloseSwitchingSafeChoiceCount V B k j y := by
      simpa [V, B] using hsafe_lower
    omega
  by_cases hK : 0 < Fintype.card (mckayWormaldGraphClass V K k)
  · have hK' :
        0 < Fintype.card
          (mckayWormaldGraphClass V
            (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y)) k) := by
      simpa [K] using hK
    have hB : 0 < Fintype.card (mckayWormaldGraphClass V B k) := by
      rcases lt_or_gt_of_ne hjy' with hjlt | hylt
      · exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hjlt hBsupport hKsupport hsafe_pos hK'
      · have hsafe_pos' :
            0 < mckayWormaldCloseSwitchingSafeChoiceCount V B k y j := by
          unfold mckayWormaldCloseSwitchingSafeChoiceCount
          rw [hedge_comm y j]
          exact hsafe_pos
        have hKsupport' :
            mckayWormaldMultigraphSupportedBy
              (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y j)) V := by
          rw [hedge_comm y j]
          exact hKsupport
        have hK'' :
            0 < Fintype.card
              (mckayWormaldGraphClass V
                (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y j)) k) := by
          rw [hedge_comm y j]
          exact hK'
        exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hylt hBsupport hKsupport' hsafe_pos' hK''
    obtain ⟨qB⟩ := Fintype.card_pos_iff.mp hB
    have hdegreeB :=
      mckayWormaldGraphClass_degree_le hBsupport qB y
    have hdegBy : mckayWormaldMultigraphDegree H y + 1 ≤ k y := by
      have hdegB' :
          mckayWormaldMultigraphDegree B y ≤ k y := hdegreeB
      dsimp [B] at hdegB'
      rw [mckayWormaldMultigraphDegree_add, hsingle_y] at hdegB'
      exact hdegB'
    have hresY :
        k y - mckayWormaldMultigraphDegree B y ≤
          mckayWormaldDegreeMaximum k - 1 := by
      have hky := mckayWormaldDegree_le_maximum k y
      have hdegB' :
          mckayWormaldMultigraphDegree B y =
            mckayWormaldMultigraphDegree H y + 1 := by
        dsimp [B]
        rw [mckayWormaldMultigraphDegree_add, hsingle_y]
      rw [hdegB']
      omega
    have hnum :
        (k j - mckayWormaldMultigraphDegree B j) *
            (k y - mckayWormaldMultigraphDegree B y) ≤
          (k j - mckayWormaldMultigraphDegree H j) *
            (mckayWormaldDegreeMaximum k - 1) := by
      rw [hdegBj]
      exact Nat.mul_le_mul_left _ hresY
    have hratio :=
      mckayWormaldCloseSwitchingConditionedCommonCellRatio_le
        hHsupport M hport hg hglobal hiy hjy hB
    have hcardBR : (0 : ℝ) <
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast hB
    have hsafeR :
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y : ℝ) := by
      simpa [V, B] using (show
        (2 : ℝ) *
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) ≤
          (mckayWormaldCloseSwitchingSafeChoiceCount
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            k j y : ℝ) by
        exact_mod_cast hsafe_lower)
    have hsafeRpos :
        0 < (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y : ℝ) := by
      exact lt_of_lt_of_le (by positivity) hsafeR
    have hnumR' :
        (((k j - mckayWormaldMultigraphDegree B j) *
            (k y - mckayWormaldMultigraphDegree B y) : ℕ) : ℝ) ≤
          (((k j - mckayWormaldMultigraphDegree H j) *
            (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) := by
      exact_mod_cast hnum
    have hratio' :
        (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
            (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
          (((k j - mckayWormaldMultigraphDegree H j) *
            (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
            ((2 : ℝ) *
              (M - mckayWormaldMultigraphEdgeCount H -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) := by
      have hratioV :
          (Fintype.card (mckayWormaldGraphClass V K k) : ℝ) /
              (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) ≤
            (((k j - mckayWormaldMultigraphDegree B j) *
              (k y - mckayWormaldMultigraphDegree B y) : ℕ) : ℝ) /
              (((B.multiplicity j y + 1 : ℕ) : ℝ) *
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y : ℝ)) := by
        simpa only [V, B, K] using hratio
      rw [hmultB] at hratioV
      have hdiv :
          (((k j - mckayWormaldMultigraphDegree B j) *
              (k y - mckayWormaldMultigraphDegree B y) : ℕ) : ℝ) /
              (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y : ℝ) ≤
            (((k j - mckayWormaldMultigraphDegree H j) *
              (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
              ((2 : ℝ) *
                (M - mckayWormaldMultigraphEdgeCount H -
                  mckayWormaldCloseSwitchingDeltaPrime L k : ℕ)) := by
        calc
          _ ≤
              (((k j - mckayWormaldMultigraphDegree H j) *
                (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) /
                (mckayWormaldCloseSwitchingSafeChoiceCount V B k j y : ℝ) := by
            apply (div_le_div_iff₀ hsafeRpos hsafeRpos).2
            exact mul_le_mul_of_nonneg_right hnumR' (le_of_lt hsafeRpos)
          _ ≤ _ := by
            have hnumBound_nonneg :
                0 ≤ (((k j - mckayWormaldMultigraphDegree H j) *
                  (mckayWormaldDegreeMaximum k - 1) : ℕ) : ℝ) := by
              exact_mod_cast (Nat.zero_le _)
            have hDposR :
                0 < (2 : ℝ) *
                  (M - mckayWormaldMultigraphEdgeCount H -
                    mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
              have hDposR' :
                  (0 : ℝ) <
                    (M - mckayWormaldMultigraphEdgeCount H -
                      mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
                exact_mod_cast hDpos
              positivity
            apply div_le_div_of_nonneg_left
            · exact hnumBound_nonneg
            · exact hDposR
            · exact hsafeR
      exact hratioV.trans (by simpa using hdiv)
    have hfinal := (div_le_iff₀ hcardBR).mp hratio'
    simpa only [V, B, K, Nat.mul_comm] using hfinal
  · have hKzero : Fintype.card (mckayWormaldGraphClass V K k) = 0 := by
      omega
    have hKzero' :
        Fintype.card
          (mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingCellSupport L i y j)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
              (closeSwitchingSingleEdge j y)) k) = 0 := by
      simpa only [V, B, K] using hKzero
    rw [hKzero']
    have hDposR :
        0 < (2 : ℝ) *
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
      have hDposR' :
          (0 : ℝ) <
            (M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        exact_mod_cast hDpos
      positivity
    have hnum_nonneg :
        0 ≤ (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hcard_nonneg :
        0 ≤
          (Fintype.card
            (mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingCellSupport L i y j)
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hnonneg :
        (0 : ℝ) ≤
          (((mckayWormaldDegreeMaximum k - 1) *
            (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
            (2 * ((M - mckayWormaldMultigraphEdgeCount H -
              mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
            (Fintype.card
              (mckayWormaldGraphClass
                (mckayWormaldCloseSwitchingCellSupport L i y j)
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y)) k) : ℝ) := by
      exact mul_nonneg
        (div_nonneg hnum_nonneg (le_of_lt hDposR)) hcard_nonneg
    simpa only [Nat.cast_zero] using hnonneg

/-- Sum the fixed-common-cell bounds over the restricted source choices. -/
theorem mckayWormaldCloseSwitchingSourceCellCollision_card_le_commonCellRow {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceCellCollision z} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) := by
  let Y := {y : Fin n // ¬ L.Adj i y ∧ ¬ L.Adj j y}
  let B : Y → Type := fun y =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1)) k
  let K : Y → Type := fun y =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingCellSupport L i y.1 j)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge j y.1)) k
  have hcollNat :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourceCellCollision z} ≤
        Fintype.card (Σ y : Y, K y) := by
    simpa only [Y, K] using
      (mckayWormaldCloseSwitchingSourceCellCollision_card_le_restrictedConditionedClasses
        hij hHsupport)
  have hcollNat' :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourceCellCollision z} ≤
        ∑ y : Y, Fintype.card (K y) := by
    simpa only [Fintype.card_sigma] using hcollNat
  let coeff : ℝ :=
    (((mckayWormaldDegreeMaximum k - 1) *
        (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))
  have hfixed (y : Y) :
      (Fintype.card (K y) : ℝ) ≤ coeff * (Fintype.card (B y) : ℝ) := by
    simpa only [B, K, coeff] using
      (mckayWormaldCloseSwitchingConditionedCommonCell_card_le_source_bound
        (y := y.1) hij hHsupport M hport hg hglobal y.2.1 y.2.2)
  have hsumK :
      (∑ y : Y, (Fintype.card (K y) : ℝ)) ≤
        coeff * (∑ y : Y, (Fintype.card (B y) : ℝ)) := by
    calc
      (∑ y : Y, (Fintype.card (K y) : ℝ)) ≤
          ∑ y : Y, coeff * (Fintype.card (B y) : ℝ) := by
        apply Finset.sum_le_sum
        intro y hy
        exact hfixed y
      _ = coeff * (∑ y : Y, (Fintype.card (B y) : ℝ)) := by
        rw [Finset.mul_sum]
  have hbaseSigma :
      Fintype.card (Σ y : Y, B y) ≤
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
    simpa only [Y, B] using
      (mckayWormaldCloseSwitchingConditionedBaseClasses_card_le_sourceResidual_i
        hij hHsupport)
  have hbaseNat :
      (∑ y : Y, Fintype.card (B y)) ≤
        Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) := by
    calc
      (∑ y : Y, Fintype.card (B y)) =
          Fintype.card (Σ y : Y, B y) := Fintype.card_sigma.symm
      _ ≤
          Fintype.card
            (Σ p : mckayWormaldGraphClass L H k,
              mckayWormaldResidualCellPortFiber p i) := hbaseSigma
      _ = ∑ p : mckayWormaldGraphClass L H k,
          Fintype.card (mckayWormaldResidualCellPortFiber p i) :=
        Fintype.card_sigma
      _ = ∑ p : mckayWormaldGraphClass L H k,
          (k i - mckayWormaldMultigraphDegree H i) := by
        apply Finset.sum_congr rfl
        intro p hp
        exact mckayWormaldResidualCellPortFiber_card p hHsupport i
      _ = Fintype.card (mckayWormaldGraphClass L H k) *
          (k i - mckayWormaldMultigraphDegree H i) := by
        simp
  have hbaseR :
      (∑ y : Y, (Fintype.card (B y) : ℝ)) ≤
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
          ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) := by
    exact_mod_cast hbaseNat
  have hDpos :
      0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
    omega
  have hcoeff_nonneg : 0 ≤ coeff := by
    dsimp [coeff]
    apply div_nonneg
    · exact_mod_cast (Nat.zero_le _)
    · have hDposR :
          (0 : ℝ) <
            (2 : ℝ) *
              (M - mckayWormaldMultigraphEdgeCount H -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        have hDposR' :
            (0 : ℝ) <
              (M - mckayWormaldMultigraphEdgeCount H -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
          exact_mod_cast hDpos
        positivity
      exact le_of_lt hDposR
  have hmain :
      (Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceCellCollision z} : ℝ) ≤
        coeff *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ)) := by
    calc
      _ ≤ (∑ y : Y, (Fintype.card (K y) : ℝ)) := by
        exact_mod_cast hcollNat'
      _ ≤ coeff * (∑ y : Y, (Fintype.card (B y) : ℝ)) := hsumK
      _ ≤ coeff *
          ((Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
            ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ)) :=
        mul_le_mul_of_nonneg_left hbaseR hcoeff_nonneg
  simpa only [coeff, mul_assoc] using hmain

/-- The third failure case in the proof of McKay (1985) Lemma 3.5: the source pairing already has
an edge between the cells of the mates `P 1` and `P 3`. -/
def mckayWormaldCloseSwitchingSourcePreexistingCollision {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) : Prop :=
  mckayWormaldCellMultiplicity k z.1.1
      (closeSwitchingPointMap z 1).1
      (closeSwitchingPointMap z 3).1 ≠ 0

/-- Reindex the off-support pre-existing-edge case by its ordered mate cells. -/
theorem mckayWormaldCloseSwitchingSourcePreexistingCollision_card_le_restrictedConditionedClasses
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
            (closeSwitchingPointMap z 1).1 ≠
              (closeSwitchingPointMap z 3).1 ∧
            ¬ L.Adj (closeSwitchingPointMap z 1).1
              (closeSwitchingPointMap z 3).1} ≤
      Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj j y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd
                  (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                  (closeSwitchingSingleEdge y.1 y'.1))
                (closeSwitchingSingleEdge j y'.1)) k) := by
  let S := {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
    mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
      (closeSwitchingPointMap z 1).1 ≠ (closeSwitchingPointMap z 3).1 ∧
      ¬ L.Adj (closeSwitchingPointMap z 1).1
        (closeSwitchingPointMap z 3).1}
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj j y'}
  let yOf : S → Y := fun z =>
    ⟨(closeSwitchingPointMap z.1 1).1,
      mckayWormaldResidualCellPortFiber_not_adj z.1.1 i z.1.2.1⟩
  let y'Of : (z : S) → Y' (yOf z) := fun z =>
    ⟨(closeSwitchingPointMap z.1 3).1, by
      constructor
      · simpa [yOf] using (Ne.symm z.2.2.1)
      · constructor
        · simpa [yOf] using z.2.2.2
        · exact mckayWormaldResidualCellPortFiber_not_adj z.1.1 j z.1.2.2⟩
  have hmem (z : S) :
      ∃ q : mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingPreexistingSupport L i (yOf z).1
            (y'Of z).1 j)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H
                (closeSwitchingSingleEdge i (yOf z).1))
              (closeSwitchingSingleEdge (yOf z).1 (y'Of z).1))
            (closeSwitchingSingleEdge j (y'Of z).1)) k,
        q.1 = z.1.1.1 := by
    apply mckayWormaldCloseSwitchingSourcePreexistingCollision_targetClass_mem
      hij hHsupport hKsupport z.1
    · rfl
    · rfl
    · exact (y'Of z).2.2.1
    · simpa [mckayWormaldCloseSwitchingSourcePreexistingCollision, yOf, y'Of]
        using z.2.1
  let f : S →
      (Σ y : Y,
        Σ y' : Y' y,
          mckayWormaldGraphClass
            (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                (closeSwitchingSingleEdge y.1 y'.1))
              (closeSwitchingSingleEdge j y'.1)) k) :=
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
  have hnotI : ¬ L.Adj i (closeSwitchingPointMap ⟨pz, xz⟩ 1).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz i xz.1
  have hnotJ : ¬ L.Adj j (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 :=
    mckayWormaldResidualCellPortFiber_not_adj pz j xz.2
  have hY1w :
      (closeSwitchingPointMap ⟨pz, xw⟩ 1).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).1.1 := by
    calc
      (closeSwitchingPointMap ⟨pz, xw⟩ 1).1 =
          (f ⟨⟨pz, xw⟩, hw⟩).1.1 := rfl
      _ = (f ⟨⟨pz, xz⟩, hz⟩).1.1 := hfst.symm
  have hY3z :
      (closeSwitchingPointMap ⟨pz, xz⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 := rfl
  have hY3w :
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
        (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 := by
    calc
      (closeSwitchingPointMap ⟨pz, xw⟩ 3).1 =
          (f ⟨⟨pz, xw⟩, hw⟩).2.1.1 := rfl
      _ = (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 := hthird.symm
  have hcellI :
      mckayWormaldCellMultiplicity k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 ≤ 1 := by
    apply pz.2.2 i _
    simpa [f, yOf] using hnotI
  have hcellJ :
      mckayWormaldCellMultiplicity k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 ≤ 1 := by
    apply pz.2.2 j _
    simpa [f, yOf, y'Of] using hnotJ
  let hxI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xz.1.1.1, ⟨xz.1.1.2, by
      rfl⟩⟩
  let hyI :
      mckayWormaldCellPairFiber k pz.1 i
          (f ⟨⟨pz, xz⟩, hz⟩).1.1 :=
    ⟨xw.1.1.1, ⟨xw.1.1.2, by
      simpa [f, yOf, closeSwitchingPointMap] using hfst.symm⟩⟩
  have hxyI : hxI = hyI :=
    (Fintype.card_le_one_iff.mp hcellI) hxI hyI
  have hportI : (xz.1.1).1 = (xw.1.1).1 := by
    calc
      (xz.1.1).1 = hxI.1 := rfl
      _ = hyI.1 := congrArg (fun x => x.1) hxyI
      _ = (xw.1.1).1 := rfl
  let hxJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xz.2.1.1, ⟨xz.2.1.2, by simpa [hY3z]⟩⟩
  let hyJ :
      mckayWormaldCellPairFiber k pz.1 j
          (f ⟨⟨pz, xz⟩, hz⟩).2.1.1 :=
    ⟨xw.2.1.1, ⟨xw.2.1.2, by simpa [hY3w]⟩⟩
  have hxyJ : hxJ = hyJ :=
    (Fintype.card_le_one_iff.mp hcellJ) hxJ hyJ
  have hportJ : (xz.2.1).1 = (xw.2.1).1 := by
    calc
      (xz.2.1).1 = hxJ.1 := rfl
      _ = hyJ.1 := congrArg (fun x => x.1) hxyJ
      _ = (xw.2.1).1 := rfl
  apply Subtype.ext
  apply congrArg (fun r :
      mckayWormaldResidualCellPortFiber pz i ×
        mckayWormaldResidualCellPortFiber pz j =>
      (⟨pz, r⟩ : mckayWormaldCloseSwitchingSourceChoice L H k i j))
  apply Prod.ext
  · apply Subtype.ext
    apply Subtype.ext
    exact hportI
  · apply Subtype.ext
    apply Subtype.ext
    exact hportJ

/-- A pre-existing-edge conditioned base pairing is still in the original graph class. -/
theorem mckayWormaldCloseSwitchingPreexistingConditionedBaseClass_exists {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (y : {y : Fin n // ¬ L.Adj i y})
    (y' : {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj j y'})
    (q : mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge y.1 y'.1)) k) :
    ∃ p : mckayWormaldGraphClass L H k, p.1 = q.1 := by
  have hij' : i ≠ j := ne_of_lt hij
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiy : i ≠ y.1 := by
    intro h
    apply y.2
    simpa [h] using L.loop i
  have hyy' : y.1 ≠ y'.1 := Ne.symm y'.2.1
  have hjy' : j ≠ y'.1 := by
    intro h
    apply y'.2.2.2
    simpa [h] using L.loop j
  have hiy' : i ≠ y'.1 := by
    intro h
    apply y'.2.2.2
    simpa [h] using (L.adj_comm j i).mpr hLij
  have hiyj : y.1 ≠ j := by
    intro h
    apply y.2
    simpa [h] using hLij
  have hjy : j ≠ y.1 := by
    intro h
    apply y.2
    simpa [h] using hLij
  have hHiy : H.multiplicity i y.1 = 0 := by
    by_contra hne
    exact y.2 (hHsupport hne)
  have hHyy' : H.multiplicity y.1 y'.1 = 0 := by
    by_contra hne
    exact y'.2.2.1 (hHsupport hne)
  have hHjy' : H.multiplicity j y'.1 = 0 := by
    by_contra hne
    exact y'.2.2.2 (hHsupport hne)
  refine ⟨⟨q.1, ?_⟩, rfl⟩
  constructor
  · intro u v huv
    have hq := q.2.1 u v (by
      change L.Adj u v ∨
        ((u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)) ∨
        ((u = y.1 ∧ v = y'.1) ∨ (u = y'.1 ∧ v = y.1)) ∨
        ((u = j ∧ v = y'.1) ∨ (u = y'.1 ∧ v = j))
      exact Or.inl huv)
    have hKI :
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
          (closeSwitchingSingleEdge y.1 y'.1)).multiplicity u v =
          H.multiplicity u v := by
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
        · simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hI, hM]
    have hreq :
        mckayWormaldRequiredCellMultiplicity H u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
              (closeSwitchingSingleEdge y.1 y'.1)) u v := by
      simp [mckayWormaldRequiredCellMultiplicity, hKI]
    calc
      mckayWormaldCellMultiplicity k q.1 u v =
          mckayWormaldRequiredCellMultiplicity
            (mckayWormaldMultigraphAdd
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
              (closeSwitchingSingleEdge y.1 y'.1)) u v := hq
      _ = mckayWormaldRequiredCellMultiplicity H u v := hreq.symm
  · intro u v huv
    by_cases hI : (u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)
    · rcases hI with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · subst u
        subst v
        have hq' := q.2.1 i y.1 (by
          change L.Adj i y.1 ∨
            ((i = i ∧ y.1 = y.1) ∨ (i = y.1 ∧ y.1 = i)) ∨
            ((i = y.1 ∧ y.1 = y'.1) ∨ (i = y'.1 ∧ y.1 = y.1)) ∨
            ((i = j ∧ y.1 = y'.1) ∨ (i = y'.1 ∧ y.1 = j))
          exact Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩)))
        simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy,
          hiy, hiy.symm, hyy', hiy'] at hq'
        omega
      · subst u
        subst v
        have hzero : H.multiplicity y.1 i = 0 := by
          rw [H.multiplicity_comm]
          exact hHiy
        have hq' := q.2.1 y.1 i (by
          change L.Adj y.1 i ∨
            ((y.1 = i ∧ i = y.1) ∨ (y.1 = y.1 ∧ i = i)) ∨
            ((y.1 = y.1 ∧ i = y'.1) ∨ (y.1 = y'.1 ∧ i = y.1)) ∨
            ((y.1 = j ∧ i = y'.1) ∨ (y.1 = y'.1 ∧ i = j))
          exact Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩)))
        simp [mckayWormaldRequiredCellMultiplicity,
          mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
          hiy, hiy.symm, hyy', hiy'] at hq'
        omega
    · by_cases hM : (u = y.1 ∧ v = y'.1) ∨ (u = y'.1 ∧ v = y.1)
      · rcases hM with ⟨hu, hv⟩ | ⟨hu, hv⟩
        · subst u
          subst v
          have hq' := q.2.1 y.1 y'.1 (by
            change L.Adj y.1 y'.1 ∨
              ((y.1 = i ∧ y'.1 = y.1) ∨ (y.1 = y.1 ∧ y'.1 = i)) ∨
              ((y.1 = y.1 ∧ y'.1 = y'.1) ∨ (y.1 = y'.1 ∧ y'.1 = y.1)) ∨
              ((y.1 = j ∧ y'.1 = y'.1) ∨ (y.1 = y'.1 ∧ y'.1 = j))
            exact Or.inr (Or.inr (Or.inl (Or.inl ⟨rfl, rfl⟩))))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHyy',
            hyy', hyy'.symm, hiy.symm, hiy'.symm] at hq'
          omega
        · subst u
          subst v
          have hzero : H.multiplicity y'.1 y.1 = 0 := by
            rw [H.multiplicity_comm]
            exact hHyy'
          have hq' := q.2.1 y'.1 y.1 (by
            change L.Adj y'.1 y.1 ∨
              ((y'.1 = i ∧ y.1 = y.1) ∨ (y'.1 = y.1 ∧ y.1 = i)) ∨
              ((y'.1 = y.1 ∧ y.1 = y'.1) ∨ (y'.1 = y'.1 ∧ y.1 = y.1)) ∨
              ((y'.1 = j ∧ y.1 = y'.1) ∨ (y'.1 = y'.1 ∧ y.1 = j))
            exact Or.inr (Or.inr (Or.inl (Or.inr ⟨rfl, rfl⟩))))
          simp [mckayWormaldRequiredCellMultiplicity,
            mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
            hyy', hyy'.symm, hiy.symm, hiy'.symm] at hq'
          omega
      · by_cases hJ : (u = j ∧ v = y'.1) ∨ (u = y'.1 ∧ v = j)
        · rcases hJ with ⟨hu, hv⟩ | ⟨hu, hv⟩
          · subst u
            subst v
            have hq' := q.2.1 j y'.1 (by
              change L.Adj j y'.1 ∨
                ((j = i ∧ y'.1 = y.1) ∨ (j = y.1 ∧ y'.1 = i)) ∨
                ((j = y.1 ∧ y'.1 = y'.1) ∨ (j = y'.1 ∧ y'.1 = y.1)) ∨
                ((j = j ∧ y'.1 = y'.1) ∨ (j = y'.1 ∧ y'.1 = j))
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHjy',
              hjy', hiy'.symm, hij'.symm, hjy] at hq'
            omega
          · subst u
            subst v
            have hzero : H.multiplicity y'.1 j = 0 := by
              rw [H.multiplicity_comm]
              exact hHjy'
            have hq' := q.2.1 y'.1 j (by
              change L.Adj y'.1 j ∨
                ((y'.1 = i ∧ j = y.1) ∨ (y'.1 = y.1 ∧ j = i)) ∨
                ((y'.1 = y.1 ∧ j = y'.1) ∨ (y'.1 = y'.1 ∧ j = y.1)) ∨
                ((y'.1 = j ∧ j = y'.1) ∨ (y'.1 = y'.1 ∧ j = j))
              exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))
            simp [mckayWormaldRequiredCellMultiplicity,
              mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hzero,
              hjy', hjy'.symm, hiy'.symm, hij'.symm, hjy] at hq'
            omega
        · apply q.2.2 u v
          intro hV
          change L.Adj u v ∨
            ((u = i ∧ v = y.1) ∨ (u = y.1 ∧ v = i)) ∨
            ((u = y.1 ∧ v = y'.1) ∨ (u = y'.1 ∧ v = y.1)) ∨
            ((u = j ∧ v = y'.1) ∨ (u = y'.1 ∧ v = j)) at hV
          rcases hV with hL | hI' | hM' | hJ'
          · exact huv hL
          · exact hI hI'
          · exact hM hM'
          · exact hJ hJ'

/-- Charge the pre-existing-edge base classes to a source residual `i`-port and a
port in the same cell as its mate, excluding that mate. -/
theorem mckayWormaldCloseSwitchingPreexistingConditionedBaseClasses_card_le_sourceResidual_i_mul_offSupportNeighbors
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
        (Σ y : {y : Fin n // ¬ L.Adj i y},
          Σ y' : {y' : Fin n //
            y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj j y'},
            mckayWormaldGraphClass
              (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
              (mckayWormaldMultigraphAdd
                (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
                (closeSwitchingSingleEdge y.1 y'.1)) k) ≤
      (mckayWormaldDegreeMaximum k - 1) *
        Fintype.card
          (Σ p : mckayWormaldGraphClass L H k,
            mckayWormaldResidualCellPortFiber p i) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj j y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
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
      mckayWormaldCloseSwitchingPreexistingConditionedBaseClass_exists
        hij hHsupport hKsupport y y' (by simpa [B] using q)
    have hij' : i ≠ j := ne_of_lt hij
    have hiy : i ≠ y.1 := by
      intro h
      apply y.2
      simpa [h] using L.loop i
    have hyy' : y.1 ≠ y'.1 := Ne.symm y'.2.1
    have hjy' : j ≠ y'.1 := by
      intro h
      apply y'.2.2.2
      simpa [h] using L.loop j
    have hLij : L.Adj i j := by
      apply hKsupport
      simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
    have hiy' : i ≠ y'.1 := by
      intro h
      apply y'.2.2.2
      simpa [h] using (L.adj_comm j i).mpr hLij
    have hiyj : y.1 ≠ j := by
      intro h
      apply y.2
      simpa [h] using hLij
    have hjy : j ≠ y.1 := by
      intro h
      apply y.2
      simpa [h] using hLij
    have hHiy : H.multiplicity i y.1 = 0 := by
      by_contra hne
      exact y.2 (hHsupport hne)
    have hHyy' : H.multiplicity y.1 y'.1 = 0 := by
      by_contra hne
      exact y'.2.2.1 (hHsupport hne)
    have hsupportI :
        (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j).Adj i y.1 := by
      simp [mckayWormaldCloseSwitchingPreexistingSupport]
    have hqI := q.2.1 i y.1 (by simpa [B] using hsupportI)
    have hcellI : mckayWormaldCellMultiplicity k q.1 i y.1 = 1 := by
      simpa [B, mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHiy,
        hiy, hiy.symm, hHyy', hyy', hyy'.symm, hiy', hiy'.symm,
        hiyj, hij', hij'.symm] using hqI
    have hposI : 0 < mckayWormaldCellMultiplicity k q.1 i y.1 := by
      omega
    obtain ⟨xq⟩ := Fintype.card_pos_iff.mp hposI
    have hxqcell : (q.1.1 xq.1).1 = y.1 := xq.2.2
    have hsupportM :
        (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j).Adj
          y.1 y'.1 := by
      simp [mckayWormaldCloseSwitchingPreexistingSupport]
    have hqM := q.2.1 y.1 y'.1 (by simpa [B] using hsupportM)
    have hcellM : mckayWormaldCellMultiplicity k q.1 y.1 y'.1 = 1 := by
      simpa [B, mckayWormaldRequiredCellMultiplicity,
        mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hHyy',
        hyy', hyy'.symm, hiy, hiy.symm, hiy', hiy'.symm,
        hjy, hjy'] using hqM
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
    refine ⟨p, x, wq.1, hp, hxcell, hwcell, hwmate, hwne'⟩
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
    ⟨pOf z, ⟨xOf z, ⟨wOf z, (hspec z).2.2.1, (hspec z).2.2.2.2⟩⟩⟩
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
          ((pOf z).1.1 (wOf z)).1 =
              ((pOf w).1.1 (wOf z)).1 := congrArg (fun r => r.1) hwPairApply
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
  simpa [A, B, Y, Y', R] using hcard.trans hR

/-- Apply the conditioned pre-existing-edge ratio to one fixed ordered pair of mate cells. -/
theorem mckayWormaldCloseSwitchingPreexisting_card_le_source_bound {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j y y' : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hiy : ¬ L.Adj i y) (hiyy' : ¬ L.Adj y y') (hjy' : ¬ L.Adj j y') :
    (Fintype.card
      (mckayWormaldGraphClass
        (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j)
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge y y'))
          (closeSwitchingSingleEdge j y')) k) : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
      (Fintype.card
        (mckayWormaldGraphClass
          (mckayWormaldCloseSwitchingPreexistingSupport L i y y' j)
          (mckayWormaldMultigraphAdd
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
            (closeSwitchingSingleEdge y y')) k) : ℝ) := by
  have hij' : i ≠ j := ne_of_lt hij
  have hiy' : i ≠ y := by
    intro h
    apply hiy
    simpa [h] using L.loop i
  have hyy' : y ≠ y' := by
    intro h
    apply hiyy'
    simpa [h] using L.loop y
  have hjy'' : j ≠ y' := by
    intro h
    apply hjy'
    simpa [h] using L.loop j
  have hLij : L.Adj i j := by
    apply hKsupport
    simp [mckayWormaldMultigraphAdd, closeSwitchingSingleEdge, hij']
  have hiy'' : i ≠ y' := by
    intro h
    apply hjy'
    exact (L.adj_comm j y').mpr (by simpa [h] using hLij)
  have hjy : j ≠ y := by
    intro h
    apply hiy
    simpa [h] using hLij
  let V := mckayWormaldCloseSwitchingPreexistingSupport L i y y' j
  let B := mckayWormaldMultigraphAdd
    (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y))
    (closeSwitchingSingleEdge y y')
  let K := mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y')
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
          L i y y' j hY
      · exact mckayWormaldCloseSwitchingPreexistingSupport_first_edge_supported
          L i y y' j hI
    · exact Or.inl (hHsupport hH)
  have hKsupportV : mckayWormaldMultigraphSupportedBy K V := by
    simpa [K, B, V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_threeEdge_profile_supported
        L H i y y' j hHsupport)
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
  have hBedge : mckayWormaldMultigraphEdgeCount B =
      mckayWormaldMultigraphEdgeCount H + 2 := by
    dsimp [B]
    rw [mckayWormaldMultigraphEdgeCount_add,
      mckayWormaldMultigraphEdgeCount_add,
      hsingle_edge_count i y hiy', hsingle_edge_count y y' hyy']
  have hVmax : mckayWormaldSupportDegreeMaximum V ≤
      mckayWormaldSupportDegreeMaximum L + 2 := by
    simpa [V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_le
        L i y y' j hij' hiy' hyy' hiy'' hjy hjy'')
  have hVlower : 3 ≤ mckayWormaldSupportDegreeMaximum V := by
    simpa [V] using
      (mckayWormaldCloseSwitchingPreexistingSupport_degreeMaximum_ge_three
        L i y y' j hiy')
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
            mckayWormaldSupportDegreeMaximum V - 3) ≤ M := by
    unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
    rw [hBedge]
    omega
  have hsafe_pos : 0 < mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' := by
    have hD : 0 < M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k := by
      omega
    rcases lt_or_gt_of_ne hjy'' with hjlt | hylt
    · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
        V B k j y' M hjlt hport hg hVlower hbound
      rw [hsafe]
      unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
      omega
    · have hsafe := mckayWormaldCloseSwitchingSafeChoiceCount_eq_of_range
        V B k y' j M hylt hport hg hVlower hbound
      have hedge_comm : closeSwitchingSingleEdge y' j =
          closeSwitchingSingleEdge j y' := by
        have hmult (u v : Fin n) :
            (closeSwitchingSingleEdge y' j).multiplicity u v =
              (closeSwitchingSingleEdge j y').multiplicity u v := by
          simp [closeSwitchingSingleEdge, or_comm]
        cases hA : closeSwitchingSingleEdge y' j with
        | mk m hm =>
          cases hB : closeSwitchingSingleEdge j y' with
          | mk m' hm' =>
            simp only [hA, hB] at hmult ⊢
            have hm_eq : m = m' := by
              funext u v
              exact hmult u v
            subst m'
            rfl
      have hsafe' : mckayWormaldCloseSwitchingSafeChoiceCount V B k j y' =
          mckayWormaldCloseSwitchingSafeChoiceCount V B k y' j := by
        unfold mckayWormaldCloseSwitchingSafeChoiceCount
        rw [hedge_comm]
      rw [hsafe'] at *
      unfold mckayWormaldCloseSwitchingDeltaPrime at hglobal
      omega
  by_cases hK : 0 < Fintype.card (mckayWormaldGraphClass V K k)
  · have hK' : 0 < Fintype.card
        (mckayWormaldGraphClass V
          (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge j y')) k) := by
      simpa [K] using hK
    have hB : 0 < Fintype.card (mckayWormaldGraphClass V B k) := by
      rcases lt_or_gt_of_ne hjy'' with hjlt | hylt
      · exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hjlt hBsupport hKsupportV hsafe_pos hK'
      · have hedge_comm : closeSwitchingSingleEdge y' j =
            closeSwitchingSingleEdge j y' := by
          have hmult (u v : Fin n) :
              (closeSwitchingSingleEdge y' j).multiplicity u v =
                (closeSwitchingSingleEdge j y').multiplicity u v := by
            simp [closeSwitchingSingleEdge, or_comm]
          cases hA : closeSwitchingSingleEdge y' j with
          | mk m hm =>
            cases hB : closeSwitchingSingleEdge j y' with
            | mk m' hm' =>
              simp only [hA, hB] at hmult ⊢
              have hm_eq : m = m' := by
                funext u v
                exact hmult u v
              subst m'
              rfl
        have hsafe_pos' : 0 <
            mckayWormaldCloseSwitchingSafeChoiceCount V B k y' j := by
          unfold mckayWormaldCloseSwitchingSafeChoiceCount
          rw [hedge_comm]
          exact hsafe_pos
        have hKsupport' : mckayWormaldMultigraphSupportedBy
            (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' j)) V := by
          rw [hedge_comm]
          exact hKsupportV
        have hK'' : 0 < Fintype.card
            (mckayWormaldGraphClass V
              (mckayWormaldMultigraphAdd B (closeSwitchingSingleEdge y' j)) k) := by
          rw [hedge_comm]
          exact hK'
        exact mckayWormaldGraphClass_add_singleEdge_base_nonempty_of_target_nonempty
          (L := V) (H := B) (k := k) hylt hBsupport hKsupport'
            hsafe_pos' hK''
    have hratio :=
      mckayWormaldCloseSwitchingPreexistingRatio_le
        (L := L) (H := H) (k := k) (y := y) (y' := y') hij
        hHsupport hKsupport M hport hg hglobal hiy hiyy' hjy'
        (by simpa [V, B] using hB)
    have hcardBR : (0 : ℝ) <
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast hB
    have hfinal := (div_le_iff₀ hcardBR).mp hratio
    simpa [V, B, K, mul_assoc, mul_comm, mul_left_comm] using hfinal
  · have hKzero : Fintype.card (mckayWormaldGraphClass V K k) = 0 := by
      omega
    rw [hKzero]
    have hcard_nonneg : 0 ≤
        (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hnum_nonneg : 0 ≤
        (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) := by
      exact_mod_cast (Nat.zero_le _)
    have hDpos : 0 < (2 : ℝ) *
        (M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
      have hDpos' : (0 : ℝ) <
          (M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) := by
        have hD : 0 < M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k := by
          omega
        exact_mod_cast hD
      positivity
    have hnonneg : 0 ≤
        ((((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
          (Fintype.card (mckayWormaldGraphClass V B k) : ℝ) := by
      exact mul_nonneg (div_nonneg hnum_nonneg (le_of_lt hDpos)) hcard_nonneg
    simpa [V, B, K, Nat.cast_zero] using hnonneg

/-- Sum the fixed pre-existing-edge bounds over the restricted source carrier. -/
theorem mckayWormaldCloseSwitchingSourcePreexistingCollision_card_le_preexistingRow {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hglobal : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M) :
    (Fintype.card
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
          (closeSwitchingPointMap z 1).1 ≠
            (closeSwitchingPointMap z 3).1 ∧
          ¬ L.Adj (closeSwitchingPointMap z 1).1
            (closeSwitchingPointMap z 3).1} : ℝ) ≤
      (((mckayWormaldDegreeMaximum k - 1) *
          (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
        ((mckayWormaldDegreeMaximum k - 1 : ℕ) : ℝ) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) *
        ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) := by
  let Y := {y : Fin n // ¬ L.Adj i y}
  let Y' : Y → Type := fun y =>
    {y' : Fin n // y' ≠ y.1 ∧ ¬ L.Adj y.1 y' ∧ ¬ L.Adj j y'}
  let B : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
        (closeSwitchingSingleEdge y.1 y'.1)) k
  let K : (y : Y) → Y' y → Type := fun y y' =>
    mckayWormaldGraphClass
      (mckayWormaldCloseSwitchingPreexistingSupport L i y.1 y'.1 j)
      (mckayWormaldMultigraphAdd
        (mckayWormaldMultigraphAdd
          (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i y.1))
          (closeSwitchingSingleEdge y.1 y'.1))
        (closeSwitchingSingleEdge j y'.1)) k
  have hcollNat :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
              (closeSwitchingPointMap z 1).1 ≠
                (closeSwitchingPointMap z 3).1 ∧
              ¬ L.Adj (closeSwitchingPointMap z 1).1
                (closeSwitchingPointMap z 3).1} ≤
        Fintype.card (Σ y : Y, Σ y' : Y' y, K y y') := by
    simpa only [Y, Y', K] using
      (mckayWormaldCloseSwitchingSourcePreexistingCollision_card_le_restrictedConditionedClasses
        hij hHsupport hKsupport)
  have hcollNat' :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
              (closeSwitchingPointMap z 1).1 ≠
                (closeSwitchingPointMap z 3).1 ∧
              ¬ L.Adj (closeSwitchingPointMap z 1).1
                (closeSwitchingPointMap z 3).1} ≤
        ∑ y : Y, ∑ y' : Y' y, Fintype.card (K y y') := by
    simpa only [Fintype.card_sigma] using hcollNat
  let coeff : ℝ :=
    (((mckayWormaldDegreeMaximum k - 1) *
        (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))
  have hfixed (y : Y) (y' : Y' y) :
      (Fintype.card (K y y') : ℝ) ≤ coeff * (Fintype.card (B y y') : ℝ) := by
    simpa only [B, K, coeff] using
      (mckayWormaldCloseSwitchingPreexisting_card_le_source_bound
        (y := y.1) (y' := y'.1) hij hHsupport hKsupport M hport hg hglobal
        y.2 y'.2.2.1 y'.2.2.2)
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
      (mckayWormaldCloseSwitchingPreexistingConditionedBaseClasses_card_le_sourceResidual_i_mul_offSupportNeighbors
        hij hHsupport hKsupport)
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
  have hmain :
      (Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
            (closeSwitchingPointMap z 1).1 ≠
              (closeSwitchingPointMap z 3).1 ∧
            ¬ L.Adj (closeSwitchingPointMap z 1).1
              (closeSwitchingPointMap z 3).1} : ℝ) ≤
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
  simpa only [coeff, mul_assoc] using hmain

/-- A source choice is unsafe if one of the three failure cases of McKay (1985) Lemma 3.5
occurs. -/
def mckayWormaldCloseSwitchingSourceUnsafe {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n}
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) : Prop :=
  mckayWormaldCloseSwitchingSourceCellCollision z ∨
    mckayWormaldCloseSwitchingSourceSupportCollision z ∨
    mckayWormaldCloseSwitchingSourcePreexistingCollision z

theorem mckayWormaldCloseSwitchingSourceSafe_iff_not_unsafe {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (z : mckayWormaldCloseSwitchingSourceChoice L H k i j) :
    (Function.Injective (fun t : Fin 4 =>
        (closeSwitchingPointMap z t).1) ∧
      ¬ L.Adj (closeSwitchingPointMap z 1).1
        (closeSwitchingPointMap z 3).1 ∧
      mckayWormaldCellMultiplicity k z.1.1
        (closeSwitchingPointMap z 1).1
        (closeSwitchingPointMap z 3).1 = 0) ↔
      ¬ mckayWormaldCloseSwitchingSourceUnsafe z := by
  rw [mckayWormaldCloseSwitchingSourceChoice_cellInjective_iff hij hKsupport z]
  unfold mckayWormaldCloseSwitchingSourceUnsafe
    mckayWormaldCloseSwitchingSourceCellCollision
    mckayWormaldCloseSwitchingSourceSupportCollision
    mckayWormaldCloseSwitchingSourcePreexistingCollision
  simp

/-- The source choices split into safe and unsafe ones; the unsafe ones are bounded by the three
conditional collision estimates. -/
theorem mckayWormaldCloseSwitchingSourceSafeChoice_card_add_unsafe_card_eq_sourceChoice_card
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L) :
    Fintype.card
        (mckayWormaldCloseSwitchingSourceSafeChoice
          (L := L) (H := H) (k := k) (i := i) (j := j)) +
      Fintype.card
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceUnsafe z} =
      Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) := by
  let e :
      mckayWormaldCloseSwitchingSourceSafeChoice
          (L := L) (H := H) (k := k) (i := i) (j := j) ≃
        {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          ¬ mckayWormaldCloseSwitchingSourceUnsafe z} :=
    { toFun := fun z => ⟨z.1, by
          rw [← mckayWormaldCloseSwitchingSourceSafe_iff_not_unsafe
            hij hKsupport z.1]
          exact z.2⟩
      invFun := fun z => ⟨z.1, by
          rw [mckayWormaldCloseSwitchingSourceSafe_iff_not_unsafe
            hij hKsupport z.1]
          exact z.2⟩
      left_inv := by
        intro z
        apply Subtype.ext
        rfl
      right_inv := by
        intro z
        apply Subtype.ext
        rfl }
  have hsafe :
      Fintype.card
          (mckayWormaldCloseSwitchingSourceSafeChoice
            (L := L) (H := H) (k := k) (i := i) (j := j)) =
        Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            ¬ mckayWormaldCloseSwitchingSourceUnsafe z} :=
    Fintype.card_congr e
  have hcomp := Fintype.card_subtype_compl
    (p := fun z : mckayWormaldCloseSwitchingSourceChoice L H k i j =>
      mckayWormaldCloseSwitchingSourceUnsafe z)
  have hle :
      Fintype.card
          {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
            mckayWormaldCloseSwitchingSourceUnsafe z} ≤
        Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) :=
    Fintype.card_subtype_le _
  rw [hsafe, hcomp]
  omega

/-- The bound on unsafe source choices in McKay (1985) Lemma 3.5, non-loop case: the sum of the
three conditional collision estimates. -/
theorem mckayWormaldCloseSwitchingSourceUnsafe_card_le_lemma35_nonloop {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hden : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (Fintype.card
      {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
        mckayWormaldCloseSwitchingSourceUnsafe z} : ℝ) ≤
      (mckayWormaldCloseSwitchingDelta L k : ℝ) /
        (2 * ((M - mckayWormaldMultigraphEdgeCount H -
          mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
      ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) *
        ((k j - mckayWormaldMultigraphDegree H j : ℕ) : ℝ) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
  let Z := mckayWormaldCloseSwitchingSourceChoice L H k i j
  let C : Z → Prop := fun z => mckayWormaldCloseSwitchingSourceCellCollision z
  let S : Z → Prop := fun z =>
    mckayWormaldCloseSwitchingSourceSupportCollision z ∧
      (closeSwitchingPointMap z 1).1 ≠ (closeSwitchingPointMap z 3).1
  let P : Z → Prop := fun z =>
    mckayWormaldCloseSwitchingSourcePreexistingCollision z ∧
      (closeSwitchingPointMap z 1).1 ≠ (closeSwitchingPointMap z 3).1 ∧
      ¬ L.Adj (closeSwitchingPointMap z 1).1
        (closeSwitchingPointMap z 3).1
  have hunsafe_le :
      Fintype.card {z : Z // mckayWormaldCloseSwitchingSourceUnsafe z} ≤
        Fintype.card {z : Z // C z ∨ S z ∨ P z} := by
    apply Fintype.card_subtype_mono _ _
    intro z hz
    have hz' :
        mckayWormaldCloseSwitchingSourceCellCollision z ∨
          mckayWormaldCloseSwitchingSourceSupportCollision z ∨
          mckayWormaldCloseSwitchingSourcePreexistingCollision z := by
      simpa [mckayWormaldCloseSwitchingSourceUnsafe] using hz
    rcases hz' with hC | hS | hP
    · exact Or.inl (by simpa [C] using hC)
    · by_cases heq :
          (closeSwitchingPointMap z 1).1 = (closeSwitchingPointMap z 3).1
      · exact Or.inl (by
          simpa [C, mckayWormaldCloseSwitchingSourceCellCollision] using heq)
      · exact Or.inr (Or.inl ⟨hS, heq⟩)
    · by_cases heq :
          (closeSwitchingPointMap z 1).1 = (closeSwitchingPointMap z 3).1
      · exact Or.inl (by
          simpa [C, mckayWormaldCloseSwitchingSourceCellCollision] using heq)
      · by_cases hadj :
            L.Adj (closeSwitchingPointMap z 1).1
              (closeSwitchingPointMap z 3).1
        · exact Or.inr (Or.inl ⟨hadj, heq⟩)
        · exact Or.inr (Or.inr ⟨hP, heq, hadj⟩)
  have hrowsNat :
      Fintype.card {z : Z // mckayWormaldCloseSwitchingSourceUnsafe z} ≤
        Fintype.card {z : Z // C z} +
          Fintype.card {z : Z // S z} +
          Fintype.card {z : Z // P z} := by
    calc
      Fintype.card {z : Z // mckayWormaldCloseSwitchingSourceUnsafe z} ≤
          Fintype.card {z : Z // C z ∨ S z ∨ P z} := hunsafe_le
      _ ≤ Fintype.card {z : Z // C z} +
          Fintype.card {z : Z // S z ∨ P z} :=
        Fintype.card_subtype_or _ _
      _ ≤ Fintype.card {z : Z // C z} +
          (Fintype.card {z : Z // S z} + Fintype.card {z : Z // P z}) := by
        exact Nat.add_le_add_left
          (Fintype.card_subtype_or (fun z : Z => S z) (fun z : Z => P z)) _
      _ = Fintype.card {z : Z // C z} +
          Fintype.card {z : Z // S z} +
          Fintype.card {z : Z // P z} := by omega
  let g : ℕ := mckayWormaldDegreeMaximum k
  let l : ℕ := mckayWormaldSupportDegreeMaximum L
  let ri : ℕ := k i - mckayWormaldMultigraphDegree H i
  let rj : ℕ := k j - mckayWormaldMultigraphDegree H j
  let c : ℕ := Fintype.card (mckayWormaldGraphClass L H k)
  let D : ℕ := M - mckayWormaldMultigraphEdgeCount H -
    mckayWormaldCloseSwitchingDeltaPrime L k
  have hcell0 := mckayWormaldCloseSwitchingSourceCellCollision_card_le_commonCellRow
    (k := k) hij hHsupport M hport hg hden
  have hcell :
      (Fintype.card {z : Z // C z} : ℝ) ≤
        (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
          (c : ℝ) * (ri : ℝ) := by
    simpa only [C, g, l, ri, rj, c, D] using hcell0
  have hsupp0 := mckayWormaldCloseSwitchingSourceSupportCollision_card_le_supportRow
    (k := k) hij hHsupport hKsupport M hport hg hden
  have hsupp :
      (Fintype.card {z : Z // S z} : ℝ) ≤
        (((g * rj : ℕ) : ℝ) / (2 * (D : ℝ))) *
          ((l - 2 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) := by
    simpa only [S, g, l, ri, rj, c, D] using hsupp0
  have hpre0 := mckayWormaldCloseSwitchingSourcePreexistingCollision_card_le_preexistingRow
    (k := k) hij hHsupport hKsupport M hport hg hden
  have hpre :
      (Fintype.card {z : Z // P z} : ℝ) ≤
        (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
          ((g - 1 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) := by
    simpa only [P, g, l, ri, rj, c, D] using hpre0
  have hrowsR :
      (Fintype.card {z : Z // mckayWormaldCloseSwitchingSourceUnsafe z} : ℝ) ≤
        (Fintype.card {z : Z // C z} : ℝ) +
          (Fintype.card {z : Z // S z} : ℝ) +
          (Fintype.card {z : Z // P z} : ℝ) := by
    exact_mod_cast hrowsNat
  have hrowSum :
      (Fintype.card {z : Z // C z} : ℝ) +
          (Fintype.card {z : Z // S z} : ℝ) +
          (Fintype.card {z : Z // P z} : ℝ) ≤
        (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
            (c : ℝ) * (ri : ℝ) +
          (((g * rj : ℕ) : ℝ) / (2 * (D : ℝ))) *
            ((l - 2 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) +
          (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
            ((g - 1 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) := by
    exact add_le_add (add_le_add hcell hsupp) hpre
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
  have hdeltaR :
      (mckayWormaldCloseSwitchingDelta L k : ℝ) =
        (((g - 1) + g * (l - 2) + (g - 1) ^ 2 : ℕ) : ℝ) := by
    exact_mod_cast hdelta.symm
  have hboundEq :
      (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
            (c : ℝ) * (ri : ℝ) +
          (((g * rj : ℕ) : ℝ) / (2 * (D : ℝ))) *
            ((l - 2 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) +
          (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
            ((g - 1 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) =
        (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * (D : ℝ)) * (ri : ℝ) * (rj : ℝ) * (c : ℝ) := by
    rw [hdeltaR]
    push_cast
    ring
  calc
    (Fintype.card {z : Z // mckayWormaldCloseSwitchingSourceUnsafe z} : ℝ) ≤
        (Fintype.card {z : Z // C z} : ℝ) +
          (Fintype.card {z : Z // S z} : ℝ) +
          (Fintype.card {z : Z // P z} : ℝ) := hrowsR
    _ ≤
        (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
            (c : ℝ) * (ri : ℝ) +
          (((g * rj : ℕ) : ℝ) / (2 * (D : ℝ))) *
            ((l - 2 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) +
          (((g - 1) * rj : ℕ) : ℝ) / (2 * (D : ℝ)) *
            ((g - 1 : ℕ) : ℝ) * (c : ℝ) * (ri : ℝ) := hrowSum
    _ = (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * (D : ℝ)) * (ri : ℝ) * (rj : ℝ) * (c : ℝ) := hboundEq
    _ = (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
          ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) *
          ((k j - mckayWormaldMultigraphDegree H j : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
      simp [D, ri, rj, c]

/-- McKay (1985) Lemma 3.5, non-loop case:
`(k_i - h_i) (k_j - h_j) (1 - Δ / (2 (M - e(H) - Δ'))) N₁ ≤ |incidences|`, where `2M` is the
number of ports and `N₁ = |𝒞(L, H; k)|`. As in the paper, the estimate is for the total count
over all source pairings, not for each source pairing separately. -/
theorem mckayWormaldCloseSwitchingIncidence_card_ge_lemma35_nonloop {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)} {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hden : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) *
        ((k j - mckayWormaldMultigraphDegree H j : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ)) ≤
      (Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) : ℝ) := by
  let a : ℝ := (k i - mckayWormaldMultigraphDegree H i : ℕ)
  let b : ℝ := (k j - mckayWormaldMultigraphDegree H j : ℕ)
  let correction : ℝ :=
    1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
      (2 * ((M - mckayWormaldMultigraphEdgeCount H -
        mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))
  let c : ℝ := Fintype.card (mckayWormaldGraphClass L H k)
  change a * b * correction * c ≤
    (Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) : ℝ)
  by_cases hcorrection : correction ≤ 0
  · calc
      a * b * correction * c = (a * b * c) * correction := by ring
      _ ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) hcorrection
      _ ≤ (Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) : ℝ) := by
        exact_mod_cast Nat.zero_le (Fintype.card
          (mckayWormaldCloseSwitchingIncidence L H k i j))
  · have hpartition :=
      mckayWormaldCloseSwitchingSourceSafeChoice_card_add_unsafe_card_eq_sourceChoice_card
        (k := k) hij hKsupport
    have hsource := mckayWormaldCloseSwitchingSourceChoice_card L H k i j hHsupport
    have hunsafe := mckayWormaldCloseSwitchingSourceUnsafe_card_le_lemma35_nonloop
      hij hHsupport hKsupport M hport hg hden hcard
    have hsafeNat :
        Fintype.card (mckayWormaldCloseSwitchingSourceSafeChoice
          (L := L) (H := H) (k := k) (i := i) (j := j)) =
          Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) -
            Fintype.card {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
              mckayWormaldCloseSwitchingSourceUnsafe z} := by
      omega
    have hunsafe_le :
        Fintype.card {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
          mckayWormaldCloseSwitchingSourceUnsafe z} ≤
        Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) :=
      Fintype.card_subtype_le _
    have hsafeR :
        (Fintype.card (mckayWormaldCloseSwitchingSourceSafeChoice
          (L := L) (H := H) (k := k) (i := i) (j := j)) : ℝ) ≥
          a * b * correction * c := by
      have hsourceR :
          (Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) : ℝ) =
            a * b * c := by
        rw [hsource]
        dsimp [a, b, c]
        push_cast
        ring
      have hratio :
          1 - correction =
            (mckayWormaldCloseSwitchingDelta L k : ℝ) /
              (2 * ((M - mckayWormaldMultigraphEdgeCount H -
                mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) := by
        dsimp [correction]
        ring
      have hunsafeR :
          (Fintype.card
              {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
                mckayWormaldCloseSwitchingSourceUnsafe z} : ℝ) ≤
            (1 - correction) * (a * b * c) := by
        calc
          (Fintype.card
              {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
                mckayWormaldCloseSwitchingSourceUnsafe z} : ℝ) ≤
              (mckayWormaldCloseSwitchingDelta L k : ℝ) /
                (2 * ((M - mckayWormaldMultigraphEdgeCount H -
                  mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ)) *
                ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) *
                ((k j - mckayWormaldMultigraphDegree H j : ℕ) : ℝ) *
                (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := hunsafe
          _ = (1 - correction) * (a * b * c) := by
            rw [hratio]
            dsimp [a, b, c]
            ring
      have hsafeR' :
          (Fintype.card (mckayWormaldCloseSwitchingSourceSafeChoice
            (L := L) (H := H) (k := k) (i := i) (j := j)) : ℝ) =
            (Fintype.card (mckayWormaldCloseSwitchingSourceChoice L H k i j) : ℝ) -
              (Fintype.card
                {z : mckayWormaldCloseSwitchingSourceChoice L H k i j //
                  mckayWormaldCloseSwitchingSourceUnsafe z} : ℝ) := by
        rw [hsafeNat, Nat.cast_sub hunsafe_le]
      rw [hsafeR', hsourceR]
      linarith
    have hinc := mckayWormaldCloseSwitchingIncidence_card_ge_sourceSafeChoice
      (k := k) hij hKsupport
    have hincR :
        (Fintype.card (mckayWormaldCloseSwitchingSourceSafeChoice
          (L := L) (H := H) (k := k) (i := i) (j := j)) : ℝ) ≤
          (Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) : ℝ) := by
      exact_mod_cast hinc
    exact le_trans hsafeR hincR

set_option maxHeartbeats 1000000 in
/-- Lower ratio bound for adding one non-loop edge `ij`, from McKay (1985) Lemmas 3.4 and 3.5:
`|𝒞(L, H + ij; k)| / |𝒞(L, H; k)|` is at least
`(k_i - h_i) (k_j - h_j) (1 - Δ / (2 (M - e(H) - Δ'))) / (2 (μ_H(ij) + 1) (M - e(H) - 1))`,
where `2M` is the number of ports. -/
theorem mckayWormaldGraphClass_add_singleEdge_normalized_ratio_ge_lemma35
    {n : ℕ}
    {L : MckayWormaldSupportGraph (Fin n)}
    {H : MckayWormaldMultigraph (Fin n)}
    {k : Fin n → ℕ}
    {i j : Fin n} (hij : i < j)
    (hHsupport : mckayWormaldMultigraphSupportedBy H L)
    (hKsupport : mckayWormaldMultigraphSupportedBy
      (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) L)
    (M : ℕ)
    (hport : Fintype.card (mckayWormaldPort k) = 2 * M)
    (hg : 1 ≤ mckayWormaldDegreeMaximum k)
    (hden : mckayWormaldMultigraphEdgeCount H +
      mckayWormaldCloseSwitchingDeltaPrime L k < M)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (((k i - mckayWormaldMultigraphDegree H i) *
        (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) /
      ((2 * (H.multiplicity i j + 1) *
        (M - mckayWormaldMultigraphEdgeCount H - 1) : ℕ) : ℝ) ≤
      (Fintype.card
          (mckayWormaldGraphClass L
            (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) /
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
  have hDeltaPrime : 1 ≤ mckayWormaldCloseSwitchingDeltaPrime L k := by
    unfold mckayWormaldCloseSwitchingDeltaPrime
    omega
  have hremaining : 0 < M - mckayWormaldMultigraphEdgeCount H - 1 := by
    omega
  have hhalf : Fintype.card (mckayWormaldPort k) / 2 = M := by
    rw [hport]
    omega
  have hupper := mckayWormaldCloseSwitchingIncidence_card_le_lemma34
    (k := k) hij hKsupport
  rw [hhalf] at hupper
  have hupperR :
      (Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) : ℝ) ≤
        (2 : ℝ) * ((H.multiplicity i j + 1 : ℕ) : ℝ) *
          ((M - mckayWormaldMultigraphEdgeCount H - 1 : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) := by
    exact_mod_cast hupper
  have hlower := mckayWormaldCloseSwitchingIncidence_card_ge_lemma35_nonloop
    hij hHsupport hKsupport M hport hg hden hcard
  have hsourceR :
      (0 : ℝ) < (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  have hdenNat :
      0 < 2 * (H.multiplicity i j + 1) *
        (M - mckayWormaldMultigraphEdgeCount H - 1) := by
    exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) hremaining
  have hdenR :
      (0 : ℝ) <
        ((2 * (H.multiplicity i j + 1) *
          (M - mckayWormaldMultigraphEdgeCount H - 1) : ℕ) : ℝ) := by
    exact_mod_cast hdenNat
  apply (div_le_div_iff₀ hdenR hsourceR).2
  calc
    (((k i - mckayWormaldMultigraphDegree H i) *
        (k j - mckayWormaldMultigraphDegree H j) : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) =
      ((k i - mckayWormaldMultigraphDegree H i : ℕ) : ℝ) *
        ((k j - mckayWormaldMultigraphDegree H j : ℕ) : ℝ) *
        (1 - (mckayWormaldCloseSwitchingDelta L k : ℝ) /
          (2 * ((M - mckayWormaldMultigraphEdgeCount H -
            mckayWormaldCloseSwitchingDeltaPrime L k : ℕ) : ℝ))) *
        (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
      push_cast
      ring
    _ ≤ (Fintype.card (mckayWormaldCloseSwitchingIncidence L H k i j) : ℝ) := hlower
    _ ≤ (2 : ℝ) * ((H.multiplicity i j + 1 : ℕ) : ℝ) *
          ((M - mckayWormaldMultigraphEdgeCount H - 1 : ℕ) : ℝ) *
          (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) := hupperR
    _ =
        (Fintype.card
            (mckayWormaldGraphClass L
              (mckayWormaldMultigraphAdd H (closeSwitchingSingleEdge i j)) k) : ℝ) *
          ((2 * (H.multiplicity i j + 1) *
            (M - mckayWormaldMultigraphEdgeCount H - 1) : ℕ) : ℝ) := by
      push_cast
      ring

/-- A finite type that carries a fixed-point-free pairing has even cardinality. This gives the
parity of the total port count when a graph class is nonempty. -/
theorem mckayWormald_finitePairingOn_card_even {α : Type*} [Fintype α]
    (p : FinitePairingOn α) : Even (Fintype.card α) := by
  let σ : Equiv.Perm α :=
    Function.Involutive.toPerm p.1 p.property.1
  have hσ : σ ^ 2 = 1 := by
    ext x
    change p.1 (p.1 x) = x
    exact p.property.1 x
  have hsupport : σ.supportFinset = (Finset.univ : Finset α) := by
    apply Finset.eq_univ_of_forall
    intro x
    rw [Equiv.Perm.mem_supportFinset_iff]
    exact p.property.2 x
  rw [even_iff_two_dvd]
  simpa [hsupport] using Equiv.Perm.two_dvd_card_supportFinset hσ

/-- The denominator condition of McKay (1985) Theorem 3.3. Under the little-o hypotheses,
`e(H) + Δ + e(J) < (∑_v k_v) / 2` eventually, where `Δ = k_max (k_max + l_max - 3)`; the
hypothesis `hbranch` asks that `Δ` and `e(J)` be eventually nonzero. -/
theorem mckayWormald_eventually_theorem33_denominator_condition
    {ι : Type*} (l : Filter ι)
    (n : ι → ℕ)
    (k : ∀ i, Fin (n i) → ℕ)
    (L : ∀ i, MckayWormaldSupportGraph (Fin (n i)))
    (H J : ∀ i, MckayWormaldMultigraph (Fin (n i)))
    (hM : Tendsto
      (fun i => ((∑ v : Fin (n i), k i v) : ℝ)) l atTop)
    (hHsmall :
      (fun i => (mckayWormaldMultigraphEdgeCount (H i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hJsmall :
      (fun i =>
        (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ)) =o[l]
        (fun i => ((∑ v : Fin (n i), k i v) : ℝ)))
    (hbranch : ∀ᶠ i in l,
      1 ≤ mckayWormaldDegreeMaximum (k i) *
          (mckayWormaldDegreeMaximum (k i) +
            mckayWormaldSupportDegreeMaximum (L i) - 3) ∧
        1 ≤ mckayWormaldMultigraphEdgeCount (J i))
    (hnonempty : ∀ᶠ i in l,
      0 < Fintype.card (mckayWormaldGraphClass (L i) (H i) (k i))) :
    ∀ᶠ i in l,
      mckayWormaldMultigraphEdgeCount (H i) +
          mckayWormaldDegreeMaximum (k i) *
            (mckayWormaldDegreeMaximum (k i) +
              mckayWormaldSupportDegreeMaximum (L i) - 3) +
          mckayWormaldMultigraphEdgeCount (J i) <
        (∑ v : Fin (n i), k i v) / 2 := by
  have hparity : ∀ᶠ i in l, 2 ∣ ∑ v : Fin (n i), k i v := by
    filter_upwards [hnonempty] with i hi
    obtain ⟨p⟩ := Fintype.card_pos_iff.mp hi
    have hEven : Even (Fintype.card (mckayWormaldPort (k i))) :=
      mckayWormald_finitePairingOn_card_even p.1
    rw [even_iff_two_dvd] at hEven
    simpa [mckayWormaldPort, Fintype.card_sigma] using hEven
  have hHbound : ∀ᶠ i in l,
      ‖(mckayWormaldMultigraphEdgeCount (H i) : ℝ)‖ ≤
        (1 / 8 : ℝ) * ‖((∑ v : Fin (n i), k i v) : ℝ)‖ :=
    hHsmall.bound (by norm_num)
  have hJbound : ∀ᶠ i in l,
      ‖(mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ)‖ ≤
        (1 / 8 : ℝ) * ‖((∑ v : Fin (n i), k i v) : ℝ)‖ :=
    hJsmall.bound (by norm_num)
  have hMpos : ∀ᶠ i in l,
      (0 : ℝ) < ((∑ v : Fin (n i), k i v) : ℝ) :=
    hM.eventually_gt_atTop 0
  filter_upwards [hHbound, hJbound, hMpos, hbranch, hparity] with
    i hH hJ hMi hbi hpari
  have hHnonneg : (0 : ℝ) ≤
      (mckayWormaldMultigraphEdgeCount (H i) : ℝ) := by positivity
  have hMnonneg : (0 : ℝ) ≤
      ((∑ v : Fin (n i), k i v) : ℝ) := by positivity
  have hJnonneg : (0 : ℝ) ≤
      (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ) := by positivity
  have hH' :
      (mckayWormaldMultigraphEdgeCount (H i) : ℝ) ≤
        (1 / 8 : ℝ) * ((∑ v : Fin (n i), k i v) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hHnonneg,
      Real.norm_eq_abs, abs_of_nonneg hMnonneg] at hH
    exact hH
  have hJ' :
      (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ) ≤
        (1 / 8 : ℝ) * ((∑ v : Fin (n i), k i v) : ℝ) := by
    rw [Real.norm_eq_abs, abs_of_nonneg hJnonneg,
      Real.norm_eq_abs, abs_of_nonneg hMnonneg] at hJ
    exact hJ
  let D : ℕ :=
    mckayWormaldDegreeMaximum (k i) *
      (mckayWormaldDegreeMaximum (k i) +
        mckayWormaldSupportDegreeMaximum (L i) - 3)
  let E : ℕ := mckayWormaldMultigraphEdgeCount (J i)
  have hD : 1 ≤ D := by simpa [D] using hbi.1
  have hE : 1 ≤ E := by simpa [E] using hbi.2
  have hDle : D ≤ D * E := by
    calc
      D = D * 1 := by simp
      _ ≤ D * E := Nat.mul_le_mul_left D hE
  have hEle : E ≤ D * E := by
    calc
      E = 1 * E := by simp
      _ ≤ D * E := Nat.mul_le_mul_right E hD
  have hDEle :
      D * E ≤
        mckayWormaldDegreeMaximum (k i) *
          (mckayWormaldDegreeMaximum (k i) +
            mckayWormaldSupportDegreeMaximum (L i)) *
            mckayWormaldMultigraphEdgeCount (J i) := by
    dsimp [D, E]
    gcongr
    omega
  have hDr : (D : ℝ) ≤
      (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ) := by
    exact_mod_cast hDle.trans hDEle
  have hEr : (E : ℝ) ≤
      (mckayWormaldDegreeMaximum (k i) : ℝ) *
          ((mckayWormaldDegreeMaximum (k i) : ℝ) +
            (mckayWormaldSupportDegreeMaximum (L i) : ℝ)) *
            (mckayWormaldMultigraphEdgeCount (J i) : ℝ) := by
    exact_mod_cast hEle.trans hDEle
  have hDr' : (D : ℝ) ≤
      (1 / 8 : ℝ) * ((∑ v : Fin (n i), k i v) : ℝ) := hDr.trans hJ'
  have hEr' : (E : ℝ) ≤
      (1 / 8 : ℝ) * ((∑ v : Fin (n i), k i v) : ℝ) := hEr.trans hJ'
  have hsum : (mckayWormaldMultigraphEdgeCount (H i) : ℝ) +
        (D : ℝ) + (E : ℝ) ≤
      (3 / 8 : ℝ) * ((∑ v : Fin (n i), k i v) : ℝ) := by
    nlinarith [hH', hDr', hEr']
  have hgoal : (mckayWormaldMultigraphEdgeCount (H i) : ℝ) +
      (D : ℝ) + (E : ℝ) <
    ((∑ v : Fin (n i), k i v) : ℝ) / 2 := by
    nlinarith [hsum, hMi]
  have hgoal' : (((mckayWormaldMultigraphEdgeCount (H i) + D + E : ℕ) : ℝ)) <
      ((∑ v : Fin (n i), k i v) : ℝ) / 2 := by
    simpa [Nat.cast_add] using hgoal
  have hgoal'' : (((mckayWormaldMultigraphEdgeCount (H i) + D + E : ℕ) : ℝ)) <
      (((∑ v : Fin (n i), k i v) / 2 : ℕ) : ℝ) := by
    rw [Nat.cast_div hpari (by norm_num)]
    simpa using hgoal'
  exact_mod_cast hgoal''

/-- If `e(J) = 0`, the ratio `|𝒞(L, H + J; k)| / |𝒞(L, H; k)|` equals the main term exactly
(both sides equal `1`). -/
theorem mckayWormaldGraphClass_ratio_eq_mainTerm_of_edgeCount_J_zero
    {n : ℕ}
    (L : MckayWormaldSupportGraph (Fin n))
    (H J : MckayWormaldMultigraph (Fin n))
    (k : Fin n → ℕ)
    (hJ : mckayWormaldMultigraphEdgeCount J = 0)
    (hcard : 0 < Fintype.card (mckayWormaldGraphClass L H k)) :
    (Fintype.card
        (mckayWormaldGraphClass L
          (mckayWormaldMultigraphAdd H J) k) : ℝ) /
      (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) =
      mckayWormaldGraphClassRatioMainTerm H J k := by
  have hdiagSum :
      (∑ v : Fin n, J.multiplicity v v) = 0 := by
    unfold mckayWormaldMultigraphEdgeCount at hJ
    omega
  have hupperSum :
      (∑ u : Fin n, ∑ v ∈ Finset.Ioi u, J.multiplicity u v) = 0 := by
    unfold mckayWormaldMultigraphEdgeCount at hJ
    omega
  have hdiag : ∀ v : Fin n, J.multiplicity v v = 0 := by
    intro v
    rw [Finset.sum_eq_zero_iff] at hdiagSum
    exact hdiagSum v (by simp)
  have hupper : ∀ (u v : Fin n), u < v → J.multiplicity u v = 0 := by
    intro u v huv
    rw [Finset.sum_eq_zero_iff] at hupperSum
    have hrow := hupperSum u (by simp)
    rw [Finset.sum_eq_zero_iff] at hrow
    exact hrow v (by simp [huv])
  have hzero : J = mckayWormaldZeroMultigraph (Fin n) := by
    cases J with
    | mk mult hcomm =>
      simp only [mckayWormaldZeroMultigraph]
      congr
      funext u v
      by_cases huv : u = v
      · subst v
        exact hdiag u
      · by_cases huv' : u < v
        · exact hupper u v huv'
        · have hvu : v < u :=
            lt_of_le_of_ne (le_of_not_gt huv') (Ne.symm huv)
          rw [hcomm]
          exact hupper v u hvu
  have hadd : mckayWormaldMultigraphAdd H J = H := by
    rw [hzero]
    cases H with
    | mk mult hcomm =>
      simp [mckayWormaldMultigraphAdd, mckayWormaldZeroMultigraph]
  have hmain :
      mckayWormaldGraphClassRatioMainTerm H J k = 1 := by
    rw [hzero]
    simp [mckayWormaldGraphClassRatioMainTerm, mckayWormaldAddedMultiplicityFactor,
      mckayWormaldMultigraphDegree, mckayWormaldMultigraphLoopCount,
      mckayWormaldMultigraphEdgeCount, mckayWormaldZeroMultigraph]
  rw [hadd, hmain]
  have hcardR : (0 : ℝ) <
      (Fintype.card (mckayWormaldGraphClass L H k) : ℝ) := by
    exact_mod_cast hcard
  exact (div_self (ne_of_gt hcardR)).trans (by norm_num)

end
end
end Games.FeigeKilian
