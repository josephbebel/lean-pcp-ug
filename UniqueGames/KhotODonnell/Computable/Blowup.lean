import UniqueGames.KhotODonnell.Construction.Blowup

/-!
# Explicit pattern sets and vertex indexing for the blow-up

The quasirandom blow-up `UniqueGames.KhotODonnell.Blowup.blowupGraph` (which turns a weighted
Max-Cut-Gain instance with zero diagonal into an unweighted graph) is a `def`, but three of its
ingredients are obtained by `Exists.choose`:

* `koPatterns` — from `QuasirandomField.exists_card_eq`, a set of bit patterns of prescribed
  cardinality;
* `Fintype.equivFin` inside `Blowup.transportGraph`, indexing the vertex type by `Fin _`;
* `koField` — the finite field itself, the hardest of the three.

This file replaces the first two by explicit constructions.  The third is constructed
explicitly by `koFieldKernel` in `UniqueGames.KhotODonnell.Computable.Field`.

## Part A — computable pattern sets

`patternsOfCard L m` is the set of the `L`-bit binary expansions of `0, …, m - 1`, and
`card_patternsOfCard` says it has cardinality exactly `m` whenever `m ≤ 2 ^ L`, the same
statement as `QuasirandomField.exists_card_eq`.  It is a plain `def` (no `noncomputable`), built
from `Nat.testBit`, and it evaluates: see the `#guard`s below.

`bitsEquivFin L : (Fin L → Bool) ≃ Fin (2 ^ L)` is the corresponding computable enumeration,
assembled from mathlib's `finFunctionFinEquiv` and `finTwoEquiv`; it is not needed for
`patternsOfCard` but records that no choice is required to index the pattern space.

## Part B — explicit vertex transport

`transportGraphOfEquiv e E hE` is `Blowup.transportGraph` with the indexing equivalence `e` taken
as a parameter instead of being `Fintype.equivFin`.  For the blow-up's vertex type `Fin n × C` the
equivalence is assembled by `vtxEquivFin` from mathlib's computable `finProdFinEquiv` together with
an indexing `eC` of the carrier `C`; `transportGraphOf eC` is the resulting graph.  So the only
choice left in the transport is the indexing of the field's carrier, which comes with `koField`.

## Part C — the blow-up with both inputs as parameters

`Blowup.blowupGraphOfE hdiag heta D hD e` is `Blowup.blowupGraph P eta hdiag heta` with the
pattern family `D` and the vertex indexing `e` supplied by the caller, and `blowupGraphOfE_size`,
`blowupGraphOfE_yes`, `blowupGraphOfE_no` are its size bound and two cut-value bounds.
`Blowup.blowupGraph` is the special case at the two `Exists.choose` inputs
(`blowupGraph_eq_blowupGraphOfE`, which holds by `rfl`).

`Blowup.blowupGraphOf hdiag heta D hD eC` is the same graph with the vertex indexing assembled by
`vtxEquivFin` from an indexing `eC` of the carrier.  Instantiating
`D := fun p => patternsOfCard (koL P eta) (koMult P eta p)` (whose cardinality hypothesis is
`card_patternsOfCard` via `koMult_le_pow`) removes the pattern choice: in
`blowupGraphExplicit` the only remaining choice-dependent input is `eC`, the indexing of the
carrier of `koField`.
-/

namespace UniqueGames.KhotODonnell.ComputableBlowup

open scoped BigOperators

/-! ## Part A — pattern sets of prescribed cardinality, computably

`Fin L → Bool` is enumerated by the `L` low bits of a natural number.  We never need the inverse
map, so we work with `Nat.testBit` directly rather than through an `Equiv`. -/

/-- The `L` low bits of `i`, as a bit pattern. -/
def natToBits (L i : ℕ) : Fin L → Bool := fun j => i.testBit (j : ℕ)

/-- Numbers below `2 ^ L` are determined by their `L` low bits. -/
lemma natToBits_injOn (L : ℕ) :
    Set.InjOn (natToBits L) ↑(Finset.range (2 ^ L)) := by
  intro i hi i' hi' h
  simp only [Finset.coe_range, Set.mem_Iio] at hi hi'
  refine Nat.eq_of_testBit_eq fun j => ?_
  by_cases hj : j < L
  · exact congrFun h ⟨j, hj⟩
  · have hLj : (2 : ℕ) ^ L ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) (by omega)
    rw [Nat.testBit_lt_two_pow (lt_of_lt_of_le hi hLj),
      Nat.testBit_lt_two_pow (lt_of_lt_of_le hi' hLj)]

/-- A set of bit patterns of prescribed cardinality, computably: the `L`-bit expansions of
`0, …, m - 1`.  This is an explicit witness for `QuasirandomField.exists_card_eq`. -/
def patternsOfCard (L m : ℕ) : Finset (Fin L → Bool) :=
  (Finset.range m).image (natToBits L)

/-- `patternsOfCard L m` has exactly `m` elements when `m ≤ 2 ^ L`, the same statement as
`QuasirandomField.exists_card_eq`. -/
theorem card_patternsOfCard (L m : ℕ) (hm : m ≤ 2 ^ L) : (patternsOfCard L m).card = m := by
  have hsub0 : Finset.range m ⊆ Finset.range (2 ^ L) := Finset.range_subset_range.mpr hm
  have hsub : (↑(Finset.range m) : Set ℕ) ⊆ ↑(Finset.range (2 ^ L)) :=
    Finset.coe_subset.mpr hsub0
  rw [patternsOfCard, Finset.card_image_of_injOn ((natToBits_injOn L).mono hsub),
    Finset.card_range]

/-- `patternsOfCard` is a witness for `exists_card_eq`. -/
theorem exists_card_eq_explicit (L : ℕ) {m : ℕ} (hm : m ≤ 2 ^ L) :
    ∃ D : Finset (Fin L → Bool), D.card = m :=
  ⟨patternsOfCard L m, card_patternsOfCard L m hm⟩

-- `patternsOfCard` evaluates: it is a computable `def`, not a `Classical.choice` term.
#guard (patternsOfCard 3 5).card = 5
#guard (patternsOfCard 4 16).card = 16
#guard (patternsOfCard 0 1).card = 1

/-- The computable enumeration of the pattern space, from mathlib's `finFunctionFinEquiv`.
Not used below; it shows that `Fintype.equivFin` is unnecessary for indexing patterns. -/
def bitsEquivFin (L : ℕ) : (Fin L → Bool) ≃ Fin (2 ^ L) :=
  (Equiv.arrowCongr (Equiv.refl (Fin L)) finTwoEquiv.symm).trans finFunctionFinEquiv

#guard ((bitsEquivFin 3) (fun j => decide (j = 0))).val = 1

end UniqueGames.KhotODonnell.ComputableBlowup

namespace UniqueGames.KhotODonnell.ComputableBlowup

/-! ## Part B — the vertex transport with an explicit indexing -/

open KhotODonnell.Blowup

/-- The transport map on pairs, along a *given* indexing `e`. -/
def transportEmbedOf {α : Type*} [Fintype α] (e : α ≃ Fin (Fintype.card α)) (q : α × α) :
    Fin (Fintype.card α) × Fin (Fintype.card α) :=
  (e q.1, e q.2)

lemma transportEmbedOf_injective {α : Type*} [Fintype α] (e : α ≃ Fin (Fintype.card α)) :
    Function.Injective (transportEmbedOf e) := by
  intro q q' h
  exact Prod.ext (e.injective (congrArg Prod.fst h)) (e.injective (congrArg Prod.snd h))

/-- `Blowup.transportGraph` with the indexing as a parameter. -/
def transportGraphOfEquiv {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (E : Finset (α × α)) (hE : E.Nonempty) : DKKMS.BundledGraph :=
  ⟨Fintype.card α, E.image (transportEmbedOf e), hE.image _⟩

@[simp] lemma transportGraphOfEquiv_n {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (E : Finset (α × α)) (hE : E.Nonempty) :
    (transportGraphOfEquiv e E hE).n = Fintype.card α := rfl

lemma transportGraphOfEquiv_cutFraction {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (E : Finset (α × α)) (hE : E.Nonempty)
    (t : Fin (transportGraphOfEquiv e E hE).n → Bool) :
    (transportGraphOfEquiv e E hE).cutFraction t = cutRatio E (fun a => t (e a)) := by
  classical
  show ((((E.image (transportEmbedOf e)).filter fun q => t q.1 ≠ t q.2).card : ℝ)
      / ((E.image (transportEmbedOf e)).card : ℝ)) = _
  rw [cutRatio, Finset.card_image_of_injective _ (transportEmbedOf_injective e)]
  congr 2
  rw [Finset.filter_image, Finset.card_image_of_injective _ (transportEmbedOf_injective e)]
  rfl

lemma transportGraphOfEquiv_surjective {α : Type*} [Fintype α] [DecidableEq α]
    (e : α ≃ Fin (Fintype.card α)) (E : Finset (α × α)) (hE : E.Nonempty) (t' : α → Bool) :
    ∃ t : Fin (transportGraphOfEquiv e E hE).n → Bool, (fun a => t (e a)) = t' :=
  ⟨fun i => t' (e.symm i), by funext a; simp⟩

/-- The blow-up's vertex indexing, explicitly, from an indexing `eC` of the blob carrier.
Computable whenever `eC` is: `finProdFinEquiv` and `finCongr` are both computable. -/
def vtxEquivFin {n : ℕ} {C : Type*} [Fintype C] (eC : C ≃ Fin (Fintype.card C)) :
    Fin n × C ≃ Fin (Fintype.card (Fin n × C)) :=
  ((Equiv.refl (Fin n)).prodCongr eC).trans
    (finProdFinEquiv.trans (finCongr (by rw [Fintype.card_prod, Fintype.card_fin])))

/-- `Blowup.exists_bundledGraph_transport` as a `def`, with no choice beyond `eC`. -/
def transportGraphOf {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (eC : C ≃ Fin (Fintype.card C)) (E : Finset ((Fin n × C) × (Fin n × C)))
    (hE : E.Nonempty) : DKKMS.BundledGraph :=
  transportGraphOfEquiv (vtxEquivFin eC) E hE

@[simp] lemma transportGraphOf_n {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (eC : C ≃ Fin (Fintype.card C)) (E : Finset ((Fin n × C) × (Fin n × C))) (hE : E.Nonempty) :
    (transportGraphOf eC E hE).n = Fintype.card (Fin n × C) := rfl

lemma transportGraphOf_cutFraction {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (eC : C ≃ Fin (Fintype.card C)) (E : Finset ((Fin n × C) × (Fin n × C))) (hE : E.Nonempty)
    (t : Fin (transportGraphOf eC E hE).n → Bool) :
    (transportGraphOf eC E hE).cutFraction t = cutRatio E (fun a => t (vtxEquivFin eC a)) :=
  transportGraphOfEquiv_cutFraction _ E hE t

lemma transportGraphOf_surjective {n : ℕ} {C : Type*} [Fintype C] [DecidableEq C]
    (eC : C ≃ Fin (Fintype.card C)) (E : Finset ((Fin n × C) × (Fin n × C))) (hE : E.Nonempty)
    (t' : (Fin n × C) → Bool) :
    ∃ t : Fin (transportGraphOf eC E hE).n → Bool, (fun a => t (vtxEquivFin eC a)) = t' :=
  transportGraphOfEquiv_surjective _ E hE t'

end UniqueGames.KhotODonnell.ComputableBlowup

/-! ## Part C — the blow-up with both inputs as parameters -/

namespace UniqueGames.KhotODonnell.Blowup

open scoped BigOperators
open KhotODonnell Boolean.QuasirandomField KhotODonnell.ComputableBlowup

noncomputable section

variable (P : BundledNegProbOp) (eta : ℝ)

/-- The blow-up's edge set `edgeSet (koField P eta) D` at an arbitrary pattern family `D`. -/
def koEdgesOf (D : Fin P.n × Fin P.n → Finset (Fin (koL P eta) → Bool)) :
    Finset (Vtx P.n (koField P eta) × Vtx P.n (koField P eta)) :=
  edgeSet (koField P eta) D

variable {P eta}

lemma koEdgesOf_nonempty (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    {D : Fin P.n × Fin P.n → Finset (Fin (koL P eta) → Bool)}
    (hD : ∀ p ∈ Pairs P.n, (D p).card = koMult P eta p) :
    (koEdgesOf P eta D).Nonempty :=
  edgeSet_nonempty (koM_pos P eta hdiag heta) rfl hD (koTheta_le_half_koS P eta hdiag heta)

/-- The main estimate at an arbitrary pattern family `D` with the prescribed cardinalities: the
cut ratio of every cut `t'` of the blow-up is within `η/4` of the relaxed cut value of the
projected cut `blowX t'`.  This is `blowupGraph_main` with `koPatterns_card_eq` replaced by the
hypothesis `hD`. -/
lemma koEdgesOf_main (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    {D : Fin P.n × Fin P.n → Finset (Fin (koL P eta) → Bool)}
    (hD : ∀ p ∈ Pairs P.n, (D p).card = koMult P eta p)
    (t' : Vtx P.n (koField P eta) → Bool) :
    |cutRatio (koEdgesOf P eta D) t' - P.op.relaxedCut (blowX t')| ≤ eta / 4 := by
  have h1 := abs_cutRatio_sub_relApprox (κ := koField P eta) (koM_pos P eta hdiag heta) rfl
    hD t' (koTheta_le_half_koS P eta hdiag heta)
  have h2 := abs_relApprox_sub_relaxedCut P.op hdiag (koMult P eta) (koM P eta) t'
    (koErr_le P eta hdiag heta)
  have h1' := abs_le.mp (le_trans h1 (koQuot_le P eta hdiag heta))
  have h2' := abs_le.mp h2
  show |cutRatio (edgeSet (koField P eta) D) t' - P.op.relaxedCut (blowX t')| ≤ eta / 4
  rw [abs_le]
  constructor <;> linarith [h1'.1, h1'.2, h2'.1, h2'.2]

/-- The quasirandom blow-up with the pattern family `D` and the vertex indexing `e` as
parameters.  `Blowup.blowupGraph` is exactly this at `D := koPatterns P eta` and
`e := Fintype.equivFin _` (`blowupGraph_eq_blowupGraphOfE`). -/
def blowupGraphOfE (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (D : Fin P.n × Fin P.n → Finset (Fin (koL P eta) → Bool))
    (hD : ∀ p ∈ Pairs P.n, (D p).card = koMult P eta p)
    (e : Vtx P.n (koField P eta) ≃ Fin (Fintype.card (Vtx P.n (koField P eta)))) :
    DKKMS.BundledGraph :=
  transportGraphOfEquiv e (koEdgesOf P eta D) (koEdgesOf_nonempty hdiag heta hD)

variable (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
  (D : Fin P.n × Fin P.n → Finset (Fin (koL P eta) → Bool))
  (hD : ∀ p ∈ Pairs P.n, (D p).card = koMult P eta p)
  (e : Vtx P.n (koField P eta) ≃ Fin (Fintype.card (Vtx P.n (koField P eta))))

lemma blowupGraphOfE_n :
    (blowupGraphOfE hdiag heta D hD e).n = Fintype.card (Vtx P.n (koField P eta)) := rfl

/-- The size bound for `blowupGraphOfE`: at most `((n + 1)(scaleC η + 1))⁶⁴` vertices. -/
lemma blowupGraphOfE_size :
    (blowupGraphOfE hdiag heta D hD e).n ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 := by
  have hbound : P.n * 2 ^ koK P eta ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 48 :=
    card_bound_aux (two_le_scaled P eta heta) (le_scaled_left P eta) (le_scaled_right P eta)
      (pow_logScale_le P.n (scaleC eta)) (pow_fieldExp_le P.n (scaleC eta))
  calc (blowupGraphOfE hdiag heta D hD e).n = Fintype.card (Vtx P.n (koField P eta)) := rfl
    _ = P.n * 2 ^ koK P eta := card_Vtx_koField P eta
    _ ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 48 := hbound
    _ ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 :=
        Nat.pow_le_pow_right (by have := two_le_scaled P eta heta; omega) (by norm_num)

/-- Completeness for `blowupGraphOfE`: every cut `s` of `P` lifts to a cut of the blow-up losing
at most `η`. -/
lemma blowupGraphOfE_yes (s : Fin P.n → Bool) :
    ∃ t : Fin (blowupGraphOfE hdiag heta D hD e).n → Bool,
      P.op.cutFraction s - eta ≤ (blowupGraphOfE hdiag heta D hD e).cutFraction t := by
  obtain ⟨t, ht⟩ := transportGraphOfEquiv_surjective e (koEdgesOf P eta D)
    (koEdgesOf_nonempty hdiag heta hD) (fun q : Vtx P.n (koField P eta) => s q.1)
  refine ⟨t, ?_⟩
  have h := abs_le.mp (koEdgesOf_main hdiag heta hD (fun q : Vtx P.n (koField P eta) => s q.1))
  rw [blowX_const, NegProbOp.relaxedCut_signVec] at h
  rw [show (blowupGraphOfE hdiag heta D hD e).cutFraction t
      = cutRatio (koEdgesOf P eta D) (fun a => t (e a)) from
        transportGraphOfEquiv_cutFraction _ _ _ t, ht]
  linarith [h.1]

/-- Soundness for `blowupGraphOfE`: every cut `t` of the blow-up is matched by a cut of `P` up to
`η`. -/
lemma blowupGraphOfE_no (t : Fin (blowupGraphOfE hdiag heta D hD e).n → Bool) :
    ∃ s : Fin P.n → Bool,
      (blowupGraphOfE hdiag heta D hD e).cutFraction t ≤ P.op.cutFraction s + eta := by
  obtain ⟨s, hs⟩ := P.op.exists_cutFraction_ge_relaxedCut hdiag
    (x := blowX (fun a : Vtx P.n (koField P eta) => t (e a)))
    (fun v => abs_blowX_le_one _ v)
  refine ⟨s, ?_⟩
  have h := abs_le.mp
    (koEdgesOf_main hdiag heta hD (fun a : Vtx P.n (koField P eta) => t (e a)))
  rw [show (blowupGraphOfE hdiag heta D hD e).cutFraction t
      = cutRatio (koEdgesOf P eta D) (fun a => t (e a)) from
        transportGraphOfEquiv_cutFraction _ _ _ t]
  linarith [h.2]

/-! ### `blowupGraph` is the special case at the two `Exists.choose` inputs -/

/-- `Blowup.blowupGraph` is `blowupGraphOfE` at `koPatterns` and `Fintype.equivFin`,
definitionally. -/
theorem blowupGraph_eq_blowupGraphOfE (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta) :
    blowupGraph P eta hdiag heta
      = blowupGraphOfE hdiag heta (koPatterns P eta) (koPatterns_card_eq P eta hdiag)
          (Fintype.equivFin _) := rfl

/-! ### The vertex indexing, built from an indexing of the carrier

`vtxEquivFin` turns an indexing of the blob carrier into one of the vertex type without any further
choice, so in `blowupGraphOf` the remaining choice is `eC` alone. -/

/-- The blow-up whose vertex indexing is assembled from a carrier indexing `eC`. -/
def blowupGraphOf (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (D : Fin P.n × Fin P.n → Finset (Fin (koL P eta) → Bool))
    (hD : ∀ p ∈ Pairs P.n, (D p).card = koMult P eta p)
    (eC : (koField P eta).Carrier ≃ Fin (Fintype.card (koField P eta).Carrier)) :
    DKKMS.BundledGraph :=
  blowupGraphOfE hdiag heta D hD (vtxEquivFin eC)

variable (eC : (koField P eta).Carrier ≃ Fin (Fintype.card (koField P eta).Carrier))

lemma blowupGraphOf_n :
    (blowupGraphOf hdiag heta D hD eC).n = Fintype.card (Vtx P.n (koField P eta)) := rfl

/-- The size bound for `blowupGraphOf`. -/
lemma blowupGraphOf_size :
    (blowupGraphOf hdiag heta D hD eC).n ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 :=
  blowupGraphOfE_size hdiag heta D hD _

/-- Completeness for `blowupGraphOf`. -/
lemma blowupGraphOf_yes (s : Fin P.n → Bool) :
    ∃ t : Fin (blowupGraphOf hdiag heta D hD eC).n → Bool,
      P.op.cutFraction s - eta ≤ (blowupGraphOf hdiag heta D hD eC).cutFraction t :=
  blowupGraphOfE_yes hdiag heta D hD _ s

/-- Soundness for `blowupGraphOf`. -/
lemma blowupGraphOf_no (t : Fin (blowupGraphOf hdiag heta D hD eC).n → Bool) :
    ∃ s : Fin P.n → Bool,
      (blowupGraphOf hdiag heta D hD eC).cutFraction t ≤ P.op.cutFraction s + eta :=
  blowupGraphOfE_no hdiag heta D hD _ t

/-! ### Removing the pattern choice

`patternsOfCard` satisfies the cardinality hypothesis, so the pattern family needs no
`Exists.choose`; only the carrier indexing `eC` of `koField` is left. -/

lemma card_koPatternsOf (hdiag : ∀ a, P.op.A a a = 0) :
    ∀ p ∈ Pairs P.n, (patternsOfCard (koL P eta) (koMult P eta p)).card = koMult P eta p :=
  fun p hp => card_patternsOfCard _ _ (koMult_le_pow P eta hdiag p hp)

/-- The blow-up with the explicit pattern sets `patternsOfCard`: the only remaining
choice-dependent input is the carrier indexing `eC`. -/
def blowupGraphExplicit (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (eC : (koField P eta).Carrier ≃ Fin (Fintype.card (koField P eta).Carrier)) :
    DKKMS.BundledGraph :=
  blowupGraphOf hdiag heta (fun p => patternsOfCard (koL P eta) (koMult P eta p))
    (card_koPatternsOf hdiag) eC

lemma blowupGraphExplicit_size
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (eC : (koField P eta).Carrier ≃ Fin (Fintype.card (koField P eta).Carrier)) :
    (blowupGraphExplicit hdiag heta eC).n ≤ ((P.n + 1) * (scaleC eta + 1)) ^ 64 :=
  blowupGraphOf_size hdiag heta _ _ eC

lemma blowupGraphExplicit_yes
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (eC : (koField P eta).Carrier ≃ Fin (Fintype.card (koField P eta).Carrier))
    (s : Fin P.n → Bool) :
    ∃ t : Fin (blowupGraphExplicit hdiag heta eC).n → Bool,
      P.op.cutFraction s - eta ≤ (blowupGraphExplicit hdiag heta eC).cutFraction t :=
  blowupGraphOf_yes hdiag heta _ _ eC s

lemma blowupGraphExplicit_no
    (hdiag : ∀ a, P.op.A a a = 0) (heta : 0 < eta)
    (eC : (koField P eta).Carrier ≃ Fin (Fintype.card (koField P eta).Carrier))
    (t : Fin (blowupGraphExplicit hdiag heta eC).n → Bool) :
    ∃ s : Fin P.n → Bool,
      (blowupGraphExplicit hdiag heta eC).cutFraction t ≤ P.op.cutFraction s + eta :=
  blowupGraphOf_no hdiag heta _ _ eC t

end

end UniqueGames.KhotODonnell.Blowup
