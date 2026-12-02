import ForMathlib.LinearAlgebra.LinearFiber
import Grassmann.Graph.PseudorandomSet

/-!
# Lemma 2.8 of Khot–Minzer–Safra: pseudorandomness transfers from `Gr` to `H`

Khot, Minzer and Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), Lemma 2.8: if `S` is `(r,ε)`-pseudorandom in the Grassmann graph, then the set
`S*` of ordered bases of members of `S` is pseudorandom in the tuple graph `H_{k,ℓ}`.

A Definition 2.5 restriction of `H_{k,ℓ}` fixes a prefix `Q = (x₁,…,x_q)` and samples
the remaining `n = ℓ - q` coordinates from a subspace `W` (`restrictionTuple`).  A sampled tuple
lies in `S*` exactly when it is linearly independent and its span belongs to `S`; and such a
span always lies in the Grassmann slice `Gr[Span Q, Q ⊕ W]` (`restrictionSlice`).  Conditioned
on independence, the span is uniform on that slice (`card_restrictionFiber_const`).

The paper's proof conditions on the event that the sampled tuple is independent,
bounds the conditional density by the Grassmann local density, and bounds the
complementary event crudely by `1`, arriving at `ε + 2^{ℓ+r-k}`.  That last step is
slack: on the complementary event the tuple is dependent, so it is not in `S*` and
contributes `0`, not `1`.  We therefore prove the sharper statement without the
additive error (`GrPseudorandom.hPseudorandom_grStar`), and record the paper's form as a
corollary (`GrPseudorandom.hPseudorandom_grStar_paper`).
-/

noncomputable section

namespace Grassmann

export ForMathlib (linearFiberEquivKer card_tupleFiber card_spanPreimage)

open Boolean

universe u u'

variable {V : Type u} [AddCommGroup V] [Module F2 V] {ell q n : ℕ}

section Restriction

/-- The `H`-vertex sampled by a Definition 2.5 restriction: the fixed prefix followed
by `n` vectors drawn from `W`. -/
def restrictionTuple {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) : HVertex (Fin ell) V :=
  hVertexCast hsplit (appendSubmoduleTail pref tail)

theorem restrictionTuple_apply {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) (i : Fin ell) :
    restrictionTuple hsplit pref tail i =
      Fin.append pref (fun j => (tail j : V)) (Fin.cast hsplit.symm i) :=
  rfl

/-- The prefix occurs among the coordinates of the sampled tuple. -/
theorem restrictionTuple_castAdd {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) (i : Fin q) :
    restrictionTuple hsplit pref tail (Fin.cast hsplit (Fin.castAdd n i)) = pref i := by
  rw [restrictionTuple_apply]
  simp [Fin.append_left]

/-- The tail occurs among the coordinates of the sampled tuple. -/
theorem restrictionTuple_natAdd {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) (j : Fin n) :
    restrictionTuple hsplit pref tail (Fin.cast hsplit (Fin.natAdd q j)) = (tail j : V) := by
  rw [restrictionTuple_apply]
  simp [Fin.append_right]

/-- Every coordinate of a sampled tuple lies in `Span Q ⊔ W`. -/
theorem restrictionTuple_mem_sup {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) (i : Fin ell) :
    restrictionTuple hsplit pref tail i ∈ spanTuple pref ⊔ W := by
  rw [restrictionTuple_apply]
  refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast hsplit.symm i)
  · rw [Fin.append_left]
    exact Submodule.mem_sup_left (mem_spanTuple pref j)
  · rw [Fin.append_right]
    exact Submodule.mem_sup_right (tail j).2

/-- The span of a sampled tuple always lies between `Span Q` and `Span Q ⊔ W`. -/
theorem spanTuple_restrictionTuple_le {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) :
    spanTuple (restrictionTuple hsplit pref tail) ≤ spanTuple pref ⊔ W := by
  rw [spanTuple, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  exact restrictionTuple_mem_sup hsplit pref tail i

theorem le_spanTuple_restrictionTuple {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) :
    spanTuple pref ≤ spanTuple (restrictionTuple hsplit pref tail) := by
  rw [spanTuple, Submodule.span_le]
  rintro _ ⟨i, rfl⟩
  rw [← restrictionTuple_castAdd hsplit pref tail i]
  exact mem_spanTuple _ _

/-- The span of a sampled tuple splits as the prefix span joined with the tail span. -/
theorem spanTuple_restrictionTuple {W : Submodule F2 V} (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (tail : HVertex (Fin n) W) :
    spanTuple (restrictionTuple hsplit pref tail) =
      spanTuple pref ⊔ Submodule.span F2 (Set.range fun j => (tail j : V)) := by
  apply le_antisymm
  · rw [spanTuple, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rw [restrictionTuple_apply]
    refine Fin.addCases (fun j => ?_) (fun j => ?_) (Fin.cast hsplit.symm i)
    · rw [Fin.append_left]
      exact Submodule.mem_sup_left (mem_spanTuple pref j)
    · rw [Fin.append_right]
      exact Submodule.mem_sup_right (Submodule.subset_span ⟨j, rfl⟩)
  · refine sup_le ?_ ?_
    · rw [spanTuple, Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      rw [← restrictionTuple_castAdd hsplit pref tail i]
      exact mem_spanTuple _ _
    · rw [Submodule.span_le]
      rintro _ ⟨j, rfl⟩
      show (tail j : V) ∈ (spanTuple (restrictionTuple hsplit pref tail) : Set V)
      rw [← restrictionTuple_natAdd hsplit pref tail j]
      exact mem_spanTuple _ _

/-- The prefix of an independent tuple is independent. -/
theorem indepTuple_prefix {W : Submodule F2 V} (hsplit : q + n = ell)
    {pref : HVertex (Fin q) V} {tail : HVertex (Fin n) W}
    (h : IndepTuple (restrictionTuple hsplit pref tail)) : IndepTuple pref := by
  have hcomp : pref = restrictionTuple hsplit pref tail ∘
      (fun i : Fin q => Fin.cast hsplit (Fin.castAdd n i)) := by
    funext i
    rw [Function.comp_apply, restrictionTuple_castAdd]
  rw [IndepTuple, hcomp]
  refine h.comp _ ?_
  intro i j hij
  simpa [Fin.ext_iff] using hij

open Boolean
open Classical in
/-- The tails whose sampled tuple is an ordered basis of `L`. -/
def restrictionFiber (hsplit : q + n = ell) (pref : HVertex (Fin q) V)
    (W : Submodule F2 V) [Fintype W] (L : GrVertex ell V) :
    Finset (HVertex (Fin n) W) :=
  Finset.univ.filter fun tail =>
    IndepTuple (restrictionTuple hsplit pref tail) ∧
      spanTuple (restrictionTuple hsplit pref tail) = (L : Submodule F2 V)

open Boolean
open Classical in
theorem mem_restrictionFiber {hsplit : q + n = ell} {pref : HVertex (Fin q) V}
    {W : Submodule F2 V} [Fintype W] {L : GrVertex ell V} {tail : HVertex (Fin n) W} :
    tail ∈ restrictionFiber hsplit pref W L ↔
      IndepTuple (restrictionTuple hsplit pref tail) ∧
        spanTuple (restrictionTuple hsplit pref tail) = (L : Submodule F2 V) := by
  rw [restrictionFiber, Finset.mem_filter]
  exact ⟨fun h => h.2, fun h => ⟨Finset.mem_univ _, h⟩⟩

/-- The prefix must be independent for any fiber to be nonempty. -/
theorem indepTuple_of_mem_restrictionFiber {hsplit : q + n = ell}
    {pref : HVertex (Fin q) V} {W : Submodule F2 V} [Fintype W] {L : GrVertex ell V}
    {tail : HVertex (Fin n) W} (h : tail ∈ restrictionFiber hsplit pref W L) :
    IndepTuple pref :=
  indepTuple_prefix hsplit ((mem_restrictionFiber).1 h).1

/-- Distinct Grassmann vertices have disjoint fibers. -/
theorem restrictionFiber_disjoint (hsplit : q + n = ell) (pref : HVertex (Fin q) V)
    (W : Submodule F2 V) [Fintype W] {L L' : GrVertex ell V} (h : L ≠ L') :
    Disjoint (restrictionFiber hsplit pref W L) (restrictionFiber hsplit pref W L') := by
  classical
  rw [Finset.disjoint_left]
  intro tail hL hL'
  exact h (Subtype.ext (((mem_restrictionFiber).1 hL).2.symm.trans
    ((mem_restrictionFiber).1 hL').2))

/-- Every fiber is empty when the prefix is dependent. -/
theorem restrictionFiber_eq_empty_of_not_indep (hsplit : q + n = ell)
    {pref : HVertex (Fin q) V} (W : Submodule F2 V) [Fintype W] (L : GrVertex ell V)
    (hpref : ¬ IndepTuple pref) : restrictionFiber hsplit pref W L = ∅ := by
  classical
  rw [Finset.eq_empty_iff_forall_notMem]
  exact fun tail htail => hpref (indepTuple_of_mem_restrictionFiber htail)

variable [Finite V]

/-- The Grassmann slice that a Definition 2.5 restriction samples from. -/
def restrictionSlice (ell : ℕ) (pref : HVertex (Fin q) V) (W : Submodule F2 V) :
    Finset (GrVertex ell V) :=
  grSlice ell (spanTuple pref) (spanTuple pref ⊔ W)

/-- A nonempty fiber forces its Grassmann vertex into the slice. -/
theorem mem_restrictionSlice_of_mem_restrictionFiber {hsplit : q + n = ell}
    {pref : HVertex (Fin q) V} {W : Submodule F2 V} [Fintype W] {L : GrVertex ell V}
    {tail : HVertex (Fin n) W} (h : tail ∈ restrictionFiber hsplit pref W L) :
    L ∈ restrictionSlice ell pref W := by
  rw [mem_restrictionFiber] at h
  rw [restrictionSlice, mem_grSlice]
  constructor
  · rw [← h.2]
    exact le_spanTuple_restrictionTuple hsplit pref tail
  · rw [← h.2]
    exact spanTuple_restrictionTuple_le hsplit pref tail

omit [Finite V] in
/-- A tuple of the right length spanning a space of matching dimension is independent. -/
theorem indepTuple_of_finrank_spanTuple {m : ℕ} {x : HVertex (Fin m) V}
    (h : Module.finrank F2 (spanTuple x) = m) : IndepTuple x := by
  rw [IndepTuple, linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  exact h.symm

/-- Over a space of the matching dimension, spanning tuples are exactly ordered bases. -/
theorem card_spanTuple_eq {m : ℕ} (M : Submodule F2 V)
    (hM : Module.finrank F2 M = m) :
    Nat.card {y : HVertex (Fin m) V // Submodule.span F2 (Set.range y) = M} =
      orderedBasisCount m := by
  rw [← card_spanFiber_eq_orderedBasisCount (V := V) (⟨M, hM⟩ : GrVertex m V)]
  refine Nat.card_congr (Equiv.subtypeEquivRight fun y => ?_)
  constructor
  · intro h
    exact ⟨indepTuple_of_finrank_spanTuple (by rw [spanTuple, h]; exact hM), h⟩
  · exact fun h => h.2

omit [Finite V] in
/-- Submodules containing `Q` are determined by their image in `V ⧸ Q`. -/
theorem eq_of_map_mkQ_eq {Q A B : Submodule F2 V} (hA : Q ≤ A) (hB : Q ≤ B)
    (h : A.map Q.mkQ = B.map Q.mkQ) : A = B := by
  have hc := congrArg (Submodule.comap Q.mkQ) h
  rwa [Submodule.comap_map_eq_self (by rwa [Submodule.ker_mkQ]),
    Submodule.comap_map_eq_self (by rwa [Submodule.ker_mkQ])] at hc

/-- The quotient by `Q` drops the dimension of a space containing `Q` by `finrank Q`. -/
theorem finrank_map_mkQ {Q L : Submodule F2 V} (hQL : Q ≤ L) :
    Module.finrank F2 (L.map Q.mkQ) + Module.finrank F2 Q = Module.finrank F2 L := by
  have _ : Module.Finite F2 V := Module.Finite.of_finite
  have hker : LinearMap.ker (Q.mkQ ∘ₗ L.subtype) = Submodule.comap L.subtype Q := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ]
  have hrange : LinearMap.range (Q.mkQ ∘ₗ L.subtype) = L.map Q.mkQ := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hkerrank : Module.finrank F2 (LinearMap.ker (Q.mkQ ∘ₗ L.subtype)) =
      Module.finrank F2 Q := by
    rw [hker]
    exact (Submodule.comapSubtypeEquivOfLe hQL).finrank_eq
  have := LinearMap.finrank_range_add_finrank_ker (Q.mkQ ∘ₗ L.subtype)
  rw [hrange, hkerrank] at this
  exact this

open Boolean
omit [Finite V] in
open Classical in
/-- Fiber membership, read off in the quotient by the prefix span. -/
theorem mem_restrictionFiber_iff_map {hsplit : q + n = ell} {pref : HVertex (Fin q) V}
    {W : Submodule F2 V} [Fintype W] {L : GrVertex ell V} {tail : HVertex (Fin n) W}
    (hQL : spanTuple pref ≤ (L : Submodule F2 V)) :
    tail ∈ restrictionFiber hsplit pref W L ↔
      Submodule.span F2 (Set.range fun j =>
          ((spanTuple pref).mkQ ∘ₗ W.subtype) (tail j)) =
        (L : Submodule F2 V).map (spanTuple pref).mkQ := by
  classical
  set Q : Submodule F2 V := spanTuple pref with hQ
  have hspan : ∀ t : HVertex (Fin n) W,
      Submodule.map Q.mkQ (Q ⊔ Submodule.span F2 (Set.range fun j => (t j : V))) =
        Submodule.span F2 (Set.range fun j => (Q.mkQ ∘ₗ W.subtype) (t j)) := by
    intro t
    rw [Submodule.map_sup, Submodule.map_span]
    have hbot : Submodule.map Q.mkQ Q = ⊥ := Submodule.mkQ_map_self Q
    rw [hbot, bot_sup_eq, ← Set.range_comp]
    rfl
  constructor
  · intro hmem
    have h2 := (mem_restrictionFiber).1 hmem
    have := congrArg (Submodule.map Q.mkQ)
      ((spanTuple_restrictionTuple hsplit pref tail).symm.trans h2.2)
    rwa [hspan tail] at this
  · intro hmap
    have heq : Q ⊔ Submodule.span F2 (Set.range fun j => (tail j : V)) =
        (L : Submodule F2 V) := by
      refine eq_of_map_mkQ_eq le_sup_left hQL ?_
      rw [hspan tail]
      exact hmap
    have hspanEq : spanTuple (restrictionTuple hsplit pref tail) = (L : Submodule F2 V) := by
      rw [spanTuple_restrictionTuple]
      exact heq
    refine (mem_restrictionFiber).2 ⟨?_, hspanEq⟩
    exact indepTuple_of_finrank_spanTuple (by rw [hspanEq]; exact L.2)

/-- For an independent prefix and `L` in the slice, the fiber over `L` has exactly
`|ker (π ∘ W.subtype)| ^ n * orderedBasisCount n` elements, where `π : V → V ⧸ Span Q` is the
quotient map. -/
theorem card_restrictionFiber_eq (hsplit : q + n = ell) (pref : HVertex (Fin q) V)
    (W : Submodule F2 V) [Fintype W] {L : GrVertex ell V}
    (hL : L ∈ restrictionSlice ell pref W) (hpref : IndepTuple pref) :
    (restrictionFiber hsplit pref W L).card =
      Nat.card (LinearMap.ker ((spanTuple pref).mkQ ∘ₗ W.subtype)) ^ n *
        orderedBasisCount n := by
  classical
  set Q : Submodule F2 V := spanTuple pref with hQ
  set p : W →ₗ[F2] V ⧸ Q := Q.mkQ ∘ₗ W.subtype with hp
  obtain ⟨hQL, hLQW⟩ := (mem_grSlice).1 hL
  set M : Submodule F2 (V ⧸ Q) := (L : Submodule F2 V).map Q.mkQ with hM
  have hMrank : Module.finrank F2 M = n := by
    have hsum := finrank_map_mkQ (Q := Q) (L := (L : Submodule F2 V)) hQL
    rw [← hM, finrank_spanTuple hpref, L.2] at hsum
    omega
  have hMle : M ≤ LinearMap.range p := by
    have hrange : LinearMap.range p = Submodule.map Q.mkQ W := by
      rw [hp, LinearMap.range_comp, Submodule.range_subtype]
    rw [hM, hrange]
    have := Submodule.map_mono (f := Q.mkQ) hLQW
    refine this.trans ?_
    rw [Submodule.map_sup]
    have hbot : Submodule.map Q.mkQ Q = ⊥ := Submodule.mkQ_map_self Q
    rw [hbot, bot_sup_eq]
  have _ : Finite (V ⧸ Q) := Quotient.finite _
  have hset : restrictionFiber hsplit pref W L =
      Finset.univ.filter fun t : HVertex (Fin n) W =>
        Submodule.span F2 (Set.range fun j => p (t j)) = M := by
    apply Finset.ext
    intro t
    rw [Finset.mem_filter]
    exact ⟨fun h => ⟨Finset.mem_univ _, (mem_restrictionFiber_iff_map hQL).1 h⟩,
      fun h => (mem_restrictionFiber_iff_map hQL).2 h.2⟩
  have hcard : (restrictionFiber hsplit pref W L).card =
      Nat.card {t : HVertex (Fin n) W //
        Submodule.span F2 (Set.range fun j => p (t j)) = M} := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype, hset]
  rw [hcard, card_spanPreimage p M hMle, card_spanTuple_eq M hMrank]

/-- **The conditional uniformity in TR18-006 Lemma 2.8.**

Conditioned on the sampled tuple being independent, its span is uniformly
distributed over the slice `Gr[Span Q, Q ⊕ W]`.  Equivalently, and this is the form
used below, all fibers of the span map over the slice have the same size.

The proof is the quotient description of a fiber (`card_restrictionFiber_eq`): writing
`π : W → (Q ⊕ W)/Q` for the restricted quotient map, a tail lies over `L` exactly
when `π ∘ tail` is an ordered basis of `L/Q`, and `π` has constant fibers of size
`|W ⊓ Q|`.  Hence the fiber size is `|W ⊓ Q|^n` times the number `orderedBasisCount n` of
ordered bases of an `n`-dimensional space, which does not depend on `L`. -/
theorem card_restrictionFiber_const (hsplit : q + n = ell) (pref : HVertex (Fin q) V)
    (W : Submodule F2 V) [Fintype W] {L L' : GrVertex ell V}
    (hL : L ∈ restrictionSlice ell pref W) (hL' : L' ∈ restrictionSlice ell pref W)
    (hpref : IndepTuple pref) :
    (restrictionFiber hsplit pref W L).card = (restrictionFiber hsplit pref W L').card := by
  rw [card_restrictionFiber_eq hsplit pref W hL hpref,
    card_restrictionFiber_eq hsplit pref W hL' hpref]

/-! ## Counting the sampled tuples -/

/-- The number of sampled tuples landing in `S*`, counted fiberwise. -/
theorem sum_grStar_restrictionTuple (S : Finset (GrVertex ell V))
    (hsplit : q + n = ell) (pref : HVertex (Fin q) V) (W : Submodule F2 V) [Fintype W] :
    ∑ tail : HVertex (Fin n) W, grStar S (restrictionTuple hsplit pref tail) =
      ∑ L ∈ S, ((restrictionFiber hsplit pref W L).card : ℝ) := by
  classical
  simp only [grStar, grPullback]
  rw [Finset.sum_comm]
  have hinner : ∀ L : GrVertex ell V,
      (∑ tail : HVertex (Fin n) W,
          if IndepTuple (restrictionTuple hsplit pref tail) ∧
              spanTuple (restrictionTuple hsplit pref tail) = (L : Submodule F2 V)
            then (if L ∈ S then (1 : ℝ) else 0) else 0) =
        if L ∈ S then ((restrictionFiber hsplit pref W L).card : ℝ) else 0 := by
    intro L
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [show (Finset.univ.filter fun tail : HVertex (Fin n) W =>
        IndepTuple (restrictionTuple hsplit pref tail) ∧
          spanTuple (restrictionTuple hsplit pref tail) = (L : Submodule F2 V)) =
        restrictionFiber hsplit pref W L from rfl]
    by_cases hmem : L ∈ S <;> simp [hmem]
  rw [Finset.sum_congr rfl fun L _ => hinner L, Finset.sum_ite_mem, Finset.univ_inter]

/-- Only the slice contributes to that count. -/
theorem sum_grStar_restrictionTuple_slice (S : Finset (GrVertex ell V))
    (hsplit : q + n = ell) (pref : HVertex (Fin q) V) (W : Submodule F2 V) [Fintype W] :
    ∑ L ∈ S, ((restrictionFiber hsplit pref W L).card : ℝ) =
      ∑ L ∈ S ∩ restrictionSlice ell pref W,
        ((restrictionFiber hsplit pref W L).card : ℝ) := by
  classical
  refine (Finset.sum_subset Finset.inter_subset_left ?_).symm
  intro L hLS hLnot
  have hempty : restrictionFiber hsplit pref W L = ∅ := by
    rw [Finset.eq_empty_iff_forall_notMem]
    intro tail htail
    exact hLnot (Finset.mem_inter.2
      ⟨hLS, mem_restrictionSlice_of_mem_restrictionFiber htail⟩)
  rw [hempty, Finset.card_empty, Nat.cast_zero]

/-- The fibers over the slice are disjoint subsets of the sample space. -/
theorem sum_card_restrictionFiber_le (hsplit : q + n = ell) (pref : HVertex (Fin q) V)
    (W : Submodule F2 V) [Fintype W] :
    ∑ L ∈ restrictionSlice ell pref W, (restrictionFiber hsplit pref W L).card ≤
      Fintype.card (HVertex (Fin n) W) := by
  classical
  rw [← Finset.card_biUnion fun L _ L' _ h => restrictionFiber_disjoint hsplit pref W h]
  exact Finset.card_le_univ _

/-! ## The density comparison -/

/-- The common fiber size, over a slice that is known to contain `L₀`. -/
theorem sum_card_restrictionFiber_eq_const (hsplit : q + n = ell)
    (pref : HVertex (Fin q) V) (W : Submodule F2 V) [Fintype W]
    (hpref : IndepTuple pref) {L₀ : GrVertex ell V}
    (hL₀ : L₀ ∈ restrictionSlice ell pref W)
    (T : Finset (GrVertex ell V)) (hT : T ⊆ restrictionSlice ell pref W) :
    ∑ L ∈ T, (restrictionFiber hsplit pref W L).card =
      T.card * (restrictionFiber hsplit pref W L₀).card := by
  rw [Finset.sum_congr rfl fun L hL =>
    card_restrictionFiber_const hsplit pref W (hT hL) hL₀ hpref, Finset.sum_const,
    smul_eq_mul]

/-- **The Definition 2.5 restriction of `S*` is dominated by the Definition 2.3 local
density of `S`.**  This is the substance of TR18-006 Lemma 2.8. -/
theorem avg_grStar_restrictionTuple_le_grLocalDensity (S : Finset (GrVertex ell V))
    (hsplit : q + n = ell) (pref : HVertex (Fin q) V) (W : Submodule F2 V) [Fintype W] :
    Probability.avg (fun tail : HVertex (Fin n) W =>
        grStar S (restrictionTuple hsplit pref tail)) ≤
      grLocalDensity S (spanTuple pref) (spanTuple pref ⊔ W) := by
  classical
  have hslice : grLocalDensity S (spanTuple pref) (spanTuple pref ⊔ W) =
      ((S ∩ restrictionSlice ell pref W).card : ℝ) /
        ((restrictionSlice ell pref W).card : ℝ) := rfl
  rw [Probability.avg, sum_grStar_restrictionTuple, sum_grStar_restrictionTuple_slice, hslice]
  -- The numerator is a fiberwise count; the denominator dominates the whole slice.
  by_cases hpref : IndepTuple pref
  · rcases Finset.eq_empty_or_nonempty (restrictionSlice ell pref W) with hempty | ⟨L₀, hL₀⟩
    · rw [hempty] at *
      simp
    · set c := (restrictionFiber hsplit pref W L₀).card with hc
      have hnum : ∑ L ∈ S ∩ restrictionSlice ell pref W,
          ((restrictionFiber hsplit pref W L).card : ℝ) =
            ((S ∩ restrictionSlice ell pref W).card : ℝ) * c := by
        have := sum_card_restrictionFiber_eq_const hsplit pref W hpref hL₀
          (S ∩ restrictionSlice ell pref W) Finset.inter_subset_right
        exact_mod_cast congrArg (fun m : ℕ => (m : ℝ)) this
      have hden : (c : ℝ) * (restrictionSlice ell pref W).card ≤
          (Fintype.card (HVertex (Fin n) W) : ℝ) := by
        have hle := sum_card_restrictionFiber_le hsplit pref W (ell := ell)
        rw [sum_card_restrictionFiber_eq_const hsplit pref W hpref hL₀ _ le_rfl] at hle
        have := (Nat.cast_le (α := ℝ)).2 hle
        rw [Nat.cast_mul] at this
        linarith
      rw [hnum]
      rcases Nat.eq_zero_or_pos c with hc0 | hcpos
      · rw [hc0]
        simp
        positivity
      · have hbpos : (0 : ℝ) < (restrictionSlice ell pref W).card :=
          Nat.cast_pos.2 (Finset.card_pos.2 ⟨L₀, hL₀⟩)
        have hcpos' : (0 : ℝ) < c := Nat.cast_pos.2 hcpos
        have hstep : ((S ∩ restrictionSlice ell pref W).card : ℝ) * c /
            (Fintype.card (HVertex (Fin n) W) : ℝ) ≤
            ((S ∩ restrictionSlice ell pref W).card : ℝ) * c /
              ((c : ℝ) * (restrictionSlice ell pref W).card) := by
          apply div_le_div_of_nonneg_left (by positivity) (by positivity) hden
        refine hstep.trans (le_of_eq ?_)
        field_simp
  · have hzero : ∀ L : GrVertex ell V,
        ((restrictionFiber hsplit pref W L).card : ℝ) = 0 := by
      intro L
      rw [restrictionFiber_eq_empty_of_not_indep hsplit W L hpref, Finset.card_empty,
        Nat.cast_zero]
    rw [Finset.sum_congr rfl fun L _ => hzero L]
    simp
    positivity

/-- The density bound `ε` of a `GrPseudorandom` set is nonnegative. -/
theorem GrPseudorandom.nonneg {S : Finset (GrVertex ell V)} {r : ℕ} {eps : ℝ}
    (hS : GrPseudorandom S r eps) : 0 ≤ eps :=
  le_trans (grLocalDensity_nonneg S ⊥ ⊤) (hS ⊥ ⊤ bot_le (by simp))

end Restriction

theorem finrank_spanTuple_le (pref : HVertex (Fin q) V) :
    Module.finrank F2 (spanTuple pref) ≤ q := by
  have h := finrank_range_le_card (R := F2) pref
  unfold Set.finrank at h
  rw [Fintype.card_fin] at h
  exact h

section Lemma28

variable [Fintype V] [DecidableEq V]

/-- **TR18-006 Lemma 2.8.**  If `S` is `(r,ε)`-pseudorandom in the Grassmann graph,
then `S*` is `(r,ε)`-pseudorandom in `H_{k,ℓ}`.

This is sharper than the paper's `(r, ε + 2^{ℓ+r-k})`: the paper bounds the
contribution of the linearly dependent samples by `1`, but a dependent tuple is never
in `S*`, so that contribution is `0`.  See `hPseudorandom_grStar_paper` for the
paper's literal form. -/
theorem GrPseudorandom.hPseudorandom_grStar {S : Finset (GrVertex ell V)} {r : ℕ}
    {eps : ℝ} (hS : GrPseudorandom S r eps) : HPseudorandom (grStar S) r eps := by
  classical
  intro q n hsplit pref W hbudget
  let : Fintype W := Fintype.ofFinite W
  show Probability.avg (fun tail : HVertex (Fin n) W =>
    grStar S (restrictionTuple hsplit pref tail)) ≤ eps
  refine (avg_grStar_restrictionTuple_le_grLocalDensity S hsplit pref W).trans ?_
  refine hS (spanTuple pref) (spanTuple pref ⊔ W) le_sup_left ?_
  have hcodim : submoduleCodim (spanTuple pref ⊔ W) ≤ submoduleCodim W :=
    submoduleCodim_le_of_le le_sup_right
  have hrank : Module.finrank F2 (spanTuple pref) ≤ q := finrank_spanTuple_le pref
  omega

/-- TR18-006 Lemma 2.8 in the paper's literal form, with its slack additive term. -/
theorem GrPseudorandom.hPseudorandom_grStar_paper {S : Finset (GrVertex ell V)} {r : ℕ}
    {eps : ℝ} (hS : GrPseudorandom S r eps) :
    HPseudorandom (grStar S) r
      (eps + (2 : ℝ) ^ (ell + r) / (2 : ℝ) ^ Module.finrank F2 V) := by
  refine hS.hPseudorandom_grStar.mono_eps ?_
  have hpos : (0 : ℝ) ≤ (2 : ℝ) ^ (ell + r) / (2 : ℝ) ^ Module.finrank F2 V := by positivity
  linarith

end Lemma28

end Grassmann
