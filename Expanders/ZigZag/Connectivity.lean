import Expanders.ZigZag.Family

/-!
# Connectivity / irreducibility of the converted RVW graphs

The spectral-to-edge-expansion conversion `edgeExpansion_ge_of_connected`
(`Expanders.ZigZag.Dinur.PerronTop`) and the family bound `edgeExpansion_Gfam_ge`
(`Expanders.ZigZag.Family`) for the Reingold–Vadhan–Wigderson (RVW, "Entropy waves, the
zig-zag graph product, and new constant-degree expanders") family both take the connectivity
hypothesis

  `hirr : (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible`.

This file proves `hirr` for a connected base graph `H` with self-loops at every vertex
(`isIrreducible_Gfam`), by induction on the recursion level `t`, using two structural
preservation facts:

* `Gfam H 0 = sq H`, and `sq` preserves connectivity (self-loops allow paths to be padded to
  even length);
* `Gfam H (t+1) = zigzag (sq (Gfam H t)) H`, and the zig-zag product of connected
  graphs is connected.

## Approach

mathlib's `Matrix.isIrreducible_iff_exists_pow_pos` characterises irreducibility of a
nonnegative matrix `A` as: for every pair `(i, j)` there is `k > 0` with
`0 < (A ^ k) i j`.  For the converted graph this reduces to *dart-step reachability*:
writing `A = adjCountMatrix (toConstraintGraph G)`, we have
`A i j = 2 · count(i,j)` (`adjCount_eq_two_mul_count`), and `count(i,j) > 0` exactly
when some dart leaves `i` and lands at `j` (`DartAdj G i j`).  Irreducibility is then
strong connectivity of the directed dart-adjacency relation (`isIrreducible_iff_dartReaches`).
-/

open scoped BigOperators

namespace Expanders.ZigZag

open PCP.Dinur PCP.Dinur.ConstraintGraph

variable {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}

/-! ## The directed dart-adjacency relation and its link to `adjCountMatrix` -/

/-- **Directed dart-adjacency.**  `DartAdj G i j` holds iff some dart `(i, k)` leaving
`i` lands at `j`, i.e. `(G.rot (i, k)).1 = j`.  This is the directed adjacency of the
underlying RVW multigraph. -/
def DartAdj (G : RotationGraph V D) (i j : V) : Prop :=
  ∃ k : Fin D, (G.rot (i, k)).1 = j

/-- The oriented count `count(i,j)` is positive exactly when `DartAdj G i j`. -/
theorem count_pos_iff_dartAdj (G : RotationGraph V D) (i j : V) :
    0 < Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) ↔
      DartAdj G i j := by
  rw [count_underlying_eq, Finset.card_pos]
  constructor
  · rintro ⟨p, hp⟩
    rw [Finset.mem_filter] at hp
    have := hp.2
    rw [Prod.mk.injEq] at this
    obtain ⟨h1, h2⟩ := this
    subst h1
    exact ⟨p.2, h2.symm⟩
  · rintro ⟨k, hk⟩
    exact ⟨(i, k), by rw [Finset.mem_filter]; exact ⟨Finset.mem_univ _, by
      rw [Prod.mk.injEq]; exact ⟨rfl, hk.symm⟩⟩⟩

/-- The `(i,j)` entry of the converted adjacency matrix is positive exactly when
`DartAdj G i j`. -/
theorem adjCountMatrix_pos_iff_dartAdj (G : RotationGraph V D) (i j : V) :
    0 < (toConstraintGraph G).adjCountMatrix i j ↔ DartAdj G i j := by
  unfold adjCountMatrix
  simp only [Matrix.of_apply]
  rw [adjCount_eq_two_mul_count, ← count_pos_iff_dartAdj G i j]
  -- `0 < (2 * count : ℝ) ↔ 0 < count`
  rw [show ((2 * Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) : ℕ) : ℝ)
        = 2 * (Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) : ℝ) by push_cast; ring]
  constructor
  · intro h
    have hc : (0 : ℝ) < (Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) : ℝ) := by
      nlinarith [h, Nat.cast_nonneg (α := ℝ)
        (Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)))]
    exact_mod_cast hc
  · intro h
    have hc : (0 : ℝ) < (Multiset.count (i, j) (underlyingMultiset (toConstraintGraph G)) : ℝ) := by
      exact_mod_cast h
    positivity

/-- Entrywise nonnegativity of the converted adjacency matrix. -/
theorem adjCountMatrix_nonneg (G : RotationGraph V D) (i j : V) :
    0 ≤ (toConstraintGraph G).adjCountMatrix i j := by
  unfold adjCountMatrix
  simp only [Matrix.of_apply]
  positivity

/-- **Symmetry of dart-adjacency.**  Because the rotation map is an involution, the
directed dart-adjacency relation is symmetric: a dart `(i, k)` leading to `j` is, by
involutivity, the reverse of a dart `(j, l)` leading back to `i`. -/
theorem dartAdj_symm (G : RotationGraph V D) {i j : V} (h : DartAdj G i j) :
    DartAdj G j i := by
  obtain ⟨k, hk⟩ := h
  -- `G.rot (i, k) = (j, l)` for `l = (G.rot (i,k)).2`; involutivity gives
  -- `G.rot (j, l) = (i, k)`, so the head is `i`.
  refine ⟨(G.rot (i, k)).2, ?_⟩
  have hinv : G.rot ((G.rot (i, k)).1, (G.rot (i, k)).2) = (i, k) := by
    rw [Prod.mk.eta]
    exact G.rot_involutive (i, k)
  rw [hk] at hinv
  rw [hinv]

/-! ## Positive powers and dart-walk reachability

We track reachability through the directed dart-adjacency relation `DartAdj` and show
it controls positivity of powers of `A = adjCountMatrix (toConstraintGraph G)`.  The
two structural ingredients are: a single dart-step gives a positive `A^1` entry, and
positive power entries compose (super-multiplicativity of nonnegative matrix powers).
-/

/-- A single `DartAdj` step gives a positive entry of `A^1`. -/
theorem pow_one_pos_of_dartAdj (G : RotationGraph V D) {i j : V}
    (h : DartAdj G i j) :
    0 < ((toConstraintGraph G).adjCountMatrix ^ 1) i j := by
  rw [pow_one]
  exact (adjCountMatrix_pos_iff_dartAdj G i j).mpr h

/-- **Super-multiplicativity of positive power entries.**  For the (nonnegative) matrix
`A = adjCountMatrix (toConstraintGraph G)`, a positive `A^a`-entry from `i` to `l`
composed with a positive `A^b`-entry from `l` to `j` gives a positive `A^(a+b)`-entry
from `i` to `j`. -/
theorem pow_add_pos (G : RotationGraph V D) {a b : ℕ} {i l j : V}
    (ha : 0 < ((toConstraintGraph G).adjCountMatrix ^ a) i l)
    (hb : 0 < ((toConstraintGraph G).adjCountMatrix ^ b) l j) :
    0 < ((toConstraintGraph G).adjCountMatrix ^ (a + b)) i j := by
  rw [pow_add, Matrix.mul_apply]
  have hnonneg : ∀ x : V,
      0 ≤ ((toConstraintGraph G).adjCountMatrix ^ a) i x *
          ((toConstraintGraph G).adjCountMatrix ^ b) x j := by
    intro x
    apply mul_nonneg
    · exact Matrix.pow_apply_nonneg (fun p q => adjCountMatrix_nonneg G p q) a i x
    · exact Matrix.pow_apply_nonneg (fun p q => adjCountMatrix_nonneg G p q) b x j
  apply Finset.sum_pos'
  · intro x _; exact hnonneg x
  · exact ⟨l, Finset.mem_univ l, mul_pos ha hb⟩

/-- **Dart-walk reachability** (one or more steps): the transitive closure of the
directed dart-adjacency relation. -/
abbrev DartReaches (G : RotationGraph V D) : V → V → Prop :=
  Relation.TransGen (DartAdj G)

/-- A positive-length dart-walk from `i` to `j` yields a positive power entry
`0 < (A^k) i j` for some `k > 0`. -/
theorem exists_pow_pos_of_dartReaches (G : RotationGraph V D) {i j : V}
    (h : DartReaches G i j) :
    ∃ k > 0, 0 < ((toConstraintGraph G).adjCountMatrix ^ k) i j := by
  induction h with
  | single hij =>
    exact ⟨1, by norm_num, pow_one_pos_of_dartAdj G hij⟩
  | tail _ hlast ih =>
    obtain ⟨k, hk, hpow⟩ := ih
    refine ⟨k + 1, by omega, ?_⟩
    have hstep : 0 < ((toConstraintGraph G).adjCountMatrix ^ 1) _ _ :=
      pow_one_pos_of_dartAdj G hlast
    exact pow_add_pos G hpow hstep

/-- **Strong dart-connectivity ⟹ irreducibility.**  If every ordered pair of vertices
is connected by a positive-length dart-walk, then the converted adjacency matrix is
irreducible. -/
theorem isIrreducible_of_dartReaches (G : RotationGraph V D)
    (h : ∀ i j : V, DartReaches G i j) :
    (toConstraintGraph G).adjCountMatrix.IsIrreducible := by
  rw [Matrix.isIrreducible_iff_exists_pow_pos (fun i j => adjCountMatrix_nonneg G i j)]
  intro i j
  exact exists_pow_pos_of_dartReaches G (h i j)

/-- A positive `A^k`-entry with `k > 0` yields a positive-length dart-walk. -/
theorem dartReaches_of_pow_pos (G : RotationGraph V D) :
    ∀ {k : ℕ}, 0 < k → ∀ {i j : V},
      0 < ((toConstraintGraph G).adjCountMatrix ^ k) i j → DartReaches G i j := by
  intro k
  induction k with
  | zero => intro h; omega
  | succ m ih =>
    intro _ i j hpos
    rw [pow_succ, Matrix.mul_apply] at hpos
    obtain ⟨l, _, hl'⟩ :
        ∃ l ∈ (Finset.univ : Finset V), 0 < ((toConstraintGraph G).adjCountMatrix ^ m) i l *
          (toConstraintGraph G).adjCountMatrix l j := by
      simpa [Finset.sum_pos_iff_of_nonneg
              (fun x _ => mul_nonneg
                (Matrix.pow_apply_nonneg (fun p q => adjCountMatrix_nonneg G p q) m i x)
                (adjCountMatrix_nonneg G x j))]
        using hpos
    have hml : 0 < ((toConstraintGraph G).adjCountMatrix ^ m) i l :=
      lt_of_le_of_ne
        (Matrix.pow_apply_nonneg (fun p q => adjCountMatrix_nonneg G p q) m i l)
        (fun he => by rw [← he, zero_mul] at hl'; exact lt_irrefl _ hl')
    have hlj : 0 < (toConstraintGraph G).adjCountMatrix l j :=
      lt_of_le_of_ne (adjCountMatrix_nonneg G l j)
        (fun he => by rw [← he, mul_zero] at hl'; exact lt_irrefl _ hl')
    have hstep : DartAdj G l j := (adjCountMatrix_pos_iff_dartAdj G l j).mp hlj
    rcases Nat.eq_zero_or_pos m with hm | hm
    · subst hm
      simp only [pow_zero, Matrix.one_apply] at hml
      by_cases hil : i = l
      · subst hil; exact Relation.TransGen.single hstep
      · simp [hil] at hml
    · exact Relation.TransGen.tail (ih hm hml) hstep

/-- **Strong dart-connectivity ⟺ irreducibility.** -/
theorem isIrreducible_iff_dartReaches (G : RotationGraph V D) :
    (toConstraintGraph G).adjCountMatrix.IsIrreducible ↔ ∀ i j : V, DartReaches G i j := by
  constructor
  · intro h i j
    rw [Matrix.isIrreducible_iff_exists_pow_pos
      (fun p q => adjCountMatrix_nonneg G p q)] at h
    obtain ⟨k, hk, hpos⟩ := h i j
    exact dartReaches_of_pow_pos G hk hpos
  · exact isIrreducible_of_dartReaches G

/-! ## Squaring preserves connectivity

`DartAdj (sq G) v w` is exactly a *two-step* dart-walk `v → v₁ → w` in `G`:
`((sq G).rot (v, m)).1` runs `G.rot` twice (`sq_rot_fst`).  A `G`-walk of odd length need not
be a `sq G`-walk; `SqConnPreserved G` asserts that every `G`-walk can be replaced by a
`sq G`-walk, which holds when `G` has self-loops (`sqConnPreserved_of_hasSelfLoops`), and then
squaring preserves connectivity (`isIrreducible_sq_of_isIrreducible`). -/

/-- **Two-step characterization of `sq`-adjacency.**  `DartAdj (sq G) v w` holds iff
there is an intermediate vertex `v₁` with `DartAdj G v v₁` and `DartAdj G v₁ w`. -/
theorem dartAdj_sq_iff (G : RotationGraph V D) (v w : V) :
    DartAdj (sq G) v w ↔ ∃ v₁ : V, DartAdj G v v₁ ∧ DartAdj G v₁ w := by
  constructor
  · rintro ⟨m, hm⟩
    rw [sq_rot_fst] at hm
    refine ⟨(G.rot (v, (finProdFinEquiv.symm m).1)).1,
      ⟨(finProdFinEquiv.symm m).1, rfl⟩, ⟨(finProdFinEquiv.symm m).2, hm⟩⟩
  · rintro ⟨v₁, ⟨k₁, hk₁⟩, ⟨k₂, hk₂⟩⟩
    refine ⟨finProdFinEquiv (k₁, k₂), ?_⟩
    rw [sq_rot_fst]
    simp only [Equiv.symm_apply_apply]
    rw [hk₁, hk₂]

/-- A single `G`-step composed with the *reverse* of itself is a `sq`-self-loop:
if `DartAdj G v u` then `DartAdj (sq G) v v` (go out to `u`, come back by symmetry). -/
theorem dartAdj_sq_self_of_dartAdj (G : RotationGraph V D) {v u : V}
    (h : DartAdj G v u) : DartAdj (sq G) v v := by
  rw [dartAdj_sq_iff]
  exact ⟨u, h, dartAdj_symm G h⟩

/-- **Squaring self-loops.**  Every vertex `v` that has *any* `G`-neighbour acquires a
`sq G`-self-loop: go out and (by symmetry) come straight back. -/
theorem dartAdj_sq_self (G : RotationGraph V D) {v u : V} (h : DartAdj G v u) :
    DartAdj (sq G) v v :=
  (dartAdj_sq_iff G v v).mpr ⟨u, h, dartAdj_symm G h⟩

/-- **Parity-tracked lift of a `G`-walk to a `sq G`-walk.**  For a positive-length
`G`-walk `a → b` we maintain the parity invariant:

* *even* underlying length: a `sq G`-walk `a → b`;
* *odd* underlying length: a `sq G`-walk (or trivial stay) `a → m` followed by one
  pending `G`-edge `m → b`.

Each step pairs the new `G`-edge either to close the pending edge into a `sq`-edge
(even ← odd) or to open a new pending edge (odd ← even). -/
theorem dartReaches_sq_parity (G : RotationGraph V D) {a b : V}
    (h : DartReaches G a b) :
    DartReaches (sq G) a b ∨
      ∃ m : V, (a = m ∨ DartReaches (sq G) a m) ∧ DartAdj G m b := by
  induction h with
  | @single b hab =>
    -- length-1 (odd): pending edge `a → b` with no prior `sq`-walk.
    exact Or.inr ⟨a, Or.inl rfl, hab⟩
  | @tail y b _ hyb ih =>
    rcases ih with hsq | ⟨m, hm, hmy⟩
    · -- even `sq`-walk `a → y`, new `G`-edge `y → b`: becomes odd, open pending edge.
      exact Or.inr ⟨y, Or.inr hsq, hyb⟩
    · -- odd: `sq`-walk/stay `a → m`, pending `m → y`, new edge `y → b`.
      -- Pair `(m → y)` and `(y → b)` into one `sq`-edge `m → b`: becomes even.
      have hsqStep : DartAdj (sq G) m b := (dartAdj_sq_iff G m b).mpr ⟨y, hmy, hyb⟩
      rcases hm with rfl | hwalk
      · exact Or.inl (Relation.TransGen.single hsqStep)
      · exact Or.inl (Relation.TransGen.tail hwalk hsqStep)

/-- **`G` has a self-loop at every vertex**: `DartAdj G v v` for all `v`.  This makes `sq`
preserve connectivity (`sqConnPreserved_of_hasSelfLoops`); squares of graphs of positive
degree always have it (`hasSelfLoops_sq`). -/
def HasSelfLoops (G : RotationGraph V D) : Prop := ∀ v : V, DartAdj G v v

/-- **Squaring always produces self-loops** (for `D ≥ 1`): every vertex of `sq G` has a
`sq`-self-loop, obtained by stepping to any `G`-neighbour and back (`dartAdj_sq_self`).
The neighbour exists because `G` is `D`-regular with `D ≥ 1`. -/
theorem hasSelfLoops_sq (hD : 0 < D) (G : RotationGraph V D) :
    HasSelfLoops (sq G) := by
  intro v
  -- the dart `(v, ⟨0, hD⟩)` of `G` lands at some neighbour `u`; loop through it.
  exact dartAdj_sq_self G (u := (G.rot (v, ⟨0, hD⟩)).1) ⟨⟨0, hD⟩, rfl⟩

/-- **The `sq`-connectivity-preservation property.**  `SqConnPreserved G` says every
`G`-dart-walk lifts to a `sq G`-dart-walk.  This is the parity / non-bipartiteness
condition that makes squaring preserve connectivity, and it is part of the invariant proved
along the RVW recursion (it is weaker than, and implied by, `HasSelfLoops`). -/
def SqConnPreserved (G : RotationGraph V D) : Prop :=
  ∀ a b : V, DartReaches G a b → DartReaches (sq G) a b

/-- Self-loops at every vertex imply the `sq`-connectivity-preservation property: in the odd
case of `dartReaches_sq_parity`, the pending edge is paired with the self-loop at its
endpoint. -/
theorem sqConnPreserved_of_hasSelfLoops (G : RotationGraph V D)
    (hself : HasSelfLoops G) : SqConnPreserved G := by
  intro a b hab
  rcases dartReaches_sq_parity G hab with hsq | ⟨m, hm, hmb⟩
  · exact hsq
  · have hsqStep : DartAdj (sq G) m b := (dartAdj_sq_iff G m b).mpr ⟨m, hself m, hmb⟩
    rcases hm with rfl | hwalk
    · exact Relation.TransGen.single hsqStep
    · exact Relation.TransGen.tail hwalk hsqStep

/-- **Connectivity of `sq G` from connectivity of `G`** (under the parity-preservation
property), in matrix form: if `G`'s converted adjacency matrix is irreducible and `G`
satisfies `SqConnPreserved` then `sq G`'s converted adjacency matrix is irreducible. -/
theorem isIrreducible_sq_of_isIrreducible (G : RotationGraph V D)
    (hsqcp : SqConnPreserved G)
    (h : (toConstraintGraph G).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (sq G)).adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_dartReaches] at h ⊢
  exact fun a b => hsqcp a b (h a b)

/-! ## The zig-zag product preserves connectivity

`DartAdj (zigzag G₁ G₂) (v,k) (w,l)` is the RVW three-substep dart: a within-cloud
`G₂`-step `k → k'`, a between-cloud `G₁`-step `v → w` (with edge labels `k' → l'`), and a
within-cloud `G₂`-step `l' → l`.  We first record this characterization, then the two
preservation facts (connectivity and `SqConnPreserved`). -/

variable {V₁ : Type*} [Fintype V₁] [DecidableEq V₁] {D₁ D₂ : ℕ}

/-- **Dart-step characterization of the zig-zag product.**  `DartAdj (zigzag G₁ G₂)
(v,k) (w,l)` holds iff there are cloud labels `i, j : Fin D₂` and an intermediate
edge-label `l'` such that, writing `k' = (G₂.rot (k,i)).1`, we have
`G₁.rot (v, k') = (w, l')` and `(G₂.rot (l', j)).1 = l`.  This is exactly RVW's
three-substep move: a `G₂`-cloud step, a `G₁`-base step, and a `G₂`-cloud step. -/
theorem dartAdj_zigzag_iff (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (v w : V₁) (k l : Fin D₁) :
    DartAdj (zigzag G₁ G₂) (v, k) (w, l) ↔
      ∃ (i j : Fin D₂),
        (G₁.rot (v, (G₂.rot (k, i)).1)).1 = w ∧
        (G₂.rot ((G₁.rot (v, (G₂.rot (k, i)).1)).2, j)).1 = l := by
  constructor
  · rintro ⟨m, hm⟩
    rw [zigzag_rot_fst] at hm
    rw [Prod.mk.injEq] at hm
    exact ⟨(finProdFinEquiv.symm m).1, (finProdFinEquiv.symm m).2, hm.1, hm.2⟩
  · rintro ⟨i, j, h1, h2⟩
    refine ⟨finProdFinEquiv (i, j), ?_⟩
    rw [zigzag_rot_fst]
    simp only [Equiv.symm_apply_apply]
    rw [Prod.mk.injEq]
    exact ⟨h1, h2⟩

/-- **Round-trip within-cloud move.**  Two G₂-darts `k → k' → k''` realize a closed
within-cloud zig-zag walk `(v, k) → (v, k'')` of length two: go out through a `G₁`-edge
(using the first G₂-dart on the way out and an arbitrary G₂-dart `l' → l`), then come
straight back through the *reverse* `G₁`-edge (involutivity), finally stepping the cloud
label `k' → k''` with the second G₂-dart.  The base vertex `v` is unchanged.  Since the
walk has length exactly two, it is a single `sq (zigzag G₁ G₂)`-dart. -/
theorem dartAdj_sq_zigzag_roundtrip (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (v : V₁) {k k' k'' : Fin D₁}
    (hk : DartAdj G₂ k k') (hk' : DartAdj G₂ k' k'') :
    DartAdj (sq (zigzag G₁ G₂)) (v, k) (v, k'') := by
  obtain ⟨i, hi⟩ := hk
  obtain ⟨i₂, hi₂⟩ := hk'
  -- the G₁-edge taken on the way out, at cloud label `k'`
  set w : V₁ := (G₁.rot (v, k')).1 with hw
  set l' : Fin D₁ := (G₁.rot (v, k')).2 with hl'
  -- the arbitrary outgoing second G₂-step `l' → l` (label `j := ⟨0, hD₂⟩`)
  set j : Fin D₂ := ⟨0, hD₂⟩ with hj
  set l : Fin D₁ := (G₂.rot (l', j)).1 with hl
  set j' : Fin D₂ := (G₂.rot (l', j)).2 with hj'
  -- first dart: (v, k) → (w, l)
  have hd1 : DartAdj (zigzag G₁ G₂) (v, k) (w, l) := by
    rw [dartAdj_zigzag_iff]
    refine ⟨i, j, ?_, ?_⟩
    · rw [hi]
    · rw [hi]
  -- reverse facts from involutivity
  have hlj' : G₂.rot (l', j) = (l, j') := by rw [hl, hj']
  have hG2inv : G₂.rot (l, j') = (l', j) := by
    have := G₂.rot_involutive (l', j)
    rw [hlj'] at this
    exact this
  have hwl' : G₁.rot (v, k') = (w, l') := by rw [hw, hl']
  have hG1inv : G₁.rot (w, l') = (v, k') := by
    have := G₁.rot_involutive (v, k')
    rw [hwl'] at this
    exact this
  -- second dart: (w, l) → (v, k'')
  have hd2 : DartAdj (zigzag G₁ G₂) (w, l) (v, k'') := by
    rw [dartAdj_zigzag_iff]
    refine ⟨j', i₂, ?_, ?_⟩
    · -- the base vertex returns to `v`
      rw [show (G₂.rot (l, j')).1 = l' from by rw [hG2inv]]
      rw [hG1inv]
    · -- the cloud label returns to `k''`
      rw [show (G₂.rot (l, j')).1 = l' from by rw [hG2inv]]
      rw [show (G₁.rot (w, l')).2 = k' from by rw [hG1inv]]
      rw [hi₂]
  exact (dartAdj_sq_iff (zigzag G₁ G₂) (v, k) (v, k'')).mpr ⟨(w, l), hd1, hd2⟩

/-- A `sq G`-dart-walk is in particular a `G`-dart-walk (each `sq`-dart is two `G`-darts via
`dartAdj_sq_iff`). -/
theorem dartReaches_of_sqReaches {V : Type*} [Fintype V] [DecidableEq V] {D : ℕ}
    (G : RotationGraph V D) {x y : V} (h : DartReaches (sq G) x y) :
    DartReaches G x y := by
  induction h with
  | @single y hxy =>
    obtain ⟨m, h1, h2⟩ := (dartAdj_sq_iff G x y).mp hxy
    exact Relation.TransGen.tail (Relation.TransGen.single h1) h2
  | @tail b c _ hlast ih =>
    obtain ⟨m, h1, h2⟩ := (dartAdj_sq_iff G b c).mp hlast
    exact Relation.TransGen.tail (Relation.TransGen.tail ih h1) h2

/-- **Within-cloud reachability (as a `sq`-walk).**  A `sq G₂`-dart-walk on the cloud labels
lifts to a `sq (zigzag G₁ G₂)`-dart-walk fixing the base vertex `v`.  Each `sq G₂`-dart is a
pair of G₂-darts (`dartAdj_sq_iff`), realized by one round trip
(`dartAdj_sq_zigzag_roundtrip`), which is itself a single `sq (zigzag)`-dart. -/
theorem dartReaches_sq_zigzag_within (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (v : V₁) {k k' : Fin D₁} (h : DartReaches (sq G₂) k k') :
    DartReaches (sq (zigzag G₁ G₂)) (v, k) (v, k') := by
  induction h with
  | @single b hkk' =>
    obtain ⟨m, h1, h2⟩ := (dartAdj_sq_iff G₂ k b).mp hkk'
    exact Relation.TransGen.single (dartAdj_sq_zigzag_roundtrip hD₂ G₁ G₂ v h1 h2)
  | @tail b c _ hlast ih =>
    obtain ⟨m, h1, h2⟩ := (dartAdj_sq_iff G₂ b c).mp hlast
    exact Relation.TransGen.tail ih (dartAdj_sq_zigzag_roundtrip hD₂ G₁ G₂ v h1 h2)

/-- **Within-cloud reachability.**  A `sq G₂`-dart-walk on the cloud labels lifts to a
within-cloud zig-zag walk fixing the base vertex `v`. -/
theorem dartReaches_zigzag_within (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (v : V₁) {k k' : Fin D₁} (h : DartReaches (sq G₂) k k') :
    DartReaches (zigzag G₁ G₂) (v, k) (v, k') :=
  dartReaches_of_sqReaches (zigzag G₁ G₂) (dartReaches_sq_zigzag_within hD₂ G₁ G₂ v h)

/-- **Cross-cloud step.**  From `(v, k₀)`, choosing a G₂-dart `k₀ → k'` (label `i`), a
single zig-zag dart performs the base `G₁`-step at label `k'`, reaching
`((G₁.rot (v, k')).1, l)` for some cloud label `l`.  This is one zig-zag dart with the
trivial (arbitrary) outgoing second G₂-step. -/
theorem dartAdj_zigzag_cross (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (v : V₁) {k₀ k' : Fin D₁} (h : DartAdj G₂ k₀ k') :
    ∃ l : Fin D₁,
      DartAdj (zigzag G₁ G₂) (v, k₀) ((G₁.rot (v, k')).1, l) := by
  obtain ⟨i, hi⟩ := h
  refine ⟨(G₂.rot ((G₁.rot (v, k')).2, ⟨0, hD₂⟩)).1, ?_⟩
  rw [dartAdj_zigzag_iff]
  refine ⟨i, ⟨0, hD₂⟩, ?_, ?_⟩
  · rw [hi]
  · rw [hi]

/-- **Single `G₁`-dart vertex advance.**  If `DartAdj G₁ v w`, then from `(v, k)` (any
cloud label) we reach `(w, l)` for some `l`: first use within-cloud reachability to align
the cloud label to a G₂-neighbour `k₀` of the required base-step label `k'`, then take one
cross-cloud zig-zag dart along the `G₁`-edge. -/
theorem dartReaches_zigzag_g1dart (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b)
    {v w : V₁} (h : DartAdj G₁ v w) (k : Fin D₁) :
    ∃ l : Fin D₁, DartReaches (zigzag G₁ G₂) (v, k) (w, l) := by
  obtain ⟨k', hk'⟩ := h
  -- pick a G₂-neighbour `k₀` of `k'`, witnessing `DartAdj G₂ k₀ k'`
  set k₀ : Fin D₁ := (G₂.rot (k', ⟨0, hD₂⟩)).1 with hk0
  have hk0k' : DartAdj G₂ k₀ k' := dartAdj_symm G₂ ⟨⟨0, hD₂⟩, hk0.symm⟩
  have hwithin : DartReaches (zigzag G₁ G₂) (v, k) (v, k₀) :=
    dartReaches_zigzag_within hD₂ G₁ G₂ v (hsqconn k k₀)
  obtain ⟨l, hcross⟩ := dartAdj_zigzag_cross hD₂ G₁ G₂ v hk0k'
  rw [hk'] at hcross
  exact ⟨l, Relation.TransGen.tail hwithin hcross⟩

/-- **Base-vertex walks.**  A positive-length `G₁`-walk `v → w` lifts to a zig-zag walk
`(v, k) → (w, l)` (for some final cloud label `l`), by chaining `dartReaches_zigzag_g1dart`
along each base dart of the walk. -/
theorem dartReaches_zigzag_baseWalk (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b)
    {v w : V₁} (h : DartReaches G₁ v w) (k : Fin D₁) :
    ∃ l : Fin D₁, DartReaches (zigzag G₁ G₂) (v, k) (w, l) := by
  induction h with
  | @single w hvw =>
    exact dartReaches_zigzag_g1dart hD₂ G₁ G₂ hsqconn hvw k
  | @tail x w _ hxw ih =>
    obtain ⟨l₁, hl₁⟩ := ih
    obtain ⟨l₂, hl₂⟩ := dartReaches_zigzag_g1dart hD₂ G₁ G₂ hsqconn hxw l₁
    exact ⟨l₂, Relation.TransGen.trans hl₁ hl₂⟩

/-- **Symmetry of `sq`-reachability.**  Since `DartAdj (sq G)` is symmetric
(`dartAdj_symm`), so is its transitive closure `DartReaches (sq G)`. -/
theorem dartReaches_sq_symm (G : RotationGraph V D) {x y : V}
    (h : DartReaches (sq G) x y) : DartReaches (sq G) y x := by
  induction h with
  | single hxy => exact Relation.TransGen.single (dartAdj_symm (sq G) hxy)
  | tail _ hlast ih => exact Relation.TransGen.head (dartAdj_symm (sq G) hlast) ih

/-- **Pushing an edge through a `sq`-walk.**  A `G`-edge `m → b` prepended to a `sq G`-walk
`b → y` is the same as a `sq G`-walk `m → p` followed by a single trailing `G`-edge
`p → y`: the leading edge pairs with the first edge of the walk into a `sq`-step, leaving
one unpaired edge at the far end. -/
theorem push_edge_through_sq (G : RotationGraph V D) {m b y : V}
    (he : DartAdj G m b) (h : DartReaches (sq G) b y) :
    ∃ p : V, DartReaches (sq G) m p ∧ DartAdj G p y := by
  induction h with
  | @single y hby =>
    -- `b → y` is one sq-dart `b → c → y`; pair `m → b → c` into a sq-step, trailing `c → y`.
    obtain ⟨c, hbc, hcy⟩ := (dartAdj_sq_iff G b y).mp hby
    exact ⟨c, Relation.TransGen.single ((dartAdj_sq_iff G m c).mpr ⟨b, he, hbc⟩), hcy⟩
  | @tail x y _ hlast ih =>
    -- `b → x` handled by IH (sq m→p, edge p→x); now extend by sq-dart `x → y` = `x→c→y`.
    obtain ⟨p, hmp, hpx⟩ := ih
    obtain ⟨c, hxc, hcy⟩ := (dartAdj_sq_iff G x y).mp hlast
    -- pair trailing `p → x` with `x → c` into a sq-step `p → c`; new trailing edge `c → y`.
    exact ⟨c, Relation.TransGen.tail hmp ((dartAdj_sq_iff G p c).mpr ⟨x, hpx, hxc⟩), hcy⟩

/-- **Parity closing from an odd loop.**  If `G`-reachability `a → b` holds and the target
`b` lies on an odd closed walk (an even `sq`-walk `b → y`, a single `G`-edge `y → z`, and an
even `sq`-walk `z → b`), then the *even* `sq`-reachability `a → b` also holds: the parity
lemma reduces to a pending single edge `m → b`, which is pushed through the walk `b → y`
(`push_edge_through_sq`) and paired with the edge `y → z`. -/
theorem sqReaches_of_reaches_oddLoop (G : RotationGraph V D) {a b : V}
    (hab : DartReaches G a b)
    (hloop : ∃ y z : V, DartReaches (sq G) b y ∧ DartAdj G y z ∧ DartReaches (sq G) z b) :
    DartReaches (sq G) a b := by
  obtain ⟨y, z, hby, hyz, hzb⟩ := hloop
  rcases dartReaches_sq_parity G hab with hsq | ⟨m, hm, hmb⟩
  · exact hsq
  · -- pending single edge `m → b`.  Push it through `b → y` (sq), pairing into sq to `p`
    -- with trailing edge `p → y`; pair `p → y` with `y → z` into a sq-step `p → z`.
    obtain ⟨p, hmp, hpy⟩ := push_edge_through_sq G hmb hby
    have hsqpz : DartReaches (sq G) p z :=
      Relation.TransGen.single ((dartAdj_sq_iff G p z).mpr ⟨y, hpy, hyz⟩)
    -- assemble `m → p → z → b`, then prepend `a → m` if present.
    have hmb' : DartReaches (sq G) m b :=
      Relation.TransGen.trans (Relation.TransGen.trans hmp hsqpz) hzb
    rcases hm with rfl | hwalk
    · exact hmb'
    · exact Relation.TransGen.trans hwalk hmb'

/-- **Odd closed walk through every zig-zag vertex** (the RVW non-bipartiteness witness).
A `G₁`-self-loop at the base vertex `b_v` (edge-label `f`) gives a single zig-zag dart that
*stays* at `b_v` (move the cloud label to a `G₂`-neighbour `k₀` of `f`, apply the base
self-loop, step the cloud).  Bracketing this single dart with two even within-cloud `sq`-walks
realises an odd closed walk `b →(sq) y →(edge) z →(sq) b`. -/
theorem oddLoop_zigzag (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hself₁ : HasSelfLoops G₁)
    (hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b)
    (b : V₁ × Fin D₁) :
    ∃ y z : V₁ × Fin D₁,
      DartReaches (sq (zigzag G₁ G₂)) b y ∧
        DartAdj (zigzag G₁ G₂) y z ∧
          DartReaches (sq (zigzag G₁ G₂)) z b := by
  obtain ⟨b_v, b_k⟩ := b
  -- a G₁-self-loop at `b_v`, edge-label `f`
  obtain ⟨f, hf⟩ := hself₁ b_v
  -- a G₂-neighbour `k₀` of `f`
  set k₀ : Fin D₁ := (G₂.rot (f, ⟨0, hD₂⟩)).1 with hk0
  have hk0f : DartAdj G₂ k₀ f := dartAdj_symm G₂ ⟨⟨0, hD₂⟩, hk0.symm⟩
  -- the lone within-vertex dart at `b_v`: cross dart along the self-loop edge `f`
  obtain ⟨l, hcross⟩ := dartAdj_zigzag_cross hD₂ G₁ G₂ b_v hk0f
  rw [hf] at hcross
  refine ⟨(b_v, k₀), (b_v, l), ?_, hcross, ?_⟩
  · exact dartReaches_sq_zigzag_within hD₂ G₁ G₂ b_v (hsqconn b_k k₀)
  · exact dartReaches_sq_zigzag_within hD₂ G₁ G₂ b_v (hsqconn l b_k)

/-- **The zig-zag product preserves the parity / `sq`-connectivity property** (RVW
§3.1 non-bipartiteness).

If the first factor `G₁` has self-loops at every vertex and the second factor `G₂` is
connected and has self-loops (as the base graph `H` does in the family),
then `zigzag G₁ G₂` satisfies `SqConnPreserved`: every zig-zag walk lifts to a square walk.
Each `G₁`-self-loop yields an odd closed walk through every vertex (`oddLoop_zigzag`), which
removes the parity obstruction via `sqReaches_of_reaches_oddLoop`. -/
theorem sqConnPreserved_zigzag (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hself₁ : HasSelfLoops G₁) (hself₂ : HasSelfLoops G₂)
    (hconn₂ : (toConstraintGraph G₂).adjCountMatrix.IsIrreducible) :
    SqConnPreserved (zigzag G₁ G₂) := by
  -- `sq G₂` is strongly connected on cloud labels (`G₂` connected, with self-loops).
  rw [isIrreducible_iff_dartReaches] at hconn₂
  have hsqconn : ∀ a b : Fin D₁, DartReaches (sq G₂) a b := fun a b =>
    sqConnPreserved_of_hasSelfLoops G₂ hself₂ a b (hconn₂ a b)
  intro a b hab
  exact sqReaches_of_reaches_oddLoop (zigzag G₁ G₂) hab
    (oddLoop_zigzag hD₂ G₁ G₂ hself₁ hsqconn b)

/-- **The zig-zag product preserves strong dart-connectivity** (RVW §3.1).

If the first factor `G₁` is connected and the second factor `G₂` is connected with
self-loops, then the zig-zag product `zigzag G₁ G₂` is connected: any vertex `(v, k)` reaches
any `(w, l)` by moving across clouds via `G₁`-base steps and within clouds via `G₂`-steps.

The proof assembles three pieces: (i)
within-cloud reachability `(v,k) → (v,k')` for all `k, k'` (`dartReaches_zigzag_within`,
from `sq G₂`-connectivity, which uses the self-loops of `G₂`); (ii) base-vertex walks
`(v,k) → (w,·)` along a `G₁`-walk (`dartReaches_zigzag_baseWalk`); and (iii) a final
within-cloud step to land at the requested `(w, l)`. -/
theorem dartReaches_zigzag_of_forall (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hself₂ : HasSelfLoops G₂)
    (h₁ : ∀ a b : V₁, DartReaches G₁ a b)
    (h₂ : ∀ a b : Fin D₁, DartReaches G₂ a b)
    (a b : V₁ × Fin D₁) :
    DartReaches (zigzag G₁ G₂) a b := by
  obtain ⟨v, k⟩ := a
  obtain ⟨w, l⟩ := b
  -- `sq G₂` is strongly connected on cloud labels: `G₂`-walks lift to `sq G₂`-walks
  -- because `G₂` has self-loops.
  have hsqconn : ∀ x y : Fin D₁, DartReaches (sq G₂) x y := fun x y =>
    sqConnPreserved_of_hasSelfLoops G₂ hself₂ x y (h₂ x y)
  -- walk the base vertex `v → w`, landing at some cloud label `l₀`
  obtain ⟨l₀, hbase⟩ := dartReaches_zigzag_baseWalk hD₂ G₁ G₂ hsqconn (h₁ v w) k
  -- then fix the cloud label `l₀ → l` within the cloud at `w`
  have hfix : DartReaches (zigzag G₁ G₂) (w, l₀) (w, l) :=
    dartReaches_zigzag_within hD₂ G₁ G₂ w (hsqconn l₀ l)
  exact Relation.TransGen.trans hbase hfix

/-- **Connectivity of `zigzag G₁ G₂`, matrix form**, from connectivity of both factors, the
second factor `G₂` also having self-loops (in the family this is the base graph `H`). -/
theorem isIrreducible_zigzag_of_isIrreducible (hD₂ : 0 < D₂)
    (G₁ : RotationGraph V₁ D₁) (G₂ : RotationGraph (Fin D₁) D₂)
    (hself₂ : HasSelfLoops G₂)
    (h₁ : (toConstraintGraph G₁).adjCountMatrix.IsIrreducible)
    (h₂ : (toConstraintGraph G₂).adjCountMatrix.IsIrreducible) :
    (toConstraintGraph (zigzag G₁ G₂)).adjCountMatrix.IsIrreducible := by
  rw [isIrreducible_iff_dartReaches] at h₁ h₂ ⊢
  exact dartReaches_zigzag_of_forall hD₂ G₁ G₂ hself₂ h₁ h₂

/-! ## Connectivity of every `Gfam H t`

We assume two hypotheses on the base graph `H`:
* `hHirr` — `H` is connected (its converted adjacency matrix is irreducible);
* `hHself` — `H` has a self-loop at every vertex (needed so that *squaring* `H` preserves
  connectivity).

The induction proves the joint statement "`Gfam H t` is connected **and** satisfies the
parity property `SqConnPreserved` (squaring it preserves connectivity)":
* `Gfam H 0 = sq H`: connected by `isIrreducible_sq_of_isIrreducible` (using
  `sqConnPreserved_of_hasSelfLoops hHself`), and `SqConnPreserved (sq H)` holds because
  `sq H` always has self-loops (`hasSelfLoops_sq`).
* `Gfam H (t+1) = zigzag (sq (Gfam H t)) H`: `sq (Gfam H t)` is connected by
  `isIrreducible_sq_of_isIrreducible` (using `SqConnPreserved (Gfam H t)` from the induction
  hypothesis), so the zig-zag is connected by `isIrreducible_zigzag_of_isIrreducible` (with
  `hHirr`); and `SqConnPreserved` of the zig-zag holds by `sqConnPreserved_zigzag` (the
  self-loops of its first factor `sq (Gfam H t)` make it non-bipartite). -/

section FamilyConnectivity

variable {D : ℕ}

/-- **Joint connectivity + parity invariant for the RVW family.**  For every recursion
level `t`, `Gfam H t` is connected and satisfies `SqConnPreserved` (squaring it preserves
connectivity), provided the base graph `H` is itself connected (`hHirr`) and has self-loops
(`hHself`), with `D ≥ 1`. -/
theorem isIrreducible_and_sqConnPreserved_Gfam (hD : 0 < D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D)
    (hHirr : (toConstraintGraph H).adjCountMatrix.IsIrreducible)
    (hHself : HasSelfLoops H) (t : ℕ) :
    (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible ∧
      SqConnPreserved (Gfam H t) := by
  have hdd : 0 < D * D := Nat.mul_pos hD hD
  induction t with
  | zero =>
    rw [Gfam_zero]
    refine ⟨isIrreducible_sq_of_isIrreducible H (sqConnPreserved_of_hasSelfLoops H hHself)
      hHirr, sqConnPreserved_of_hasSelfLoops (sq H) (hasSelfLoops_sq hD H)⟩
  | succ t IH =>
    obtain ⟨hirr_t, hsqcp_t⟩ := IH
    rw [Gfam_succ]
    -- `sq (Gfam H t)` is connected (by `SqConnPreserved (Gfam H t)`) and has self-loops.
    have hsq_irr : (toConstraintGraph (sq (Gfam H t))).adjCountMatrix.IsIrreducible :=
      isIrreducible_sq_of_isIrreducible (Gfam H t) hsqcp_t hirr_t
    have hsq_self : HasSelfLoops (sq (Gfam H t)) := hasSelfLoops_sq hdd (Gfam H t)
    refine ⟨?_, ?_⟩
    · -- zig-zag of two connected graphs is connected.  Here the first factor
      -- `sq (Gfam H t)` has degree `(D*D)*(D*D)` and the second factor `H` has degree `D`.
      exact isIrreducible_zigzag_of_isIrreducible hD (sq (Gfam H t)) H hHself hsq_irr hHirr
    · -- the zig-zag satisfies `SqConnPreserved` because its first factor has self-loops.
      exact sqConnPreserved_zigzag hD (sq (Gfam H t)) H hsq_self hHself hHirr

/-- **Connectivity of the RVW family.**  For `D ≥ 1`, every member `Gfam H t` of the RVW
family has an irreducible converted adjacency matrix (the connectivity hypothesis `hirr` of
`edgeExpansion_Gfam_ge`), provided the base graph `H` is connected and has self-loops
(`hHirr`, `hHself`). -/
theorem isIrreducible_Gfam (hD : 0 < D)
    (H : RotationGraph (Fin ((D * D) * (D * D))) D)
    (hHirr : (toConstraintGraph H).adjCountMatrix.IsIrreducible)
    (hHself : HasSelfLoops H) (t : ℕ) :
    (toConstraintGraph (Gfam H t)).adjCountMatrix.IsIrreducible :=
  (isIrreducible_and_sqConnPreserved_Gfam hD H hHirr hHself t).1

end FamilyConnectivity

end Expanders.ZigZag
