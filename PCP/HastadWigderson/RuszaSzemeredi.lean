import PCP.HastadWigderson.ImprovedAnalysis
import Mathlib.Combinatorics.Additive.AP.Three.Behrend

/-!
# Theorem 3.7 (Ruzsa–Szemerédi): the explicit construction

This file gives the explicit Ruzsa–Szemerédi bipartite graph construction from Appendix A of
Håstad–Wigderson (HW), "Simple analysis of graph tests for linearity and PCP". Given a
3-AP-free set `A ⊆ {0, …, n−1}`, it constructs a bipartite graph on `6n` vertices which is the
union of `n` induced matchings, each of size `|A|`.

Vertex encoding: `Fin (6n)`, with left vertices `a + (i+1) < 2n` and right vertices
`a + 2(i+1) + 3n ≥ 3n + 2`. The two sides are therefore disjoint as natural numbers, so every
edge goes from a left vertex to a right vertex.

* `rsLeftVertex`, `rsRightVertex`: the vertex maps.
* `rsMatching A i`: the `i`-th matching `M_i`.
* `rsGraph A`: the union `G(A) = ⋃ᵢ M_i`.
* `rsMatching_isInduced`: each `M_i` is induced in `G(A)`.
* `ruszaSzemerediOfThreeAPFree`: the construction as a `RuszaSzemeredi (6n)` decomposition.

Combined with mathlib's `Behrend.roth_lower_bound`, this gives matchings of size at least
`n · exp(-4√log n) = n^{1-o(1)}`, as required by HW Theorem 3.7 (`exists_ruszaSzemeredi`).
`hwTheorem38` applies the Theorem 3.2 bound to this graph. -/

namespace PCP.HastadWigderson
section
namespace RuszaSzemeredi

open PCP.HastadWigderson.GraphTest
open PCP.HastadWigderson.ImprovedAnalysis

open scoped BigOperators

variable {n : ℕ}

/-- Left vertex `a + (i.val + 1)` cast into `Fin (6n)`.

For `a < n` and `i : Fin n`: `a + i.val + 1 ≤ (n-1) + (n-1) + 1 = 2n - 1 < 6n`. -/
def rsLeftVertex (a : ℕ) (ha : a < n) (i : Fin n) : Fin (6 * n) :=
  ⟨a + i.val + 1, by
    have hi : i.val < n := i.isLt
    omega⟩

/-- Right vertex `a + 2(i.val + 1) + 3n` cast into `Fin (6n)`.

For `a < n` and `i : Fin n`: `a + 2*(i+1) + 3n ≤ (n-1) + 2n + 3n = 6n - 1 < 6n`. -/
def rsRightVertex (a : ℕ) (ha : a < n) (i : Fin n) : Fin (6 * n) :=
  ⟨a + 2 * (i.val + 1) + 3 * n, by
    have hi : i.val < n := i.isLt
    omega⟩

/-- The `i`-th matching `M_i = {(a + (i+1), a + 2(i+1) + 3n) : a ∈ A}`. -/
def rsMatching (A : Finset ℕ) (hA : ∀ a ∈ A, a < n) (i : Fin n) :
    Finset (Fin (6 * n) × Fin (6 * n)) :=
  A.attach.image (fun a =>
    (rsLeftVertex a.val (hA a.val a.property) i,
     rsRightVertex a.val (hA a.val a.property) i))

/-- The Ruzsa–Szemerédi graph `G(A) = ⋃ᵢ M_i`. -/
def rsGraph (A : Finset ℕ) (hA : ∀ a ∈ A, a < n) :
    Finset (Fin (6 * n) × Fin (6 * n)) :=
  (Finset.univ : Finset (Fin n)).biUnion (rsMatching A hA)

/-! ### Structural lemmas about the vertex casts. -/

@[simp]
lemma rsLeftVertex_val (a : ℕ) (ha : a < n) (i : Fin n) :
    (rsLeftVertex a ha i).val = a + i.val + 1 := rfl

@[simp]
lemma rsRightVertex_val (a : ℕ) (ha : a < n) (i : Fin n) :
    (rsRightVertex a ha i).val = a + 2 * (i.val + 1) + 3 * n := rfl

/-- Right vertices land in `{3n+2, …, 6n−1}` (so disjoint from left). -/
lemma rsRightVertex_ge (a : ℕ) (ha : a < n) (i : Fin n) :
    3 * n + 2 ≤ (rsRightVertex a ha i).val := by
  simp [rsRightVertex_val]
  have : 1 ≤ i.val + 1 := Nat.one_le_iff_ne_zero.mpr (by omega)
  omega

/-- Left vertices stay in `{1, …, 2n−1}`. -/
lemma rsLeftVertex_lt_two_n (a : ℕ) (ha : a < n) (i : Fin n) :
    (rsLeftVertex a ha i).val < 2 * n := by
  simp [rsLeftVertex_val]
  have hi : i.val < n := i.isLt
  omega

/-- Left vertices are disjoint from right vertices (as natural-number values). -/
lemma rsLeftVertex_val_ne_rsRightVertex_val
    (a a' : ℕ) (ha : a < n) (ha' : a' < n) (i i' : Fin n) :
    (rsLeftVertex a ha i).val ≠ (rsRightVertex a' ha' i').val := by
  have hL := rsLeftVertex_lt_two_n a ha i
  have hR := rsRightVertex_ge a' ha' i'
  omega

/-! ### Left/right vertex injectivity from edge identification. -/

/-- Two left vertices coincide iff `a + i = b + j`. -/
lemma rsLeftVertex_eq_iff (a b : ℕ) (ha : a < n) (hb : b < n) (i j : Fin n) :
    rsLeftVertex a ha i = rsLeftVertex b hb j ↔ a + i.val = b + j.val := by
  simp only [Fin.ext_iff, rsLeftVertex_val]
  omega

/-- Two right vertices coincide iff `a + 2(i + 1) = b + 2(j + 1)`. -/
lemma rsRightVertex_eq_iff (a b : ℕ) (ha : a < n) (hb : b < n) (i j : Fin n) :
    rsRightVertex a ha i = rsRightVertex b hb j ↔
      a + 2 * (i.val + 1) = b + 2 * (j.val + 1) := by
  simp only [Fin.ext_iff, rsRightVertex_val]
  omega

/-! ### Membership in the matchings and in the graph -/

/-- Membership in `rsMatching` characterized in terms of `a ∈ A`. -/
lemma mem_rsMatching {A : Finset ℕ} {hA : ∀ a ∈ A, a < n} {i : Fin n}
    {e : Fin (6 * n) × Fin (6 * n)} :
    e ∈ rsMatching A hA i ↔
      ∃ a, ∃ ha : a ∈ A,
        e = (rsLeftVertex a (hA a ha) i, rsRightVertex a (hA a ha) i) := by
  classical
  unfold rsMatching
  simp only [Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
  constructor
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h.symm⟩
  · rintro ⟨a, ha, h⟩; exact ⟨a, ha, h.symm⟩

/-- Membership in `rsGraph`. -/
lemma mem_rsGraph {A : Finset ℕ} {hA : ∀ a ∈ A, a < n}
    {e : Fin (6 * n) × Fin (6 * n)} :
    e ∈ rsGraph A hA ↔ ∃ i : Fin n, e ∈ rsMatching A hA i := by
  unfold rsGraph
  simp [Finset.mem_biUnion]

/-! ### From edge recovery to `(a, i)` identification

Given an edge `(L, R) ∈ rsGraph` where `L = rsLeftVertex a _ i_L` and
`R = rsRightVertex b _ i_R` (for `a, b ∈ A` and `i_L, i_R : Fin n`),
membership `(L, R) ∈ rsMatching A hA i_R` forces specific arithmetic
relations among `a, b, i_L, i_R`. -/

/-- If `(L, R) ∈ rsMatching A hA j` and `L = rsLeftVertex a _ i_L`,
`R = rsRightVertex b _ i_R`, then the `a, b, i_L, i_R, j` satisfy the
arithmetic constraints `a + i_L + 1 = c + j + 1` and
`b + 2*(i_R + 1) = c + 2*(j + 1)` for some `c ∈ A`. -/
lemma rsMatching_arith_constraints
    {A : Finset ℕ} {hA : ∀ a ∈ A, a < n} {i_L i_R j : Fin n}
    {a b : ℕ} (ha : a ∈ A) (hb : b ∈ A)
    (h_edge : (rsLeftVertex a (hA a ha) i_L,
              rsRightVertex b (hA b hb) i_R) ∈ rsMatching A hA j) :
    ∃ c ∈ A,
      a + i_L.val + 1 = c + j.val + 1 ∧
      b + 2 * (i_R.val + 1) = c + 2 * (j.val + 1) := by
  classical
  rw [mem_rsMatching] at h_edge
  obtain ⟨c, hc, h_eq⟩ := h_edge
  have h_L := Prod.mk.inj h_eq |>.1
  have h_R := Prod.mk.inj h_eq |>.2
  rw [rsLeftVertex_eq_iff] at h_L
  rw [rsRightVertex_eq_iff] at h_R
  exact ⟨c, hc, by omega, by omega⟩

/-! ### The matching `M_i` is induced in `G(A)`

This is the combinatorial claim of HW Theorem 3.7 (Appendix A.1): if `A` is 3-AP-free, then for
each `i` the matching `M_i` is induced in `G(A) = ⋃ⱼ M_j`, that is, an edge of `G(A)` with both
endpoints among the vertices of `M_i` lies in `M_i`. The proof uses the 3-AP-free property
of `A`. -/

/-- An edge in `rsGraph` whose endpoints are both `M_i`-vertices must
itself be in `M_i`.  Proven using the 3-AP-free property of `A`.

Setup: from `(left a i, right b i) ∈ M_j`, we have c ∈ A with
`a + i + 1 = c + j + 1` and `b + 2(i+1) = c + 2(j+1)`.  Subtracting
twice-h1 from h2 gives `c = 2a - b` (over ℤ), i.e., `b + c = 2a`.
This is the 3-AP relation: `b + c = a + a`.  Applying ThreeAPFree
(with the triple `(b, a, c)`) gives `b = a`.  Then from h1, `c = a`,
and so `j = i`. -/
lemma edge_in_Mi_of_endpoints_in_Mi_vertices
    {A : Finset ℕ} {hA : ∀ a ∈ A, a < n}
    (hA_no3AP : ThreeAPFree (A : Set ℕ))
    {i : Fin n} {e : Fin (6 * n) × Fin (6 * n)} (he_in_G : e ∈ rsGraph A hA)
    {a : ℕ} (ha_in_A : a ∈ A) (h_e1 : e.1 = rsLeftVertex a (hA a ha_in_A) i)
    {b : ℕ} (hb_in_A : b ∈ A) (h_e2 : e.2 = rsRightVertex b (hA b hb_in_A) i) :
    e ∈ rsMatching A hA i := by
  classical
  rw [mem_rsGraph] at he_in_G
  obtain ⟨j, hj⟩ := he_in_G
  have h_eq_pair : e = (rsLeftVertex a (hA a ha_in_A) i,
                       rsRightVertex b (hA b hb_in_A) i) :=
    Prod.ext h_e1 h_e2
  rw [h_eq_pair] at hj
  have ⟨c, hc, h1, h2⟩ := rsMatching_arith_constraints ha_in_A hb_in_A hj
  -- Derive c = 2a - b (over ℤ), giving b + c = a + a (the 3-AP relation).
  have h_three_ap : b + c = a + a := by omega
  -- ThreeAPFree A applied to (b, a, c): b + c = a + a → b = a.
  have hb_eq_a : b = a := hA_no3AP hb_in_A ha_in_A hc h_three_ap
  -- With `b = a`, the 3-AP relation gives `c = a`.
  have hc_eq_a : c = a := by omega
  -- From h1 (with hc_eq_a): a + i + 1 = a + j + 1, so i.val = j.val.
  have hij_val : i.val = j.val := by omega
  have hij : i = j := Fin.ext hij_val
  rw [h_eq_pair, mem_rsMatching]
  refine ⟨a, ha_in_A, ?_⟩
  refine Prod.ext rfl ?_
  apply Fin.ext
  simp [rsRightVertex_val]
  omega

/-- Distinct edges of `rsMatching A hA i` have four pairwise distinct endpoints. -/
lemma rsMatching_vertex_disjoint
    {A : Finset ℕ} {hA : ∀ a ∈ A, a < n} (i : Fin n)
    {e e' : Fin (6 * n) × Fin (6 * n)}
    (he : e ∈ rsMatching A hA i) (he' : e' ∈ rsMatching A hA i)
    (h_ne : e ≠ e') :
    e.1 ≠ e'.1 ∧ e.1 ≠ e'.2 ∧ e.2 ≠ e'.1 ∧ e.2 ≠ e'.2 := by
  classical
  rw [mem_rsMatching] at he he'
  obtain ⟨a, ha, h_e_eq⟩ := he
  obtain ⟨b, hb, h_e'_eq⟩ := he'
  subst h_e_eq
  subst h_e'_eq
  have h_ab_ne : a ≠ b := by
    intro hab
    apply h_ne
    congr 1
    · -- rsLeftVertex a _ i = rsLeftVertex b _ i
      apply Fin.ext
      simp [rsLeftVertex_val, hab]
    · -- rsRightVertex a _ i = rsRightVertex b _ i
      apply Fin.ext
      simp [rsRightVertex_val, hab]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- left a i ≠ left b i
    intro h
    have hval : (rsLeftVertex a (hA a ha) i).val = (rsLeftVertex b (hA b hb) i).val :=
      congrArg Fin.val h
    rw [rsLeftVertex_val, rsLeftVertex_val] at hval
    exact h_ab_ne (by omega)
  · -- left a i ≠ right b i (across left/right)
    intro h
    apply rsLeftVertex_val_ne_rsRightVertex_val a b (hA a ha) (hA b hb) i i
    exact congrArg Fin.val h
  · -- right a i ≠ left b i
    intro h
    apply rsLeftVertex_val_ne_rsRightVertex_val b a (hA b hb) (hA a ha) i i
    exact (congrArg Fin.val h).symm
  · -- right a i ≠ right b i
    intro h
    have hval : (rsRightVertex a (hA a ha) i).val = (rsRightVertex b (hA b hb) i).val :=
      congrArg Fin.val h
    rw [rsRightVertex_val, rsRightVertex_val] at hval
    exact h_ab_ne (by omega)

/-- **Theorem 3.7 (Ruzsa–Szemerédi induced matching property).** Each
`M_i` is an induced matching of `G(A)` when `A` is 3-AP-free. -/
theorem rsMatching_isInduced
    {A : Finset ℕ} {hA : ∀ a ∈ A, a < n}
    (hA_no3AP : ThreeAPFree (A : Set ℕ)) (i : Fin n) :
    InducedMatching (rsGraph A hA) (rsMatching A hA i) := by
  classical
  refine ⟨?_, ?_, ?_⟩
  · -- M_i ⊆ G(A)
    intro e he
    rw [mem_rsGraph]
    exact ⟨i, he⟩
  · -- vertex_disjoint: distinct edges in M_i have all 4 endpoints distinct.
    intro e he e' he' h_ne
    exact rsMatching_vertex_disjoint i he he' h_ne
  · -- induced: any edge in G(A) with both endpoints in V_{M_i} must be in M_i.
    intro e he_in_G he_not_in_Mi ⟨h_e1_in_VM, h_e2_in_VM⟩
    obtain ⟨e_a, h_ea_in_Mi, h_e1_eq⟩ := h_e1_in_VM
    obtain ⟨e_b, h_eb_in_Mi, h_e2_eq⟩ := h_e2_in_VM
    rw [mem_rsMatching] at h_ea_in_Mi h_eb_in_Mi
    obtain ⟨a, ha, h_eq_a⟩ := h_ea_in_Mi
    obtain ⟨b, hb, h_eq_b⟩ := h_eb_in_Mi
    subst h_eq_a
    subst h_eq_b
    have he_in_G' := he_in_G
    rw [mem_rsGraph] at he_in_G'
    obtain ⟨j, hj⟩ := he_in_G'
    rw [mem_rsMatching] at hj
    obtain ⟨c, hc, h_e_eq⟩ := hj
    have h_e1_val : e.1.val = c + j.val + 1 := by
      rw [h_e_eq]; rfl
    have h_e2_val : e.2.val = c + 2 * (j.val + 1) + 3 * n := by
      rw [h_e_eq]; rfl
    have hc_lt : c < n := hA c hc
    have hj_lt : j.val < n := j.isLt
    have hi_lt : i.val < n := i.isLt
    have ha_lt : a < n := hA a ha
    have hb_lt : b < n := hA b hb
    -- Left vertices are `< 2n` and right vertices `≥ 3n + 2`: of the four cases for the
    -- endpoints of `e`, only (left, right) is consistent.
    rcases h_e1_eq with h_e1_L | h_e1_R
    · -- e.1 = (left a i, right a i).1 = rsLeftVertex a (hA a ha) i.
      have h_e1_val_L : e.1.val = a + i.val + 1 := by
        rw [h_e1_L]; rfl
      rcases h_e2_eq with h_e2_L | h_e2_R
      · -- e.2 = (left b i, right b i).1 = rsLeftVertex b (hA b hb) i.
        -- But e.2 = right vertex of M_j, so e.2.val ≥ 3n+2.
        -- And e.2.val = b + i + 1 < 2n.  Contradiction.
        have h_e2_val_L : e.2.val = b + i.val + 1 := by
          rw [h_e2_L]; rfl
        omega
      · -- e.2 = (left b i, right b i).2 = rsRightVertex b (hA b hb) i.
        -- This case is `edge_in_Mi_of_endpoints_in_Mi_vertices`.
        apply he_not_in_Mi
        have h_e1_clean : e.1 = rsLeftVertex a (hA a ha) i := h_e1_L
        have h_e2_clean : e.2 = rsRightVertex b (hA b hb) i := h_e2_R
        exact edge_in_Mi_of_endpoints_in_Mi_vertices hA_no3AP he_in_G
          ha h_e1_clean hb h_e2_clean
    · -- e.1 = (left a i, right a i).2 = rsRightVertex a (hA a ha) i.
      -- e.1.val ≥ 3n + 2 (right vertex bound).  But e.1.val = c + j + 1 < 2n.  Contradiction.
      have h_e1_val_R : e.1.val = a + 2 * (i.val + 1) + 3 * n := by
        rw [h_e1_R]; rfl
      omega

/-! ### Matching sizes and pairwise disjointness -/

/-- The matching `M_i` has cardinality `|A|`. -/
lemma rsMatching_card {A : Finset ℕ} {hA : ∀ a ∈ A, a < n} (i : Fin n) :
    (rsMatching A hA i).card = A.card := by
  classical
  unfold rsMatching
  rw [Finset.card_image_of_injective _ ?_]
  · rw [Finset.card_attach]
  · -- Injectivity on A.attach.
    intro a a' h
    have hval : (rsLeftVertex a.val (hA a.val a.property) i).val =
                 (rsLeftVertex a'.val (hA a'.val a'.property) i).val :=
      congrArg (·.val) (Prod.ext_iff.mp h).1
    rw [rsLeftVertex_val, rsLeftVertex_val] at hval
    apply Subtype.ext
    omega

/-- Distinct matchings are disjoint:  `M_i ∩ M_j = ∅` for `i ≠ j`. -/
lemma rsMatching_disjoint
    {A : Finset ℕ} {hA : ∀ a ∈ A, a < n} {i j : Fin n} (hij : i ≠ j) :
    Disjoint (rsMatching A hA i) (rsMatching A hA j) := by
  classical
  rw [Finset.disjoint_left]
  intro e hei hej
  rw [mem_rsMatching] at hei hej
  obtain ⟨a, ha, h_e_eq_i⟩ := hei
  obtain ⟨b, hb, h_e_eq_j⟩ := hej
  rw [h_e_eq_i] at h_e_eq_j
  have h_L := (Prod.ext_iff.mp h_e_eq_j).1
  have h_R := (Prod.ext_iff.mp h_e_eq_j).2
  have h_L_val := congrArg Fin.val h_L
  have h_R_val := congrArg Fin.val h_R
  rw [rsLeftVertex_val, rsLeftVertex_val] at h_L_val
  rw [rsRightVertex_val, rsRightVertex_val] at h_R_val
  -- From h_L_val: a + i + 1 = b + j + 1, so a - b = j - i.
  -- From h_R_val: a + 2(i+1) = b + 2(j+1), so a - b = 2(j - i).
  -- Therefore j - i = 2(j - i), so j - i = 0, so i = j.  Contradiction.
  apply hij
  apply Fin.ext
  omega

/-- The union of all matchings equals `rsGraph A hA`. -/
lemma rsGraph_eq_biUnion {A : Finset ℕ} (hA : ∀ a ∈ A, a < n) :
    rsGraph A hA =
      (Finset.univ : Finset (Fin n)).biUnion (rsMatching A hA) := rfl

/-! ### No-self-loop and antisymmetry for `rsGraph` -/

/-- The `rsGraph` has no self-loops:  every edge has distinct endpoints
(left vertex `< 2n` while right vertex `≥ 3n + 2`). -/
lemma rsGraph_no_self_loop {A : Finset ℕ} {hA : ∀ a ∈ A, a < n}
    (e : Fin (6 * n) × Fin (6 * n)) (he : e ∈ rsGraph A hA) :
    e.1 ≠ e.2 := by
  classical
  rw [mem_rsGraph] at he
  obtain ⟨j, hj⟩ := he
  rw [mem_rsMatching] at hj
  obtain ⟨a, ha, h_eq⟩ := hj
  rw [h_eq]
  intro h
  have hval : (rsLeftVertex a (hA a ha) j).val = (rsRightVertex a (hA a ha) j).val :=
    congrArg Fin.val h
  exact rsLeftVertex_val_ne_rsRightVertex_val a a (hA a ha) (hA a ha) j j hval

/-- The `rsGraph` is antisymmetric:  if `(x, y) ∈ rsGraph`, then `(y, x) ∉ rsGraph`. -/
lemma rsGraph_antisymm {A : Finset ℕ} {hA : ∀ a ∈ A, a < n}
    (e : Fin (6 * n) × Fin (6 * n)) (he : e ∈ rsGraph A hA) :
    (e.2, e.1) ∉ rsGraph A hA := by
  classical
  intro he'
  rw [mem_rsGraph] at he he'
  obtain ⟨j, hj⟩ := he
  obtain ⟨j', hj'⟩ := he'
  rw [mem_rsMatching] at hj hj'
  obtain ⟨a, ha, h_eq⟩ := hj
  obtain ⟨b, hb, h_eq'⟩ := hj'
  -- From h_eq: e = (left a j, right a j).
  -- From h_eq': (e.2, e.1) = (left b j', right b j').
  -- So e.2 = left b j' (val < 2n) and e.1 = right b j' (val ≥ 3n + 2).
  -- But e.1 = left a j (val < 2n).  Contradiction.
  have h_e1_left : e.1 = rsLeftVertex a (hA a ha) j := by
    rw [h_eq]
  have h_e1_right : e.1 = rsRightVertex b (hA b hb) j' := by
    rw [show e.1 = (e.2, e.1).2 from rfl, h_eq']
  have h_val_eq : (rsLeftVertex a (hA a ha) j).val =
      (rsRightVertex b (hA b hb) j').val :=
    congrArg Fin.val (h_e1_left.symm.trans h_e1_right)
  exact rsLeftVertex_val_ne_rsRightVertex_val a b (hA a ha) (hA b hb) j j' h_val_eq

/-! ### The construction as a `RuszaSzemeredi (6 * n)` decomposition -/

/-- **Theorem 3.7 (construction).** For a 3-AP-free set `A ⊆ {0,…,n−1}`, the
Ruzsa–Szemerédi graph on `6n` vertices: the union of `n` induced matchings, each of size
`|A|`. -/
noncomputable def ruszaSzemerediOfThreeAPFree
    (A : Finset ℕ) (hA : ∀ a ∈ A, a < n) (hA_no3AP : ThreeAPFree (A : Set ℕ)) :
    RuszaSzemeredi (6 * n) where
  E := rsGraph A hA
  t := n
  r := A.card
  M := rsMatching A hA
  M_subset_E := by
    intro i e he
    rw [mem_rsGraph]
    exact ⟨i, he⟩
  M_card := rsMatching_card
  matchings_partition_E := by
    refine ⟨rsGraph_eq_biUnion hA, ?_⟩
    intros i j hij
    exact rsMatching_disjoint hij
  M_isInduced := rsMatching_isInduced hA_no3AP

/-! ### Combination with Behrend's bound

By Behrend's construction, `rothNumberNat n ≥ n · exp(-4√log n)` for every `n`
(`Behrend.roth_lower_bound`). This gives a 3-AP-free set in `{0,…,n−1}` of nearly linear size
(`rothNumberNat_spec`), and with `ruszaSzemerediOfThreeAPFree` a Ruzsa–Szemerédi graph with
matchings of size `n^{1-o(1)}`. -/

/-- **HW Theorem 3.7.** For every `n`, there exists a Ruzsa–Szemerédi
decomposition on `6n` vertices with `n` matchings whose common size is at least the Behrend
bound `n · exp(-4√log n)`. -/
theorem exists_ruszaSzemeredi (n : ℕ) :
    ∃ (rs : RuszaSzemeredi (6 * n)),
      rs.t = n ∧
      ((n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log n)) ≤ rs.r) := by
  classical
  -- Extract a 3-AP-free set via mathlib's rothNumberNat_spec.
  obtain ⟨A, hA_subset, hA_card, hA_no3AP⟩ := rothNumberNat_spec n
  -- A ⊆ Finset.range n, so all elements < n.
  have hA_lt : ∀ a ∈ A, a < n := fun a ha =>
    Finset.mem_range.mp (hA_subset ha)
  -- Build the RS instance.
  refine ⟨ruszaSzemerediOfThreeAPFree A hA_lt hA_no3AP, rfl, ?_⟩
  -- Size bound from Behrend.
  have h_behrend := Behrend.roth_lower_bound (N := n)
  rw [show (ruszaSzemerediOfThreeAPFree A hA_lt hA_no3AP).r = A.card from rfl]
  rw [hA_card]
  exact h_behrend

/-! ### Theorem 3.8 on the Ruzsa–Szemerédi graph

Theorem 3.8 of the paper combines Theorem 3.7 (a graph `G(A)` that is the union of `t = n`
induced matchings of size `r = |A| ≥ n^{1-o(1)}`) with Lemma 3.6 (which bounds the graph-test
acceptance for such graphs). `hwTheorem38` below proves only the Theorem 3.2 bound
`(1/2)^|E| + d(f)` on this graph; the Lemma 3.6 bound for an arbitrary decomposition is
`ImprovedAnalysis.hwTheorem38_matching_form`. -/

open PCP.HastadWigderson.GraphTest

/-- **Theorem 3.8 (Theorem 3.2 bound).** For every `±1`-valued `f` whose Fourier coefficients
all have absolute value at most `d`, there exists a Ruzsa–Szemerédi decomposition on `6n`
vertices with `t = n` and `r ≥ n · exp(-4√log n)` whose graph-test acceptance for `f` is at
most `(1/2)^|E| + d`. -/
theorem hwTheorem38 (n : ℕ) {α : Type*} [Fintype α] [DecidableEq α]
    (f : Boolean.Cube.Ω α → ℝ) {d : ℝ}
    (hf_pm : ∀ x, f x * f x = 1)
    (hf_dist : ∀ S, |Boolean.Cube.fhat f S| ≤ d) :
    ∃ rs : RuszaSzemeredi (6 * n),
      rs.t = n ∧
      ((n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log n)) ≤ rs.r) ∧
      graphTestAcceptance rs.E f ≤ (1 : ℝ) / 2 ^ rs.E.card + d := by
  classical
  -- Extract a 3-AP-free set via mathlib's `rothNumberNat_spec`.
  obtain ⟨A, hA_subset, hA_card, hA_no3AP⟩ := rothNumberNat_spec n
  have hA_lt : ∀ a ∈ A, a < n := fun a ha =>
    Finset.mem_range.mp (hA_subset ha)
  refine ⟨ruszaSzemerediOfThreeAPFree A hA_lt hA_no3AP, rfl, ?_, ?_⟩
  · -- Size bound from Behrend.
    have h_behrend := Behrend.roth_lower_bound (N := n)
    show (n : ℝ) * Real.exp (-4 * Real.sqrt (Real.log n)) ≤
        ((ruszaSzemerediOfThreeAPFree A hA_lt hA_no3AP).r : ℝ)
    rw [show (ruszaSzemerediOfThreeAPFree A hA_lt hA_no3AP).r = A.card from rfl]
    rw [hA_card]
    exact h_behrend
  · -- Apply the basic Theorem 3.2 bound via `graphTestAcceptance_le`.
    show graphTestAcceptance (rsGraph A hA_lt) f ≤
        (1 : ℝ) / 2 ^ (rsGraph A hA_lt).card + d
    exact graphTestAcceptance_le (rsGraph A hA_lt)
      (fun e he => rsGraph_no_self_loop e he)
      (fun e he => rsGraph_antisymm e he)
      f hf_dist hf_pm

end RuszaSzemeredi
end
end PCP.HastadWigderson
