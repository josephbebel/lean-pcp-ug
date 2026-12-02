import Slice.BKM.Exact.TranspositionEnergy
import Slice.BKM.Exact.GapBridge

/-!
# Degree-one projections and stability from a spectral-gap estimate
-/

namespace Slice.BKM.Exact

open UniqueGames UniqueGames.RichGames UniqueGames
open scoped BigOperators Classical

noncomputable section

set_option maxHeartbeats 1000000

/-- Orient an ordered pair of distinct points increasingly. -/
def sortPair {N : ℕ} (i j : Fin N) : Fin N × Fin N := if i < j then (i, j) else (j, i)

/-- Select an ordering of a pair by a Boolean. -/
def pickPair {N : ℕ} (s : Bool) (p : Fin N × Fin N) : Fin N × Fin N :=
  if s then p else (p.2, p.1)

lemma mem_appendixDisjointSource_iff {N : ℕ}
    {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N} :
    z ∈ appendixDisjointSource N ↔
      z.1.1 < z.1.2 ∧ z.2.1 < z.2.2 ∧ appendixDisjointPair z.1 z.2 := by
  classical
  constructor
  · intro hz
    rw [appendixDisjointSource, Finset.mem_sigma] at hz
    obtain ⟨h1, h2⟩ := hz
    rw [appendixTranspositionPairs, Finset.mem_filter] at h1
    rw [Finset.mem_filter, appendixTranspositionPairs, Finset.mem_filter] at h2
    exact ⟨h1.2, h2.1.2, h2.2⟩
  · rintro ⟨h1, h2, h3⟩
    rw [appendixDisjointSource, Finset.mem_sigma]
    refine ⟨?_, ?_⟩
    · rw [appendixTranspositionPairs, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, h1⟩
    · rw [Finset.mem_filter, appendixTranspositionPairs, Finset.mem_filter]
      exact ⟨⟨Finset.mem_univ _, h2⟩, h3⟩

lemma sortPair_cases {N : ℕ} (i j : Fin N) : sortPair i j = (i, j) ∨ sortPair i j = (j, i) := by
  unfold sortPair; split
  · exact Or.inl rfl
  · exact Or.inr rfl

lemma pickPair_cases {N : ℕ} (s : Bool) (p : Fin N × Fin N) :
    pickPair s p = p ∨ pickPair s p = (p.2, p.1) := by
  cases s
  · exact Or.inr rfl
  · exact Or.inl rfl

lemma sortPair_fst_lt_snd {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    (sortPair i j).1 < (sortPair i j).2 := by
  unfold sortPair
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [h']
  · simp [asymm h', h']

lemma sortPair_pickPair {N : ℕ} {a b : Fin N} (hab : a < b) (s : Bool) :
    sortPair (pickPair s (a, b)).1 (pickPair s (a, b)).2 = (a, b) := by
  cases s
  · simp [pickPair, sortPair, asymm hab]
  · simp [pickPair, sortPair, hab]

lemma decide_lt_pickPair {N : ℕ} {a b : Fin N} (hab : a < b) (s : Bool) :
    decide ((pickPair s (a, b)).1 < (pickPair s (a, b)).2) = s := by
  cases s
  · simp [pickPair, asymm hab]
  · simp [pickPair, hab]

lemma pickPair_sortPair {N : ℕ} {i j : Fin N} (h : i ≠ j) :
    pickPair (decide (i < j)) (sortPair i j) = (i, j) := by
  rcases lt_or_gt_of_ne h with h' | h'
  · simp [pickPair, sortPair, h']
  · simp [pickPair, sortPair, asymm h']

/-- Splitting an ordered disjoint transposition pair into its canonical representative and the
two orientation bits. -/
def disjointSourceEquiv (N : ℕ) :
    ({z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N // z ∈ appendixDisjointSource N} ×
      Bool × Bool) ≃ Slice.BKM.Gap.DisjointTransPair N where
  toFun q :=
    ⟨((pickPair q.2.1 q.1.1.1).1, (pickPair q.2.1 q.1.1.1).2,
      (pickPair q.2.2 q.1.1.2).1, (pickPair q.2.2 q.1.1.2).2), by
      obtain ⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hz⟩ := q.1
      obtain ⟨hab, hcd, hac, had, hbc, hbd⟩ := mem_appendixDisjointSource_iff.mp hz
      have hab' : a ≠ b := ne_of_lt hab
      have hcd' : c ≠ d := ne_of_lt hcd
      rcases pickPair_cases q.2.1 (a, b) with h1 | h1 <;>
        rcases pickPair_cases q.2.2 (c, d) with h2 | h2 <;>
          refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
            simp_all [Ne.symm, ne_comm] ⟩
  invFun p :=
    (⟨⟨sortPair p.1.1 p.1.2.1, sortPair p.1.2.2.1 p.1.2.2.2⟩, by
      obtain ⟨hij, hkl, hik, hil, hjk, hjl⟩ := p.2
      refine mem_appendixDisjointSource_iff.mpr
        ⟨sortPair_fst_lt_snd hij, sortPair_fst_lt_snd hkl, ?_⟩
      rcases sortPair_cases p.1.1 p.1.2.1 with h1 | h1 <;>
        rcases sortPair_cases p.1.2.2.1 p.1.2.2.2 with h2 | h2 <;>
          refine ⟨?_, ?_, ?_, ?_⟩ <;>
            simp_all [Ne.symm] ⟩,
      decide (p.1.1 < p.1.2.1), decide (p.1.2.2.1 < p.1.2.2.2))
  left_inv := by
    rintro ⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hz⟩, s, t⟩
    obtain ⟨hab, hcd, _, _, _, _⟩ := mem_appendixDisjointSource_iff.mp hz
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · apply Subtype.ext
      have h1 : sortPair (pickPair s (a, b)).1 (pickPair s (a, b)).2 = (a, b) :=
        sortPair_pickPair hab s
      have h2 : sortPair (pickPair t (c, d)).1 (pickPair t (c, d)).2 = (c, d) :=
        sortPair_pickPair hcd t
      exact Sigma.ext h1 (heq_of_eq h2)
    · exact decide_lt_pickPair hab s
    · exact decide_lt_pickPair hcd t
  right_inv := by
    rintro ⟨⟨i, j, k, l⟩, hij, hkl, _, _, _, _⟩
    apply Subtype.ext
    have h1 := pickPair_sortPair hij
    have h2 := pickPair_sortPair hkl
    simp only [Prod.ext_iff] at h1 h2
    exact Prod.ext h1.1 (Prod.ext h1.2 (Prod.ext h2.1 h2.2))

@[simp] lemma disjointSourceEquiv_apply (N : ℕ)
    (q : {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N // z ∈ appendixDisjointSource N} ×
      Bool × Bool) :
    (disjointSourceEquiv N q).1 =
      ((pickPair q.2.1 q.1.1.1).1, (pickPair q.2.1 q.1.1.1).2,
        (pickPair q.2.2 q.1.1.2).1, (pickPair q.2.2 q.1.1.2).2) := rfl

lemma disjointSecondDeriv_comm_left {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ)
    (i j k l : Fin (wordLen n)) (x : LongCodePoint 3 (wordLen n)) :
    disjointSecondDeriv h j i k l x = disjointSecondDeriv h i j k l x := by
  unfold disjointSecondDeriv
  rw [swapCoords_comm j i, swapCoords_comm j i]

lemma disjointSecondDeriv_comm_right {n : ℕ} (h : LongCodePoint 3 (wordLen n) → ℝ)
    (i j k l : Fin (wordLen n)) (x : LongCodePoint 3 (wordLen n)) :
    disjointSecondDeriv h i j l k x = disjointSecondDeriv h i j k l x := by
  unfold disjointSecondDeriv
  rw [swapCoords_comm l k]

/-- Averaging a pairwise-symmetric weight over the canonical disjoint transposition pairs is the
same as averaging it over `Slice.BKM.Gap`'s ordered ones: the forgetful map is exactly
`4`-to-`1`. -/
lemma avgOn_appendixDisjointSource_eq_avg_dtp {N : ℕ}
    (G : Fin N × Fin N → Fin N × Fin N → ℝ)
    (hsym1 : ∀ p q, G (p.2, p.1) q = G p q)
    (hsym2 : ∀ p q, G p (q.2, q.1) = G p q) :
    Probability.avgOn (appendixDisjointSource N) (fun z => G z.1 z.2) =
      Probability.avg (fun p : Slice.BKM.Gap.DisjointTransPair N =>
        G (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2)) := by
  classical
  set A := {z : Sigma fun _ : Fin N × Fin N => Fin N × Fin N // z ∈ appendixDisjointSource N}
    with hA
  set F : Slice.BKM.Gap.DisjointTransPair N → ℝ :=
    fun p => G (p.1.1, p.1.2.1) (p.1.2.2.1, p.1.2.2.2) with hF
  have hcomp : ∀ q : A × Bool × Bool,
      F (disjointSourceEquiv N q) = G q.1.1.1 q.1.1.2 := by
    rintro ⟨⟨⟨⟨a, b⟩, ⟨c, d⟩⟩, hz⟩, s, t⟩
    simp only [hF]
    rw [disjointSourceEquiv_apply]
    cases s <;> cases t <;>
      simp only [pickPair, ite_true, ite_false, Bool.false_eq_true] <;>
      first
        | rfl
        | rw [hsym1 (a, b) (c, d)]
        | rw [hsym2 (a, b) (c, d)]
        | rw [hsym1 (a, b) ((c, d).2, (c, d).1), hsym2 (a, b) (c, d)]
  have hEq := Probability.avg_equiv (disjointSourceEquiv N) F
  rw [← hEq]
  rw [avgOn_eq_avg_subtype]
  by_cases hne : Nonempty A
  · have hBne : Nonempty (Bool × Bool) := ⟨(true, true)⟩
    have hsplit :
        Probability.avg (fun q : A × Bool × Bool => F (disjointSourceEquiv N q)) =
          Probability.avg (fun z : A => Probability.avg (fun _ : Bool × Bool => G z.1.1 z.1.2)) := by
      rw [← Probability.avg_prod_eq_avg_avg (fun (z : A) (_ : Bool × Bool) => G z.1.1 z.1.2)]
      exact congrArg Probability.avg (funext hcomp)
    rw [hsplit]
    apply congrArg Probability.avg
    funext z
    unfold Probability.avg
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have hcard : (Fintype.card (Bool × Bool) : ℝ) ≠ 0 := by
      simp [Fintype.card_prod]
    field_simp
  · have hAempty : IsEmpty A := not_nonempty_iff.mp hne
    have hDempty : IsEmpty (A × Bool × Bool) := by
      exact ⟨fun q => hAempty.elim q.1⟩
    have h1 : Probability.avg (fun z : A => G z.1.1 z.1.2) = 0 := by
      unfold Probability.avg
      simp [Finset.univ_eq_empty]
    have h2 : Probability.avg (fun q : A × Bool × Bool => F (disjointSourceEquiv N q)) = 0 := by
      unfold Probability.avg
      simp [Finset.univ_eq_empty]
    rw [h1, h2]

/-- The appendix comparison between the disjoint derivative energy and the triangle energy: for
`n ≥ 2`, the average over canonical disjoint transposition pairs `(i<j, k<l)` of
`E_{x ∈ V_n}[(disjointSecondDeriv h i j k l x)²]` is at most `16 · E_{C}[(Bh)(C)²]`, where
`disjointSecondDeriv h i j k l x = h(x) - h(x^{ij}) - h(x^{kl}) + h(x^{ij,kl})`. In the notes
the proof goes through the four-triangle trade, a four-term square inequality and the uniform
triangle reindex; here it follows from the ordered-pair estimate
`gap_disjointDeriv_le_triangle_energy` by the `4`-to-`1` reindex. The kernel identity `padded_tradeIdentity` is the zero-energy case. -/
lemma appendix_bkm_disjoint_derivative_le_triangle_energy
    (n : ℕ) (hn : 2 ≤ n)
    (h : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (appendixDisjointSource (wordLen n))
        (fun z => Probability.avgOn (multislice n) (fun x =>
          (disjointSecondDeriv h z.1.1 z.1.2 z.2.1 z.2.2 x) ^ 2)) ≤
      16 * Probability.avgOn (triangleSet n) (fun C => (B n h C) ^ 2) := by
  have hre := avgOn_appendixDisjointSource_eq_avg_dtp (N := wordLen n)
    (fun p q => Probability.avgOn (multislice n) (fun x =>
      (disjointSecondDeriv h p.1 p.2 q.1 q.2 x) ^ 2))
    (by
      intro p q
      exact congrArg (Probability.avgOn (multislice n))
        (funext fun x => by rw [disjointSecondDeriv_comm_left]))
    (by
      intro p q
      exact congrArg (Probability.avgOn (multislice n))
        (funext fun x => by rw [disjointSecondDeriv_comm_right]))
  rw [hre]
  exact gap_disjointDeriv_le_triangle_energy n hn h

/-- The finite vertex space of the balanced BKM multislice. -/
abbrev Vertex (n : ℕ) := {x : LongCodePoint 3 (wordLen n) // x ∈ multislice n}

/-- A centered coordinate-color indicator on the vertex space. -/
def centeredCoord (n : ℕ) (i : Fin (wordLen n)) (a : ZMod 3) : Vertex n → ℝ :=
  fun x => (if x.1 i = a then (1 : ℝ) else 0) - 1 / 3

/-- The centered degree-one subspace in the Euclidean function space on the vertices. -/
def centeredDegreeOneSubspace (n : ℕ) :
    Submodule ℝ (EuclideanSpace ℝ (Vertex n)) :=
  Submodule.span ℝ (Set.range fun p : Fin (wordLen n) × ZMod 3 =>
    WithLp.toLp 2 (centeredCoord n p.1 p.2))

/-- Orthogonal projection of an ambient function onto the centered degree-one space. -/
def centeredProjection (n : ℕ) (f : LongCodePoint 3 (wordLen n) → ℝ) : Vertex n → ℝ :=
  WithLp.ofLp
    ((centeredDegreeOneSubspace n).starProjection
      (WithLp.toLp 2 (fun x : Vertex n => f x.1)))

/-- The projection lies in the centered coordinate subspace. -/
theorem centeredProjection_mem (n : ℕ) (f : LongCodePoint 3 (wordLen n) → ℝ) :
    WithLp.toLp 2 (centeredProjection n f) ∈ centeredDegreeOneSubspace n := by
  exact (centeredDegreeOneSubspace n).starProjection_apply_mem
    (WithLp.toLp 2 (fun x : Vertex n => f x.1))

/-- The conditional mean of `f` given that coordinate `i` carries color `a`. -/
def condMean (n : ℕ) (i : Fin (wordLen n)) (a : ZMod 3)
    (f : LongCodePoint 3 (wordLen n) → ℝ) : ℝ :=
  Probability.avgOn ((multislice n).filter fun x => x i = a) f

/-- The centered degree-one part of `f`, namely its orthogonal projection onto the span of
centered coordinate-color indicators on the multislice. -/
def levelOnePart (n : ℕ) (f : LongCodePoint 3 (wordLen n) → ℝ) :
    LongCodePoint 3 (wordLen n) → ℝ :=
  fun x => if hx : x ∈ multislice n then centeredProjection n f ⟨x, hx⟩ else 0

/-- The degree-`> 1` residual `f_{>1} = f - E[f] - f_1`. -/
def levelGtOnePart (n : ℕ) (f : LongCodePoint 3 (wordLen n) → ℝ) :
    LongCodePoint 3 (wordLen n) → ℝ :=
  fun x => f x - Probability.avgOn (multislice n) f - levelOnePart n f x

lemma card_coord_fiber_eq_third (n : ℕ) (i : Fin (wordLen n)) (a : ZMod 3) :
    3 * ((multislice n).filter (fun x => x i = a)).card = (multislice n).card := by
  let s : Finset (Σ b : ZMod 3, LongCodePoint 3 (wordLen n)) :=
    (Finset.univ : Finset (ZMod 3)).sigma (fun b => dictatorClass n i b)
  let t : Finset (LongCodePoint 3 (wordLen n)) := multislice n
  have hbij : s.card = t.card := by
    refine Finset.card_bij' (s := s) (t := t)
      (fun p _ => p.2)
      (fun x _ => (⟨x i, x⟩ :
        Σ b : ZMod 3, LongCodePoint 3 (wordLen n))) ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨b, x⟩
      have hp' := Finset.mem_sigma.mp hp
      exact (Finset.mem_filter.mp hp'.2).1
    · intro x hx
      apply Finset.mem_sigma.mpr
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨hx, rfl⟩⟩
    · intro p hp
      rcases p with ⟨b, x⟩
      have hp' := Finset.mem_sigma.mp hp
      have hxi := (Finset.mem_filter.mp hp'.2).2
      apply Sigma.ext
      · exact hxi
      · rfl
    · intro x hx
      rfl
  have hsum :
      (∑ b : ZMod 3, (dictatorClass n i b).card) = (multislice n).card := by
    simpa [s, t] using hbij
  calc
    3 * ((multislice n).filter (fun x => x i = a)).card =
        ∑ b : ZMod 3, ((multislice n).filter (fun x => x i = a)).card := by
          simp
    _ = ∑ b : ZMod 3, (dictatorClass n i b).card := by
      apply Finset.sum_congr rfl
      intro b hb
      change (dictatorClass n i a).card = (dictatorClass n i b).card
      exact card_dictatorClass_eq i a b
    _ = (multislice n).card := hsum

lemma centeredCoord_sum_zero (n : ℕ) (i : Fin (wordLen n)) (a : ZMod 3) :
    (∑ x : Vertex n, centeredCoord n i a x) = 0 := by
  have hcard := card_coord_fiber_eq_third n i a
  have hcard_real :
      (3 : ℝ) * ((multislice n).filter (fun x => x i = a)).card =
        (multislice n).card := by
    exact_mod_cast hcard
  simp only [centeredCoord]
  rw [Finset.sum_coe_sort_eq_attach]
  rw [Finset.sum_sub_distrib]
  have hindicator :
      (∑ x ∈ (multislice n).attach,
          (if (x : LongCodePoint 3 (wordLen n)) i = a then (1 : ℝ) else 0)) =
        ∑ x ∈ multislice n, (if x i = a then (1 : ℝ) else 0) :=
    Finset.sum_attach (multislice n) (fun x => if x i = a then (1 : ℝ) else 0)
  have hconstant :
      (∑ x ∈ (multislice n).attach, (1 / 3 : ℝ)) =
        ∑ x ∈ multislice n, (1 / 3 : ℝ) :=
    Finset.sum_attach (multislice n) (fun _ => (1 / 3 : ℝ))
  rw [hindicator, hconstant]
  simp only [Finset.sum_boole, Finset.sum_const]
  rw [nsmul_eq_mul]
  nlinarith [hcard_real]

lemma centeredDegreeOneSubspace_sum_zero (n : ℕ)
    (v : EuclideanSpace ℝ (Vertex n))
    (hv : v ∈ centeredDegreeOneSubspace n) :
    ∑ x : Vertex n, (WithLp.ofLp v) x = 0 := by
  refine Submodule.span_induction
    (p := fun w _ => ∑ x : Vertex n, (WithLp.ofLp w) x = 0) ?_ ?_ ?_ ?_ hv
  · rintro w ⟨p, rfl⟩
    rcases p with ⟨i, a⟩
    simpa using centeredCoord_sum_zero n i a
  · simp
  · intro x y hx hy hxs hys
    simp only [WithLp.ofLp_add, Pi.add_apply]
    rw [Finset.sum_add_distrib, hxs, hys, add_zero]
  · intro c x hx hxs
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
    rw [← Finset.mul_sum, hxs, mul_zero]

lemma sum_vertex_restrict (n : ℕ) (f : LongCodePoint 3 (wordLen n) → ℝ) :
    (∑ x : Vertex n, f x.1) = ∑ x ∈ multislice n, f x := by
  rw [Finset.sum_coe_sort_eq_attach]
  exact Finset.sum_attach (multislice n) f

lemma avgOn_vertex_sum (n : ℕ) (f : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (multislice n) f =
      (∑ x : Vertex n, f x.1) / (multislice n).card := by
  have hne : (multislice n).card ≠ 0 := Nat.ne_of_gt (multislice_card_pos n)
  unfold Probability.avgOn
  simp only [dite_eq_right hne]
  rw [sum_vertex_restrict]

lemma degree_pos (n : ℕ) : 0 < degree n := by
  unfold degree
  exact pow_pos (Nat.choose_pos (by omega)) _

lemma T_add_on_vertex (n : ℕ) (f g : LongCodePoint 3 (wordLen n) → ℝ) :
    ∀ x ∈ multislice n, T n (fun y => f y + g y) x = T n f x + T n g x := by
  intro x hx
  have hne : (neighbors n x).card ≠ 0 := by
    rw [card_neighbors_eq_degree hx]
    exact Nat.ne_of_gt (degree_pos n)
  unfold T
  simp only [Probability.avgOn, dite_eq_right hne]
  rw [Finset.sum_add_distrib]
  ring

lemma T_smul_on_vertex (n : ℕ) (c : ℝ) (f : LongCodePoint 3 (wordLen n) → ℝ) :
    ∀ x ∈ multislice n, T n (fun y => c * f y) x = c * T n f x := by
  intro x hx
  have hne : (neighbors n x).card ≠ 0 := by
    rw [card_neighbors_eq_degree hx]
    exact Nat.ne_of_gt (degree_pos n)
  unfold T
  simp only [Probability.avgOn, dite_eq_right hne]
  rw [← Finset.mul_sum]
  ring

lemma T_const_on_vertex (n : ℕ) (c : ℝ) :
    ∀ x ∈ multislice n, T n (fun _ => c) x = c := by
  intro x hx
  have hne : (neighbors n x).card ≠ 0 := by
    rw [card_neighbors_eq_degree hx]
    exact Nat.ne_of_gt (degree_pos n)
  unfold T
  simp only [Probability.avgOn, dite_eq_right hne]
  simp only [Finset.sum_const]
  rw [card_neighbors_eq_degree hx, nsmul_eq_mul]
  have hdegree_ne : (degree n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (degree_pos n)
  field_simp [hdegree_ne]

lemma neighbor_sum_swap (n : ℕ) (h k : LongCodePoint 3 (wordLen n) → ℝ) :
    (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * k y) =
      ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h y * k x := by
  let s : Finset (Σ x : LongCodePoint 3 (wordLen n),
      LongCodePoint 3 (wordLen n)) :=
    (multislice n).sigma (fun x => neighbors n x)
  let t := s
  have hbij :
      (∑ p ∈ s, h p.1 * k p.2) =
        ∑ q ∈ t, h q.2 * k q.1 := by
    refine Finset.sum_bij'
      (s := s) (t := t)
      (i := fun p _ => (⟨p.2, p.1⟩ :
        Σ x : LongCodePoint 3 (wordLen n), LongCodePoint 3 (wordLen n)))
      (j := fun q _ => (⟨q.2, q.1⟩ :
        Σ x : LongCodePoint 3 (wordLen n), LongCodePoint 3 (wordLen n)))
      ?_ ?_ ?_ ?_ ?_
    · intro p hp
      rcases p with ⟨x, y⟩
      have hp' := Finset.mem_sigma.mp hp
      have hxy := mem_neighbors.mp hp'.2
      exact Finset.mem_sigma.mpr
        ⟨isBkmAdj_mem_multislice_right hxy,
          mem_neighbors.mpr (isBkmAdj_comm.mp hxy)⟩
    · intro q hq
      rcases q with ⟨x, y⟩
      have hq' := Finset.mem_sigma.mp hq
      have hxy := mem_neighbors.mp hq'.2
      exact Finset.mem_sigma.mpr
        ⟨isBkmAdj_mem_multislice_right hxy,
          mem_neighbors.mpr (isBkmAdj_comm.mp hxy)⟩
    · intro p hp
      rfl
    · intro q hq
      rfl
    · intro p hp
      rfl
  simpa [s, t, Finset.sum_sigma'] using hbij

lemma T_sum_formula (n : ℕ) (h : LongCodePoint 3 (wordLen n) → ℝ) :
    ∀ x ∈ multislice n,
      T n h x = (∑ y ∈ neighbors n x, h y) / (degree n : ℝ) := by
  intro x hx
  have hne : (neighbors n x).card ≠ 0 := by
    rw [card_neighbors_eq_degree hx]
    exact Nat.ne_of_gt (degree_pos n)
  unfold T
  simp only [Probability.avgOn, dite_eq_right hne]
  rw [card_neighbors_eq_degree hx]

lemma T_numerator_formula (n : ℕ) (h k : LongCodePoint 3 (wordLen n) → ℝ) :
    (∑ x ∈ multislice n, h x * T n k x) =
      (1 / (degree n : ℝ)) *
        ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * k y := by
  have hdegree_ne : (degree n : ℝ) ≠ 0 := by
    exact_mod_cast Nat.ne_of_gt (degree_pos n)
  calc
    (∑ x ∈ multislice n, h x * T n k x) =
        ∑ x ∈ multislice n,
          (1 / (degree n : ℝ)) *
            (∑ y ∈ neighbors n x, h x * k y) := by
      apply Finset.sum_congr rfl
      intro x hx
      rw [T_sum_formula n k x hx]
      field_simp [hdegree_ne]
      rw [Finset.mul_sum]
    _ = (1 / (degree n : ℝ)) *
        ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * k y := by
      rw [Finset.mul_sum]

lemma avgOn_mul_T_comm (n : ℕ) (h k : LongCodePoint 3 (wordLen n) → ℝ) :
    Probability.avgOn (multislice n) (fun x => h x * T n k x) =
      Probability.avgOn (multislice n) (fun x => k x * T n h x) := by
  have hVne : (multislice n).card ≠ 0 := Nat.ne_of_gt (multislice_card_pos n)
  have hnum1 := T_numerator_formula n h k
  have hnum2 := T_numerator_formula n k h
  have hswap := neighbor_sum_swap n h k
  have hswap' :
      (∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h x * k y) =
        ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, k x * h y := by
    calc
      _ = ∑ x ∈ multislice n, ∑ y ∈ neighbors n x, h y * k x := hswap
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x hx
        apply Finset.sum_congr rfl
        intro y hy
        ring
  unfold Probability.avgOn
  simp only [dite_eq_right hVne]
  rw [hnum1, hnum2, hswap']

lemma T_centeredDegreeOneSubspace (n : ℕ) (hn : 1 ≤ n)
    {v : EuclideanSpace ℝ (Vertex n)} (hv : v ∈ centeredDegreeOneSubspace n) :
    ∀ (x : LongCodePoint 3 (wordLen n)) (hx : x ∈ multislice n),
      T n (fun y =>
        if hy : y ∈ multislice n then (WithLp.ofLp v) ⟨y, hy⟩ else 0) x =
        (-1 / 2) * (WithLp.ofLp v) ⟨x, hx⟩ := by
  refine Submodule.span_induction (p := fun w _ =>
      ∀ (x : LongCodePoint 3 (wordLen n)) (hx : x ∈ multislice n),
        T n (fun y =>
          if hy : y ∈ multislice n then (WithLp.ofLp w) ⟨y, hy⟩ else 0) x =
          (-1 / 2) * (WithLp.ofLp w) ⟨x, hx⟩) ?_ ?_ ?_ ?_ hv
  · rintro w ⟨p, rfl⟩
    rcases p with ⟨i, a⟩
    intro x hx
    have heig := neighbor_coord_centered_eigen hn hx i a
    have hne : (neighbors n x).card ≠ 0 := by
      rw [card_neighbors_eq_degree hx]
      exact Nat.ne_of_gt (degree_pos n)
    have hsum :
        (∑ y ∈ neighbors n x,
            (if hy : y ∈ multislice n then
              (WithLp.ofLp (WithLp.toLp 2 (centeredCoord n i a))) ⟨y, hy⟩ else 0)) =
          ∑ y ∈ neighbors n x, coordIndicator i a y := by
      apply Finset.sum_congr rfl
      intro y hy
      have hymem := isBkmAdj_mem_multislice_right (mem_neighbors.mp hy)
      simp [hymem, centeredCoord, coordIndicator]
    have hTcongr :
        T n (fun y =>
          if hy : y ∈ multislice n then
            (WithLp.ofLp (WithLp.toLp 2 (centeredCoord n i a))) ⟨y, hy⟩ else 0) x =
          T n (coordIndicator i a) x := by
      unfold T
      simp only [Probability.avgOn, dite_eq_right hne]
      rw [hsum]
    calc
      T n (fun y =>
          if hy : y ∈ multislice n then
            (WithLp.ofLp (WithLp.toLp 2 (centeredCoord n i a))) ⟨y, hy⟩ else 0) x =
          T n (coordIndicator i a) x := hTcongr
      _ = (-1 / 2) * (WithLp.ofLp (WithLp.toLp 2 (centeredCoord n i a)))
          ⟨x, hx⟩ := by
        change T n (fun y => (if y i = a then (1 : ℝ) else 0) - 1 / 3) x =
          (-1 / 2) * ((if x i = a then (1 : ℝ) else 0) - 1 / 3)
        exact heig
  · intro x hx
    have hzero : T n (fun _ => (0 : ℝ)) x = 0 := by
      have hne : (neighbors n x).card ≠ 0 := by
        rw [card_neighbors_eq_degree hx]
        exact Nat.ne_of_gt (degree_pos n)
      unfold T
      simp only [Probability.avgOn, dite_eq_right hne]
      simp
    simpa using hzero
  · intro x y hx hy hxx hyy x' hx'
    let ex : LongCodePoint 3 (wordLen n) → ℝ := fun z =>
      if hz : z ∈ multislice n then (WithLp.ofLp x) ⟨z, hz⟩ else 0
    let ey : LongCodePoint 3 (wordLen n) → ℝ := fun z =>
      if hz : z ∈ multislice n then (WithLp.ofLp y) ⟨z, hz⟩ else 0
    let exy : LongCodePoint 3 (wordLen n) → ℝ := fun z =>
      if hz : z ∈ multislice n then (WithLp.ofLp (x + y)) ⟨z, hz⟩ else 0
    have hext : exy = ex + ey := by
      funext z
      dsimp [exy, ex, ey]
      by_cases hz : z ∈ multislice n
      · simp only [dite_eq_left hz]
      · simp only [dite_eq_right hz]
        ring
    have hadd : T n (ex + ey) x' = T n ex x' + T n ey x' := by
      rw [show ex + ey = (fun z => ex z + ey z) by rfl]
      exact T_add_on_vertex n ex ey x' hx'
    calc
      T n exy x' = T n (ex + ey) x' := by rw [hext]
      _ = T n ex x' + T n ey x' := hadd
      _ = (-1 / 2) * (WithLp.ofLp (x + y)) ⟨x', hx'⟩ := by
        rw [hxx x' hx', hyy x' hx']
        rw [WithLp.ofLp_add]
        simp only [Pi.add_apply]
        ring
  · intro c x hx hxx x' hx'
    let ex : LongCodePoint 3 (wordLen n) → ℝ := fun z =>
      if hz : z ∈ multislice n then (WithLp.ofLp x) ⟨z, hz⟩ else 0
    let ecx : LongCodePoint 3 (wordLen n) → ℝ := fun z =>
      if hz : z ∈ multislice n then (WithLp.ofLp (c • x)) ⟨z, hz⟩ else 0
    have hext : ecx = fun z => c * ex z := by
      funext z
      dsimp [ecx, ex]
      by_cases hz : z ∈ multislice n
      · simp only [dite_eq_left hz]
      · simp only [dite_eq_right hz]
        ring
    have hsmul : T n (fun z => c * ex z) x' = c * T n ex x' :=
      T_smul_on_vertex n c ex x' hx'
    calc
      T n ecx x' = T n (fun z => c * ex z) x' := by rw [hext]
      _ = c * T n ex x' := hsmul
      _ = (-1 / 2) * (WithLp.ofLp (c • x)) ⟨x', hx'⟩ := by
        rw [hxx x' hx']
        rw [WithLp.ofLp_smul]
        simp only [Pi.smul_apply, smul_eq_mul]
        ring

lemma centeredDegreeOneSubspace_one_orthogonal (n : ℕ) :
    WithLp.toLp 2 (fun _ : Vertex n => (1 : ℝ)) ∈
      (centeredDegreeOneSubspace n)ᗮ := by
  rw [Submodule.mem_orthogonal']
  intro v hv
  rw [PiLp.inner_apply]
  simpa using centeredDegreeOneSubspace_sum_zero n v hv

lemma levelGtOnePart_vector_eq (n : ℕ)
    (f : LongCodePoint 3 (wordLen n) → ℝ) :
    WithLp.toLp 2 (fun x : Vertex n => levelGtOnePart n f x.1) =
      WithLp.toLp 2 (fun x : Vertex n => f x.1) -
        Probability.avgOn (multislice n) f •
          WithLp.toLp 2 (fun _ : Vertex n => (1 : ℝ)) -
        centeredProjection n f := by
  ext x
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  simp [levelGtOnePart, levelOnePart, centeredProjection]

lemma levelGtOnePart_mem_orthogonal (n : ℕ)
    (f : LongCodePoint 3 (wordLen n) → ℝ) :
    WithLp.toLp 2 (fun x : Vertex n => levelGtOnePart n f x.1) ∈
      (centeredDegreeOneSubspace n)ᗮ := by
  have hv := Submodule.sub_starProjection_mem_orthogonal
    (K := centeredDegreeOneSubspace n)
    (WithLp.toLp 2 (fun x : Vertex n => f x.1))
  have hone := centeredDegreeOneSubspace_one_orthogonal n
  have hone' := (centeredDegreeOneSubspace n)ᗮ.smul_mem
    (Probability.avgOn (multislice n) f) hone
  have hsub := (centeredDegreeOneSubspace n)ᗮ.sub_mem hv hone'
  have hres :
      WithLp.toLp 2 (fun x : Vertex n => levelGtOnePart n f x.1) =
        WithLp.toLp 2 (fun x : Vertex n => f x.1) -
            (centeredDegreeOneSubspace n).starProjection
              (WithLp.toLp 2 (fun x : Vertex n => f x.1)) -
            Probability.avgOn (multislice n) f •
              WithLp.toLp 2 (fun _ : Vertex n => (1 : ℝ)) := by
    ext x
    simp only [WithLp.ofLp_sub, WithLp.ofLp_smul, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
    simp [levelGtOnePart, levelOnePart, centeredProjection]
    ring
  rw [hres]
  exact hsub

lemma levelOnePart_levelGtOnePart_eq_zero (n : ℕ)
    (f : LongCodePoint 3 (wordLen n) → ℝ) :
    levelOnePart n (levelGtOnePart n f) = 0 := by
  have hr := levelGtOnePart_mem_orthogonal n f
  have hrproj := (Submodule.starProjection_apply_eq_zero_iff
    (centeredDegreeOneSubspace n)).2 hr
  funext x
  by_cases hx : x ∈ multislice n
  · simp [levelOnePart, centeredProjection, hx, hrproj]
  · simp [levelOnePart, hx]

lemma finite_energy_expand {α : Type} [Fintype α]
    (μ : ℝ) (p r q : α → ℝ)
    (hp : ∑ x, p x = 0)
    (hr : ∑ x, r x = 0)
    (hq : ∑ x, q x = 0)
    (hpr : ∑ x, p x * r x = 0)
    (hpq : ∑ x, p x * q x = 0) :
    ∑ x, (μ + p x + r x) * (μ + (-1 / 2) * p x + q x) =
      (Fintype.card α : ℝ) * μ ^ 2 -
        (1 / 2) * (∑ x, p x ^ 2) + ∑ x, r x * q x := by
  have hμp : ∑ x, μ * ((-1 / 2) * p x) = 0 := by
    calc
      ∑ x, μ * ((-1 / 2) * p x) =
          μ * ∑ x, ((-1 / 2) * p x) := by rw [Finset.mul_sum]
      _ = μ * ((-1 / 2) * ∑ x, p x) := by rw [← Finset.mul_sum]
      _ = 0 := by rw [hp]; ring
  have hμq : ∑ x, μ * q x = 0 := by
    rw [← Finset.mul_sum, hq, mul_zero]
  have hpμ : ∑ x, p x * μ = 0 := by
    rw [← Finset.sum_mul, hp, zero_mul]
  have hp2 : ∑ x, p x * ((-1 / 2) * p x) =
      (-1 / 2) * ∑ x, p x ^ 2 := by
    calc
      ∑ x, p x * ((-1 / 2) * p x) =
          ∑ x, ((-1 / 2) * (p x * p x)) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = (-1 / 2) * ∑ x, (p x * p x) := by
        rw [Finset.mul_sum]
      _ = (-1 / 2) * ∑ x, p x ^ 2 := by
        apply congrArg (fun z : ℝ => (-1 / 2) * z)
        apply Finset.sum_congr rfl
        intro x hx
        ring
  have hrμ : ∑ x, r x * μ = 0 := by
    rw [← Finset.sum_mul, hr, zero_mul]
  have hrp : ∑ x, r x * ((-1 / 2) * p x) = 0 := by
    have hrp' : ∑ x, r x * p x = 0 := by
      calc
        ∑ x, r x * p x = ∑ x, p x * r x := by
          apply Finset.sum_congr rfl
          intro x hx
          ring
        _ = 0 := hpr
    calc
      ∑ x, r x * ((-1 / 2) * p x) =
          (-1 / 2) * ∑ x, (r x * p x) := by
            calc
              ∑ x, r x * ((-1 / 2) * p x) =
                  ∑ x, ((-1 / 2) * (r x * p x)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    ring
              _ = (-1 / 2) * ∑ x, (r x * p x) := by
                    rw [Finset.mul_sum]
      _ = 0 := by rw [hrp']; ring
  calc
    ∑ x, (μ + p x + r x) * (μ + (-1 / 2) * p x + q x) =
        ∑ x, (μ ^ 2 + μ * ((-1 / 2) * p x) + μ * q x +
          p x * μ + p x * ((-1 / 2) * p x) + p x * q x +
          r x * μ + r x * ((-1 / 2) * p x) + r x * q x) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
    _ = (∑ x, μ ^ 2) +
          (∑ x, μ * ((-1 / 2) * p x)) +
          (∑ x, μ * q x) +
          (∑ x, p x * μ) +
          (∑ x, p x * ((-1 / 2) * p x)) +
          (∑ x, p x * q x) +
          (∑ x, r x * μ) +
          (∑ x, r x * ((-1 / 2) * p x)) +
          (∑ x, r x * q x) := by
            simp_rw [Finset.sum_add_distrib]
            ring
    _ = (Fintype.card α : ℝ) * μ ^ 2 -
          (1 / 2) * (∑ x, p x ^ 2) + ∑ x, r x * q x := by
            rw [hμp, hμq, hpμ, hp2, hpq, hrμ, hrp]
            simp only [add_zero]
            rw [Finset.sum_const, nsmul_eq_mul]
            simp
            ring

lemma finite_square_expand {α : Type} [Fintype α]
    (μ : ℝ) (p r : α → ℝ)
    (hp : ∑ x, p x = 0)
    (hr : ∑ x, r x = 0)
    (hpr : ∑ x, p x * r x = 0) :
    ∑ x, (μ + p x + r x) ^ 2 =
      (Fintype.card α : ℝ) * μ ^ 2 + ∑ x, p x ^ 2 + ∑ x, r x ^ 2 := by
  have hμp : ∑ x, (2 * μ) * p x = 0 := by
    rw [← Finset.mul_sum, hp, mul_zero]
  have hμr : ∑ x, (2 * μ) * r x = 0 := by
    rw [← Finset.mul_sum, hr, mul_zero]
  have hpr2 : ∑ x, 2 * (p x * r x) = 0 := by
    rw [← Finset.mul_sum, hpr, mul_zero]
  calc
    ∑ x, (μ + p x + r x) ^ 2 =
        ∑ x, (μ ^ 2 + (2 * μ) * p x + (2 * μ) * r x +
          p x ^ 2 + 2 * (p x * r x) + r x ^ 2) := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
    _ = (∑ x, μ ^ 2) +
          (∑ x, (2 * μ) * p x) +
          (∑ x, (2 * μ) * r x) +
          (∑ x, p x ^ 2) +
          (∑ x, 2 * (p x * r x)) +
          (∑ x, r x ^ 2) := by
            simp_rw [Finset.sum_add_distrib]
            ring
    _ = (Fintype.card α : ℝ) * μ ^ 2 + ∑ x, p x ^ 2 + ∑ x, r x ^ 2 := by
            rw [hμp, hμr, hpr2]
            simp only [add_zero]
            rw [Finset.sum_const, nsmul_eq_mul]
            simp

lemma levelOnePart_T_eigen (n : ℕ) (hn : 1 ≤ n)
    (f : LongCodePoint 3 (wordLen n) → ℝ) :
    ∀ x ∈ multislice n,
      T n (levelOnePart n f) x = (-1 / 2) * levelOnePart n f x := by
  have hpaction := T_centeredDegreeOneSubspace n hn
    (v := WithLp.toLp 2 (centeredProjection n f))
    (centeredProjection_mem n f)
  have hp_ext :
      (fun y => if hy : y ∈ multislice n then
        (WithLp.ofLp (WithLp.toLp 2 (centeredProjection n f))) ⟨y, hy⟩ else 0) =
        levelOnePart n f := by
    funext y
    by_cases hy : y ∈ multislice n
    · simp [levelOnePart, hy]
    · simp [levelOnePart, hy]
  intro x hx
  have h := hpaction x hx
  rw [hp_ext] at h
  simpa [levelOnePart, hx] using h

/-- **Conditional robust theorem.** Suppose `⟨h, T_n h⟩ ≥ (-1/2 + γ) ‖h‖²` for every `h` with
zero mean and zero `levelOnePart` (`hgap`). Then every `A ⊆ V_n`, with `f = 1_A` and
`μ = measure n A`, satisfies `⟨f, T_n f⟩ ≥ μ(3μ-1)/2 + γ ‖f_{>1}‖₂²`, all norms and pairings being
uniform averages over `V_n`. -/
theorem robust_theorem_of_spectral_gap (n : ℕ) (hn : 1 ≤ n) (γ : ℝ)
    (hgap : ∀ h : LongCodePoint 3 (wordLen n) → ℝ,
        Probability.avgOn (multislice n) h = 0 → levelOnePart n h = 0 →
        Probability.avgOn (multislice n) (fun x => h x * T n h x)
          ≥ (-1 / 2 + γ) * Probability.avgOn (multislice n) (fun x => (h x) ^ 2))
    (A : Finset (LongCodePoint 3 (wordLen n)))
    (hA : A ⊆ multislice n) :
    Probability.avgOn (multislice n) (fun x =>
        (if x ∈ A then (1 : ℝ) else 0) * T n (fun y => if y ∈ A then (1 : ℝ) else 0) x)
      ≥ measure n A * (3 * measure n A - 1) / 2
        + γ * Probability.avgOn (multislice n)
            (fun x => (levelGtOnePart n (fun y => if y ∈ A then (1 : ℝ) else 0) x) ^ 2) := by
  let f : LongCodePoint 3 (wordLen n) → ℝ := fun y => if y ∈ A then 1 else 0
  let μ : ℝ := Probability.avgOn (multislice n) f
  let p : LongCodePoint 3 (wordLen n) → ℝ := levelOnePart n f
  let r : LongCodePoint 3 (wordLen n) → ℝ := levelGtOnePart n f
  have hVne : (multislice n).card ≠ 0 := Nat.ne_of_gt (multislice_card_pos n)
  have hAfilter : (multislice n).filter (fun x => x ∈ A) = A := by
    ext x
    simp only [Finset.mem_filter]
    constructor
    · intro hx
      exact hx.2
    · intro hx
      exact ⟨hA hx, hx⟩
  have hsum_indicator :
      ∑ x ∈ multislice n, f x = (A.card : ℝ) := by
    dsimp [f]
    simp only [Finset.sum_boole]
    rw [hAfilter]
  have hAmean : Probability.avgOn (multislice n) f = measure n A := by
    unfold Probability.avgOn
    simp only [dite_eq_right hVne]
    rw [hsum_indicator]
    rfl
  have hpsum : ∑ x : Vertex n, p x.1 = 0 := by
    have hpsum' := centeredDegreeOneSubspace_sum_zero n
      (WithLp.toLp 2 (centeredProjection n f)) (centeredProjection_mem n f)
    calc
      ∑ x : Vertex n, p x.1 =
          ∑ x : Vertex n, centeredProjection n f x := by
            apply Finset.sum_congr rfl
            intro x hx
            simp [p, levelOnePart, x.property]
      _ = 0 := by
        simpa using hpsum'
  have hpavg : Probability.avgOn (multislice n) p = 0 := by
    rw [avgOn_vertex_sum n p, hpsum]
    simp
  have hsumf :
      ∑ x : Vertex n, f x.1 = (multislice n).card * μ := by
    have hcardR : ((multislice n).card : ℝ) ≠ 0 := by
      exact_mod_cast hVne
    calc
      ∑ x : Vertex n, f x.1 =
          Probability.avgOn (multislice n) f * (multislice n).card := by
            rw [avgOn_vertex_sum n f]
            field_simp [hcardR]
      _ = μ * (multislice n).card := by rfl
      _ = (multislice n).card * μ := by ring
  have hrsum : ∑ x : Vertex n, r x.1 = 0 := by
    calc
      ∑ x : Vertex n, r x.1 =
          ∑ x : Vertex n, (f x.1 - μ - p x.1) := by
            apply Finset.sum_congr rfl
            intro x hx
            simp [r, levelGtOnePart, μ, p]
      _ = (∑ x : Vertex n, f x.1) -
          (∑ x : Vertex n, μ) - (∑ x : Vertex n, p x.1) := by
            rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib]
      _ = 0 := by
            rw [hsumf, hpsum]
            simp only [Finset.sum_const, nsmul_eq_mul]
            rw [Finset.card_univ]
            simp only [Fintype.card_coe]
            ring
  have hprsum : ∑ x : Vertex n, p x.1 * r x.1 = 0 := by
    have hinner := Submodule.inner_right_of_mem_orthogonal
      (K := centeredDegreeOneSubspace n)
      (centeredProjection_mem n f) (levelGtOnePart_mem_orthogonal n f)
    rw [PiLp.inner_apply] at hinner
    calc
      ∑ x : Vertex n, p x.1 * r x.1 =
          ∑ x : Vertex n, r x.1 * p x.1 := by
            apply Finset.sum_congr rfl
            intro x hx
            ring
      _ = 0 := by
        simpa [p, levelOnePart, centeredProjection, r, levelGtOnePart] using hinner
  have hdecomp (x : Vertex n) :
      f x.1 = μ + p x.1 + r x.1 := by
    simp [p, r, levelGtOnePart, μ]
  have hpeigen : ∀ x ∈ multislice n,
      T n p x = (-1 / 2) * p x := by
    intro x hx
    simpa [p] using levelOnePart_T_eigen n hn f x hx
  have hTdecomp (x : Vertex n) :
      T n f x.1 = μ + (-1 / 2) * p x.1 + T n r x.1 := by
    have hne : (neighbors n x.1).card ≠ 0 := by
      rw [card_neighbors_eq_degree x.property]
      exact Nat.ne_of_gt (degree_pos n)
    have hsum :
        T n f x.1 = T n (fun y => μ + p y + r y) x.1 := by
      unfold T
      simp only [Probability.avgOn, dite_eq_right hne]
      congr 1
      apply Finset.sum_congr rfl
      intro y hy
      have hy' : y ∈ multislice n :=
        isBkmAdj_mem_multislice_right (mem_neighbors.mp hy)
      exact hdecomp ⟨y, hy'⟩
    calc
      T n f x.1 = T n (fun y => μ + p y + r y) x.1 := hsum
      _ = T n (fun y => μ + p y) x.1 + T n r x.1 := by
        simpa only [Pi.add_apply] using
          T_add_on_vertex n (fun y => μ + p y) r x.1 x.property
      _ = T n (fun _ => μ) x.1 + T n p x.1 + T n r x.1 := by
        rw [T_add_on_vertex n (fun _ => μ) p x.1 x.property]
      _ = μ + (-1 / 2) * p x.1 + T n r x.1 := by
        rw [T_const_on_vertex n μ x.1 x.property, hpeigen x.1 x.property]
  have hravg : Probability.avgOn (multislice n) r = 0 := by
    rw [avgOn_vertex_sum n r, hrsum]
    simp
  have hcardR : ((multislice n).card : ℝ) ≠ 0 := by
    exact_mod_cast hVne
  have hqsum : ∑ x : Vertex n, T n r x.1 = 0 := by
    have hcomm := avgOn_mul_T_comm n
      (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ)) r
    rw [avgOn_vertex_sum n (fun x =>
      (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ)) x * T n r x),
      avgOn_vertex_sum n (fun x =>
        r x * T n (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ)) x)] at hcomm
    field_simp [hcardR] at hcomm
    calc
      ∑ x : Vertex n, T n r x.1 =
          ∑ x : Vertex n, r x.1 *
            T n (fun _ : LongCodePoint 3 (wordLen n) => (1 : ℝ)) x.1 := hcomm
      _ = ∑ x : Vertex n, r x.1 := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [T_const_on_vertex n 1 x.1 x.property]
            ring
      _ = 0 := hrsum
  have hpqsum : ∑ x : Vertex n, p x.1 * T n r x.1 = 0 := by
    have hcomm := avgOn_mul_T_comm n p r
    rw [avgOn_vertex_sum n (fun x => p x * T n r x),
      avgOn_vertex_sum n (fun x => r x * T n p x)] at hcomm
    field_simp [hcardR] at hcomm
    calc
      ∑ x : Vertex n, p x.1 * T n r x.1 =
          ∑ x : Vertex n, r x.1 * T n p x.1 := hcomm
      _ = ∑ x : Vertex n, r x.1 * ((-1 / 2) * p x.1) := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hpeigen x.1 x.property]
      _ = (-1 / 2) * ∑ x : Vertex n, r x.1 * p x.1 := by
            calc
              ∑ x : Vertex n, r x.1 * ((-1 / 2) * p x.1) =
                  ∑ x : Vertex n, ((-1 / 2) * (r x.1 * p x.1)) := by
                    apply Finset.sum_congr rfl
                    intro x hx
                    ring
              _ = (-1 / 2) * ∑ x : Vertex n, r x.1 * p x.1 := by
                    rw [Finset.mul_sum]
      _ = 0 := by
            have hrp : ∑ x : Vertex n, r x.1 * p x.1 = 0 := by
              calc
                ∑ x : Vertex n, r x.1 * p x.1 =
                    ∑ x : Vertex n, p x.1 * r x.1 := by
                      apply Finset.sum_congr rfl
                      intro x hx
                      ring
                _ = 0 := hprsum
            rw [hrp]
            ring
  have hlevelr : levelOnePart n r = 0 := by
    simpa [r] using levelOnePart_levelGtOnePart_eq_zero n f
  have hgapr := hgap r hravg hlevelr
  have hbool : ∑ x : Vertex n, f x.1 ^ 2 = ∑ x : Vertex n, f x.1 := by
    apply Finset.sum_congr rfl
    intro x hx
    by_cases hxin : x.1 ∈ A <;> simp [f, hxin]
  have hsquare := finite_square_expand μ
    (fun x : Vertex n => p x.1) (fun x : Vertex n => r x.1)
    hpsum hrsum hprsum
  have hsquare_f :
      ∑ x : Vertex n, f x.1 ^ 2 =
        (multislice n).card * μ ^ 2 +
          ∑ x : Vertex n, p x.1 ^ 2 + ∑ x : Vertex n, r x.1 ^ 2 := by
    calc
      ∑ x : Vertex n, f x.1 ^ 2 =
          ∑ x : Vertex n, (μ + p x.1 + r x.1) ^ 2 := by
            apply Finset.sum_congr rfl
            intro x hx
            rw [hdecomp x]
      _ = (Fintype.card (Vertex n) : ℝ) * μ ^ 2 +
            ∑ x : Vertex n, p x.1 ^ 2 + ∑ x : Vertex n, r x.1 ^ 2 := hsquare
      _ = (multislice n).card * μ ^ 2 +
            ∑ x : Vertex n, p x.1 ^ 2 + ∑ x : Vertex n, r x.1 ^ 2 := by
            simp
  have hvar_sum :
      (∑ x : Vertex n, p x.1 ^ 2) + ∑ x : Vertex n, r x.1 ^ 2 =
        (multislice n).card * (μ - μ ^ 2) := by
    rw [hbool] at hsquare_f
    rw [hsumf] at hsquare_f
    linarith
  have hparseval :
      Probability.avgOn (multislice n) (fun x => p x ^ 2) +
          Probability.avgOn (multislice n) (fun x => r x ^ 2) = μ - μ ^ 2 := by
    rw [avgOn_vertex_sum n (fun x => p x ^ 2),
      avgOn_vertex_sum n (fun x => r x ^ 2)]
    field_simp [hcardR]
    nlinarith [hvar_sum]
  have henergy_sum :
      ∑ x : Vertex n, (μ + p x.1 + r x.1) *
          (μ + (-1 / 2) * p x.1 + T n r x.1) =
        (multislice n).card * μ ^ 2 -
          (1 / 2) * (∑ x : Vertex n, p x.1 ^ 2) +
            ∑ x : Vertex n, r x.1 * T n r x.1 := by
    simpa using finite_energy_expand μ
      (fun x : Vertex n => p x.1) (fun x : Vertex n => r x.1)
      (fun x : Vertex n => T n r x.1)
      hpsum hrsum hqsum hprsum hpqsum
  have henergy_vertex :
      ∑ x : Vertex n, f x.1 * T n f x.1 =
        (multislice n).card * μ ^ 2 -
          (1 / 2) * (∑ x : Vertex n, p x.1 ^ 2) +
            ∑ x : Vertex n, r x.1 * T n r x.1 := by
    calc
      ∑ x : Vertex n, f x.1 * T n f x.1 =
          ∑ x : Vertex n, (μ + p x.1 + r x.1) *
            (μ + (-1 / 2) * p x.1 + T n r x.1) := by
              apply Finset.sum_congr rfl
              intro x hx
              rw [hdecomp x, hTdecomp x]
      _ = _ := henergy_sum
  have henergy :
      Probability.avgOn (multislice n) (fun x => f x * T n f x) =
        μ ^ 2 - (1 / 2) * Probability.avgOn (multislice n) (fun x => p x ^ 2) +
          Probability.avgOn (multislice n) (fun x => r x * T n r x) := by
    rw [avgOn_vertex_sum n (fun x => f x * T n f x),
      avgOn_vertex_sum n (fun x => p x ^ 2),
      avgOn_vertex_sum n (fun x => r x * T n r x)]
    field_simp [hcardR]
    nlinarith [henergy_vertex]
  have hmain :
      Probability.avgOn (multislice n) (fun x => f x * T n f x) ≥
        μ * (3 * μ - 1) / 2 +
          γ * Probability.avgOn (multislice n) (fun x => r x ^ 2) := by
    nlinarith [henergy, hgapr, hparseval]
  have hμmeasure : μ = measure n A := by
    simpa [μ] using hAmean
  rw [hμmeasure] at hmain
  simpa [f, r] using hmain

/-- **Consequence.** Under the spectral-gap hypothesis `hgap` with `γ > 0`, a set `A ⊆ V_n` of
measure `1/3 + τ` and edge density at most `η` has degree-`> 1` mass
`‖(1_A)_{>1}‖₂² ≤ (η + |τ|) / γ`. -/
theorem levelGtOne_sq_le_of_measure_edgeDensity {n : ℕ} (hn : 1 ≤ n) {γ : ℝ} (hγ : 0 < γ)
    (hgap : ∀ h : LongCodePoint 3 (wordLen n) → ℝ,
        Probability.avgOn (multislice n) h = 0 → levelOnePart n h = 0 →
        Probability.avgOn (multislice n) (fun x => h x * T n h x)
          ≥ (-1 / 2 + γ) * Probability.avgOn (multislice n) (fun x => (h x) ^ 2))
    {A : Finset (LongCodePoint 3 (wordLen n))} (hA : A ⊆ multislice n) {τ η : ℝ}
    (hτ : measure n A = 1 / 3 + τ) (hη : edgeDensity n A ≤ η) :
    Probability.avgOn (multislice n)
        (fun x => (levelGtOnePart n (fun y => if y ∈ A then (1 : ℝ) else 0) x) ^ 2)
      ≤ (1 / γ) * (η + |τ|) := by
  let f : LongCodePoint 3 (wordLen n) → ℝ := fun y => if y ∈ A then 1 else 0
  have henergy :
      Probability.avgOn (multislice n) (fun x => f x * T n f x) = edgeDensity n A := by
    unfold edgeDensity T
    apply congrArg (fun g : (LongCodePoint 3 (wordLen n)) → ℝ => Probability.avgOn (multislice n) g)
    funext x
    by_cases hx : x ∈ A
    · simp [f, hx]
    · simp [f, hx, Probability.avgOn]
  have hrobust := robust_theorem_of_spectral_gap n hn γ hgap A hA
  have hrobust' :
      edgeDensity n A ≥ measure n A * (3 * measure n A - 1) / 2
        + γ * Probability.avgOn (multislice n) (fun x => (levelGtOnePart n f x) ^ 2) := by
    rw [← henergy]
    simpa [f] using hrobust
  have hmain :
      γ * Probability.avgOn (multislice n) (fun x => (levelGtOnePart n f x) ^ 2)
        ≤ η - measure n A * (3 * measure n A - 1) / 2 := by
    linarith
  have hbase :
      measure n A * (3 * measure n A - 1) / 2 = τ / 2 + 3 * τ ^ 2 / 2 := by
    rw [hτ]
    ring
  have habs : -τ / 2 - 3 * τ ^ 2 / 2 ≤ |τ| := by
    have hhalf : -τ / 2 ≤ |τ| / 2 := by
      nlinarith [neg_le_abs τ]
    have hsq : 0 ≤ 3 * τ ^ 2 / 2 := by positivity
    have habsnonneg : 0 ≤ |τ| := abs_nonneg τ
    linarith
  have hscaled :
      γ * Probability.avgOn (multislice n) (fun x => (levelGtOnePart n f x) ^ 2)
        ≤ η + |τ| := by
    rw [hbase] at hmain
    nlinarith
  have hquot :
      Probability.avgOn (multislice n) (fun x => (levelGtOnePart n f x) ^ 2)
        ≤ (η + |τ|) / γ := by
    calc
      Probability.avgOn (multislice n) (fun x => (levelGtOnePart n f x) ^ 2) =
          (γ * Probability.avgOn (multislice n) (fun x => (levelGtOnePart n f x) ^ 2)) / γ := by
            field_simp
      _ ≤ (η + |τ|) / γ :=
        div_le_div_of_nonneg_right hscaled (le_of_lt hγ)
  simpa [f] using hquot.trans_eq (by ring)

end

end Slice.BKM.Exact
