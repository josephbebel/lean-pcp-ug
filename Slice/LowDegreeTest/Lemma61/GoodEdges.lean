import Slice.LowDegreeTest.Lemma61.LocalCovariance

/-!
# TR26-152 Lemma 6.1: good edge restrictions

For an edge `a ≠ b` of the slice coordinates, the restriction `f^{(a,b)}` of TR26-152 (Amireddy,
Behera, Srinivasan, Sudan, Willumsgaard, *Low-Degree Testing Over Boolean Slices*) is `f` on the
points with exactly one of `a, b` in the slice set. Its distance to degree `d` is the least number
of mismatches with a degree-`d` local polynomial, divided by the size of the restricted domain.
The coefficient group need not be finite, so the minimum is taken over the finite set of
attained mismatch counts. An edge is good when this distance is at most `δ`; the main result
(`lemma61_goodOrderedEdges_large_with_witnesses`) turns the probability hypothesis of Lemma 6.1
into a lower bound on the number of good edges, with a closest local polynomial on each.
-/

namespace Slice.LowDegreeTest

open Gaussian

noncomputable section

/-- The edge restriction `f^{(a,b)}` of TR26-152 Lemma 6.1: `f` as a function of the cube
part, one Boolean value placed on exactly one endpoint of the edge `{a, b}`
(`edgeCompletion`), and an `(n-1)`-subset of the other `2n-2` coordinates. -/
def lemma61EdgeRestrictedFunction
    {n₁ n : ℕ} {G : Type*}
    (hn : 1 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b) → G :=
  fun q =>
    f (q.1,
      ⟨(edgeCompletion a b hab q.2.1 q.2.2).1, by
        calc
          _ = (n - 1) + 1 :=
            (edgeCompletion a b hab q.2.1 q.2.2).2
          _ = n := by omega⟩)

/-- The number of points of the restricted domain where `f^{(a,b)}` differs from the local
polynomial `p`. -/
def lemma61EdgeMismatchCount
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (EdgeVariable n₁ n) G) : ℕ :=
  (Finset.univ.filter (fun q =>
    lemma61EdgeRestrictedFunction hn f a b hab q ≠
      GroupPolynomial.eval p (edgeCoordinate a b) q)).card

/-- The finite set of mismatch counts attained by degree-`d` local edge
polynomials. -/
noncomputable def lemma61EdgeDistanceCounts
    {n₁ n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (d : ℕ)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) : Finset ℕ :=
  let Domain :=
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)
  (Finset.range (Fintype.card Domain + 1)).filter (fun q =>
    ∃ p : GroupPolynomial (EdgeVariable n₁ n) G,
      p.HasDegreeAtMost d ∧
        lemma61EdgeMismatchCount hn f a b hab p = q)

lemma lemma61EdgeDistanceCounts_nonempty
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    (lemma61EdgeDistanceCounts hn d f a b hab).Nonempty := by
  classical
  let Domain :=
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)
  let p : GroupPolynomial (EdgeVariable n₁ n) G := ⟨[]⟩
  let q := lemma61EdgeMismatchCount hn f a b hab p
  have hqle : q ≤ Fintype.card Domain := by
    simpa [q, lemma61EdgeMismatchCount, Domain] using
      (Finset.card_filter_le
        (s := (Finset.univ : Finset Domain))
        (p := fun x =>
          lemma61EdgeRestrictedFunction hn f a b hab x ≠
            GroupPolynomial.eval p (edgeCoordinate a b) x))
  have hq : q < Fintype.card Domain + 1 := by omega
  refine ⟨q, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hq, ?_⟩⟩
  exact ⟨p, by simp [p, GroupPolynomial.HasDegreeAtMost], rfl⟩

/-- The distance `δ_d(f^{(a,b)})`: the least mismatch count of a degree-`d` local polynomial,
divided by the size of the restricted domain. -/
noncomputable def lemma61EdgeDegreeDistance
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) : ℝ := by
  classical
  let C := lemma61EdgeDistanceCounts hn d f a b hab
  let Domain :=
    BooleanCube n₁ × (Bool × EdgeSlice (2 * n) (n - 1) a b)
  exact (C.min' (lemma61EdgeDistanceCounts_nonempty hn f a b hab) : ℝ) /
    (Fintype.card Domain : ℝ)

lemma lemma61Edge_exists_closestPolynomial
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b) :
    ∃ p : GroupPolynomial (EdgeVariable n₁ n) G,
      p.HasDegreeAtMost d ∧
      lemma61EdgeMismatchCount hn f a b hab p =
        (lemma61EdgeDistanceCounts hn d f a b hab).min'
          (lemma61EdgeDistanceCounts_nonempty hn f a b hab) := by
  classical
  have hmem := Finset.min'_mem
    (lemma61EdgeDistanceCounts hn d f a b hab)
    (lemma61EdgeDistanceCounts_nonempty hn f a b hab)
  rcases Finset.mem_filter.mp hmem with ⟨_, hp⟩
  exact hp

lemma lemma61Edge_closestPolynomial_distance_eq
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (a b : Fin (2 * n)) (hab : a ≠ b)
    (p : GroupPolynomial (EdgeVariable n₁ n) G)
    (hmin : lemma61EdgeMismatchCount hn f a b hab p =
      (lemma61EdgeDistanceCounts hn d f a b hab).min'
        (lemma61EdgeDistanceCounts_nonempty hn f a b hab)) :
    (lemma61EdgeMismatchCount hn f a b hab p : ℝ) /
        (Fintype.card
          (BooleanCube n₁ ×
            (Bool × EdgeSlice (2 * n) (n - 1) a b)) : ℝ) =
      lemma61EdgeDegreeDistance (d := d) hn f a b hab := by
  unfold lemma61EdgeDegreeDistance
  dsimp
  rw [hmin]

/-- The good edges: ordered pairs `(a, b)` with `a < b` and `δ_d(f^{(a,b)}) ≤ delta`. -/
noncomputable def lemma61GoodOrderedEdges
    {n₁ n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (delta : ℝ)
    (f : BooleanCube n₁ × Slice (2 * n) n → G) :
    Finset (Fin (2 * n) × Fin (2 * n)) :=
  Finset.univ.filter (fun e =>
    ∃ h : e.1 < e.2,
      lemma61EdgeDegreeDistance (d := d) hn f e.1 e.2 (ne_of_lt h) ≤ delta)

/-- From the probability hypothesis of Lemma 6.1 (the good edges are at least a
`2t²/C(2n, 2)` fraction of all pairs): every good edge is ordered, there are more than
`2(t-1)²` of them, and every good edge has a degree-`d` local polynomial attaining
`δ_d(f^{(a,b)})`. -/
theorem lemma61_goodOrderedEdges_large_with_witnesses
    {n₁ n d t : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 1 ≤ n) (ht : 1 ≤ t) (delta : ℝ)
    (f : BooleanCube n₁ × Slice (2 * n) n → G)
    (hprob :
      ((2 * t * t : ℕ) : ℝ) / (((2 * n).choose 2 : ℕ) : ℝ) ≤
        ((lemma61GoodOrderedEdges (d := d) hn delta f).card : ℝ) /
          (((2 * n).choose 2 : ℕ) : ℝ)) :
    (∀ e ∈ lemma61GoodOrderedEdges (d := d) hn delta f,
        e.1 < e.2) ∧
      2 * (t - 1) * (t - 1) <
        (lemma61GoodOrderedEdges (d := d) hn delta f).card ∧
      ∀ e, ∀ heorder : e.1 < e.2,
        e ∈ lemma61GoodOrderedEdges (d := d) hn delta f →
        ∃ p : GroupPolynomial (EdgeVariable n₁ n) G,
          p.HasDegreeAtMost d ∧
          (lemma61EdgeMismatchCount hn f e.1 e.2
              (ne_of_lt heorder) p : ℝ) /
              (Fintype.card
                (BooleanCube n₁ ×
                  (Bool × EdgeSlice (2 * n) (n - 1) e.1 e.2)) : ℝ) ≤
            delta := by
  classical
  let D := lemma61GoodOrderedEdges (d := d) hn delta f
  have hchooseNat : 0 < (2 * n).choose 2 :=
    Nat.choose_pos (by omega)
  have hchoose : (0 : ℝ) < (((2 * n).choose 2 : ℕ) : ℝ) := by
    exact_mod_cast hchooseNat
  have hcardR : ((2 * t * t : ℕ) : ℝ) ≤ (D.card : ℝ) := by
    apply (div_le_div_iff_of_pos_right hchoose).mp
    simpa [D] using hprob
  have hcardNat : 2 * t * t ≤ D.card := by
    exact_mod_cast hcardR
  have hprevious : t - 1 < t := by omega
  have hsquare : (t - 1) * (t - 1) < t * t :=
    Nat.mul_self_lt_mul_self hprevious
  have hthreshold : 2 * (t - 1) * (t - 1) < 2 * t * t := by
    simpa [Nat.mul_assoc] using
      Nat.mul_lt_mul_of_pos_left hsquare (by norm_num : 0 < 2)
  refine ⟨?_, lt_of_lt_of_le hthreshold hcardNat, ?_⟩
  · intro e he
    rcases (Finset.mem_filter.mp he).2 with ⟨heorder, _⟩
    exact heorder
  · intro e heorder he
    rcases (Finset.mem_filter.mp he).2 with ⟨_, hegood⟩
    obtain ⟨p, hp, hmin⟩ :=
      lemma61Edge_exists_closestPolynomial (d := d)
        hn f e.1 e.2 (ne_of_lt heorder)
    refine ⟨p, hp, ?_⟩
    rw [lemma61Edge_closestPolynomial_distance_eq
      (d := d) hn f e.1 e.2 (ne_of_lt heorder) p hmin]
    exact hegood

end

end Slice.LowDegreeTest
