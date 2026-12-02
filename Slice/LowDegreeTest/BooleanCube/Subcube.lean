import Slice.LowDegreeTest.BooleanCube.Distance

/-!
# Polynomials under coordinate maps of the cube

Renaming variables along a map `φ` (`groupPolynomialMap`) does not increase degree. As a
special case, identifying the last coordinate of `{0,1}^(n+1)` with coordinate `n - 1` embeds
`{0,1}^n` as a subcube, and the uniqueness bound for cube polynomials transfers to that subcube
(`mergeLast_eq_of_disagreement_card_lt`).
-/

namespace Slice.LowDegreeTest

/-- Rename the variables of `p` along `φ`, replacing each support `S` by its image `φ '' S`. -/
noncomputable def groupPolynomialMap {ι κ G : Type*} [AddCommGroup G]
    [DecidableEq κ]
    (φ : ι → κ) (p : GroupPolynomial ι G) : GroupPolynomial κ G :=
  ⟨p.terms.map (fun t => (t.1, t.2.image φ))⟩

lemma monomialEval_groupPolynomialMap
    {X ι κ G : Type*} [AddCommGroup G] [DecidableEq ι] [DecidableEq κ]
    (coordinate : X → κ → Bool) (φ : ι → κ)
    (c : G) (S : Finset ι) (x : X) :
    GroupPolynomial.monomialEval coordinate c (S.image φ) x =
      GroupPolynomial.monomialEval (fun x i => coordinate x (φ i)) c S x := by
  unfold GroupPolynomial.monomialEval
  have hiff :
      (∀ j ∈ S.image φ, coordinate x j = true) ↔
        ∀ i ∈ S, coordinate x (φ i) = true := by
    constructor
    · intro h i hi
      exact h (φ i) (Finset.mem_image.mpr ⟨i, hi, rfl⟩)
    · intro h j hj
      rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩
      exact h i hi
  by_cases hleft : ∀ j ∈ S.image φ, coordinate x j = true
  · rw [ite_eq_left hleft, ite_eq_left (hiff.mp hleft)]
  · rw [ite_eq_right hleft, ite_eq_right (fun h => hleft (hiff.mpr h))]

lemma eval_groupPolynomialMap
    {X ι κ G : Type*} [AddCommGroup G] [DecidableEq ι] [DecidableEq κ]
    (coordinate : X → κ → Bool) (φ : ι → κ)
    (p : GroupPolynomial ι G) (x : X) :
    GroupPolynomial.eval (groupPolynomialMap φ p) coordinate x =
      GroupPolynomial.eval p (fun x i => coordinate x (φ i)) x := by
  cases p with
  | mk terms =>
      simp only [groupPolynomialMap, GroupPolynomial.eval, List.map_map,
        Function.comp_def]
      induction terms with
      | nil => simp
      | cons t ts ih =>
          simp only [List.map_cons, List.sum_cons]
          have hterm := monomialEval_groupPolynomialMap coordinate φ t.1 t.2 x
          calc
            GroupPolynomial.monomialEval coordinate t.1 (t.2.image φ) x +
                (List.map (fun x_1 => GroupPolynomial.monomialEval coordinate
                  x_1.1 (x_1.2.image φ) x) ts).sum =
                GroupPolynomial.monomialEval (fun x i => coordinate x (φ i))
                  t.1 t.2 x +
                (List.map (fun x_1 => GroupPolynomial.monomialEval coordinate
                  x_1.1 (x_1.2.image φ) x) ts).sum := by rw [hterm]
            _ = GroupPolynomial.monomialEval (fun x i => coordinate x (φ i))
                  t.1 t.2 x +
                (List.map (fun t => GroupPolynomial.monomialEval
                  (fun x i => coordinate x (φ i)) t.1 t.2 x) ts).sum := by
              exact congrArg (fun z : G =>
                GroupPolynomial.monomialEval (fun x i => coordinate x (φ i))
                  t.1 t.2 x + z) ih

lemma hasDegreeAtMost_groupPolynomialMap
    {ι κ G : Type*} [AddCommGroup G] [DecidableEq κ]
    (φ : ι → κ) (p : GroupPolynomial ι G) (d : ℕ)
    (hp : p.HasDegreeAtMost d) :
    (groupPolynomialMap φ p).HasDegreeAtMost d := by
  intro t ht
  change t ∈ (groupPolynomialMap φ p).terms at ht
  simp only [groupPolynomialMap] at ht
  rcases List.mem_map.mp ht with ⟨u, hu, rfl⟩
  exact (Finset.card_image_le.trans (hp u hu))

/-- The index map `Fin (n+1) → Fin n` that is the identity on `Fin n` and sends the last index to
`n - 1`. -/
def mergeLastIndex {n : ℕ} (hn : 0 < n) : Fin (n + 1) → Fin n :=
  Fin.lastCases ⟨n - 1, by omega⟩ (fun j => j)

/-- Embed `{0,1}^n` into `{0,1}^(n+1)` by repeating coordinate `n - 1` as the last coordinate. -/
def mergeLastCube {n : ℕ} (hn : 0 < n) (b : BooleanCube n) : BooleanCube (n + 1) :=
  fun i => b (mergeLastIndex hn i)

/-- The polynomial on `Fin n` obtained from `p` by identifying the last variable with variable
`n - 1`; it evaluates at `b` to `p (mergeLastCube hn b)`. -/
noncomputable def mergeLastPolynomial {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 0 < n) (p : GroupPolynomial (Fin (n + 1)) G) : GroupPolynomial (Fin n) G :=
  groupPolynomialMap (mergeLastIndex hn) p

lemma eval_mergeLastPolynomial
    {n : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 0 < n) (p : GroupPolynomial (Fin (n + 1)) G) (b : BooleanCube n) :
    GroupPolynomial.eval (mergeLastPolynomial hn p) (fun b k => b k) b =
      GroupPolynomial.eval p (fun b k => b k) (mergeLastCube hn b) := by
  have h := eval_groupPolynomialMap (fun b k => b k)
    (mergeLastIndex hn) p b
  change GroupPolynomial.eval (groupPolynomialMap (mergeLastIndex hn) p)
      (fun b k => b k) b =
    GroupPolynomial.eval p (fun x i => x (mergeLastIndex hn i)) b
  exact h

lemma hasDegreeAtMost_mergeLastPolynomial
    {n d : ℕ} {G : Type*} [AddCommGroup G]
    (hn : 0 < n) (p : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d) :
    (mergeLastPolynomial hn p).HasDegreeAtMost d := by
  exact hasDegreeAtMost_groupPolynomialMap (mergeLastIndex hn) p d hp

/-- Two polynomials of degree at most `d ≥ 1` on `{0,1}^(n+1)` whose merged forms disagree on
fewer than `2^(n-d)` points agree on the whole subcube `mergeLastCube hn '' {0,1}^n`. -/
theorem mergeLast_eq_of_disagreement_card_lt
    {n d : ℕ} (hn : 0 < n) (hd : 1 ≤ d) {G : Type*} [AddCommGroup G]
    (p q : GroupPolynomial (Fin (n + 1)) G) (hp : p.HasDegreeAtMost d)
    (hq : q.HasDegreeAtMost d)
    (hcard : (cubeDisagreement (mergeLastPolynomial hn p)
      (mergeLastPolynomial hn q)).card < 2 ^ (n - d)) :
    ∀ b : BooleanCube n,
      GroupPolynomial.eval p (fun b k => b k) (mergeLastCube hn b) =
        GroupPolynomial.eval q (fun b k => b k) (mergeLastCube hn b) := by
  have h := cube_eq_of_disagreement_card_lt hd
    (mergeLastPolynomial hn p) (mergeLastPolynomial hn q)
    (hasDegreeAtMost_mergeLastPolynomial hn p hp)
    (hasDegreeAtMost_mergeLastPolynomial hn q hq) hcard
  intro b
  rw [← eval_mergeLastPolynomial hn p b, ← eval_mergeLastPolynomial hn q b]
  exact h b

end Slice.LowDegreeTest
