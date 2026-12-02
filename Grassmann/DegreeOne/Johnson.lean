import Grassmann.DegreeOne.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Powerset
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-!
# Boolean degree-1 functions on Johnson graphs

Source: Filmus, Ihringer, *Boolean degree 1 functions on some classical association schemes*,
arXiv:1801.06034v4, §3 ("Johnson graphs").

The Johnson graph `J(n,k)` has vertex set the `k`-element subsets of `[n]`, coordinatized by
`[n]` itself via `i^+(S) = 1_{i ∈ S}`.  We work over an *arbitrary* finite ground set `ι` in
place of `[n]` (so that the fiber construction below, which passes to the smaller ground set
`{x : ι // x ≠ a}`, stays inside the same framework without needing an explicit `Fin`
reindexing bijection).

## Main definitions

* `Vertices ι k`      : `k`-element subsets of `ι`, i.e. the vertex set of `J(|ι|, k)`.
* `coordIndicator`    : the coordinate indicators `i^+`.
* `Classification ι k`: the trichotomy conclusion of Theorem 1.2 (constant, or a
  single coordinate's indicator/co-indicator), packaged as data.
* `IsClassified ι k`  : every Boolean degree-1 function on `Vertices ι k` is a `Classification`.
* `PJohnson k l`      : the paper's induction statement `P(k,l)` — `IsClassified` holds
  uniformly for every ground set of size `k + l`.
* `fiberAt a f`       : the coordinate restriction `f_a` (§3), landing on `k`-subsets of the
  smaller ground set `ι \ {a}`.

## Main theorems

* `PJohnson_two_two`         : the base case `P(2,2)`.
* `johnson_pair`              : Lemma 3.1.
* `johnson_inductive`         : Lemma 3.2.
* `eq_const_or_coord_of_isBooleanDegreeOne` : Theorem 1.2.
-/

namespace Grassmann.DegreeOne

namespace Johnson

noncomputable section

open scoped BigOperators

variable {ι : Type*}

/-- **Johnson-graph-style vertex set**: `k`-element subsets of a finite ground set `ι`. This is
the vertex set of the Johnson graph `J(|ι|, k)`. -/
@[reducible] def Vertices (ι : Type*) (k : ℕ) : Type _ := {S : Finset ι // S.card = k}

instance instFintypeVertices [Fintype ι] {k : ℕ} : Fintype (Vertices ι k) := by
  unfold Vertices; infer_instance

instance instDecidableEqVertices [DecidableEq ι] {k : ℕ} : DecidableEq (Vertices ι k) := by
  unfold Vertices; infer_instance

/-- **The coordinate indicator `x_i^+`** on `J(|ι|,k)`: `1` if `i` belongs to the `k`-subset,
else `0`. -/
def coordIndicator [DecidableEq ι] (k : ℕ) (i : ι) : Vertices ι k → ℝ :=
  fun S => if i ∈ S.val then 1 else 0

theorem isBoolean_coordIndicator [DecidableEq ι] (k : ℕ) (i : ι) :
    IsBoolean (coordIndicator (ι := ι) k i) := by
  intro S; unfold coordIndicator; split <;> simp

/-- **The trichotomy conclusion of Theorem 1.2**, packaged as data: constant `0`,
constant `1`, or the indicator/co-indicator of a single ground-set element. -/
inductive Classification (ι : Type*) (k : ℕ) where
  | const0
  | const1
  | coordPos (x : ι)
  | coordNeg (x : ι)

/-- The function on `Vertices ι k` named by a `Classification`. -/
def Classification.toFun [DecidableEq ι] {k : ℕ} : Classification ι k → Vertices ι k → ℝ
  | .const0 => fun _ => 0
  | .const1 => fun _ => 1
  | .coordPos x => coordIndicator k x
  | .coordNeg x => fun S => 1 - coordIndicator k x S

/-- Reindex Johnson vertices along an equivalence of their ground sets. -/
def verticesEquiv {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) (k : ℕ) : Vertices α k ≃ Vertices β k where
  toFun S := ⟨S.val.map e.toEmbedding, by simp [S.property]⟩
  invFun T := ⟨T.val.map e.symm.toEmbedding, by simp [T.property]⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    simp
  right_inv T := by
    apply Subtype.ext
    ext x
    simp

/-- Reindex a Johnson classification along an equivalence of ground sets. -/
def Classification.reindex {α β : Type*} (e : α ≃ β) {k : ℕ} :
    Classification β k → Classification α k
  | .const0 => .const0
  | .const1 => .const1
  | .coordPos y => .coordPos (e.symm y)
  | .coordNeg y => .coordNeg (e.symm y)

/-- Evaluating a reindexed classification agrees with reindexing the Johnson vertex. -/
theorem Classification.toFun_reindex {α β : Type*} [DecidableEq α] [DecidableEq β]
    (e : α ≃ β) {k : ℕ} (d : Classification β k) (S : Vertices α k) :
    (d.reindex e).toFun S = d.toFun (verticesEquiv e k S) := by
  cases d <;>
    simp [Classification.reindex, Classification.toFun, coordIndicator, verticesEquiv]

/-- **`P(k,l)`'s conclusion at a fixed ground set `ι`** (paper §3, statement before the proof of
Theorem 1.2): every Boolean degree-1 function on `Vertices ι k` is constant or a
single coordinate's indicator/co-indicator. -/
def IsClassified (ι : Type*) [DecidableEq ι] [Fintype ι] (k : ℕ) : Prop :=
  ∀ f : Vertices ι k → ℝ, IsBooleanDegreeOne (coordIndicator k) f →
    ∃ c : Classification ι k, f = c.toFun

/-- **`P(k,l)`** (paper §3): `IsClassified` holds for `k`-subsets of *every* ground set of size
`k + l`.  Since the Johnson graph `J(n,k)` only depends on `n` up to isomorphism, this
ground-set-agnostic formulation is what makes the fiber argument (`fiberAt`, below) recurse: the
fiber of a `Vertices ι (k+1)`-function lives on `Vertices {x : ι // x ≠ a} k`, a *different*
concrete ground set of the same size `k + l`. -/
def PJohnson (k l : ℕ) : Prop :=
  ∀ (τ : Type) [DecidableEq τ] [Fintype τ], Fintype.card τ = k + l → IsClassified τ k

/-- **Coordinate restriction `f_a`** (§3): the fiber of `f` at a ground-set element `a`,
identified with a function on `k`-subsets of `ι \ {a}` by inserting `a` back in. This is total
and needs no side condition: `a` is never a member of the image of the embedding
`{x : ι // x ≠ a} ↪ ι`, so `insert a (T.val.map ·)` always has cardinality `T.val.card + 1`. -/
def fiberAt [DecidableEq ι] {k : ℕ} (a : ι) (f : Vertices ι (k + 1) → ℝ) :
    Vertices {x : ι // x ≠ a} k → ℝ :=
  fun T =>
    f ⟨insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))), by
      have hnotmem :
          a ∉ T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a)) := by
        rw [Finset.mem_map]
        rintro ⟨z, -, hz⟩
        simp only [Function.Embedding.subtype_apply] at hz
        exact z.property hz
      rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, T.property]⟩

/-- **`fiberAt` preserves Boolean degree 1.**

The coordinate `a` is a constant `1` on the fiber (it is always inserted back in), so its
contribution folds into the fiber's constant term; every other coordinate `i ≠ a` restricts
literally. -/
theorem isBooleanDegreeOne_fiberAt [DecidableEq ι] [Fintype ι] {k : ℕ} (a : ι)
    {f : Vertices ι (k + 1) → ℝ}
    (hf : IsBooleanDegreeOne (coordIndicator (k + 1)) f) :
    IsBooleanDegreeOne (coordIndicator (ι := {x : ι // x ≠ a}) k) (fiberAt a f) := by
  classical
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  have hcardS : ∀ T : Vertices {x : ι // x ≠ a} k,
      (insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a)))).card = k + 1 := by
    intro T
    have hnotmem : a ∉ T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a)) := by
      rw [Finset.mem_map]
      rintro ⟨z, -, hz⟩
      simp only [Function.Embedding.subtype_apply] at hz
      exact z.property hz
    rw [Finset.card_insert_of_notMem hnotmem, Finset.card_map, T.property]
  have hfT : ∀ T : Vertices {x : ι // x ≠ a} k, fiberAt a f T
      = f ⟨insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))), hcardS T⟩ :=
    fun T => rfl
  have hiS : ∀ (T : Vertices {x : ι // x ≠ a} k) (i : ι) (hi : i ≠ a),
      i ∈ insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a)))
        ↔ (⟨i, hi⟩ : {x : ι // x ≠ a}) ∈ T.val := by
    intro T i hi
    rw [Finset.mem_insert, Finset.mem_map]
    constructor
    · rintro (rfl | ⟨b, hb, hbeq⟩)
      · exact absurd rfl hi
      · simp only [Function.Embedding.subtype_apply] at hbeq
        have hbeq' : b = (⟨i, hi⟩ : {x : ι // x ≠ a}) := Subtype.ext hbeq
        rwa [hbeq'] at hb
    · intro h
      exact Or.inr ⟨⟨i, hi⟩, h, Function.Embedding.subtype_apply ⟨i, hi⟩⟩
  refine ⟨fun T => by rw [hfT T]; exact hbool _, c + coeff a, fun i => coeff i.val, fun T => ?_⟩
  rw [hfT T, heq]
  have haindic : coordIndicator (k + 1) a
      (⟨insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))), hcardS T⟩ :
        Vertices ι (k + 1)) = 1 := by
    unfold coordIndicator
    rw [ite_eq_left (Finset.mem_insert_self a _)]
  have hsum : ∑ i ∈ ({a} : Finset ι)ᶜ, coeff i * coordIndicator (k + 1) i
        (⟨insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))), hcardS T⟩ :
          Vertices ι (k + 1))
      = ∑ i : {x : ι // x ≠ a}, coeff i.val * coordIndicator (ι := {x : ι // x ≠ a}) k i T := by
    rw [Finset.sum_subtype (p := fun x : ι => x ≠ a) ({a} : Finset ι)ᶜ (fun x => by simp)]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    have heqmem : (i.val ∈ insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))))
        ↔ i ∈ T.val := hiS T i.val i.property
    have hindiceq : coordIndicator (k + 1) i.val
        (⟨insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))), hcardS T⟩ :
          Vertices ι (k + 1))
        = coordIndicator (ι := {x : ι // x ≠ a}) k i T := by
      unfold coordIndicator
      simp only [heqmem]
    rw [hindiceq]
  rw [Fintype.sum_eq_add_sum_compl a
      (fun i => coeff i * coordIndicator (k + 1) i
        (⟨insert a (T.val.map (Function.Embedding.subtype (fun x : ι => x ≠ a))), hcardS T⟩ :
          Vertices ι (k + 1))),
    haindic, hsum]
  ring

/-- The vertex of `J(4,2)` consisting of a specified pair of distinct coordinates. -/
def finFourPairVertex (i j : Fin 4) (hij : i ≠ j) : Vertices (Fin 4) 2 :=
  ⟨{i, j}, by simp [hij]⟩

/-- The six pairs exhaust the vertices of `J(4,2)`. -/
theorem finFourPairVertices_exhaustive (S : Vertices (Fin 4) 2) :
    S = finFourPairVertex 0 1 (by decide) ∨
    S = finFourPairVertex 0 2 (by decide) ∨
    S = finFourPairVertex 0 3 (by decide) ∨
    S = finFourPairVertex 1 2 (by decide) ∨
    S = finFourPairVertex 1 3 (by decide) ∨
    S = finFourPairVertex 2 3 (by decide) := by
  fin_cases S <;> decide

/-- Six Boolean pair values whose three opposite-pair sums agree are either constant, the
indicator of a star in `K₄`, or the complement of such a star. -/
theorem booleanOppositePairClassification
    (x01 x02 x03 x12 x13 x23 : ℝ)
    (h01 : x01 = 0 ∨ x01 = 1) (h02 : x02 = 0 ∨ x02 = 1)
    (h03 : x03 = 0 ∨ x03 = 1) (h12 : x12 = 0 ∨ x12 = 1)
    (h13 : x13 = 0 ∨ x13 = 1) (h23 : x23 = 0 ∨ x23 = 1)
    (hop1 : x01 + x23 = x02 + x13) (hop2 : x02 + x13 = x03 + x12) :
    (x01 = 0 ∧ x02 = 0 ∧ x03 = 0 ∧ x12 = 0 ∧ x13 = 0 ∧ x23 = 0) ∨
    (x01 = 1 ∧ x02 = 1 ∧ x03 = 1 ∧ x12 = 1 ∧ x13 = 1 ∧ x23 = 1) ∨
    (x01 = 1 ∧ x02 = 1 ∧ x03 = 1 ∧ x12 = 0 ∧ x13 = 0 ∧ x23 = 0) ∨
    (x01 = 1 ∧ x02 = 0 ∧ x03 = 0 ∧ x12 = 1 ∧ x13 = 1 ∧ x23 = 0) ∨
    (x01 = 0 ∧ x02 = 1 ∧ x03 = 0 ∧ x12 = 1 ∧ x13 = 0 ∧ x23 = 1) ∨
    (x01 = 0 ∧ x02 = 0 ∧ x03 = 1 ∧ x12 = 0 ∧ x13 = 1 ∧ x23 = 1) ∨
    (x01 = 0 ∧ x02 = 0 ∧ x03 = 0 ∧ x12 = 1 ∧ x13 = 1 ∧ x23 = 1) ∨
    (x01 = 0 ∧ x02 = 1 ∧ x03 = 1 ∧ x12 = 0 ∧ x13 = 0 ∧ x23 = 1) ∨
    (x01 = 1 ∧ x02 = 0 ∧ x03 = 1 ∧ x12 = 0 ∧ x13 = 1 ∧ x23 = 0) ∨
    (x01 = 1 ∧ x02 = 1 ∧ x03 = 0 ∧ x12 = 1 ∧ x13 = 0 ∧ x23 = 0) := by
  rcases h01 with rfl | rfl <;>
    rcases h02 with rfl | rfl <;>
    rcases h03 with rfl | rfl <;>
    rcases h12 with rfl | rfl <;>
    rcases h13 with rfl | rfl <;>
    rcases h23 with rfl | rfl <;>
    norm_num at *

/-- Every Boolean affine function on the concrete six-vertex slice `J(4,2)` is classified. -/
theorem isClassified_fin_four_two : IsClassified (Fin 4) 2 := by
  intro f hf
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let s01 := finFourPairVertex 0 1 (by decide)
  let s02 := finFourPairVertex 0 2 (by decide)
  let s03 := finFourPairVertex 0 3 (by decide)
  let s12 := finFourPairVertex 1 2 (by decide)
  let s13 := finFourPairVertex 1 3 (by decide)
  let s23 := finFourPairVertex 2 3 (by decide)
  have huniv : (Finset.univ : Finset (Fin 4)) = {0, 1, 2, 3} := by decide
  have hop1 : f s01 + f s23 = f s02 + f s13 := by
    simp [s01, s02, s13, s23, heq, finFourPairVertex, coordIndicator,
      huniv]
    ring
  have hop2 : f s02 + f s13 = f s03 + f s12 := by
    simp [s02, s03, s12, s13, heq, finFourPairVertex, coordIndicator,
      huniv]
    ring
  have eq_of_six (g : Vertices (Fin 4) 2 → ℝ)
      (h01 : f s01 = g s01) (h02 : f s02 = g s02) (h03 : f s03 = g s03)
      (h12 : f s12 = g s12) (h13 : f s13 = g s13) (h23 : f s23 = g s23) : f = g := by
    funext S
    rcases finFourPairVertices_exhaustive S with hS | hS | hS | hS | hS | hS
    · subst S
      exact h01
    · subst S
      exact h02
    · subst S
      exact h03
    · subst S
      exact h12
    · subst S
      exact h13
    · subst S
      exact h23
  have build (d : Classification (Fin 4) 2)
      (h01 : f s01 = d.toFun s01) (h02 : f s02 = d.toFun s02)
      (h03 : f s03 = d.toFun s03) (h12 : f s12 = d.toFun s12)
      (h13 : f s13 = d.toFun s13) (h23 : f s23 = d.toFun s23) :
      ∃ d : Classification (Fin 4) 2, f = d.toFun :=
    ⟨d, eq_of_six d.toFun h01 h02 h03 h12 h13 h23⟩
  have hpatterns := booleanOppositePairClassification
    (f s01) (f s02) (f s03) (f s12) (f s13) (f s23)
    (hbool s01) (hbool s02) (hbool s03) (hbool s12) (hbool s13) (hbool s23) hop1 hop2
  rcases hpatterns with h | h | h | h | h | h | h | h | h | h
  all_goals rcases h with ⟨h01, h02, h03, h12, h13, h23⟩
  · apply build .const0 <;> simp only [Classification.toFun] <;> assumption
  · apply build .const1 <;> simp only [Classification.toFun] <;> assumption
  · apply build (.coordPos 0) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordPos 1) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordPos 2) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordPos 3) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordNeg 0) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordNeg 1) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordNeg 2) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption
  · apply build (.coordNeg 3) <;>
      simp [Classification.toFun, coordIndicator, s01, s02, s03, s12, s13, s23,
        finFourPairVertex] <;> assumption

/-- **Base case `P(2,2)`.**

There are `2^(2^4)` Boolean functions on `J(4,2)`; the paper checks this case exhaustively.
Here the affine representation reduces the check to the equality of the three opposite-pair sums
on the six vertices, after which only ten Boolean patterns remain. -/
theorem PJohnson_two_two : PJohnson 2 2 := by
  intro τ _ _ hcard f hf
  let e : τ ≃ Fin 4 := Fintype.equivOfCardEq (by simpa using hcard)
  let E : Vertices τ 2 ≃ Vertices (Fin 4) 2 := verticesEquiv e 2
  let g : Vertices (Fin 4) 2 → ℝ := f ∘ E.symm
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  have hg : IsBooleanDegreeOne (coordIndicator (ι := Fin 4) 2) g := by
    refine ⟨fun T => hbool (E.symm T), c, fun j => coeff (e.symm j), fun T => ?_⟩
    change f (E.symm T) = _
    rw [heq]
    rw [← e.sum_comp (fun j : Fin 4 => coeff (e.symm j) * coordIndicator 2 j T)]
    apply congrArg (c + ·)
    apply Finset.sum_congr rfl
    intro i _
    simp [E, e, verticesEquiv, coordIndicator]
  obtain ⟨d, hd⟩ := isClassified_fin_four_two g hg
  refine ⟨d.reindex e, ?_⟩
  funext S
  have hvalue := congrFun hd (E S)
  change f S = (d.reindex e).toFun S
  rw [Classification.toFun_reindex]
  simpa [g] using hvalue

/- The declarations below formalize the overlap and witness-set steps used in the
   "sudoku" argument for Lemma 3.1.  They are ground-set generic because the
   fiber at `a` changes the ground-set type from `ι` to the subtype avoiding `a`. -/

/-- The set `S \ {a}`, as a finset of the subtype `{x : ι // x ≠ a}`. -/
def eraseFiberVal [DecidableEq ι] (a : ι) (S : Vertices ι k) : Finset {x : ι // x ≠ a} :=
  (S.val.erase a).attach.map
    { toFun := fun x => ⟨x.1, (Finset.mem_erase.mp x.2).1⟩
      inj' := by
        intro x y h
        apply Subtype.ext
        exact congrArg (fun z : {x : ι // x ≠ a} => z.1) h }

/-- The vertex `S \ {a}` of the Johnson graph on `{x : ι // x ≠ a}`, for a `(k+1)`-set `S`
containing `a`; it is the point of the fiber `fiberAt a` corresponding to `S`. -/
def eraseFiber [DecidableEq ι] (a : ι) (S : Vertices ι (k + 1)) (ha : a ∈ S.val) :
    Vertices {x : ι // x ≠ a} k :=
  ⟨eraseFiberVal a S, by
    simp [eraseFiberVal, Finset.card_erase_of_mem ha, S.property]⟩

theorem mem_eraseFiber [DecidableEq ι] (a : ι) (S : Vertices ι (k + 1)) (ha : a ∈ S.val)
    (x : ι) (hxa : x ≠ a) :
    (⟨x, hxa⟩ : {x : ι // x ≠ a}) ∈ (eraseFiber a S ha).val ↔ x ∈ S.val := by
  change (⟨x, hxa⟩ : {x : ι // x ≠ a}) ∈ eraseFiberVal a S ↔ x ∈ S.val
  constructor
  · intro hx
    rcases Finset.mem_map.mp hx with ⟨w, hw, hwx⟩
    have hw' : w.1 ∈ S.val.erase a := w.2
    have hval : w.1 = x := congrArg Subtype.val hwx
    rw [hval] at hw'
    exact (Finset.mem_erase.mp hw').2
  · intro hx
    let w : {y // y ∈ S.val.erase a} := ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
    apply Finset.mem_map.mpr
    refine ⟨w, Finset.mem_attach _ w, ?_⟩
    apply Subtype.ext
    rfl

theorem coordIndicator_eraseFiber [DecidableEq ι] (a : ι) (S : Vertices ι (k + 1))
    (ha : a ∈ S.val) (x : {x : ι // x ≠ a}) :
    coordIndicator k x (eraseFiber a S ha) = if x.val ∈ S.val then 1 else 0 := by
  have h := mem_eraseFiber a S ha x.val x.property
  unfold coordIndicator
  by_cases hx : x.val ∈ S.val
  · have hmem : x ∈ (eraseFiber a S ha).val := h.mpr hx
    simp [hmem, hx]
  · have hmem : x ∉ (eraseFiber a S ha).val := fun hm => hx (h.mp hm)
    simp [hmem, hx]

theorem fiberAt_eraseFiber [DecidableEq ι] (a : ι) (S : Vertices ι (k + 1)) (ha : a ∈ S.val)
    (f : Vertices ι (k + 1) → ℝ) :
    fiberAt a f (eraseFiber a S ha) = f S := by
  unfold fiberAt
  apply congrArg f
  apply Subtype.ext
  ext x
  rw [Finset.mem_insert, Finset.mem_map]
  constructor
  · rintro (rfl | ⟨z, hz, rfl⟩)
    · exact ha
    · rcases Finset.mem_map.mp hz with ⟨w, hw, rfl⟩
      simp only [Finset.mem_attach] at hw
      exact Finset.mem_erase.mp w.2 |>.2
  · intro hx
    by_cases hxa : x = a
    · exact Or.inl hxa
    · right
      refine ⟨⟨x, hxa⟩, ?_, rfl⟩
      let w : {y // y ∈ S.val.erase a} := ⟨x, Finset.mem_erase.mpr ⟨hxa, hx⟩⟩
      exact Finset.mem_map.mpr ⟨w, Finset.mem_attach _ w, rfl⟩

lemma exists_vertex_superset_disjoint [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hcard : Fintype.card ι = k + l + 1)
    (r t : Finset ι) (hdis : Disjoint r t) (hr : r.card ≤ k + 1) (ht : t.card ≤ l) :
    ∃ S : Vertices ι (k + 1), r ⊆ S.val ∧ Disjoint S.val t := by
  have hsub : r ⊆ (Finset.univ : Finset ι) \ t := by
    intro x hx
    exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ x, Finset.disjoint_left.mp hdis hx⟩
  have hle : k + 1 ≤ ((Finset.univ : Finset ι) \ t).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ t), Finset.card_univ, hcard]
    omega
  obtain ⟨u, hru, hut, hucard⟩ :=
    Finset.exists_subsuperset_card_eq hsub hr hle
  refine ⟨⟨u, hucard⟩, hru, ?_⟩
  rw [Finset.disjoint_left]
  intro x hx hxt
  exact (Finset.mem_sdiff.mp (hut hx)).2 hxt

/-- Two fiber classifications `ca` of `f_a` and `cb` of `f_b` that agree on every vertex through
both `a` and `b` are in the paper's intermediate list of possible pairs `(f_a, f_b)` in the
proof of Lemma 3.1, with matching signs. The list still contains the two exceptional
`(b^±, a^±)` pairs; `johnson_pair` removes them using a third fiber. -/
theorem compatible_classifications_on_overlap {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l)
    {ι : Type} [DecidableEq ι] [Fintype ι]
    (hcard : Fintype.card ι = k + l + 1) {a b : ι} (hab : a ≠ b)
    (ca : Classification {x : ι // x ≠ a} k) (cb : Classification {x : ι // x ≠ b} k)
    (hagree : ∀ (S : Vertices ι (k + 1)) (ha : a ∈ S.val) (hb : b ∈ S.val),
      ca.toFun (eraseFiber a S ha) = cb.toFun (eraseFiber b S hb)) :
    (ca = .const1 ∧ cb = .const1) ∨
    (ca = .const0 ∧ cb = .const0) ∨
    (ca = .const1 ∧ cb = .coordPos ⟨a, hab⟩) ∨
    (ca = .const0 ∧ cb = .coordNeg ⟨a, hab⟩) ∨
    (ca = .coordPos ⟨b, hab.symm⟩ ∧ cb = .const1) ∨
    (ca = .coordNeg ⟨b, hab.symm⟩ ∧ cb = .const0) ∨
    (ca = .coordPos ⟨b, hab.symm⟩ ∧ cb = .coordPos ⟨a, hab⟩) ∨
    (ca = .coordNeg ⟨b, hab.symm⟩ ∧ cb = .coordNeg ⟨a, hab⟩) ∨
    (∃ (x : ι) (hxa : x ≠ a) (hxb : x ≠ b),
      (ca = .coordPos ⟨x, hxa⟩ ∧ cb = .coordPos ⟨x, hxb⟩) ∨
      (ca = .coordNeg ⟨x, hxa⟩ ∧ cb = .coordNeg ⟨x, hxb⟩)) := by
  have hcard2 (x y : ι) : ({x, y} : Finset ι).card ≤ 2 := by
    calc
      ({x, y} : Finset ι).card ≤ ({y} : Finset ι).card + 1 :=
        Finset.card_insert_le x {y}
      _ ≤ 2 := by simp
  have hcard3 (x y z : ι) : ({x, y, z} : Finset ι).card ≤ 3 := by
    calc
      ({x, y, z} : Finset ι).card ≤ ({y, z} : Finset ι).card + 1 :=
        Finset.card_insert_le x {y, z}
      _ ≤ (({z} : Finset ι).card + 1) + 1 := by
        gcongr
        exact Finset.card_insert_le y {z}
      _ ≤ 3 := by simp
  have hreq2 (x y : ι) : ({x, y} : Finset ι).card ≤ k + 1 := by
    have hx := hcard2 x y
    omega
  have hreq3 (x y z : ι) : ({x, y, z} : Finset ι).card ≤ k + 1 := by
    have hx := hcard3 x y z
    omega
  have hforbid1 (x : ι) : ({x} : Finset ι).card ≤ l := by
    simp
    omega
  have hforbid2 (x y : ι) : ({x, y} : Finset ι).card ≤ l := by
    have hx := hcard2 x y
    omega
  have hdis2single (u v w : ι) (hwu : w ≠ u) (hwv : w ≠ v) :
      Disjoint ({u, v} : Finset ι) {w} := by
    rw [Finset.disjoint_left]
    intro x hx hxw
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxw
    rcases hx with rfl | rfl
    · exact hwu hxw.symm
    · exact hwv hxw.symm
  have hdis3single (u v w z : ι) (hzu : z ≠ u) (hzv : z ≠ v) (hzw : z ≠ w) :
      Disjoint ({u, v, w} : Finset ι) {z} := by
    rw [Finset.disjoint_left]
    intro x hx hxz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxz
    rcases hx with rfl | rfl | rfl
    · exact hzu hxz.symm
    · exact hzv hxz.symm
    · exact hzw hxz.symm
  have hdis2pair (u v w z : ι) (hwu : w ≠ u) (hwv : w ≠ v)
      (hzu : z ≠ u) (hzv : z ≠ v) (hwz : w ≠ z) :
      Disjoint ({u, v} : Finset ι) {w, z} := by
    rw [Finset.disjoint_left]
    intro x hx hxwz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx hxwz
    rcases hx with rfl | rfl
    · rcases hxwz with rfl | rfl
      · exact hwu rfl
      · exact hzu rfl
    · rcases hxwz with rfl | rfl
      · exact hwv rfl
      · exact hzv rfl
  have hposA (S : Vertices ι (k + 1)) (ha : a ∈ S.val)
      (x : {x : ι // x ≠ a}) :
      coordIndicator k x (eraseFiber a S ha) = if x.val ∈ S.val then 1 else 0 :=
    coordIndicator_eraseFiber a S ha x
  have hposB (S : Vertices ι (k + 1)) (hb : b ∈ S.val)
      (x : {x : ι // x ≠ b}) :
      coordIndicator k x (eraseFiber b S hb) = if x.val ∈ S.val then 1 else 0 :=
    coordIndicator_eraseFiber b S hb x
  have hcontra (S : Vertices ι (k + 1)) (ha : a ∈ S.val) (hb : b ∈ S.val)
      (u v : ℝ) (hleft : ca.toFun (eraseFiber a S ha) = u)
      (hright : cb.toFun (eraseFiber b S hb) = v) (huv : u ≠ v) : False := by
    apply huv
    calc
      u = ca.toFun (eraseFiber a S ha) := hleft.symm
      _ = cb.toFun (eraseFiber b S hb) := hagree S ha hb
      _ = v := hright
  cases ca with
  | const1 =>
    cases cb with
    | const1 => exact Or.inl ⟨rfl, rfl⟩
    | const0 =>
      exfalso
      obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} ∅
        (by simp) (hreq2 a b) (by simp)
      have haS : a ∈ S.val := hS (by simp)
      have hbS : b ∈ S.val := hS (by simp)
      apply hcontra S haS hbS 1 0 <;> simp [Classification.toFun]
    | coordPos y =>
      by_cases hy : y.val = a
      · have hyEq : y = (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
          apply Subtype.ext
          exact hy
        have hclassEq : Classification.coordPos (k := k) y =
            Classification.coordPos (k := k) (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
          rw [hyEq]
        exact Or.inr (Or.inr (Or.inl ⟨rfl, hclassEq⟩))
      · exfalso
        obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {y.val}
          (hdis2single a b y.val hy y.property) (hreq2 a b) (hforbid1 y.val)
        have haS : a ∈ S.val := hS (by simp)
        have hbS : b ∈ S.val := hS (by simp)
        have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
        apply hcontra S haS hbS 1 0
        · simp [Classification.toFun]
        · simp [Classification.toFun, hposB S hbS y, hyS]
        · norm_num
    | coordNeg y =>
      exfalso
      obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, y.val} ∅
        (by simp) (hreq3 a b y.val) (by simp)
      have haS : a ∈ S.val := hS (by simp)
      have hbS : b ∈ S.val := hS (by simp)
      have hyS : y.val ∈ S.val := hS (by simp)
      apply hcontra S haS hbS 1 0
      · simp [Classification.toFun]
      · simp [Classification.toFun, hposB S hbS y, hyS]
      · norm_num
  | const0 =>
    cases cb with
    | const0 => exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    | const1 =>
      exfalso
      obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} ∅
        (by simp) (hreq2 a b) (by simp)
      have haS : a ∈ S.val := hS (by simp)
      have hbS : b ∈ S.val := hS (by simp)
      apply hcontra S haS hbS 0 1 <;> simp [Classification.toFun]
    | coordPos y =>
      exfalso
      obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, y.val} ∅
        (by simp) (hreq3 a b y.val) (by simp)
      have haS : a ∈ S.val := hS (by simp)
      have hbS : b ∈ S.val := hS (by simp)
      have hyS : y.val ∈ S.val := hS (by simp)
      apply hcontra S haS hbS 0 1
      · simp [Classification.toFun]
      · simp [Classification.toFun, hposB S hbS y, hyS]
      · norm_num
    | coordNeg y =>
      by_cases hy : y.val = a
      · have hyEq : y = (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
          apply Subtype.ext
          exact hy
        have hclassEq : Classification.coordNeg (k := k) y =
            Classification.coordNeg (k := k) (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
          rw [hyEq]
        exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, hclassEq⟩)))
      · exfalso
        obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {y.val}
          (hdis2single a b y.val hy y.property) (hreq2 a b) (hforbid1 y.val)
        have haS : a ∈ S.val := hS (by simp)
        have hbS : b ∈ S.val := hS (by simp)
        have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
        apply hcontra S haS hbS 0 1
        · simp [Classification.toFun]
        · simp [Classification.toFun, hposB S hbS y, hyS]
        · norm_num
  | coordPos x =>
    cases cb with
    | const1 =>
      by_cases hx : x.val = b
      · have hxEq : x = (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
          apply Subtype.ext
          exact hx
        have hclassEq : Classification.coordPos (k := k) x =
            Classification.coordPos (k := k) (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
          rw [hxEq]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hclassEq, rfl⟩))))
      · exfalso
        obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {x.val}
          (hdis2single a b x.val x.property hx) (hreq2 a b) (hforbid1 x.val)
        have haS : a ∈ S.val := hS (by simp)
        have hbS : b ∈ S.val := hS (by simp)
        have hxS : x.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
        apply hcontra S haS hbS 0 1
        · simp [Classification.toFun, hposA S haS x, hxS]
        · simp [Classification.toFun]
        · norm_num
    | const0 =>
      exfalso
      obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} ∅
        (by simp) (hreq3 a b x.val) (by simp)
      have haS : a ∈ S.val := hS (by simp)
      have hbS : b ∈ S.val := hS (by simp)
      have hxS : x.val ∈ S.val := hS (by simp)
      apply hcontra S haS hbS 1 0
      · simp [Classification.toFun, hposA S haS x, hxS]
      · simp [Classification.toFun]
      · norm_num
    | coordPos y =>
      by_cases hx : x.val = b
      · by_cases hy : y.val = a
        · have hxEq : x = (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
            apply Subtype.ext
            exact hx
          have hyEq : y = (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
            apply Subtype.ext
            exact hy
          have hcx : Classification.coordPos (k := k) x =
              Classification.coordPos (k := k) (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
            rw [hxEq]
          have hcy : Classification.coordPos (k := k) y =
              Classification.coordPos (k := k) (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
            rw [hyEq]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hcx, hcy⟩))))))
        · exfalso
          obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {y.val}
            (hdis2single a b y.val hy y.property) (hreq2 a b) (hforbid1 y.val)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
          have hxS : x.val ∈ S.val := by simpa [hx] using hbS
          apply hcontra S haS hbS 1 0
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
      · by_cases hy : y.val = a
        · exfalso
          obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {x.val}
            (hdis2single a b x.val x.property hx) (hreq2 a b) (hforbid1 x.val)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hxS : x.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
          have hyS : y.val ∈ S.val := by simpa [hy] using haS
          apply hcontra S haS hbS 0 1
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
        · by_cases hxy : x.val = y.val
          · have hyb : x.val ≠ b := by simpa [hxy] using y.property
            have hcy : Classification.coordPos (k := k) y =
                Classification.coordPos (k := k) (⟨x.val, hyb⟩ : {x : ι // x ≠ b}) := by
              apply congrArg (Classification.coordPos (k := k))
              apply Subtype.ext
              exact hxy.symm
            exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
              (Or.inr ⟨x.val, x.property, hyb, Or.inl ⟨rfl, hcy⟩⟩)))))))
          · exfalso
            obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} {y.val}
              (hdis3single a b x.val y.val hy y.property (Ne.symm hxy)) (hreq3 a b x.val)
                (hforbid1 y.val)
            have haS : a ∈ S.val := hS (by simp)
            have hbS : b ∈ S.val := hS (by simp)
            have hxS : x.val ∈ S.val := hS (by simp)
            have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
            apply hcontra S haS hbS 1 0
            · simp [Classification.toFun, hposA S haS x, hxS]
            · simp [Classification.toFun, hposB S hbS y, hyS]
            · norm_num
    | coordNeg y =>
      exfalso
      by_cases hx : x.val = b
      · by_cases hy : y.val = a
        · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} ∅
            (by simp) (hreq2 a b) (by simp)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          apply hcontra S haS hbS 1 0
          · have hxS : x.val ∈ S.val := by simpa [hx] using hbS
            simp [Classification.toFun, hposA S haS x, hxS]
          · have hyS : y.val ∈ S.val := by simpa [hy] using haS
            simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
        · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, y.val} ∅
            (by simp) (hreq3 a b y.val) (by simp)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hyS : y.val ∈ S.val := hS (by simp)
          apply hcontra S haS hbS 1 0
          · have hxS : x.val ∈ S.val := by simpa [hx] using hbS
            simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
      · by_cases hy : y.val = a
        · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} ∅
            (by simp) (hreq3 a b x.val) (by simp)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hxS : x.val ∈ S.val := hS (by simp)
          apply hcontra S haS hbS 1 0
          · simp [Classification.toFun, hposA S haS x, hxS]
          · have hyS : y.val ∈ S.val := by simpa [hy] using haS
            simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
        · by_cases hxy : x.val = y.val
          · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} ∅
              (by simp) (hreq3 a b x.val) (by simp)
            have haS : a ∈ S.val := hS (by simp)
            have hbS : b ∈ S.val := hS (by simp)
            have hxS : x.val ∈ S.val := hS (by simp)
            apply hcontra S haS hbS 1 0
            · simp [Classification.toFun, hposA S haS x, hxS]
            · have hyS : y.val ∈ S.val := by simpa [hxy] using hxS
              simp [Classification.toFun, hposB S hbS y, hyS]
            · norm_num
          · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {x.val, y.val}
              (hdis2pair a b x.val y.val x.property hx hy y.property hxy)
                (hreq2 a b) (hforbid2 x.val y.val)
            have haS : a ∈ S.val := hS (by simp)
            have hbS : b ∈ S.val := hS (by simp)
            have hxS : x.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
            have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
            apply hcontra S haS hbS 0 1
            · simp [Classification.toFun, hposA S haS x, hxS]
            · simp [Classification.toFun, hposB S hbS y, hyS]
            · norm_num
  | coordNeg x =>
    cases cb with
    | const1 =>
      exfalso
      obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} ∅
        (by simp) (hreq3 a b x.val) (by simp)
      have haS : a ∈ S.val := hS (by simp)
      have hbS : b ∈ S.val := hS (by simp)
      have hxS : x.val ∈ S.val := hS (by simp)
      apply hcontra S haS hbS 0 1
      · simp [Classification.toFun, hposA S haS x, hxS]
      · simp [Classification.toFun]
      · norm_num
    | const0 =>
      by_cases hx : x.val = b
      · have hxEq : x = (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
          apply Subtype.ext
          exact hx
        have hclassEq : Classification.coordNeg (k := k) x =
            Classification.coordNeg (k := k) (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
          rw [hxEq]
        exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨hclassEq, rfl⟩)))))
      · exfalso
        obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {x.val}
          (hdis2single a b x.val x.property hx) (hreq2 a b) (hforbid1 x.val)
        have haS : a ∈ S.val := hS (by simp)
        have hbS : b ∈ S.val := hS (by simp)
        have hxS : x.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
        apply hcontra S haS hbS 1 0
        · simp [Classification.toFun, hposA S haS x, hxS]
        · simp [Classification.toFun]
        · norm_num
    | coordPos y =>
      exfalso
      by_cases hx : x.val = b
      · by_cases hy : y.val = a
        · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} ∅
            (by simp) (hreq2 a b) (by simp)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hxS : x.val ∈ S.val := by simpa [hx] using hbS
          have hyS : y.val ∈ S.val := by simpa [hy] using haS
          apply hcontra S haS hbS 0 1
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
        · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, y.val} ∅
            (by simp) (hreq3 a b y.val) (by simp)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hxS : x.val ∈ S.val := by simpa [hx] using hbS
          have hyS : y.val ∈ S.val := hS (by simp)
          apply hcontra S haS hbS 0 1
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
      · by_cases hy : y.val = a
        · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} ∅
            (by simp) (hreq3 a b x.val) (by simp)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hxS : x.val ∈ S.val := hS (by simp)
          have hyS : y.val ∈ S.val := by simpa [hy] using haS
          apply hcontra S haS hbS 0 1
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
        · by_cases hxy : x.val = y.val
          · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} ∅
              (by simp) (hreq3 a b x.val) (by simp)
            have haS : a ∈ S.val := hS (by simp)
            have hbS : b ∈ S.val := hS (by simp)
            have hxS : x.val ∈ S.val := hS (by simp)
            have hyS : y.val ∈ S.val := by simpa [hxy] using hxS
            apply hcontra S haS hbS 0 1
            · simp [Classification.toFun, hposA S haS x, hxS]
            · simp [Classification.toFun, hposB S hbS y, hyS]
            · norm_num
          · obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {x.val, y.val}
              (hdis2pair a b x.val y.val x.property hx hy y.property hxy)
                (hreq2 a b) (hforbid2 x.val y.val)
            have haS : a ∈ S.val := hS (by simp)
            have hbS : b ∈ S.val := hS (by simp)
            have hxS : x.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
            have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
            apply hcontra S haS hbS 1 0
            · simp [Classification.toFun, hposA S haS x, hxS]
            · simp [Classification.toFun, hposB S hbS y, hyS]
            · norm_num
    | coordNeg y =>
      by_cases hx : x.val = b
      · by_cases hy : y.val = a
        · have hxEq : x = (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
            apply Subtype.ext
            exact hx
          have hyEq : y = (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
            apply Subtype.ext
            exact hy
          have hcx : Classification.coordNeg (k := k) x =
              Classification.coordNeg (k := k) (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) := by
            rw [hxEq]
          have hcy : Classification.coordNeg (k := k) y =
              Classification.coordNeg (k := k) (⟨a, hab⟩ : {x : ι // x ≠ b}) := by
            rw [hyEq]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr
            (Or.inl ⟨hcx, hcy⟩)))))))
        · exfalso
          obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {y.val}
            (hdis2single a b y.val hy y.property) (hreq2 a b) (hforbid1 y.val)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
          have hxS : x.val ∈ S.val := by simpa [hx] using hbS
          apply hcontra S haS hbS 0 1
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
      · by_cases hy : y.val = a
        · exfalso
          obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b} {x.val}
            (hdis2single a b x.val x.property hx) (hreq2 a b) (hforbid1 x.val)
          have haS : a ∈ S.val := hS (by simp)
          have hbS : b ∈ S.val := hS (by simp)
          have hxS : x.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
          have hyS : y.val ∈ S.val := by simpa [hy] using haS
          apply hcontra S haS hbS 1 0
          · simp [Classification.toFun, hposA S haS x, hxS]
          · simp [Classification.toFun, hposB S hbS y, hyS]
          · norm_num
        · by_cases hxy : x.val = y.val
          · have hyb : x.val ≠ b := by simpa [hxy] using y.property
            have hcy : Classification.coordNeg (k := k) y =
                Classification.coordNeg (k := k)
                  (⟨x.val, hyb⟩ : {x : ι // x ≠ b}) := by
              apply congrArg (Classification.coordNeg (k := k))
              apply Subtype.ext
              exact hxy.symm
            right
            right
            right
            right
            right
            right
            right
            right
            refine ⟨x.val, x.property, hyb, ?_⟩
            exact Or.inr ⟨rfl, hcy⟩
          · exfalso
            obtain ⟨S, hS, hdis⟩ := exists_vertex_superset_disjoint hcard {a, b, x.val} {y.val}
              (hdis3single a b x.val y.val hy y.property (Ne.symm hxy)) (hreq3 a b x.val)
                (hforbid1 y.val)
            have haS : a ∈ S.val := hS (by simp)
            have hbS : b ∈ S.val := hS (by simp)
            have hxS : x.val ∈ S.val := hS (by simp)
            have hyS : y.val ∉ S.val := fun h => Finset.disjoint_left.mp hdis h (by simp)
            apply hcontra S haS hbS 0 1
            · simp [Classification.toFun, hposA S haS x, hxS]
            · simp [Classification.toFun, hposB S hbS y, hyS]
            · norm_num

/-- **Lemma 3.1 of Filmus–Ihringer.**

For a Boolean degree-1 function `f` on `Vertices ι (k+1)` with `Fintype.card ι = k + l + 1`,
`k, l ≥ 2`, and distinct ground-set elements `a ≠ b`, the classifications of the fibers `f_a`
and `f_b` (which exist by `PJohnson k l`) satisfy exactly one of the paper's four cases
(with "the signs agree" on each side): both constant and
equal (`1^± , 1^±`); `f_a = 1^±, f_b = a^±` (same sign); `f_a = b^±, f_b = 1^±` (same sign); or
both equal to the same third coordinate's indicator with matching sign (`x^±, x^±` for some
`x ≠ a, b`). This conclusion excludes both the swapped-coordinate case
`(f_a, f_b) = (b^±, a^±)` and indicators of two distinct third coordinates. -/
theorem johnson_pair {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) {ι : Type} [DecidableEq ι] [Fintype ι]
    (hcard : Fintype.card ι = k + l + 1) (hPkl : PJohnson k l) (f : Vertices ι (k + 1) → ℝ)
    (hf : IsBooleanDegreeOne (coordIndicator (k + 1)) f) {a b : ι} (hab : a ≠ b) :
    ∃ (ca : Classification {x : ι // x ≠ a} k) (cb : Classification {x : ι // x ≠ b} k),
      fiberAt a f = ca.toFun ∧ fiberAt b f = cb.toFun ∧
        ((ca = .const1 ∧ cb = .const1) ∨
         (ca = .const0 ∧ cb = .const0) ∨
         (ca = .const1 ∧ cb = .coordPos ⟨a, hab⟩) ∨
         (ca = .const0 ∧ cb = .coordNeg ⟨a, hab⟩) ∨
         (ca = .coordPos ⟨b, hab.symm⟩ ∧ cb = .const1) ∨
         (ca = .coordNeg ⟨b, hab.symm⟩ ∧ cb = .const0) ∨
         (∃ (x : ι) (hxa : x ≠ a) (hxb : x ≠ b),
           (ca = .coordPos ⟨x, hxa⟩ ∧ cb = .coordPos ⟨x, hxb⟩) ∨
           (ca = .coordNeg ⟨x, hxa⟩ ∧ cb = .coordNeg ⟨x, hxb⟩))) := by
  have hcarda : Fintype.card {x : ι // x ≠ a} = k + l := by
    rw [Fintype.card_subtype_compl]
    simp [hcard]
  have hcardb : Fintype.card {x : ι // x ≠ b} = k + l := by
    rw [Fintype.card_subtype_compl]
    simp [hcard]
  have hclassa : IsClassified {x : ι // x ≠ a} k := hPkl _ hcarda
  have hclassb : IsClassified {x : ι // x ≠ b} k := hPkl _ hcardb
  obtain ⟨ca, hca⟩ := hclassa (fiberAt a f) (isBooleanDegreeOne_fiberAt a hf)
  obtain ⟨cb, hcb⟩ := hclassb (fiberAt b f) (isBooleanDegreeOne_fiberAt b hf)
  have hagree (S : Vertices ι (k + 1)) (ha : a ∈ S.val) (hb : b ∈ S.val) :
      ca.toFun (eraseFiber a S ha) = cb.toFun (eraseFiber b S hb) := by
    calc
      ca.toFun (eraseFiber a S ha) = fiberAt a f (eraseFiber a S ha) :=
        (congrFun hca (eraseFiber a S ha)).symm
      _ = f S := fiberAt_eraseFiber a S ha f
      _ = fiberAt b f (eraseFiber b S hb) := (fiberAt_eraseFiber b S hb f).symm
      _ = cb.toFun (eraseFiber b S hb) := congrFun hcb (eraseFiber b S hb)
  have hcompat := compatible_classifications_on_overlap hk hl hcard hab ca cb hagree
  rcases hcompat with h | h | h | h | h | h | h | h | h
  · exact ⟨ca, cb, hca, hcb, Or.inl h⟩
  · exact ⟨ca, cb, hca, hcb, Or.inr (Or.inl h)⟩
  · exact ⟨ca, cb, hca, hcb, Or.inr (Or.inr (Or.inl h))⟩
  · exact ⟨ca, cb, hca, hcb, Or.inr (Or.inr (Or.inr (Or.inl h)))⟩
  · exact ⟨ca, cb, hca, hcb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h))))⟩
  · exact ⟨ca, cb, hca, hcb, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))⟩
  · rcases h with ⟨hcaClass, hcbClass⟩
    subst ca
    subst cb
    have hex : ∃ c : ι, c ≠ a ∧ c ≠ b := by
      by_contra hnone
      have hsub : (Finset.univ : Finset ι) ⊆ {a, b} := by
        intro c hc
        by_cases hca : c = a
        · exact Finset.mem_insert.mpr (Or.inl hca)
        · have hcb : c = b := by
            by_contra hcb
            exact hnone ⟨c, hca, hcb⟩
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hcb))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard] at hle
      simp [hab] at hle
      omega
    obtain ⟨c, hca0, hcb0⟩ := hex
    have hcardc : Fintype.card {x : ι // x ≠ c} = k + l := by
      rw [Fintype.card_subtype_compl]
      simp [hcard]
    have hclassc : IsClassified {x : ι // x ≠ c} k := hPkl _ hcardc
    obtain ⟨cc, hcc⟩ := hclassc (fiberAt c f) (isBooleanDegreeOne_fiberAt c hf)
    have hagreeAC (S : Vertices ι (k + 1)) (ha : a ∈ S.val) (hc : c ∈ S.val) :
        (.coordPos (k := k) (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) : Classification {x : ι // x ≠ a} k).toFun
            (eraseFiber a S ha) = cc.toFun (eraseFiber c S hc) := by
      calc
        _ = fiberAt a f (eraseFiber a S ha) := (congrFun hca (eraseFiber a S ha)).symm
        _ = f S := fiberAt_eraseFiber a S ha f
        _ = fiberAt c f (eraseFiber c S hc) := (fiberAt_eraseFiber c S hc f).symm
        _ = cc.toFun (eraseFiber c S hc) := congrFun hcc (eraseFiber c S hc)
    have hagreeBC (S : Vertices ι (k + 1)) (hb : b ∈ S.val) (hc : c ∈ S.val) :
        (.coordPos (k := k) (⟨a, hab⟩ : {x : ι // x ≠ b}) : Classification {x : ι // x ≠ b} k).toFun
            (eraseFiber b S hb) = cc.toFun (eraseFiber c S hc) := by
      calc
        _ = fiberAt b f (eraseFiber b S hb) := (congrFun hcb (eraseFiber b S hb)).symm
        _ = f S := fiberAt_eraseFiber b S hb f
        _ = fiberAt c f (eraseFiber c S hc) := (fiberAt_eraseFiber c S hc f).symm
        _ = cc.toFun (eraseFiber c S hc) := congrFun hcc (eraseFiber c S hc)
    have hAC := compatible_classifications_on_overlap hk hl hcard (a := a) (b := c)
      (Ne.symm hca0) (.coordPos ⟨b, hab.symm⟩) cc hagreeAC
    have hBC := compatible_classifications_on_overlap hk hl hcard (a := b) (b := c)
      (Ne.symm hcb0) (.coordPos ⟨a, hab⟩) cc hagreeBC
    have hccB : cc = (.coordPos (k := k) (⟨b, hcb0.symm⟩ : {x : ι // x ≠ c})) := by
      rcases hAC with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · cases h1.1
      · cases h2.1
      · cases h3.1
      · cases h4.1
      · have hs : (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) = ⟨c, hca0⟩ := by
          injection h5.1
        have hbc : b = c := congrArg Subtype.val hs
        exact (hcb0 hbc.symm).elim
      · cases h6.1
      · have hs : (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) = ⟨c, hca0⟩ := by
          injection h7.1
        have hbc : b = c := congrArg Subtype.val hs
        exact (hcb0 hbc.symm).elim
      · cases h8.1
      · rcases h9 with ⟨x, hxa, hxc, hinner⟩
        rcases hinner with hpos | hneg
        · have hs : (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) = ⟨x, hxa⟩ := by
            injection hpos.1
          have hbx : b = x := congrArg Subtype.val hs
          have hs' : (⟨x, hxc⟩ : {x : ι // x ≠ c}) = ⟨b, hcb0.symm⟩ := by
            apply Subtype.ext
            exact hbx.symm
          rw [hs'] at hpos
          exact hpos.2
        · cases hneg.1
    have hccA : cc = (.coordPos (k := k) (⟨a, hca0.symm⟩ : {x : ι // x ≠ c})) := by
      rcases hBC with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · cases h1.1
      · cases h2.1
      · cases h3.1
      · cases h4.1
      · have hs : (⟨a, hab⟩ : {x : ι // x ≠ b}) = ⟨c, hcb0⟩ := by
          injection h5.1
        have hac : a = c := congrArg Subtype.val hs
        exact (hca0 hac.symm).elim
      · cases h6.1
      · have hs : (⟨a, hab⟩ : {x : ι // x ≠ b}) = ⟨c, hcb0⟩ := by
          injection h7.1
        have hac : a = c := congrArg Subtype.val hs
        exact (hca0 hac.symm).elim
      · cases h8.1
      · rcases h9 with ⟨x, hxb, hxc, hinner⟩
        rcases hinner with hpos | hneg
        · have hs : (⟨a, hab⟩ : {x : ι // x ≠ b}) = ⟨x, hxb⟩ := by
            injection hpos.1
          have hax : a = x := congrArg Subtype.val hs
          have hs' : (⟨x, hxc⟩ : {x : ι // x ≠ c}) = ⟨a, hca0.symm⟩ := by
            apply Subtype.ext
            exact hax.symm
          rw [hs'] at hpos
          exact hpos.2
        · cases hneg.1
    have hEq :
        (.coordPos (k := k) (⟨b, hcb0.symm⟩ : {x : ι // x ≠ c}) : Classification {x : ι // x ≠ c} k) =
          .coordPos ⟨a, hca0.symm⟩ := hccB.symm.trans hccA
    have hs : (⟨b, hcb0.symm⟩ : {x : ι // x ≠ c}) = ⟨a, hca0.symm⟩ := by
      injection hEq
    have hba : b = a := congrArg Subtype.val hs
    exact (hab hba.symm).elim
  · rcases h with ⟨hcaClass, hcbClass⟩
    subst ca
    subst cb
    have hex : ∃ c : ι, c ≠ a ∧ c ≠ b := by
      by_contra hnone
      have hsub : (Finset.univ : Finset ι) ⊆ {a, b} := by
        intro c hc
        by_cases hca : c = a
        · exact Finset.mem_insert.mpr (Or.inl hca)
        · have hcb : c = b := by
            by_contra hcb
            exact hnone ⟨c, hca, hcb⟩
          exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hcb))
      have hle := Finset.card_le_card hsub
      rw [Finset.card_univ, hcard] at hle
      simp [hab] at hle
      omega
    obtain ⟨c, hca0, hcb0⟩ := hex
    have hcardc : Fintype.card {x : ι // x ≠ c} = k + l := by
      rw [Fintype.card_subtype_compl]
      simp [hcard]
    have hclassc : IsClassified {x : ι // x ≠ c} k := hPkl _ hcardc
    obtain ⟨cc, hcc⟩ := hclassc (fiberAt c f) (isBooleanDegreeOne_fiberAt c hf)
    have hagreeAC (S : Vertices ι (k + 1)) (ha : a ∈ S.val) (hc : c ∈ S.val) :
        (.coordNeg (k := k) (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) : Classification {x : ι // x ≠ a} k).toFun
            (eraseFiber a S ha) = cc.toFun (eraseFiber c S hc) := by
      calc
        _ = fiberAt a f (eraseFiber a S ha) := (congrFun hca (eraseFiber a S ha)).symm
        _ = f S := fiberAt_eraseFiber a S ha f
        _ = fiberAt c f (eraseFiber c S hc) := (fiberAt_eraseFiber c S hc f).symm
        _ = cc.toFun (eraseFiber c S hc) := congrFun hcc (eraseFiber c S hc)
    have hagreeBC (S : Vertices ι (k + 1)) (hb : b ∈ S.val) (hc : c ∈ S.val) :
        (.coordNeg (k := k) (⟨a, hab⟩ : {x : ι // x ≠ b}) : Classification {x : ι // x ≠ b} k).toFun
            (eraseFiber b S hb) = cc.toFun (eraseFiber c S hc) := by
      calc
        _ = fiberAt b f (eraseFiber b S hb) := (congrFun hcb (eraseFiber b S hb)).symm
        _ = f S := fiberAt_eraseFiber b S hb f
        _ = fiberAt c f (eraseFiber c S hc) := (fiberAt_eraseFiber c S hc f).symm
        _ = cc.toFun (eraseFiber c S hc) := congrFun hcc (eraseFiber c S hc)
    have hAC := compatible_classifications_on_overlap hk hl hcard (a := a) (b := c)
      (Ne.symm hca0) (.coordNeg ⟨b, hab.symm⟩) cc hagreeAC
    have hBC := compatible_classifications_on_overlap hk hl hcard (a := b) (b := c)
      (Ne.symm hcb0) (.coordNeg ⟨a, hab⟩) cc hagreeBC
    have hccB : cc = (.coordNeg (k := k) (⟨b, hcb0.symm⟩ : {x : ι // x ≠ c})) := by
      rcases hAC with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · cases h1.1
      · cases h2.1
      · cases h3.1
      · cases h4.1
      · cases h5.1
      · have hs : (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) = ⟨c, hca0⟩ := by
          injection h6.1
        have hbc : b = c := congrArg Subtype.val hs
        exact (hcb0 hbc.symm).elim
      · cases h7.1
      · have hs : (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) = ⟨c, hca0⟩ := by
          injection h8.1
        have hbc : b = c := congrArg Subtype.val hs
        exact (hcb0 hbc.symm).elim
      · rcases h9 with ⟨x, hxa, hxc, hinner⟩
        rcases hinner with hpos | hneg
        · cases hpos.1
        · have hs : (⟨b, hab.symm⟩ : {x : ι // x ≠ a}) = ⟨x, hxa⟩ := by
            injection hneg.1
          have hbx : b = x := congrArg Subtype.val hs
          have hs' : (⟨x, hxc⟩ : {x : ι // x ≠ c}) = ⟨b, hcb0.symm⟩ := by
            apply Subtype.ext
            exact hbx.symm
          rw [hs'] at hneg
          exact hneg.2
    have hccA : cc = (.coordNeg (k := k) (⟨a, hca0.symm⟩ : {x : ι // x ≠ c})) := by
      rcases hBC with h1 | h2 | h3 | h4 | h5 | h6 | h7 | h8 | h9
      · cases h1.1
      · cases h2.1
      · cases h3.1
      · cases h4.1
      · cases h5.1
      · have hs : (⟨a, hab⟩ : {x : ι // x ≠ b}) = ⟨c, hcb0⟩ := by
          injection h6.1
        have hac : a = c := congrArg Subtype.val hs
        exact (hca0 hac.symm).elim
      · cases h7.1
      · have hs : (⟨a, hab⟩ : {x : ι // x ≠ b}) = ⟨c, hcb0⟩ := by
          injection h8.1
        have hac : a = c := congrArg Subtype.val hs
        exact (hca0 hac.symm).elim
      · rcases h9 with ⟨x, hxb, hxc, hinner⟩
        rcases hinner with hpos | hneg
        · cases hpos.1
        · have hs : (⟨a, hab⟩ : {x : ι // x ≠ b}) = ⟨x, hxb⟩ := by
            injection hneg.1
          have hax : a = x := congrArg Subtype.val hs
          have hs' : (⟨x, hxc⟩ : {x : ι // x ≠ c}) = ⟨a, hca0.symm⟩ := by
            apply Subtype.ext
            exact hax.symm
          rw [hs'] at hneg
          exact hneg.2
    have hEq :
        (.coordNeg (k := k) (⟨b, hcb0.symm⟩ : {x : ι // x ≠ c}) : Classification {x : ι // x ≠ c} k) =
          .coordNeg ⟨a, hca0.symm⟩ := hccB.symm.trans hccA
    have hs : (⟨b, hcb0.symm⟩ : {x : ι // x ≠ c}) = ⟨a, hca0.symm⟩ := by
      injection hEq
    have hba : b = a := congrArg Subtype.val hs
    exact (hab hba.symm).elim
  · refine ⟨ca, cb, hca, hcb, ?_⟩
    right
    right
    right
    right
    right
    right
    exact h

lemma exists_vertex_superset_disjoint_card [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hk : 1 ≤ k) (hcard : Fintype.card ι = k + l)
    (r t : Finset ι) (hdis : Disjoint r t) (hr : r.card ≤ k) (ht : t.card ≤ l) :
    ∃ S : Vertices ι k, r ⊆ S.val ∧ Disjoint S.val t := by
  have hcard' : Fintype.card ι = (k - 1) + l + 1 := by omega
  obtain ⟨S, hS, hSt⟩ := exists_vertex_superset_disjoint
    (k := k - 1) (l := l) hcard' r t hdis (by omega) ht
  have hk' : k - 1 + 1 = k := by omega
  refine ⟨⟨S.val, ?_⟩, hS, hSt⟩
  simpa [hk'] using S.property

lemma classification_toFun_injective [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hk : 2 ≤ k) (hl : 2 ≤ l) (hcard : Fintype.card ι = k + l) :
    Function.Injective (fun c : Classification ι k => c.toFun) := by
  have hdis (x y : ι) (hxy : x ≠ y) : Disjoint ({x} : Finset ι) {y} := by
    rw [Finset.disjoint_left]
    intro z hz1 hz2
    simp only [Finset.mem_singleton] at hz1 hz2
    exact hxy (hz1.symm.trans hz2)
  have hpospos (x y : ι) (hxy : x ≠ y) :
      (.coordPos (k := k) x : Classification ι k).toFun ≠
        (.coordPos y : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, hS, hSt⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      ({x} : Finset ι) {y} (hdis x y hxy) (by simp; omega) (by simp; omega)
    have hxS : x ∈ S.val := hS (by simp)
    have hyS : y ∉ S.val := by
      intro hy
      exact (Finset.disjoint_left.mp hSt) hy (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS, hyS] at hv
  have hnegneg (x y : ι) (hxy : x ≠ y) :
      (.coordNeg (k := k) x : Classification ι k).toFun ≠
        (.coordNeg y : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, hS, hSt⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      ({x} : Finset ι) {y} (hdis x y hxy) (by simp; omega) (by simp; omega)
    have hxS : x ∈ S.val := hS (by simp)
    have hyS : y ∉ S.val := by
      intro hy
      exact (Finset.disjoint_left.mp hSt) hy (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS, hyS] at hv
  have hposneg (x y : ι) :
      (.coordPos (k := k) x : Classification ι k).toFun ≠
        (.coordNeg y : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, hS, -⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      ({x, y} : Finset ι) (∅ : Finset ι) (Finset.disjoint_empty_right _)
        (by
          calc
            ({x, y} : Finset ι).card ≤ ({y} : Finset ι).card + 1 :=
              Finset.card_insert_le _ _
            _ ≤ k := by simp; omega)
        (by simp)
    have hxS : x ∈ S.val := hS (by simp)
    have hyS : y ∈ S.val := hS (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS, hyS] at hv
  have hpos0 (x : ι) :
      (.coordPos (k := k) x : Classification ι k).toFun ≠
        (.const0 : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, hS, -⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      ({x} : Finset ι) (∅ : Finset ι) (Finset.disjoint_empty_right _)
        (by simp; omega) (by simp)
    have hxS : x ∈ S.val := hS (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS] at hv
  have hpos1 (x : ι) :
      (.coordPos (k := k) x : Classification ι k).toFun ≠
        (.const1 : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, -, hSt⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      (∅ : Finset ι) {x} (Finset.disjoint_empty_left _)
        (by simp) (by simp; omega)
    have hxS : x ∉ S.val := by
      intro hx
      exact (Finset.disjoint_left.mp hSt) hx (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS] at hv
  have hneg0 (x : ι) :
      (.coordNeg (k := k) x : Classification ι k).toFun ≠
        (.const0 : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, -, hSt⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      (∅ : Finset ι) {x} (Finset.disjoint_empty_left _)
        (by simp) (by simp; omega)
    have hxS : x ∉ S.val := by
      intro hx
      exact (Finset.disjoint_left.mp hSt) hx (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS] at hv
  have hneg1 (x : ι) :
      (.coordNeg (k := k) x : Classification ι k).toFun ≠
        (.const1 : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, hS, -⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      ({x} : Finset ι) (∅ : Finset ι) (Finset.disjoint_empty_right _)
        (by simp; omega) (by simp)
    have hxS : x ∈ S.val := hS (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun, coordIndicator, hxS] at hv
  have hconst01 :
      (.const0 : Classification ι k).toFun ≠ (.const1 : Classification ι k).toFun := by
    intro hfun
    obtain ⟨S, -, -⟩ := exists_vertex_superset_disjoint_card (by omega) hcard
      (∅ : Finset ι) (∅ : Finset ι) (Finset.disjoint_empty_right _)
        (by simp) (by simp)
    have hv := congrFun hfun S
    simp [Classification.toFun] at hv
  intro c₁ c₂ hfun
  cases c₁ with
  | const0 =>
      cases c₂ with
      | const0 => rfl
      | const1 => exact (hconst01 hfun).elim
      | coordPos y => exact (hpos0 y hfun.symm).elim
      | coordNeg y => exact (hneg0 y hfun.symm).elim
  | const1 =>
      cases c₂ with
      | const0 => exact (hconst01 hfun.symm).elim
      | const1 => rfl
      | coordPos y => exact (hpos1 y hfun.symm).elim
      | coordNeg y => exact (hneg1 y hfun.symm).elim
  | coordPos x =>
      cases c₂ with
      | const0 => exact (hpos0 x hfun).elim
      | const1 => exact (hpos1 x hfun).elim
      | coordPos y =>
          by_cases hxy : x = y
          · subst y
            rfl
          · exact (hpospos x y hxy hfun).elim
      | coordNeg y => exact (hposneg x y hfun).elim
  | coordNeg x =>
      cases c₂ with
      | const0 => exact (hneg0 x hfun).elim
      | const1 => exact (hneg1 x hfun).elim
      | coordPos y => exact (hposneg y x hfun.symm).elim
      | coordNeg y =>
          by_cases hxy : x = y
          · subst y
            rfl
          · exact (hnegneg x y hxy hfun).elim

/-- **Lemma 3.2 of Filmus–Ihringer**: `P(k,l)` implies `P(k+1,l)` (and, by the isomorphism
`J(n,k) ≅ J(n,n-k)`, `P(k,l)` implies `P(k,l+1)`). -/
-- Use `johnson_pair` to assemble the fiber classifications supplied by `PJohnson k l`,
-- separating the case of a nonconstant fiber from the case where all fibers are constant.
theorem johnson_inductive {k l : ℕ} (hk : 2 ≤ k) (hl : 2 ≤ l) (hPkl : PJohnson k l) :
    PJohnson (k + 1) l := by
  intro τ _ _ hcard f hf
  have hcardPair : Fintype.card τ = k + l + 1 := by omega
  have hcard_fiber (b : τ) : Fintype.card {x : τ // x ≠ b} = k + l := by
    rw [Fintype.card_subtype_compl]
    simp [hcard]
  have hclass (b : τ) :
      ∃ c : Classification {x : τ // x ≠ b} k, fiberAt b f = c.toFun := by
    obtain ⟨c, hc⟩ := (hPkl {x : τ // x ≠ b} (hcard_fiber b))
      (fiberAt b f) (isBooleanDegreeOne_fiberAt b hf)
    exact ⟨c, hc⟩
  choose c hc using hclass
  have hpairAny (r s : τ) (hrs : r ≠ s) :
      (c r = .const1 ∧ c s = .const1) ∨
      (c r = .const0 ∧ c s = .const0) ∨
      (c r = .const1 ∧ c s = .coordPos ⟨r, hrs⟩) ∨
      (c r = .const0 ∧ c s = .coordNeg ⟨r, hrs⟩) ∨
      (c r = .coordPos ⟨s, hrs.symm⟩ ∧ c s = .const1) ∨
      (c r = .coordNeg ⟨s, hrs.symm⟩ ∧ c s = .const0) ∨
      (∃ x hxr hxs, (c r = .coordPos ⟨x, hxr⟩ ∧ c s = .coordPos ⟨x, hxs⟩) ∨
        (c r = .coordNeg ⟨x, hxr⟩ ∧ c s = .coordNeg ⟨x, hxs⟩)) := by
    obtain ⟨dr, ds, hdr, hds, hcases⟩ :=
      johnson_pair hk hl hcardPair hPkl f hf hrs
    have hdr' : dr = c r := classification_toFun_injective hk hl (hcard_fiber r)
      (hdr.symm.trans (hc r))
    have hds' : ds = c s := classification_toFun_injective hk hl (hcard_fiber s)
      (hds.symm.trans (hc s))
    simpa [hdr', hds'] using hcases
  have propagatePos (r x : τ) (hrx : x ≠ r)
      (hcr : c r = .coordPos ⟨x, hrx⟩) :
      ∀ (s : τ) (hxs : x ≠ s), c s = .coordPos ⟨x, hxs⟩ := by
    intro s hxs
    by_cases hrs : r = s
    · subst s
      simpa using hcr
    · have hp := hpairAny r s hrs
      rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · rw [hcr] at h1
        cases h1.1
      · rw [hcr] at h2
        cases h2.1
      · rw [hcr] at h3
        cases h3.1
      · rw [hcr] at h4
        cases h4.1
      · rw [hcr] at h5
        have hs : (⟨x, hrx⟩ : {z : τ // z ≠ r}) = ⟨s, Ne.symm hrs⟩ := by
          injection h5.1
        have hxs' : x = s := congrArg Subtype.val hs
        exact (hxs hxs').elim
      · rw [hcr] at h6
        cases h6.1
      · rw [hcr] at h7
        rcases h7 with ⟨y, hyr, hys, hinner⟩
        rcases hinner with hpos | hneg
        · have hs : (⟨x, hrx⟩ : {z : τ // z ≠ r}) = ⟨y, hyr⟩ := by
            injection hpos.1
          have hxy : x = y := congrArg Subtype.val hs
          have hs' : (⟨y, hys⟩ : {z : τ // z ≠ s}) = ⟨x, hxs⟩ := by
            apply Subtype.ext
            exact hxy.symm
          rw [hs'] at hpos
          exact hpos.2
        · cases hneg.1
  have propagateNeg (r x : τ) (hrx : x ≠ r)
      (hcr : c r = .coordNeg ⟨x, hrx⟩) :
      ∀ (s : τ) (hxs : x ≠ s), c s = .coordNeg ⟨x, hxs⟩ := by
    intro s hxs
    by_cases hrs : r = s
    · subst s
      simpa using hcr
    · have hp := hpairAny r s hrs
      rcases hp with h1 | h2 | h3 | h4 | h5 | h6 | h7
      · rw [hcr] at h1
        cases h1.1
      · rw [hcr] at h2
        cases h2.1
      · rw [hcr] at h3
        cases h3.1
      · rw [hcr] at h4
        cases h4.1
      · rw [hcr] at h5
        cases h5.1
      · rw [hcr] at h6
        have hs : (⟨x, hrx⟩ : {z : τ // z ≠ r}) = ⟨s, Ne.symm hrs⟩ := by
          injection h6.1
        have hxs' : x = s := congrArg Subtype.val hs
        exact (hxs hxs').elim
      · rw [hcr] at h7
        rcases h7 with ⟨y, hyr, hys, hinner⟩
        rcases hinner with hpos | hneg
        · cases hpos.1
        · have hs : (⟨x, hrx⟩ : {z : τ // z ≠ r}) = ⟨y, hyr⟩ := by
            injection hneg.1
          have hxy : x = y := congrArg Subtype.val hs
          have hs' : (⟨y, hys⟩ : {z : τ // z ≠ s}) = ⟨x, hxs⟩ := by
            apply Subtype.ext
            exact hxy.symm
          rw [hs'] at hneg
          exact hneg.2
  have hcard_vertex (S : Vertices τ (k + 1)) : 1 < S.val.card := by
    rw [S.property]
    omega
  have hcard_pos : 0 < Fintype.card τ := by
    rw [hcard]
    omega
  let a : τ := Classical.choice (Fintype.card_pos_iff.mp hcard_pos)
  cases hanchor : c a with
  | const0 =>
      by_cases hcoord : ∃ b : τ, ∃ hab : a ≠ b, c b = .coordNeg ⟨a, hab⟩
      · obtain ⟨b, hab, hcb⟩ := hcoord
        have hall := propagateNeg b a hab hcb
        refine ⟨.coordNeg a, ?_⟩
        funext S
        obtain ⟨d, hdS, hda⟩ := Finset.exists_mem_ne (hcard_vertex S) a
        have hfd : f S = 1 - coordIndicator k (⟨a, hda.symm⟩ : {z : τ // z ≠ d})
            (eraseFiber d S hdS) := by
          calc
            f S = fiberAt d f (eraseFiber d S hdS) :=
              (fiberAt_eraseFiber d S hdS f).symm
            _ = (c d).toFun (eraseFiber d S hdS) := congrFun (hc d) _
            _ = 1 - coordIndicator k (⟨a, hda.symm⟩ : {z : τ // z ≠ d})
                (eraseFiber d S hdS) := by
                  rw [hall d hda.symm]
                  rfl
        rw [coordIndicator_eraseFiber] at hfd
        simp [Classification.toFun, coordIndicator, hfd]
      · have hall : ∀ (b : τ) (hab : a ≠ b), c b = .const0 := by
          intro b hab
          rcases hpairAny a b hab with h1 | h2 | h3 | h4 | h5 | h6 | h7
          · rw [hanchor] at h1
            cases h1.1
          · exact h2.2
          · rw [hanchor] at h3
            cases h3.1
          · exact (hcoord ⟨b, hab, h4.2⟩).elim
          · rw [hanchor] at h5
            cases h5.1
          · rw [hanchor] at h6
            cases h6.1
          · rw [hanchor] at h7
            rcases h7 with ⟨x, hxa, hxb, hinner⟩
            rcases hinner with hpos | hneg
            · cases hpos.1
            · cases hneg.1
        refine ⟨.const0, ?_⟩
        funext S
        by_cases haS : a ∈ S.val
        · have hfa := calc
            f S = fiberAt a f (eraseFiber a S haS) := (fiberAt_eraseFiber a S haS f).symm
            _ = (c a).toFun (eraseFiber a S haS) := congrFun (hc a) _
          rw [hanchor] at hfa
          simpa [Classification.toFun] using hfa
        · have hcardS : 0 < S.val.card := by rw [S.property]; omega
          obtain ⟨b, hbS⟩ := Finset.card_pos.mp hcardS
          have hab : a ≠ b := by
            intro hab
            exact haS (hab ▸ hbS)
          have hfb := calc
            f S = fiberAt b f (eraseFiber b S hbS) := (fiberAt_eraseFiber b S hbS f).symm
            _ = (c b).toFun (eraseFiber b S hbS) := congrFun (hc b) _
          rw [hall b hab] at hfb
          simpa [Classification.toFun] using hfb
  | const1 =>
      by_cases hcoord : ∃ b : τ, ∃ hab : a ≠ b, c b = .coordPos ⟨a, hab⟩
      · obtain ⟨b, hab, hcb⟩ := hcoord
        have hall := propagatePos b a hab hcb
        refine ⟨.coordPos a, ?_⟩
        funext S
        obtain ⟨d, hdS, hda⟩ := Finset.exists_mem_ne (hcard_vertex S) a
        have hfd : f S = coordIndicator k (⟨a, hda.symm⟩ : {z : τ // z ≠ d})
            (eraseFiber d S hdS) := by
          calc
            f S = fiberAt d f (eraseFiber d S hdS) :=
              (fiberAt_eraseFiber d S hdS f).symm
            _ = (c d).toFun (eraseFiber d S hdS) := congrFun (hc d) _
            _ = coordIndicator k (⟨a, hda.symm⟩ : {z : τ // z ≠ d})
                (eraseFiber d S hdS) := by
                  rw [hall d hda.symm]
                  rfl
        rw [coordIndicator_eraseFiber] at hfd
        simp [Classification.toFun, coordIndicator, hfd]
      · have hall : ∀ (b : τ) (hab : a ≠ b), c b = .const1 := by
          intro b hab
          rcases hpairAny a b hab with h1 | h2 | h3 | h4 | h5 | h6 | h7
          · exact h1.2
          · rw [hanchor] at h2
            cases h2.1
          · exact (hcoord ⟨b, hab, h3.2⟩).elim
          · rw [hanchor] at h4
            cases h4.1
          · rw [hanchor] at h5
            cases h5.1
          · rw [hanchor] at h6
            cases h6.1
          · rw [hanchor] at h7
            rcases h7 with ⟨x, hxa, hxb, hinner⟩
            rcases hinner with hpos | hneg
            · cases hpos.1
            · cases hneg.1
        refine ⟨.const1, ?_⟩
        funext S
        by_cases haS : a ∈ S.val
        · have hfa := calc
            f S = fiberAt a f (eraseFiber a S haS) :=
              (fiberAt_eraseFiber a S haS f).symm
            _ = (c a).toFun (eraseFiber a S haS) := congrFun (hc a) _
          rw [hanchor] at hfa
          simpa [Classification.toFun] using hfa
        · have hcardS : 0 < S.val.card := by rw [S.property]; omega
          obtain ⟨b, hbS⟩ := Finset.card_pos.mp hcardS
          have hab : a ≠ b := by
            intro hab
            exact haS (hab ▸ hbS)
          have hfb := calc
            f S = fiberAt b f (eraseFiber b S hbS) :=
              (fiberAt_eraseFiber b S hbS f).symm
            _ = (c b).toFun (eraseFiber b S hbS) := congrFun (hc b) _
          rw [hall b hab] at hfb
          simpa [Classification.toFun] using hfb
  | coordPos x =>
      have hca : c a = .coordPos (⟨x.val, x.property⟩ : {z : τ // z ≠ a}) := by
        simpa using hanchor
      have hall := propagatePos a x.val x.property hca
      refine ⟨.coordPos x.val, ?_⟩
      funext S
      obtain ⟨b, hbS, hbx⟩ := Finset.exists_mem_ne (hcard_vertex S) x.val
      have hfb : f S = coordIndicator k (⟨x.val, hbx.symm⟩ : {z : τ // z ≠ b})
          (eraseFiber b S hbS) := by
        calc
          f S = fiberAt b f (eraseFiber b S hbS) :=
            (fiberAt_eraseFiber b S hbS f).symm
          _ = (c b).toFun (eraseFiber b S hbS) := congrFun (hc b) _
          _ = coordIndicator k (⟨x.val, hbx.symm⟩ : {z : τ // z ≠ b})
              (eraseFiber b S hbS) := by
                rw [hall b hbx.symm]
                rfl
      rw [coordIndicator_eraseFiber] at hfb
      simp [Classification.toFun, coordIndicator, hfb]
  | coordNeg x =>
      have hca : c a = .coordNeg (⟨x.val, x.property⟩ : {z : τ // z ≠ a}) := by
        simpa using hanchor
      have hall := propagateNeg a x.val x.property hca
      refine ⟨.coordNeg x.val, ?_⟩
      funext S
      obtain ⟨b, hbS, hbx⟩ := Finset.exists_mem_ne (hcard_vertex S) x.val
      have hfb : f S = 1 - coordIndicator k (⟨x.val, hbx.symm⟩ : {z : τ // z ≠ b})
          (eraseFiber b S hbS) := by
        calc
          f S = fiberAt b f (eraseFiber b S hbS) :=
            (fiberAt_eraseFiber b S hbS f).symm
          _ = (c b).toFun (eraseFiber b S hbS) := congrFun (hc b) _
          _ = 1 - coordIndicator k (⟨x.val, hbx.symm⟩ : {z : τ // z ≠ b})
              (eraseFiber b S hbS) := by
                rw [hall b hbx.symm]
                rfl
      rw [coordIndicator_eraseFiber] at hfb
      simp [Classification.toFun, coordIndicator, hfb]

/-- Complementation identifies `k`-subsets with `l`-subsets when the ground set has size `k+l`.
This is the Johnson-graph isomorphism used to mirror the inductive step. -/
def verticesComplEquiv [DecidableEq ι] [Fintype ι] (k l : ℕ)
    (hcard : Fintype.card ι = k + l) : Vertices ι k ≃ Vertices ι l where
  toFun S := ⟨S.valᶜ, by rw [Finset.card_compl, S.property]; omega⟩
  invFun T := ⟨T.valᶜ, by rw [Finset.card_compl, T.property]; omega⟩
  left_inv S := by
    apply Subtype.ext
    ext x
    simp
  right_inv T := by
    apply Subtype.ext
    ext x
    simp

theorem coordIndicator_compl [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hcard : Fintype.card ι = k + l) (i : ι) (S : Vertices ι k) :
    coordIndicator l i (verticesComplEquiv k l hcard S) =
      1 - coordIndicator k i S := by
  unfold coordIndicator
  simp [verticesComplEquiv]
  split <;> simp

theorem isBooleanDegreeOne_complementTransport [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hcard : Fintype.card ι = k + l) {f : Vertices ι l → ℝ}
    (hf : IsBooleanDegreeOne (coordIndicator l) f) :
    IsBooleanDegreeOne (coordIndicator k)
      (fun S => 1 - f (verticesComplEquiv k l hcard S)) := by
  obtain ⟨hbool, c, coeff, heq⟩ := hf
  let e := verticesComplEquiv k l hcard
  refine ⟨?_, 1 - c - ∑ i, coeff i, coeff, ?_⟩
  · intro S
    rcases hbool (e S) with h | h
    · change 1 - f (e S) = 0 ∨ 1 - f (e S) = 1
      rw [h]
      norm_num
    · change 1 - f (e S) = 0 ∨ 1 - f (e S) = 1
      rw [h]
      norm_num
  · intro S
    change 1 - f (e S) = _
    dsimp [e]
    rw [heq]
    simp only [coordIndicator_compl hcard, mul_sub, Finset.sum_sub_distrib]
    simp only [mul_one, sub_eq_add_neg]
    ring

/-- Complementation swaps the two constants and preserves coordinate signs. -/
def Classification.complement {k l : ℕ} : Classification ι k → Classification ι l
  | .const0 => .const1
  | .const1 => .const0
  | .coordPos x => .coordPos x
  | .coordNeg x => .coordNeg x

theorem Classification.toFun_complement [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hcard : Fintype.card ι = k + l) (d : Classification ι k) (T : Vertices ι l) :
    (d.complement (l := l)).toFun T =
      1 - d.toFun ((verticesComplEquiv k l hcard).symm T) := by
  cases d <;>
    simp [Classification.complement, Classification.toFun, coordIndicator,
      verticesComplEquiv]
  all_goals split <;> simp

theorem isClassified_complement [DecidableEq ι] [Fintype ι] {k l : ℕ}
    (hcard : Fintype.card ι = k + l) (hclass : IsClassified ι k) :
    IsClassified ι l := by
  intro f hf
  have hg := isBooleanDegreeOne_complementTransport hcard hf
  obtain ⟨d, hd⟩ := hclass _ hg
  refine ⟨d.complement, ?_⟩
  let e := verticesComplEquiv k l hcard
  funext T
  have hgd : 1 - f T = d.toFun (e.symm T) := by
    simpa [e] using congrFun hd (e.symm T)
  calc
    f T = 1 - (1 - f T) := by ring
    _ = 1 - d.toFun (e.symm T) := by rw [hgd]
    _ = (d.complement (l := l)).toFun T :=
      (Classification.toFun_complement hcard d T).symm

theorem pJohnson_complement {k l : ℕ} (hPkl : PJohnson k l) : PJohnson l k := by
  intro τ _ _ hcard
  apply isClassified_complement (ι := τ) (k := k) (l := l)
    (by omega)
  exact hPkl τ (by omega)

/-- **Theorem 1.2 of Filmus–Ihringer.**

For `k, n - k ≥ 2`, every Boolean degree-1 function on `J(n,k)` (`k`-subsets of `Fin n`) is
either constant or a single coordinate's indicator/co-indicator.

Starting from `PJohnson_two_two`, complementation and `johnson_inductive` first give
`PJohnson 2 l` for all `l ≥ 2`. Induction on `k` then gives `PJohnson k l` for
all `k, l ≥ 2`, applied here with `l = n - k`. -/
theorem eq_const_or_coord_of_isBooleanDegreeOne {n k : ℕ} (hk : 2 ≤ k) (hnk : 2 ≤ n - k)
    (f : Vertices (Fin n) k → ℝ) (hf : IsBooleanDegreeOne (coordIndicator k) f) :
    ∃ c : Classification (Fin n) k, f = c.toFun := by
  have htwo : ∀ l : ℕ, 2 ≤ l → PJohnson 2 l := by
    intro l
    induction l with
    | zero =>
        intro hl
        omega
    | succ l ih =>
        intro hl
        by_cases hbase : l + 1 = 2
        · have hl1 : l = 1 := by omega
          subst l
          simpa using PJohnson_two_two
        · have hprev : PJohnson 2 l := ih (by omega)
          have hcomp : PJohnson l 2 := pJohnson_complement hprev
          have hinc : PJohnson (l + 1) 2 := johnson_inductive (by omega) (by omega) hcomp
          exact pJohnson_complement hinc
  have hall : ∀ k l : ℕ, 2 ≤ k → 2 ≤ l → PJohnson k l := by
    intro k
    induction k with
    | zero =>
        intro l hk' hl'
        omega
    | succ k ih =>
        intro l hk' hl'
        by_cases hbase : k + 1 = 2
        · have hk1 : k = 1 := by omega
          subst k
          simpa using htwo l hl'
        · have hprev : PJohnson k l := ih l (by omega) hl'
          exact johnson_inductive (by omega) hl' hprev
  have hP : PJohnson k (n - k) := hall k (n - k) hk hnk
  apply hP (Fin n) (by simp; omega) f hf

end

end Johnson

end Grassmann.DegreeOne
