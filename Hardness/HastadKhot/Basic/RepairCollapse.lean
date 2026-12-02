import Hardness.HastadKhot.Basic.Soundness

/-!
# The repaired projection collapses: Håstad's Lemma 6.9 fails for `twoPP` without conditioning

Reference: Johan Håstad, Subhash Khot, *Query Efficient PCPs with Perfect Completeness*, §3;
Johan Håstad, *Some optimal inapproximability results*, Lemma 6.9.

`(eq size pi)`, i.e. `E_U[|π(β)|^{-1}] ≤ |β|^{-c}`, is a statement about the coordinate
restriction `π : {−1,1}^W → {−1,1}^U`.  In this formalization `P₁`'s answer is *repaired* into a
clause-satisfying assignment before it is read (`Clause3.repair`; a `ProjectionGame` has no room
for a second acceptance condition), so `(twoPP φ u).proj x y` is `repair` followed by a coordinate
read.  `repair` is not injective: the unique falsifying assignment of a clause is sent to `C.val`,
so every fibre of `repair` over a satisfying assignment has one or two elements, and the
two-element fibres are invisible to the projection.

This makes the aggregated form of Lemma 6.9 false for unconditioned tables.  Taking `β` to be a set
of answers all of whose coordinates lie in a two-element fibre of `repair` gives `|β| = 2^u − 1`
(arbitrarily large, and odd, so a *folded* table may put all of its Fourier mass there) while
`|π(β)| = 1` for every question pair, so the geometric factor `2^{1−|π(β)|/2}` of `(eq pi sum)`
never decays and the discarded tail is `√2`, not `≤ δ/2`.

`repair_refutes_unconditioned_outerBigBetaSum_le` is the formal refutation: it disproves
`Hardness.HastadKhot.twoPP_outerBigBetaSum_le` with the conditioning hypothesis removed.  The
paper's own hypothesis repairs this: `B_W` is *conditioned upon* `φ_W` (Håstad–Khot §3: "We
assume that `B` is folded over true and conditioned upon `φ_W`"), which confines the Fourier
support of `B_W` to `β`s consisting of *satisfying* assignments (the paper's lemma on conditioned
tables, §2.3); on those `repair` is the identity and the projection is the paper's.  See
`Hardness.HastadKhot.twoPP_outerBigBetaSum_le` for the statement with that hypothesis.

## Contents

* `parityTable`: the character `χ_S` written as a `±1` table, with `signEval_parityTable`,
  `fhat_parityTable_self` and `folded_parityTable`.  This lets a *folded* table place all of its
  Fourier mass on one prescribed odd set.
* `allTrueCNF`, `collapseSet`: the formula and the set of answers described above.
* `repair_refutes_unconditioned_outerBigBetaSum_le`: the refutation.
-/

namespace Hardness.HastadKhot

open PCP Games
open scoped BigOperators

noncomputable section

/-! ## A folded table supported on a single prescribed Fourier set -/

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The character `χ_S` written as a Boolean table: `parityTable S x` is `true` exactly when `x`
is `true` on an odd number of points of `S`.  In the `±1` convention (`sgn true = −1`) this is
`χ_S`. -/
def parityTable (S : Finset α) : BoolCube α → Bool :=
  fun x => decide (Odd ((S.filter fun a => x a = true).card))

omit [Fintype α] in
/-- The sign evaluation of `parityTable S` is exactly the character `χ_S`. -/
theorem signEval_parityTable (S : Finset α) (x : BoolCube α) :
    BoolCube.signEval (parityTable S) x = Boolean.Cube.χ S x := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [parityTable, BoolCube.signEval, Boolean.Cube.χ]
  | @insert a S ha ih =>
      have hfilter : ((insert a S).filter fun b => x b = true)
          = if x a = true then insert a (S.filter fun b => x b = true)
            else S.filter fun b => x b = true := by
        by_cases hxa : x a = true
        · rw [ite_eq_left hxa, Finset.filter_insert, ite_eq_left hxa]
        · rw [ite_eq_right hxa, Finset.filter_insert, ite_eq_right hxa]
      have hanot : a ∉ S.filter fun b => x b = true := fun h => ha (Finset.mem_filter.mp h).1
      have hchi : Boolean.Cube.χ (insert a S) x = Boolean.Cube.sgn (x a) * Boolean.Cube.χ S x := by
        unfold Boolean.Cube.χ
        exact Finset.prod_insert ha
      rw [hchi, ← ih]
      unfold BoolCube.signEval parityTable
      rw [hfilter]
      by_cases hxa : x a = true
      · rw [ite_eq_left hxa, Finset.card_insert_of_notMem hanot, hxa]
        rcases Nat.even_or_odd (S.filter fun b => x b = true).card with hpar | hpar
        · rw [decide_eq_true (by simpa using hpar.add_one),
            decide_eq_false (by simpa using hpar)]
          norm_num
        · rw [decide_eq_false (by simpa using (Nat.even_add_one.mpr (by simpa using hpar))),
            decide_eq_true (by simpa using hpar)]
          norm_num
      · rw [ite_eq_right hxa]
        have : x a = false := by
          cases hb : x a
          · rfl
          · exact absurd hb hxa
        rw [this]
        norm_num

/-- The Fourier coefficient of `parityTable S` at `S` itself is `1`: all the Fourier mass sits on
the prescribed set. -/
theorem fhat_parityTable_self (S : Finset α) :
    Boolean.Cube.fhat (BoolCube.signEval (parityTable S)) S = 1 := by
  have hfun : BoolCube.signEval (parityTable S) = Boolean.Cube.χ S :=
    funext (signEval_parityTable S)
  rw [hfun]
  simpa [Boolean.Cube.fhat, Boolean.Cube.ip] using Boolean.Cube.χ_orthonormal (ι := α) S S

theorem sgn_injective : Function.Injective Boolean.Cube.sgn := by
  intro p q h
  cases p <;> cases q <;> first | rfl | (exfalso; norm_num at h)

omit [Fintype α] in
/-- **A table supported on an odd set is folded.**  This is a converse of the paper's lemma that a
folded table has Fourier weight only on odd sets: for every odd `S` there is a *folded* table whose
entire Fourier mass sits on `S`. -/
theorem folded_parityTable {S : Finset α} (hS : Odd S.card) :
    BoolCube.Folded (parityTable S) := by
  intro x
  refine sgn_injective ?_
  have h1 : Boolean.Cube.sgn (parityTable S (BoolCube.neg x)) = Boolean.Cube.χ S (BoolCube.neg x) :=
    signEval_parityTable S (BoolCube.neg x)
  have h2 : Boolean.Cube.sgn (parityTable S x) = Boolean.Cube.χ S x := signEval_parityTable S x
  rw [h1, PCP.Hastad.Fourier.chi_neg_of_odd S x hS, ← h2, BoolCube.sgn_not]

end

/-! ## The collapsing configuration -/

noncomputable section

/-- A clause on three distinct variables, all of whose literals are positive. -/
def allTrueClause : Clause3 (Fin 3) where
  var := id
  val := fun _ => true
  var_inj := Function.injective_id

/-- The one-clause formula `x₀ ∨ x₁ ∨ x₂`. -/
def allTrueCNF : CNF3 (Fin 3) where
  numClauses := 1
  clause := fun _ => allTrueClause

instance : NeZero allTrueCNF.numClauses := ⟨one_ne_zero⟩

/-- The two answers of a clause that `repair` identifies: the all-true assignment (which satisfies
`allTrueClause`) and the all-false one (the unique falsifying assignment, which `repair` sends to
`C.val`, i.e. to the all-true assignment). -/
def collapsePair (c : Bool) : Fin 3 → Bool := fun _ => c

theorem repair_collapsePair (c : Bool) :
    allTrueClause.repair (collapsePair c) = fun _ => true := by
  cases c with
  | true =>
      have hsat : allTrueClause.SatBy (collapsePair true) := ⟨0, rfl⟩
      rw [Clause3.repair_of_satBy _ hsat]
      rfl
  | false =>
      have hnsat : ¬ allTrueClause.SatBy (collapsePair false) := by
        rintro ⟨i, hi⟩
        exact Bool.false_ne_true hi
      rw [Clause3.repair, ite_eq_right hnsat]
      rfl

/-- The answers of `2PP(u)` all of whose coordinates lie in a collapsing pair, with one point
removed so that the cardinality is odd (and a folded table may be supported there). -/
def collapseSet (u : ℕ) : Finset (Fin u → Fin 3 → Bool) :=
  (Finset.univ.image fun c : Fin u → Bool => fun j => collapsePair (c j)) \
    {fun _ => collapsePair true}

theorem collapse_injective (u : ℕ) :
    Function.Injective fun c : Fin u → Bool => fun j => collapsePair (c j) := by
  intro c d h
  funext j
  have := congrFun h j
  have h3 : collapsePair (c j) 0 = collapsePair (d j) 0 := congrFun this 0
  exact h3

theorem card_collapseImage (u : ℕ) :
    (Finset.univ.image fun c : Fin u → Bool => fun j => collapsePair (c j)).card = 2 ^ u := by
  rw [Finset.card_image_of_injective _ (collapse_injective u), Finset.card_univ]
  simp

theorem mem_collapseImage (u : ℕ) :
    (fun _ => collapsePair true) ∈
      (Finset.univ.image fun c : Fin u → Bool => fun j => collapsePair (c j)) := by
  refine Finset.mem_image.mpr ⟨fun _ => true, Finset.mem_univ _, rfl⟩

theorem card_collapseSet (u : ℕ) : (collapseSet u).card = 2 ^ u - 1 := by
  classical
  unfold collapseSet
  rw [Finset.card_sdiff, card_collapseImage,
    Finset.inter_eq_left.mpr (Finset.singleton_subset_iff.mpr (mem_collapseImage u)),
    Finset.card_singleton]

theorem collapseSet_nonempty {u : ℕ} (hu : 1 ≤ u) : (collapseSet u).Nonempty := by
  rw [← Finset.card_pos, card_collapseSet]
  have h2 : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
  omega

theorem odd_card_collapseSet {u : ℕ} (hu : 1 ≤ u) : Odd (collapseSet u).card := by
  rw [card_collapseSet]
  have h2 : 2 ^ 1 ≤ 2 ^ u := Nat.pow_le_pow_right (by norm_num) hu
  have hpar : 2 ^ u % 2 = 0 := by
    have : (2 : ℕ) ∣ 2 ^ u := dvd_pow_self 2 (by omega)
    omega
  rw [Nat.odd_iff]
  omega

/-- The point of `A` that the whole of `collapseSet u` projects to. -/
def collapseTarget (u : ℕ) : Fin u → Bool := fun _ => true

/-- **The collapse.**  Every answer in `collapseSet u` is projected to the *same* point, whatever
the question pair is: `repair` erases the only coordinate the projection would have read. -/
theorem proj_collapseSet {u : ℕ} (x : Fin u → Fin 3) (y : Fin u → Fin allTrueCNF.numClauses)
    {b : Fin u → Fin 3 → Bool} (hb : b ∈ collapseSet u) :
    (twoPP allTrueCNF u).proj x y b = collapseTarget u := by
  classical
  obtain ⟨c, -, hc⟩ := Finset.mem_image.mp (Finset.mem_sdiff.mp hb).1
  funext j
  have hbj : b j = collapsePair (c j) := by rw [← hc]
  show (allTrueCNF.clause (y j)).repair (b j) ((allTrueCNF.clause (y j)).posOf _) = true
  have hcl : allTrueCNF.clause (y j) = allTrueClause := rfl
  rw [hcl, hbj, repair_collapsePair]

/-- The image of `collapseSet u` under the projection is a single point. -/
theorem projImage_collapseSet {u : ℕ} (hu : 1 ≤ u) (x : Fin u → Fin 3)
    (y : Fin u → Fin allTrueCNF.numClauses) :
    projImage ((twoPP allTrueCNF u).proj x y) (collapseSet u) = {collapseTarget u} := by
  classical
  unfold projImage
  refine Finset.eq_singleton_iff_nonempty_unique_mem.mpr ⟨?_, ?_⟩
  · obtain ⟨b, hb⟩ := collapseSet_nonempty hu
    exact ⟨_, Finset.mem_image_of_mem _ hb⟩
  · intro a ha
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp ha
    exact proj_collapseSet x y hb

/-- The *parity* image of `collapseSet u` is the same single point: the whole of `collapseSet u`
lies in one fibre, and its cardinality is odd. -/
theorem parityImage_collapseSet {u : ℕ} (hu : 1 ≤ u) (x : Fin u → Fin 3)
    (y : Fin u → Fin allTrueCNF.numClauses) :
    PCP.Fourier.parityImage ((twoPP allTrueCNF u).proj x y) (collapseSet u)
      = {collapseTarget u} := by
  classical
  ext a
  rw [PCP.Fourier.mem_parityImage_iff, Finset.mem_singleton]
  constructor
  · intro hodd
    by_contra hne
    have hempty : ((collapseSet u).filter fun b => (twoPP allTrueCNF u).proj x y b = a) = ∅ := by
      refine Finset.filter_false_of_mem ?_
      intro b hb
      rw [proj_collapseSet x y hb]
      exact fun h => hne h.symm
    rw [hempty] at hodd
    simp at hodd
  · rintro rfl
    have hall : ((collapseSet u).filter
        fun b => (twoPP allTrueCNF u).proj x y b = collapseTarget u) = collapseSet u :=
      Finset.filter_true_of_mem fun b hb => proj_collapseSet x y hb
    rw [hall]
    exact odd_card_collapseSet hu

/-- The tables of the refutation: `P₂`'s table is the long code (the dictator) of the point every
answer collapses to, `P₁`'s is the parity table of `collapseSet u`.  Both are folded. -/
def collapseProof (u : ℕ) : PCP.Hastad.InnerProof (twoPP allTrueCNF u) where
  left := fun _ => parityTable {collapseTarget u}
  right := fun _ => parityTable (collapseSet u)

theorem collapseProof_left_folded (u : ℕ) (x : Fin u → Fin 3) :
    BoolCube.Folded ((collapseProof u).left x) :=
  folded_parityTable (by simp)

theorem collapseProof_right_folded {u : ℕ} (hu : 1 ≤ u) (y : Fin u → Fin allTrueCNF.numClauses) :
    BoolCube.Folded ((collapseProof u).right y) :=
  folded_parityTable (odd_card_collapseSet hu)

/-- **The discarded term does not decay.**  For every question pair, the `(eq pi sum)` summand at
`collapseSet u` is `√2`. -/
theorem betaTerm_collapseSet {u : ℕ} (hu : 1 ≤ u) (x : Fin u → Fin 3)
    (y : Fin u → Fin allTrueCNF.numClauses) :
    betaTerm (twoPP allTrueCNF u) (collapseProof u) x y (collapseSet u)
      = 2 * Real.sqrt ((1 / 2 : ℝ) ^ 1) := by
  classical
  unfold betaTerm
  rw [parityImage_collapseSet hu, projImage_collapseSet hu, Finset.card_singleton]
  have hright : Boolean.Cube.fhat (BoolCube.signEval ((collapseProof u).right y)) (collapseSet u) = 1 :=
    fhat_parityTable_self _
  have hleft : Boolean.Cube.fhat (BoolCube.signEval ((collapseProof u).left x)) {collapseTarget u} = 1 :=
    fhat_parityTable_self _
  rw [hright, hleft]
  norm_num

end

/-! ## The refutation -/

section Refutation

variable {X Y A B : Type*} [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B]

omit [DecidableEq X] [DecidableEq Y] in
/-- A pointwise lower bound on the discarded tail survives the outer average. -/
theorem le_outerBigBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G) (S : ℕ)
    {c : ℝ} (h : ∀ x y, c ≤ bigBetaSum G P S x y) : c ≤ outerBigBetaSum G P S := by
  unfold outerBigBetaSum
  calc c = ∑ xy : X × Y, (G.q.p xy : ℝ) * c := by
        rw [← Finset.sum_mul, sum_q_eq_one, one_mul]
    _ ≤ _ := Finset.sum_le_sum fun xy _ =>
        mul_le_mul_of_nonneg_left (h xy.1 xy.2) (q_nonneg G xy)

omit [DecidableEq X] [DecidableEq Y] in
/-- A single big `β` is a lower bound for the discarded tail. -/
theorem betaTerm_le_bigBetaSum (G : ProjectionGame X Y A B) (P : PCP.Hastad.InnerProof G)
    (S : ℕ) (x : X) (y : Y) {β : Finset B} (hβ : S ≤ β.card) :
    betaTerm G P x y β ≤ bigBetaSum G P S x y := by
  classical
  refine Finset.single_le_sum (f := fun γ => betaTerm G P x y γ)
    (fun γ _ => betaTerm_nonneg G P x y γ) ?_
  simpa [bigBetas, Finset.mem_filter] using hβ

end Refutation

theorem half_lt_two_mul_sqrt_half : (1 : ℝ) / 2 < 2 * Real.sqrt ((1 / 2 : ℝ) ^ 1) := by
  have h0 : (0 : ℝ) ≤ Real.sqrt ((1 / 2 : ℝ) ^ 1) := Real.sqrt_nonneg _
  have hsq : Real.sqrt ((1 / 2 : ℝ) ^ 1) ^ 2 = (1 / 2 : ℝ) ^ 1 :=
    Real.sq_sqrt (by norm_num)
  nlinarith

/-- **The refutation.**

The negated statement is `Hardness.HastadKhot.twoPP_outerBigBetaSum_le` without its conditioning
hypothesis: Håstad's Lemma 6.9 in the aggregated form the `S_δ` truncation uses, for *folded*
tables only.  It is false.

The witness is `φ = x₀ ∨ x₁ ∨ x₂`, `δ = 1`, `u = S_1`, `B_W = χ_{collapseSet u}` and
`A_U = χ_{collapseTarget u}` (a dictator).  Both tables are folded and
`|collapseSet u| = 2^u − 1 ≥ S_1`, so the whole Fourier mass of `B_W` sits on a *discarded* `β`;
and the discarded term is `√2`, not `≤ δ/2 = 1/2`, because `repair` maps the two-element set
`{all-true, all-false}` of each coordinate to a single answer, so `|π(β)| = 1` for every question
pair.

The construction uses Fourier mass on a `β` containing non-satisfying answers, which conditioning
upon `φ_W` excludes. -/
theorem repair_refutes_unconditioned_outerBigBetaSum_le :
    ¬ ∀ (Var : Type) (_ : Fintype Var) (_ : DecidableEq Var) (φ : CNF3 Var)
        (_ : NeZero φ.numClauses) (u : ℕ) (P : PCP.Hastad.InnerProof (twoPP φ u)),
        (∀ x, BoolCube.Folded (P.left x)) → (∀ y, BoolCube.Folded (P.right y)) →
        ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
          outerBigBetaSum (twoPP φ u) P (hkTrunc δ) ≤ δ / 2 := by
  intro h
  classical
  set u : ℕ := hkTrunc (1 : ℝ) with hu_def
  have hu : 1 ≤ u := one_le_hkTrunc 1
  -- the collapsing `β` is big enough to be discarded
  have hbig : hkTrunc (1 : ℝ) ≤ (collapseSet u).card := by
    rw [card_collapseSet]
    have := Nat.lt_two_pow_self (n := u)
    omega
  have hlow : (2 : ℝ) * Real.sqrt ((1 / 2 : ℝ) ^ 1)
      ≤ outerBigBetaSum (twoPP allTrueCNF u) (collapseProof u) (hkTrunc (1 : ℝ)) := by
    refine le_outerBigBetaSum _ _ _ ?_
    intro x y
    calc (2 : ℝ) * Real.sqrt ((1 / 2 : ℝ) ^ 1)
        = betaTerm (twoPP allTrueCNF u) (collapseProof u) x y (collapseSet u) :=
          (betaTerm_collapseSet hu x y).symm
      _ ≤ _ := betaTerm_le_bigBetaSum _ _ _ _ _ hbig
  have hupper := h (Fin 3) inferInstance inferInstance allTrueCNF inferInstance u
    (collapseProof u) (collapseProof_left_folded u) (collapseProof_right_folded hu)
    1 one_pos le_rfl
  have := half_lt_two_mul_sqrt_half
  linarith

end Hardness.HastadKhot
