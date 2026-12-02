import PCP.Hastad.FoldedValue

/-!
# The folded Håstad verifier as a weighted MAX-3LIN instance

This module implements folding by convention.  Instead of giving the MAX-3LIN instance a separate
variable for both long-code queries `x` and `-x`, it quotients query locations by the antipodal
relation (`FoldedCube`) and records the orientation as a literal sign.  The constraints of
`foldedMax3Lin G ρ` are the verifier's samples, weighted by the sample distribution.

The resulting weighted MAX-3LIN value is exactly the folded verifier value from
`PCP.Hastad.FoldedValue` (`foldedMax3Lin_value_eq_foldedVerifierValue`), so the completeness and
soundness bounds of the folded verifier transfer to it (`foldedMax3Lin_value_ge_completeness`,
`rho_mul_foldedMax3Lin_value_advantage_sq_le_value`, `foldedMax3Lin_value_le_half_add_of_value_le`).
-/

namespace PCP.Hastad

open scoped BigOperators

noncomputable section

section
open PCP.BoolCube

variable {α : Type*}

@[simp]
theorem _root_.PCP.BoolCube.neg_neg (x : BoolCube α) : neg (neg x) = x := by
  funext a
  simp [neg]

theorem _root_.PCP.BoolCube.neg_ne_self [Nonempty α] (x : BoolCube α) : neg x ≠ x := by
  intro h
  rcases ‹Nonempty α› with ⟨a⟩
  have ha := congr_fun h a
  cases x a <;> simp [neg] at ha

theorem _root_.PCP.BoolCube.self_ne_neg [Nonempty α] (x : BoolCube α) : x ≠ neg x := by
  intro h
  exact PCP.BoolCube.neg_ne_self x h.symm

end

section

open Games

variable {α : Type*}

/-- Antipodal equivalence on a Boolean cube. -/
def AntipodalRel (x y : BoolCube α) : Prop :=
  x = y ∨ x = BoolCube.neg y

/-- The setoid identifying each long-code query with its antipode. -/
def AntipodalSetoid (α : Type*) : Setoid (BoolCube α) where
  r := AntipodalRel
  iseqv := by
    refine ⟨?_, ?_, ?_⟩
    · intro x
      exact Or.inl rfl
    · intro x y h
      rcases h with rfl | h
      · exact Or.inl rfl
      · exact Or.inr (by rw [h, BoolCube.neg_neg])
    · intro x y z hxy hyz
      rcases hxy with rfl | hxy
      · exact hyz
      · rcases hyz with rfl | hyz
        · exact Or.inr hxy
        · left
          rw [hxy, hyz, BoolCube.neg_neg]

/-- Antipodal pairs of Boolean-cube query locations. -/
abbrev FoldedCube (α : Type*) :=
  Quotient (AntipodalSetoid α)

instance instFoldedCubeFintype [Fintype α] [DecidableEq α] : Fintype (FoldedCube α) := by
  unfold FoldedCube
  letI : DecidableRel (AntipodalSetoid α).r := by
    intro x y
    change Decidable (AntipodalRel x y)
    dsimp [AntipodalRel]
    infer_instance
  exact Quotient.fintype (AntipodalSetoid α)

/-- The antipodal class of a cube point. -/
def foldedCubeClass (x : BoolCube α) : FoldedCube α :=
  Quotient.mk'' x

/-- A fixed representative of an antipodal class. -/
def foldedCubeRep (q : FoldedCube α) : BoolCube α :=
  Quot.out q

@[simp]
theorem foldedCube_rep_class (q : FoldedCube α) :
    foldedCubeClass (foldedCubeRep q) = q := by
  exact Quotient.out_eq q

@[simp]
theorem foldedCube_neg_class (x : BoolCube α) :
    foldedCubeClass (BoolCube.neg x) = foldedCubeClass x := by
  exact Quotient.sound (Or.inr rfl)

/-- Any cube point is either the chosen representative of its class or the antipode of it. -/
theorem foldedCube_eq_or_eq_neg_rep (x : BoolCube α) :
    x = foldedCubeRep (foldedCubeClass x) ∨
      x = BoolCube.neg (foldedCubeRep (foldedCubeClass x)) := by
  let q : FoldedCube α := foldedCubeClass x
  have hrel : AntipodalRel (foldedCubeRep q) x := by
    exact Quotient.exact (Quotient.out_eq q)
  rcases hrel with h | h
  · exact Or.inl h.symm
  · right
    dsimp [foldedCubeRep] at h ⊢
    rw [h, BoolCube.neg_neg]

/-- Query variables of the folded MAX-3LIN instance. -/
abbrev FoldedQueryVar (X Y A B : Type*) :=
  (X × FoldedCube A) ⊕ (Y × FoldedCube B)

namespace FoldedQueryVar

/-- Left-prover folded long-code query variable. -/
def left (u : X) (x : BoolCube A) : FoldedQueryVar X Y A B :=
  Sum.inl (u, foldedCubeClass x)

/-- Right-prover folded long-code query variable. -/
def right (v : Y) (y : BoolCube B) : FoldedQueryVar X Y A B :=
  Sum.inr (v, foldedCubeClass y)

end FoldedQueryVar

/-- Evaluate an antipodal-pair variable at a concrete oriented cube point. -/
def foldedEval {Var : Type*} (τ : Var → Bool) (v : Var) (x rep : BoolCube α) : Bool := by
  classical
  exact if x = rep then τ v else !(τ v)

lemma foldedEval_neg [Nonempty α] {Var : Type*} (τ : Var → Bool) (v : Var)
    (x rep : BoolCube α) (hx : x = rep ∨ x = BoolCube.neg rep) :
    foldedEval τ v (BoolCube.neg x) rep = !(foldedEval τ v x rep) := by
  classical
  unfold foldedEval
  rcases hx with hx | hx
  · subst x
    have hne : BoolCube.neg rep ≠ rep := BoolCube.neg_ne_self rep
    rw [ite_eq_right hne, ite_eq_left rfl]
  · have hx' : x ≠ rep := by
      intro h
      rw [h] at hx
      exact BoolCube.self_ne_neg rep hx
    have hneg : BoolCube.neg x = rep := by
      rw [hx, BoolCube.neg_neg]
    rw [ite_eq_left hneg, ite_eq_right hx']
    simp

/-- The signed literal obtained by orienting a folded query against its chosen representative. -/
def foldedLiteral {Var : Type*} (v : Var) (x : BoolCube α) : Literal Var := by
  classical
  exact ⟨v, decide (x ≠ foldedCubeRep (foldedCubeClass x))⟩

lemma foldedEval_sign_eq_literal_eval {Var : Type*}
    (τ : Var → Bool) (v : Var) (x : BoolCube α) :
    Boolean.Cube.sgn (foldedEval τ v x (foldedCubeRep (foldedCubeClass x))) =
      Literal.eval τ (foldedLiteral v x) := by
  classical
  unfold foldedEval foldedLiteral
  by_cases h : x = foldedCubeRep (foldedCubeClass x)
  · rw [ite_eq_left h]
    have hdec : decide (x ≠ foldedCubeRep (foldedCubeClass x)) = false := by
      exact decide_eq_false (fun hn => hn h)
    rw [hdec]
    simp [Literal.eval]
  · rw [ite_eq_right h]
    have hdec : decide (x ≠ foldedCubeRep (foldedCubeClass x)) = true := by
      exact decide_eq_true h
    rw [hdec]
    simp [Literal.eval]
    cases τ v <;> norm_num [Boolean.Cube.sgn]

variable {X Y A B : Type*}
variable [Fintype X] [Fintype Y] [Fintype A] [Fintype B]
variable [DecidableEq X] [DecidableEq Y]
variable [DecidableEq A] [DecidableEq B]

/-- Left literal for a concrete oriented left long-code query. -/
def foldedLeftLiteral (u : X) (x : BoolCube A) :
    Literal (FoldedQueryVar X Y A B) :=
  foldedLiteral (FoldedQueryVar.left (X := X) (Y := Y) (A := A) (B := B) u x) x

/-- Right literal for a concrete oriented right long-code query. -/
def foldedRightLiteral (v : Y) (y : BoolCube B) :
    Literal (FoldedQueryVar X Y A B) :=
  foldedLiteral (FoldedQueryVar.right (X := X) (Y := Y) (A := A) (B := B) v y) y

/-- Convert an assignment to folded-query variables into the corresponding folded inner proof. -/
def foldedProofOfAssignment
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) : InnerProof G where
  left u x :=
    foldedEval τ (FoldedQueryVar.left (X := X) (Y := Y) (A := A) (B := B) u x)
      x (foldedCubeRep (foldedCubeClass x))
  right v y :=
    foldedEval τ (FoldedQueryVar.right (X := X) (Y := Y) (A := A) (B := B) v y)
      y (foldedCubeRep (foldedCubeClass y))

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem foldedProofOfAssignment_left_folded
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (u : X) :
    BoolCube.Folded ((foldedProofOfAssignment G τ).left u) := by
  intro x
  unfold foldedProofOfAssignment
  dsimp
  rw [FoldedQueryVar.left, FoldedQueryVar.left, foldedCube_neg_class]
  exact foldedEval_neg τ (Sum.inl (u, foldedCubeClass x) : FoldedQueryVar X Y A B)
    x (foldedCubeRep (foldedCubeClass x)) (foldedCube_eq_or_eq_neg_rep x)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem foldedProofOfAssignment_right_folded
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (v : Y) :
    BoolCube.Folded ((foldedProofOfAssignment G τ).right v) := by
  intro y
  unfold foldedProofOfAssignment
  dsimp
  rw [FoldedQueryVar.right, FoldedQueryVar.right, foldedCube_neg_class]
  exact foldedEval_neg τ (Sum.inr (v, foldedCubeClass y) : FoldedQueryVar X Y A B)
    y (foldedCubeRep (foldedCubeClass y)) (foldedCube_eq_or_eq_neg_rep y)

/-- The folded verifier proof given by an assignment to the folded-query variables. -/
def foldedProof
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) : FoldedProof G :=
  ⟨foldedProofOfAssignment G τ,
    ⟨foldedProofOfAssignment_left_folded G τ, foldedProofOfAssignment_right_folded G τ⟩⟩

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem signEval_foldedProofOfAssignment_left
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (u : X) (x : BoolCube A) :
    BoolCube.signEval ((foldedProofOfAssignment G τ).left u) x =
      Literal.eval τ (foldedLeftLiteral (X := X) (Y := Y) (A := A) (B := B) u x) := by
  unfold BoolCube.signEval foldedProofOfAssignment foldedLeftLiteral
  exact foldedEval_sign_eq_literal_eval (α := A) τ
    (FoldedQueryVar.left (X := X) (Y := Y) (A := A) (B := B) u x) x

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem signEval_foldedProofOfAssignment_right
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (τ : FoldedQueryVar X Y A B → Bool) (v : Y) (y : BoolCube B) :
    BoolCube.signEval ((foldedProofOfAssignment G τ).right v) y =
      Literal.eval τ (foldedRightLiteral (X := X) (Y := Y) (A := A) (B := B) v y) := by
  unfold BoolCube.signEval foldedProofOfAssignment foldedRightLiteral
  exact foldedEval_sign_eq_literal_eval (α := B) τ
    (FoldedQueryVar.right (X := X) (Y := Y) (A := A) (B := B) v y) y

/-- Convert a folded verifier proof into an assignment on antipodal-pair variables. -/
def foldedAssignmentOfProof
    (G : ProjectionGame X Y A B) (P : InnerProof G) :
    FoldedQueryVar X Y A B → Bool
  | Sum.inl (u, q) => P.left u (foldedCubeRep q)
  | Sum.inr (v, q) => P.right v (foldedCubeRep q)

omit [DecidableEq X] [DecidableEq Y] [DecidableEq A] [DecidableEq B] in
theorem foldedProofOfAssignment_assignmentOfProof
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v)) :
    foldedProofOfAssignment G (foldedAssignmentOfProof G P) = P := by
  cases P with
  | mk left right =>
      unfold foldedProofOfAssignment foldedAssignmentOfProof foldedEval
      congr
      · funext u x
        rcases foldedCube_eq_or_eq_neg_rep x with hx | hx
        · rw [ite_eq_left hx]
          unfold FoldedQueryVar.left
          exact congrArg (left u) hx.symm
        · have hxne : x ≠ foldedCubeRep (foldedCubeClass x) := by
            intro h
            exact BoolCube.self_ne_neg (foldedCubeRep (foldedCubeClass x)) (h.symm.trans hx)
          rw [ite_eq_right hxne]
          unfold FoldedQueryVar.left
          change (!(left u (foldedCubeRep (foldedCubeClass x)))) = left u x
          calc
            (!(left u (foldedCubeRep (foldedCubeClass x))))
                = left u (BoolCube.neg (foldedCubeRep (foldedCubeClass x))) :=
                  (hleft u (foldedCubeRep (foldedCubeClass x))).symm
            _ = left u x := congrArg (left u) hx.symm
      · funext v y
        rcases foldedCube_eq_or_eq_neg_rep y with hy | hy
        · rw [ite_eq_left hy]
          unfold FoldedQueryVar.right
          exact congrArg (right v) hy.symm
        · have hyne : y ≠ foldedCubeRep (foldedCubeClass y) := by
            intro h
            exact BoolCube.self_ne_neg (foldedCubeRep (foldedCubeClass y)) (h.symm.trans hy)
          rw [ite_eq_right hyne]
          unfold FoldedQueryVar.right
          change (!(right v (foldedCubeRep (foldedCubeClass y)))) = right v y
          calc
            (!(right v (foldedCubeRep (foldedCubeClass y))))
                = right v (BoolCube.neg (foldedCubeRep (foldedCubeClass y))) :=
                  (hright v (foldedCubeRep (foldedCubeClass y))).symm
            _ = right v y := congrArg (right v) hy.symm

/-- The folded weighted MAX-3LIN instance: one constraint per verifier sample `(u, v, x, y, z)`,
weighted by `sampleDist G ρ`, on the folded literals for the right query `x`, the left query `y`
and the right query `thirdRightQuery … x y z`, with right-hand side `false`. -/
@[reducible] def foldedMax3Lin
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    WeightedMax3Lin (FoldedQueryVar X Y A B) where
  Constraint := Sample X Y A B
  weight := sampleDist G ρ hρ
  lit₁ := fun s =>
    foldedRightLiteral (X := X) (Y := Y) (A := A) (B := B) s.edge.2 s.x
  lit₂ := fun s =>
    foldedLeftLiteral (X := X) (Y := Y) (A := A) (B := B) s.edge.1 s.y
  lit₃ := fun s =>
    foldedRightLiteral (X := X) (Y := Y) (A := A) (B := B) s.edge.2
      (thirdRightQuery G s.edge.1 s.edge.2 s.x s.y s.z)
  rhs := fun _ => false

omit [DecidableEq X] [DecidableEq Y] in
/-- A folded 3LIN constraint is satisfied exactly when the corresponding verifier sample accepts. -/
theorem foldedMax3Lin_accepts_iff
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) (s : Sample X Y A B) :
    (foldedMax3Lin G ρ hρ).accepts τ s ↔
      accepts G (foldedProofOfAssignment G τ) s.edge.1 s.edge.2 s.x s.y s.z := by
  unfold WeightedMax3Lin.accepts accepts testProduct foldedMax3Lin
  rw [← signEval_foldedProofOfAssignment_right G τ s.edge.2 s.x,
    ← signEval_foldedProofOfAssignment_left G τ s.edge.1 s.y,
    ← signEval_foldedProofOfAssignment_right G τ s.edge.2
      (thirdRightQuery G s.edge.1 s.edge.2 s.x s.y s.z)]
  rfl

omit [DecidableEq X] [DecidableEq Y] in
/-- Folded MAX-3LIN satisfaction is verifier acceptance for the induced folded proof. -/
theorem foldedMax3Lin_satProb_eq_verifierAcceptance
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (τ : FoldedQueryVar X Y A B → Bool) :
    (foldedMax3Lin G ρ hρ).satProb τ =
      verifierAcceptance G (foldedProofOfAssignment G τ) ρ hρ := by
  classical
  unfold WeightedMax3Lin.satProb verifierAcceptance
  exact (sampleDist G ρ hρ).prob_congr
    (fun s => foldedMax3Lin_accepts_iff G ρ hρ τ s)

/-- Bound a weighted MAX-3LIN value by bounding every assignment. -/
theorem weightedMax3Lin_value_le_of_forall_assignment
    {Var : Type*} [Fintype Var] (I : WeightedMax3Lin Var) {c : ℝ}
    (h : ∀ τ : Var → Bool, I.satProb τ ≤ c) :
    I.value ≤ c := by
  classical
  unfold WeightedMax3Lin.value
  exact Finset.max'_le _ _ _ (by
    intro v hv
    rcases Finset.mem_image.mp hv with ⟨τ, _hτ, rfl⟩
    exact h τ)

/-- The folded MAX-3LIN value is at most the folded verifier value. -/
theorem foldedMax3Lin_value_le_foldedVerifierValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (foldedMax3Lin G ρ hρ).value ≤ foldedVerifierValue G ρ hρ := by
  classical
  refine weightedMax3Lin_value_le_of_forall_assignment (foldedMax3Lin G ρ hρ) ?_
  intro τ
  rw [foldedMax3Lin_satProb_eq_verifierAcceptance]
  exact verifierAcceptance_le_foldedVerifierValue G (foldedProofOfAssignment G τ)
    (foldedProofOfAssignment_left_folded G τ) (foldedProofOfAssignment_right_folded G τ) ρ hρ

omit [DecidableEq X] [DecidableEq Y] in
/-- Every folded verifier proof has a folded MAX-3LIN assignment with the same value. -/
theorem verifierAcceptance_le_foldedMax3Lin_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (P : InnerProof G)
    (hleft : ∀ u : X, BoolCube.Folded (P.left u))
    (hright : ∀ v : Y, BoolCube.Folded (P.right v))
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    verifierAcceptance G P ρ hρ ≤ (foldedMax3Lin G ρ hρ).value := by
  calc
    verifierAcceptance G P ρ hρ =
        verifierAcceptance G
          (foldedProofOfAssignment G (foldedAssignmentOfProof G P)) ρ hρ := by
          rw [foldedProofOfAssignment_assignmentOfProof G P hleft hright]
    _ = (foldedMax3Lin G ρ hρ).satProb (foldedAssignmentOfProof G P) := by
          rw [foldedMax3Lin_satProb_eq_verifierAcceptance]
    _ ≤ (foldedMax3Lin G ρ hρ).value :=
          (foldedMax3Lin G ρ hρ).satProb_le_value (foldedAssignmentOfProof G P)

/-- The folded verifier value is at most the folded MAX-3LIN value. -/
theorem foldedVerifierValue_le_foldedMax3Lin_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    foldedVerifierValue G ρ hρ ≤ (foldedMax3Lin G ρ hρ).value := by
  classical
  unfold foldedVerifierValue
  refine Finset.max'_le _ _ _ ?_
  intro value hvalue
  rcases Finset.mem_image.mp hvalue with ⟨P, _hP, rfl⟩
  exact verifierAcceptance_le_foldedMax3Lin_value G P.1 P.2.1 P.2.2 ρ hρ

/-- The folding-by-convention MAX-3LIN optimum is exactly the folded verifier optimum. -/
theorem foldedMax3Lin_value_eq_foldedVerifierValue
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    (foldedMax3Lin G ρ hρ).value = foldedVerifierValue G ρ hρ :=
  le_antisymm (foldedMax3Lin_value_le_foldedVerifierValue G ρ hρ)
    (foldedVerifierValue_le_foldedMax3Lin_value G ρ hρ)

/-- Completeness for the folded MAX-3LIN instance: its value is at least
`1/2 + (1/2 - ρ)·G.value`. -/
theorem foldedMax3Lin_value_ge_completeness
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) :
    1 / 2 + (1 / 2 - (ρ : ℝ)) * G.value ≤ (foldedMax3Lin G ρ hρ).value := by
  rw [foldedMax3Lin_value_eq_foldedVerifierValue]
  exact foldedVerifierValue_ge_completeness G ρ hρ

/-- Perfectly satisfiable outer games give folded MAX-3LIN value at least `1 - ρ`. -/
theorem foldedMax3Lin_value_ge_one_sub_noise_of_value_one
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1) (hval : G.value = 1) :
    1 - (ρ : ℝ) ≤ (foldedMax3Lin G ρ hρ).value := by
  rw [foldedMax3Lin_value_eq_foldedVerifierValue]
  exact foldedVerifierValue_ge_one_sub_noise_of_value_one G ρ hρ hval

/-- Folded MAX-3LIN soundness in value form: for `0 < ρ ≤ 1/2`,
`ρ * (value - 1/2)^2 ≤ val(G)`. -/
theorem rho_mul_foldedMax3Lin_value_advantage_sq_le_value
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2) :
    (ρ : ℝ) * ((foldedMax3Lin G ρ hρ).value - 1 / 2) ^ 2 ≤ G.value := by
  rw [foldedMax3Lin_value_eq_foldedVerifierValue]
  exact rho_mul_foldedVerifierValue_advantage_sq_le_value G ρ hρ hρpos hρhalf

/-- If the outer game has value at most `ρ * δ^2` (with `0 < ρ ≤ 1/2`, `0 ≤ δ`), the folded
MAX-3LIN value is at most `1/2 + δ`. -/
theorem foldedMax3Lin_value_le_half_add_of_value_le
    (G : ProjectionGame X Y A B) [Nonempty A] [Nonempty B]
    (ρ : NNReal) (hρ : ρ ≤ 1)
    (hρpos : 0 < (ρ : ℝ)) (hρhalf : (ρ : ℝ) ≤ 1 / 2)
    (δ : ℝ) (hδ : 0 ≤ δ) (houter : G.value ≤ (ρ : ℝ) * δ ^ 2) :
    (foldedMax3Lin G ρ hρ).value ≤ 1 / 2 + δ := by
  rw [foldedMax3Lin_value_eq_foldedVerifierValue]
  exact foldedVerifierValue_le_half_add_of_value_le G ρ hρ hρpos hρhalf δ hδ houter

end

end

end PCP.Hastad
