import Codes.Spielman.SharedLocalCircuit

/-!
# Shared Boolean gates and decisions

Fan-in-two Boolean gates (`notGateSharedCircuit`, `andGateSharedCircuit`, the constant
`constTrueSharedCircuit`) as `SharedBinaryEncoderCircuit`s, used to turn a shared multi-output
computation into one decision bit. The main construction is `allFalseMaskSharedCircuit mask`, a
circuit with at most `2n + 1` gates whose output is true exactly when every input coordinate
selected by the Boolean mask `mask` is false (`allFalseMaskSharedCircuit_eval`,
`allFalseMaskValue_eq_true_iff`, `allFalseMaskSharedCircuit_size_le`).
-/

namespace Codes.Spielman

noncomputable section

open Codes.Spielman.SharedBinaryEncoderCircuit

/-- A one-input shared circuit computing Boolean negation. -/
def notGateSharedCircuit : SharedBinaryEncoderCircuit 1 1 where
  nNodes := 2
  node := Fin.lastCases (SharedNode.not (0 : Fin 2))
    (fun i => SharedNode.var i)
  gates := {Fin.last 1}
  outputs := fun _ => Fin.last 1
  gates_are_gates := by
    intro g hg
    simp only [Finset.mem_singleton] at hg
    subst g
    norm_num [Fin.lastCases, SharedNode.isGate]
  gates_complete := by
    intro g
    refine Fin.lastCases ?_ ?_ g
    · intro hg
      simp
    · intro i hg
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.isGate] at hg
      exact hfalse.elim
  acyclic := by
    apply no_transgen_self_of_edge_lt
    intro u v
    refine Fin.lastCases ?_ ?_ v
    · intro hv
      fin_cases u
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo] at hv
    · intro i hv
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.edgeTo] at hv
      exact hfalse.elim

/-- A two-input shared circuit computing Boolean conjunction. -/
def andGateSharedCircuit : SharedBinaryEncoderCircuit 2 1 where
  nNodes := 3
  node := Fin.lastCases (SharedNode.and ⟨0, by omega⟩ ⟨1, by omega⟩)
    (fun i => SharedNode.var i)
  gates := {Fin.last 2}
  outputs := fun _ => Fin.last 2
  gates_are_gates := by
    intro g hg
    simp only [Finset.mem_singleton] at hg
    subst g
    norm_num [Fin.lastCases, SharedNode.isGate]
  gates_complete := by
    intro g
    refine Fin.lastCases ?_ ?_ g
    · intro hg
      simp
    · intro i hg
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.isGate] at hg
      exact hfalse.elim
  acyclic := by
    apply no_transgen_self_of_edge_lt
    intro u v
    refine Fin.lastCases ?_ ?_ v
    · intro hv
      fin_cases u
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo]
      · norm_num [Fin.lastCases, SharedNode.edgeTo] at hv
    · intro i hv
      have hfalse : False := by
        simp [Fin.lastCases_castSucc, SharedNode.edgeTo] at hv
      exact hfalse.elim

theorem notGateSharedCircuit_eval (x : Fin 1 → Bool) :
    notGateSharedCircuit.evalOutputs x = fun _ => !x 0 := by
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp only [SharedBinaryEncoderCircuit.evalOutputs]
  change notGateSharedCircuit.eval x (notGateSharedCircuit.outputs 0) = !x 0
  have hout : notGateSharedCircuit.outputs 0 =
      Fin.cast (by rfl) (Fin.last 1) := by
    rfl
  rw [hout, eval_eq]
  have hnode : notGateSharedCircuit.node (Fin.cast (by rfl) (Fin.last 1)) =
      SharedNode.not
        (Fin.cast (by rfl) (Fin.castSucc (0 : Fin 1))) := by
    dsimp [notGateSharedCircuit]
    have hlast : (1 : Fin 2) = Fin.last 1 := by
      ext
      rfl
    rw [hlast, Fin.lastCases_last]
  rw [hnode]
  have h0 : notGateSharedCircuit.eval x
      (Fin.cast (by rfl) (Fin.castSucc (0 : Fin 1))) = x 0 := by
    rw [eval_eq]
    dsimp [notGateSharedCircuit]
    have hzero : (0 : Fin 2) = Fin.castSucc (0 : Fin 1) := by
      ext
      rfl
    simp only [hzero, Fin.lastCases_castSucc]
  change Bool.not (notGateSharedCircuit.eval x _) = Bool.not (x 0)
  congr 1

theorem andGateSharedCircuit_eval (x : Fin 2 → Bool) :
    andGateSharedCircuit.evalOutputs x = fun _ => x 0 && x 1 := by
  funext j
  have hj : j = 0 := Fin.eq_zero j
  subst j
  simp only [SharedBinaryEncoderCircuit.evalOutputs]
  change andGateSharedCircuit.eval x (andGateSharedCircuit.outputs 0) =
    (x 0 && x 1)
  have hout : andGateSharedCircuit.outputs 0 =
      Fin.cast (by rfl) (Fin.last 2) := by
    rfl
  rw [hout, eval_eq]
  have hnode : andGateSharedCircuit.node (Fin.cast (by rfl) (Fin.last 2)) =
      SharedNode.and
        (Fin.cast (by rfl) (Fin.castSucc (⟨0, by omega⟩ : Fin 2)))
        (Fin.cast (by rfl) (Fin.castSucc (⟨1, by omega⟩ : Fin 2))) := by
    dsimp [andGateSharedCircuit]
    have hlast : (2 : Fin 3) = Fin.last 2 := by
      ext
      rfl
    rw [hlast, Fin.lastCases_last]
  rw [hnode]
  have h0 : andGateSharedCircuit.eval x
      (Fin.cast (by rfl) (Fin.castSucc (⟨0, by omega⟩ : Fin 2))) = x 0 := by
    rw [eval_eq]
    dsimp [andGateSharedCircuit]
    have hzero : (0 : Fin 3) = Fin.castSucc (0 : Fin 2) := by
      ext
      rfl
    simp only [hzero, Fin.lastCases_castSucc]
  have h1 : andGateSharedCircuit.eval x
      (Fin.cast (by rfl) (Fin.castSucc (⟨1, by omega⟩ : Fin 2))) = x 1 := by
    rw [eval_eq]
    dsimp [andGateSharedCircuit]
    have hone : (1 : Fin 3) = Fin.castSucc (1 : Fin 2) := by
      ext
      rfl
    simp only [hone, Fin.lastCases_castSucc]
  change Bool.and (andGateSharedCircuit.eval x _)
      (andGateSharedCircuit.eval x _) = Bool.and (x 0) (x 1)
  congr 1

@[simp] theorem notGateSharedCircuit_size : notGateSharedCircuit.size = 1 := rfl

@[simp] theorem andGateSharedCircuit_size : andGateSharedCircuit.size = 1 := rfl

/-- A constant-true shared circuit, obtained by negating the gate-free false constant. -/
def constTrueSharedCircuit (inputs : ℕ) : SharedBinaryEncoderCircuit inputs 1 :=
  compose (constFalseSharedCircuit inputs) notGateSharedCircuit

theorem constTrueSharedCircuit_eval (inputs : ℕ) (x : Fin inputs → Bool) :
    (constTrueSharedCircuit inputs).evalOutputs x = fun _ => true := by
  rw [constTrueSharedCircuit, compose_evalOutputs, notGateSharedCircuit_eval,
    constFalseSharedCircuit_eval]
  funext j
  simp

@[simp] theorem constTrueSharedCircuit_size (inputs : ℕ) :
    (constTrueSharedCircuit inputs).size = 1 := by
  simp [constTrueSharedCircuit, compose_size, constFalseSharedCircuit_size]

/-- The Boolean value asserting that every coordinate selected by `mask` is false. -/
def allFalseMaskValue : {n : ℕ} → (Fin n → Bool) → (Fin n → Bool) → Bool
  | 0, _, _ => true
  | _n + 1, mask, x =>
      (if mask 0 then !x 0 else true) &&
        allFalseMaskValue (fun i => mask i.succ) (fun i => x i.succ)

/-- A linear-size shared circuit asserting that every coordinate selected by `mask` is false. -/
def allFalseMaskSharedCircuit : {n : ℕ} → (Fin n → Bool) →
    SharedBinaryEncoderCircuit n 1
  | 0, _ => constTrueSharedCircuit 0
  | n + 1, mask =>
      let head : SharedBinaryEncoderCircuit (n + 1) 1 :=
        if mask 0 then
          compose (wireCircuit (fun _ : Fin 1 => (0 : Fin (n + 1))))
            notGateSharedCircuit
        else
          constTrueSharedCircuit (n + 1)
      let tail : SharedBinaryEncoderCircuit (n + 1) 1 :=
        compose (wireCircuit (fun i : Fin n => i.succ))
          (allFalseMaskSharedCircuit (fun i => mask i.succ))
      compose (parallel head tail) andGateSharedCircuit

/-- `allFalseMaskSharedCircuit mask` computes `allFalseMaskValue mask`. -/
theorem allFalseMaskSharedCircuit_eval {n : ℕ}
    (mask x : Fin n → Bool) :
    (allFalseMaskSharedCircuit mask).evalOutputs x =
      fun _ => allFalseMaskValue mask x := by
  induction n with
  | zero =>
      rw [allFalseMaskSharedCircuit, constTrueSharedCircuit_eval]
      funext j
      rfl
  | succ n ih =>
      funext j
      have hj : j = 0 := Fin.eq_zero j
      subst j
      simp only [allFalseMaskSharedCircuit]
      rw [compose_evalOutputs, andGateSharedCircuit_eval, parallel_evalOutputs]
      by_cases hm : mask 0 = true
      · simp only [hm, ite_true, compose_evalOutputs, notGateSharedCircuit_eval,
          wireCircuit_evalOutputs]
        rw [ih]
        simp [allFalseMaskValue, hm, Fin.append, Fin.addCases]
      · have hm' : mask 0 = false := Bool.eq_false_of_not_eq_true hm
        simp only [hm', Bool.false_eq_true, ↓reduceIte,
          constTrueSharedCircuit_eval, compose_evalOutputs,
          wireCircuit_evalOutputs]
        rw [ih]
        simp [allFalseMaskValue, hm', Fin.append, Fin.addCases]

/-- `allFalseMaskValue mask x` is true exactly when `x i = false` for every `i` with
`mask i = true`. -/
theorem allFalseMaskValue_eq_true_iff {n : ℕ}
    (mask x : Fin n → Bool) :
    allFalseMaskValue mask x = true ↔
      ∀ i, mask i = true → x i = false := by
  induction n with
  | zero =>
      simp [allFalseMaskValue]
  | succ n ih =>
      rw [allFalseMaskValue, Bool.and_eq_true, ih]
      constructor
      · rintro ⟨hhead, htail⟩ i hi
        refine Fin.cases ?_ (fun j => htail j) i hi
        by_cases hm : mask 0 = true
        · cases hx : x 0 <;> simp_all
        · exact fun h => (hm h).elim
      · intro hall
        constructor
        · by_cases hm : mask 0 = true
          · have hx := hall 0 hm
            simp [hm, hx]
          · have hm' : mask 0 = false := Bool.eq_false_of_not_eq_true hm
            simp [hm']
        · intro i hi
          exact hall i.succ hi

/-- `allFalseMaskSharedCircuit mask` on `n` inputs has at most `2n + 1` gates. -/
theorem allFalseMaskSharedCircuit_size_le {n : ℕ}
    (mask : Fin n → Bool) :
    (allFalseMaskSharedCircuit mask).size ≤ 2 * n + 1 := by
  induction n with
  | zero =>
      simp [allFalseMaskSharedCircuit]
  | succ n ih =>
      have htail := ih (fun i => mask i.succ)
      simp only [allFalseMaskSharedCircuit, compose_size, parallel_size]
      split
      · simp only [compose_size, wireCircuit_size, notGateSharedCircuit_size,
          andGateSharedCircuit_size]
        omega
      · simp only [constTrueSharedCircuit_size, wireCircuit_size,
          andGateSharedCircuit_size]
        omega

/-- The conjunction of a finite family of one-output circuits on the same input word. -/
noncomputable def andDecisionFamilySharedCircuit {inputs : ℕ} :
    {k : ℕ} → (Fin k → SharedBinaryEncoderCircuit inputs 1) →
      SharedBinaryEncoderCircuit inputs 1
  | 0, _ => constTrueSharedCircuit inputs
  | k + 1, family =>
      compose
        (parallel (family 0)
          (andDecisionFamilySharedCircuit (fun i : Fin k => family i.succ)))
        andGateSharedCircuit

/-- The conjunction circuit accepts iff every circuit of the family accepts. -/
theorem andDecisionFamilySharedCircuit_eval_eq_true_iff
    {inputs k : ℕ} (family : Fin k → SharedBinaryEncoderCircuit inputs 1)
    (x : Fin inputs → Bool) :
    (andDecisionFamilySharedCircuit family).evalOutputs x 0 = true ↔
      ∀ i, (family i).evalOutputs x 0 = true := by
  induction k with
  | zero =>
      have htrue := congrFun (constTrueSharedCircuit_eval inputs x) (0 : Fin 1)
      simp only [andDecisionFamilySharedCircuit]
      rw [htrue]
      exact ⟨fun _ i => Fin.elim0 i, fun _ => rfl⟩
  | succ k ih =>
      rw [andDecisionFamilySharedCircuit, compose_evalOutputs, andGateSharedCircuit_eval,
        parallel_evalOutputs, Bool.and_eq_true]
      change (family 0).evalOutputs x 0 = true ∧
          (andDecisionFamilySharedCircuit (fun i : Fin k => family i.succ)).evalOutputs x 0 =
            true ↔
        ∀ i, (family i).evalOutputs x 0 = true
      rw [ih]
      constructor
      · rintro ⟨hzero, htail⟩ i
        refine Fin.cases hzero (fun j => htail j) i
      · intro hall
        exact ⟨hall 0, fun i => hall i.succ⟩

/-- If each member costs at most `B` gates, the conjunction costs at most `k·B + k + 1`. -/
theorem andDecisionFamilySharedCircuit_size_le
    {inputs k B : ℕ} (family : Fin k → SharedBinaryEncoderCircuit inputs 1)
    (hfamily : ∀ i, (family i).size ≤ B) :
    (andDecisionFamilySharedCircuit family).size ≤ k * B + k + 1 := by
  induction k with
  | zero =>
      simp [andDecisionFamilySharedCircuit]
  | succ k ih =>
      rw [andDecisionFamilySharedCircuit, compose_size, parallel_size,
        andGateSharedCircuit_size]
      have hhead := hfamily (0 : Fin (k + 1))
      have htail := ih (fun i : Fin k => family i.succ) (fun i => hfamily i.succ)
      rw [Nat.succ_mul]
      omega

theorem parallelDecisionAnd_eval_eq_true_iff
    {inputs : ℕ} (left right : SharedBinaryEncoderCircuit inputs 1)
    (x : Fin inputs → Bool) :
    (compose (parallel left right) andGateSharedCircuit).evalOutputs x 0 = true ↔
      left.evalOutputs x 0 = true ∧ right.evalOutputs x 0 = true := by
  rw [compose_evalOutputs, andGateSharedCircuit_eval, parallel_evalOutputs]
  change (left.evalOutputs x 0 && right.evalOutputs x 0) = true ↔ _
  rw [Bool.and_eq_true]

end

end Codes.Spielman
