import PCP.BGHSV04.Structured.CktSAT

/-!
# Definition 6.9: the YES condition of structured AS-CktSAT

In the paper, a witness for an AS-CktSAT instance is a sequence of bounded-degree assignment
polynomials `A_i`, one per layer, satisfying the local constraint of Definition 6.9 at every point
of `H^m`. This file states that condition (`structuredASCktSatYes`), with `H^m` represented by
binary blocks through `structuredBinaryBlockNode`, and relates it to legal Structured-CktSAT
tables:

* `structuredCktSatLegal_implies_structuredASCktSatYes`: interpolating a legal assignment table
  gives a witness of total degree at most `m * 2^h`;
* `structuredASCktSatYes_implies_exists_structuredCktSatLegal`: conversely, a witness yields a
  legal assignment table;
* `structuredASWitness_implies_exists_structuredCktSatLegal_with_eval`: the converse, keeping the
  relation between the given polynomials and the table;
* `structuredASCktSatYes_produces_PZero`: the oracle `P_{i,0}` of Equation (3).
-/

namespace PCP.BGHSV04
section

noncomputable section

/-- The YES condition of Definition 6.9: there are assignment polynomials `A i`, one per layer, of
total degree at most `d`, such that the local constraint value `structuredASConstraintValue` with
constraint polynomial `psi1` and gate polynomials `gatePolynomial` is `(0, 0)` at every point of
`H^m` and every layer `i`. -/
def structuredASCktSatYes
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (d : ℕ) : Prop :=
  ∃ A : Fin l → MvPolynomial (Fin m) F,
    (∀ i, (A i).totalDegree ≤ d) ∧
      ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
        structuredASConstraintValue b hh4 hhf hm hhh hl psi1
            gatePolynomial A i (fun q => structuredBinaryBlockNode b hhf (u q)) = (0, 0)

/-- Completeness: if the assignment table is legal for the gate table, its interpolants witness the
YES condition of Definition 6.9 for the interpolated gate rule, with degree bound `m * 2^h`. -/
theorem structuredCktSatLegal_implies_structuredASCktSatYes
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F) (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2))
    (hlegal : structuredCktSatLegal hm hhh hl rule gateTable assignmentTable) :
    structuredASCktSatYes b hh4 hhf hm hhh hl
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding b hh4 (m := 1) v 0) rule)
      (structuredGateInterpolants b hhf gateNodes gateTable)
      (m * Fintype.card (Fin h → ZMod 2)) := by
  refine ⟨structuredAssignmentInterpolants b hh4 hhf assignmentTable, ?_, ?_⟩
  · intro i
    simpa [structuredAssignmentInterpolants] using
      (totalDegree_structuredInterpolation_le_card b hhf (fun w =>
        structuredBinaryBlockEmbedding b hh4 (m := 1)
          (assignmentTable i (structuredBlockFlatten w)) 0))
  · intro i u
    exact eval_structuredASConstraintValue_eq_zero_of_legal b hh4 hhf hm hhh hl
      gateNodes hgate rule gateTable assignmentTable hlegal i u

/-- Conversely, a witness of the YES condition of Definition 6.9 for the interpolated gate rule
yields a legal assignment table. -/
theorem structuredASCktSatYes_implies_exists_structuredCktSatLegal
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F) (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (hyes : structuredASCktSatYes b hh4 hhf hm hhh hl
      (gateRuleInterpolate gateNodes
        (fun v : Fin 4 → ZMod 2 =>
          structuredBinaryBlockEmbedding b hh4 (m := 1) v 0) rule)
      (structuredGateInterpolants b hhf gateNodes gateTable)
      (m * Fintype.card (Fin h → ZMod 2))) :
    ∃ assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2),
      structuredCktSatLegal hm hhh hl rule gateTable assignmentTable := by
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding b hh4 (m := 1) v 0
  have hassign : Set.InjOn assignmentNodes
      (Set.univ : Set (Fin 4 → ZMod 2)) := by
    intro a ha a' ha' haa'
    apply structuredBinaryBlockEmbedding_injective (m := 1) b hh4
    funext q
    have hq : q = (0 : Fin 1) := Fin.eq_zero q
    subst q
    exact haa'
  rcases hyes with ⟨A, hdegree, hzero⟩
  have hroot_exists (i : Fin l) (u : Fin m → Fin h → ZMod 2) :
      ∃ a : Fin 4 → ZMod 2,
        MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q)) (A i) =
          assignmentNodes a := by
    have hfirst := congrArg Prod.fst (hzero i u)
    have hroot :
        (structuredAssignmentPolynomial b hh4).eval
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode b hhf (u q)) (A i)) = 0 := by
      simpa [structuredASConstraintValue, structuredPsiPrime] using hfirst
    rcases (eval_structuredAssignmentPolynomial b hh4 _).mp hroot with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  let assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2) :=
    fun i v => Classical.choose (hroot_exists i (fun q k => v (finProdFinEquiv (q, k))))
  have htable_eval (i : Fin l) (v : Fin (m * h) → ZMod 2) :
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode b hhf
            (fun k => v (finProdFinEquiv (q, k)))) (A i) =
        assignmentNodes (assignmentTable i v) := by
    exact Classical.choose_spec
      (hroot_exists i (fun q k => v (finProdFinEquiv (q, k))))
  refine ⟨assignmentTable, ?_⟩
  intro i v
  let u : Fin m → Fin h → ZMod 2 := fun q k => v (finProdFinEquiv (q, k))
  let x : Fin m → F := fun q => structuredBinaryBlockNode b hhf (u q)
  let next : Fin l := wrappedDeBruijnLayerSuccessor hl i
  let v' : Fin (m * h) → ZMod 2 :=
    wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1 (structuredBlockFlatten u)
  let u' : Fin m → Fin h → ZMod 2 := fun q k => v' (finProdFinEquiv (q, k))
  have hflatten : structuredBlockFlatten u = v := by
    funext k
    change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
    exact congrArg v (finProdFinEquiv.apply_symm_apply k)
  have hflatten' : structuredBlockFlatten u' = v' := by
    funext k
    change v' (finProdFinEquiv (finProdFinEquiv.symm k)) = v' k
    exact congrArg v' (finProdFinEquiv.apply_symm_apply k)
  have hgate_eval :
      MvPolynomial.aeval x (structuredGateInterpolants b hhf gateNodes gateTable i) =
        gateNodes (gateTable i v) := by
    have hEval := eval_structuredInterpolation b hhf
      (fun w => gateNodes (gateTable i (structuredBlockFlatten w))) u
    simpa [structuredGateInterpolants, x, u, hflatten] using hEval
  have hA_i : MvPolynomial.aeval x (A i) = assignmentNodes (assignmentTable i v) := by
    simpa [x, u] using htable_eval i v
  have hA_next : MvPolynomial.aeval x (A next) =
      assignmentNodes (assignmentTable next v) := by
    simpa [x, u, next] using htable_eval next v
  have hneighbor :
      structuredNeighborOneAt b hhf hm hhh i.1 x =
        structuredBinaryBlockEmbedding b hhf v' := by
    change structuredNeighborOneAt b hhf hm hhh i.1
      (fun q => structuredBinaryBlockNode b hhf (u q)) =
        structuredBinaryBlockEmbedding b hhf v'
    rw [← structuredBinaryBlockEmbedding_blocked b hhf u]
    exact structuredNeighborOneAt_wrappedDeBruijn b hhf hm hhh i.1
      (structuredBlockFlatten u)
  have hneighbor_blocked :
      structuredBinaryBlockEmbedding b hhf v' =
        (fun q => structuredBinaryBlockNode b hhf (u' q)) := by
    rw [← hflatten']
    exact structuredBinaryBlockEmbedding_blocked b hhf u'
  have hA_neighbor :
      MvPolynomial.aeval (structuredNeighborOneAt b hhf hm hhh i.1 x) (A next) =
        assignmentNodes (assignmentTable next v') := by
    rw [hneighbor, hneighbor_blocked]
    simpa [u'] using htable_eval next v'
  have hsecond :
      MvPolynomial.aeval
          (fun q =>
            if q = 0 then MvPolynomial.aeval x
                (structuredGateInterpolants b hhf gateNodes gateTable i)
            else if q = 1 then MvPolynomial.aeval x (A i)
            else if q = 2 then MvPolynomial.aeval x (A next)
            else MvPolynomial.aeval
              (structuredNeighborOneAt b hhf hm hhh i.1 x) (A next))
          (gateRuleInterpolate gateNodes assignmentNodes rule) = 0 := by
    have h := congrArg Prod.snd (hzero i u)
    simpa [structuredASConstraintValue, structuredPsiPrime, x, next] using h
  have hcoords :
      (fun q =>
        if q = 0 then MvPolynomial.aeval x
            (structuredGateInterpolants b hhf gateNodes gateTable i)
        else if q = 1 then MvPolynomial.aeval x (A i)
        else if q = 2 then MvPolynomial.aeval x (A next)
        else MvPolynomial.aeval
          (structuredNeighborOneAt b hhf hm hhh i.1 x) (A next)) =
      gateRulePoint gateNodes assignmentNodes
        (gateTable i v) (assignmentTable i v)
        (assignmentTable next v) (assignmentTable next v') := by
    funext q
    fin_cases q
    · simpa [gateRulePoint] using hgate_eval
    · simpa [gateRulePoint] using hA_i
    · simpa [gateRulePoint] using hA_next
    · simpa [gateRulePoint] using hA_neighbor
  have hsecond' :
      MvPolynomial.aeval
          (gateRulePoint gateNodes assignmentNodes
            (gateTable i v) (assignmentTable i v)
            (assignmentTable next v) (assignmentTable next v'))
          (gateRuleInterpolate gateNodes assignmentNodes rule) = 0 := by
    rw [← hcoords]
    exact hsecond
  rw [eval_gateRuleInterpolate gateNodes assignmentNodes hgate hassign rule
    (gateTable i v) (assignmentTable i v)
    (assignmentTable next v) (assignmentTable next v')] at hsecond'
  simpa [next, v', hflatten] using hsecond'

/-- A version of `structuredASCktSatYes_implies_exists_structuredCktSatLegal` that keeps the
given polynomials `A`: if their constraint values vanish on `H^m`, there is a legal assignment
table whose embedded values are the values of `A i` at the binary nodes. This relation is what
lets the soundness argument compare the assignment with the input oracle. -/
theorem structuredASWitness_implies_exists_structuredCktSatLegal_with_eval
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    {Gate : Type*} [Fintype Gate] [DecidableEq Gate]
    (gateNodes : Gate → F) (hgate : Set.InjOn gateNodes (Set.univ : Set Gate))
    (rule : Gate → (Fin 4 → ZMod 2) → (Fin 4 → ZMod 2) →
      (Fin 4 → ZMod 2) → F)
    (gateTable : Fin l → (Fin (m * h) → ZMod 2) → Gate)
    (A : Fin l → MvPolynomial (Fin m) F)
    (hzero : ∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
      structuredASConstraintValue b hh4 hhf hm hhh hl
          (gateRuleInterpolate gateNodes
            (fun v : Fin 4 → ZMod 2 =>
              structuredBinaryBlockEmbedding b hh4 (m := 1) v 0) rule)
          (structuredGateInterpolants b hhf gateNodes gateTable) A i
          (fun q => structuredBinaryBlockNode b hhf (u q)) = (0, 0)) :
    ∃ assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2),
      (∀ (i : Fin l) (v : Fin (m * h) → ZMod 2),
        MvPolynomial.aeval
            (fun q => structuredBinaryBlockNode b hhf
              (fun k => v (finProdFinEquiv (q, k)))) (A i) =
          structuredBinaryBlockEmbedding b hh4 (m := 1)
            (assignmentTable i v) 0) ∧
      structuredCktSatLegal hm hhh hl rule gateTable assignmentTable := by
  let assignmentNodes : (Fin 4 → ZMod 2) → F := fun v =>
    structuredBinaryBlockEmbedding b hh4 (m := 1) v 0
  have hassign : Set.InjOn assignmentNodes
      (Set.univ : Set (Fin 4 → ZMod 2)) := by
    intro a ha a' ha' haa'
    apply structuredBinaryBlockEmbedding_injective (m := 1) b hh4
    funext q
    have hq : q = (0 : Fin 1) := Fin.eq_zero q
    subst q
    exact haa'
  have hroot_exists (i : Fin l) (u : Fin m → Fin h → ZMod 2) :
      ∃ a : Fin 4 → ZMod 2,
        MvPolynomial.aeval (fun q => structuredBinaryBlockNode b hhf (u q)) (A i) =
          assignmentNodes a := by
    have hfirst := congrArg Prod.fst (hzero i u)
    have hroot :
        (structuredAssignmentPolynomial b hh4).eval
            (MvPolynomial.aeval
              (fun q => structuredBinaryBlockNode b hhf (u q)) (A i)) = 0 := by
      simpa [structuredASConstraintValue, structuredPsiPrime] using hfirst
    rcases (eval_structuredAssignmentPolynomial b hh4 _).mp hroot with ⟨a, ha⟩
    exact ⟨a, ha.symm⟩
  let assignmentTable : Fin l → (Fin (m * h) → ZMod 2) → (Fin 4 → ZMod 2) :=
    fun i v => Classical.choose (hroot_exists i (fun q k => v (finProdFinEquiv (q, k))))
  have htable_eval (i : Fin l) (v : Fin (m * h) → ZMod 2) :
      MvPolynomial.aeval
          (fun q => structuredBinaryBlockNode b hhf
            (fun k => v (finProdFinEquiv (q, k)))) (A i) =
        assignmentNodes (assignmentTable i v) := by
    exact Classical.choose_spec
      (hroot_exists i (fun q k => v (finProdFinEquiv (q, k))))
  refine ⟨assignmentTable, ?_, ?_⟩
  · intro i v
    simpa [assignmentNodes] using htable_eval i v
  · intro i v
    let u : Fin m → Fin h → ZMod 2 := fun q k => v (finProdFinEquiv (q, k))
    let x : Fin m → F := fun q => structuredBinaryBlockNode b hhf (u q)
    let next : Fin l := wrappedDeBruijnLayerSuccessor hl i
    let v' : Fin (m * h) → ZMod 2 :=
      wrappedDeBruijnNeighborOne (Nat.mul_pos hm hhh) i.1 (structuredBlockFlatten u)
    let u' : Fin m → Fin h → ZMod 2 := fun q k => v' (finProdFinEquiv (q, k))
    have hflatten : structuredBlockFlatten u = v := by
      funext k
      change v (finProdFinEquiv (finProdFinEquiv.symm k)) = v k
      exact congrArg v (finProdFinEquiv.apply_symm_apply k)
    have hflatten' : structuredBlockFlatten u' = v' := by
      funext k
      change v' (finProdFinEquiv (finProdFinEquiv.symm k)) = v' k
      exact congrArg v' (finProdFinEquiv.apply_symm_apply k)
    have hgate_eval :
        MvPolynomial.aeval x (structuredGateInterpolants b hhf gateNodes gateTable i) =
          gateNodes (gateTable i v) := by
      have hEval := eval_structuredInterpolation b hhf
        (fun w => gateNodes (gateTable i (structuredBlockFlatten w))) u
      simpa [structuredGateInterpolants, x, u, hflatten] using hEval
    have hA_i : MvPolynomial.aeval x (A i) = assignmentNodes (assignmentTable i v) := by
      simpa [x, u] using htable_eval i v
    have hA_next : MvPolynomial.aeval x (A next) =
        assignmentNodes (assignmentTable next v) := by
      simpa [x, u, next] using htable_eval next v
    have hneighbor :
        structuredNeighborOneAt b hhf hm hhh i.1 x =
          structuredBinaryBlockEmbedding b hhf v' := by
      change structuredNeighborOneAt b hhf hm hhh i.1
        (fun q => structuredBinaryBlockNode b hhf (u q)) =
          structuredBinaryBlockEmbedding b hhf v'
      rw [← structuredBinaryBlockEmbedding_blocked b hhf u]
      exact structuredNeighborOneAt_wrappedDeBruijn b hhf hm hhh i.1
        (structuredBlockFlatten u)
    have hneighbor_blocked :
        structuredBinaryBlockEmbedding b hhf v' =
          (fun q => structuredBinaryBlockNode b hhf (u' q)) := by
      rw [← hflatten']
      exact structuredBinaryBlockEmbedding_blocked b hhf u'
    have hA_neighbor :
        MvPolynomial.aeval (structuredNeighborOneAt b hhf hm hhh i.1 x) (A next) =
          assignmentNodes (assignmentTable next v') := by
      rw [hneighbor, hneighbor_blocked]
      simpa [u'] using htable_eval next v'
    have hsecond :
        MvPolynomial.aeval
            (fun q =>
              if q = 0 then MvPolynomial.aeval x
                  (structuredGateInterpolants b hhf gateNodes gateTable i)
              else if q = 1 then MvPolynomial.aeval x (A i)
              else if q = 2 then MvPolynomial.aeval x (A next)
              else MvPolynomial.aeval
                (structuredNeighborOneAt b hhf hm hhh i.1 x) (A next))
            (gateRuleInterpolate gateNodes assignmentNodes rule) = 0 := by
      have h := congrArg Prod.snd (hzero i u)
      simpa [structuredASConstraintValue, structuredPsiPrime, x, next] using h
    have hcoords :
        (fun q =>
          if q = 0 then MvPolynomial.aeval x
              (structuredGateInterpolants b hhf gateNodes gateTable i)
          else if q = 1 then MvPolynomial.aeval x (A i)
          else if q = 2 then MvPolynomial.aeval x (A next)
          else MvPolynomial.aeval
            (structuredNeighborOneAt b hhf hm hhh i.1 x) (A next)) =
        gateRulePoint gateNodes assignmentNodes
          (gateTable i v) (assignmentTable i v)
          (assignmentTable next v) (assignmentTable next v') := by
      funext q
      fin_cases q
      · simpa [gateRulePoint] using hgate_eval
      · simpa [gateRulePoint] using hA_i
      · simpa [gateRulePoint] using hA_next
      · simpa [gateRulePoint] using hA_neighbor
    have hsecond' :
        MvPolynomial.aeval
            (gateRulePoint gateNodes assignmentNodes
              (gateTable i v) (assignmentTable i v)
              (assignmentTable next v) (assignmentTable next v'))
            (gateRuleInterpolate gateNodes assignmentNodes rule) = 0 := by
      rw [← hcoords]
      exact hsecond
    rw [eval_gateRuleInterpolate gateNodes assignmentNodes hgate hassign rule
      (gateTable i v) (assignmentTable i v)
      (assignmentTable next v) (assignmentTable next v')] at hsecond'
    simpa [next, v', hflatten] using hsecond'

/-- The oracle `P_{i,0}` of Equation (3) for a YES witness, as the pair of coordinate functions
`p₀`, `p₁` of the constraint value: `(p₀ z, p₁ z)` is the constraint value at every point of `F^m`
(not only of `H^m`), and both coordinates vanish on `H^m`. -/
theorem structuredASCktSatYes_produces_PZero
    {F : Type*} [Field F] [Algebra (ZMod 2) F]
    {f h m l : ℕ} (b : Module.Basis (Fin f) (ZMod 2) F)
    (hh4 : 4 ≤ f) (hhf : h ≤ f) (hm : 0 < m) (hhh : 0 < h) (hl : 0 < l)
    (psi1 : MvPolynomial (Fin 4) F)
    (gatePolynomial : Fin l → MvPolynomial (Fin m) F)
    (hyes : structuredASCktSatYes b hh4 hhf hm hhh hl psi1 gatePolynomial
      (m * Fintype.card (Fin h → ZMod 2))) :
    ∃ A : Fin l → MvPolynomial (Fin m) F,
      ∃ p₀ p₁ : (Fin l × (Fin m → F)) → F,
        (∀ i, (A i).totalDegree ≤ m * Fintype.card (Fin h → ZMod 2)) ∧
        (∀ z, (p₀ z, p₁ z) =
          structuredASConstraintValue b hh4 hhf hm hhh hl psi1 gatePolynomial (fun i => A i)
            z.1 z.2) ∧
        (∀ (i : Fin l) (u : Fin m → Fin h → ZMod 2),
          p₀ (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0 ∧
          p₁ (i, fun q => structuredBinaryBlockNode b hhf (u q)) = 0) := by
  rcases hyes with ⟨A, hdegree, hzero⟩
  let p₀ : (Fin l × (Fin m → F)) → F := fun z =>
    (structuredASConstraintValue b hh4 hhf hm hhh hl psi1 gatePolynomial (fun i => A i)
      z.1 z.2).1
  let p₁ : (Fin l × (Fin m → F)) → F := fun z =>
    (structuredASConstraintValue b hh4 hhf hm hhh hl psi1 gatePolynomial (fun i => A i)
      z.1 z.2).2
  refine ⟨A, p₀, p₁, hdegree, ?_, ?_⟩
  · intro z
    rfl
  · intro i u
    have hz := hzero i u
    constructor
    · change (structuredASConstraintValue b hh4 hhf hm hhh hl psi1 gatePolynomial
        (fun j => A j) i (fun q => structuredBinaryBlockNode b hhf (u q))).1 = 0
      exact congrArg Prod.fst hz
    · change (structuredASConstraintValue b hh4 hhf hm hhh hl psi1 gatePolynomial
        (fun j => A j) i (fun q => structuredBinaryBlockNode b hhf (u q))).2 = 0
      exact congrArg Prod.snd hz

end

end
end PCP.BGHSV04
