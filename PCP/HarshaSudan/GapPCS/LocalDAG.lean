import PCP.HarshaSudan.GapPCS.Hardness

/-!
# Compiling a local polynomial DAG to GapPCS

A *local polynomial system* is a finite family of low-degree polynomials (the nodes of a directed
acyclic graph) together with equations of the form `p_target = R(p_{i_1}(y_1), …, p_{i_K}(y_K))`:
at a point `x`, the value of the target node is computed by a bounded algebraic circuit from
boundedly many node values at points `y_k(x)`. One distinguished final node is required to
vanish. This file compiles such a system into the bundled-polynomial GapPCS format of
Appendix B.2 of Harsha–Sudan (the nodes are interpolated into one polynomial in an extra
variable), and proves completeness (`localSystemGapPCS_isYes`) and exact recovery from high
agreement (`localSystem_exact_of_high_agreement`).

A `LocalEquation` carries its RHS polynomial, the identity relating it to the local circuit, and
its degree and circuit-size bounds, so nothing about the compiled instance is assumed.
-/

namespace PCP.HarshaSudan
section

open scoped BigOperators

open PCP.BGHSV05

noncomputable section

/-! ## Local polynomial equations -/

/-- One local equation in a polynomial DAG. -/
structure LocalEquation (F : Type*) [Field F] (M N K : ℕ) where
  /-- Node defined by this equation. -/
  target : Fin N
  /-- Node queried in each RHS slot. -/
  queryNode : Fin K → Fin N
  /-- Ambient point queried in each RHS slot. -/
  queryPoint : (Fin M → F) → Fin K → (Fin M → F)
  /-- Circuit computing the RHS from the queried node values. -/
  rhsCircuit : (Fin M → F) → AlgCircuit F K
  /-- The polynomial represented by the RHS when node polynomials are supplied. -/
  rhsPolynomial : (Fin N → MvPolynomial (Fin M) F) → MvPolynomial (Fin M) F
  /-- Pointwise agreement between the polynomial RHS and its local circuit. -/
  eval_rhs : ∀ p x,
    MvPolynomial.eval x (rhsPolynomial p) =
      (rhsCircuit x).eval
        (fun k => MvPolynomial.eval (queryPoint x k) (p (queryNode k)))
  /-- Degree bound as a function of a common node-degree bound. -/
  degreeBound : ℕ → ℕ
  degree_le : ∀ p D, (∀ i, (p i).totalDegree ≤ D) →
    (rhsPolynomial p).totalDegree ≤ degreeBound D
  /-- Uniform circuit-size bound. -/
  circuitSizeBound : ℕ
  circuit_size_le : ∀ x, (rhsCircuit x).size ≤ circuitSizeBound

/-- A finite local polynomial system: `E` equations on `N` nodes, with one distinguished final
node required to vanish. -/
structure LocalSystem (F : Type*) [Field F] (M N E K : ℕ) where
  equation : Fin E → LocalEquation F M N K
  finalNode : Fin N

namespace LocalSystem

variable {F : Type*} [Field F] {M N E K : ℕ}

/-- Uniform degree threshold for every equation residual and the final node. -/
def degreeThreshold (S : LocalSystem F M N E K) (D : ℕ) : ℕ :=
  max D (Finset.univ.sup fun e => (S.equation e).degreeBound D)

theorem degree_le_threshold (S : LocalSystem F M N E K) (D : ℕ) :
    D ≤ S.degreeThreshold D := le_max_left _ _

theorem equation_degree_le_threshold (S : LocalSystem F M N E K) (D : ℕ) (e : Fin E) :
    (S.equation e).degreeBound D ≤ S.degreeThreshold D := by
  exact le_max_of_le_right
    (Finset.le_sup (f := fun e => (S.equation e).degreeBound D) (Finset.mem_univ e))

/-- Uniform RHS-circuit size. -/
def rhsCircuitSize (S : LocalSystem F M N E K) : ℕ :=
  Finset.univ.sup fun e => (S.equation e).circuitSizeBound

theorem equation_circuitSize_le (S : LocalSystem F M N E K) (e : Fin E) :
    (S.equation e).circuitSizeBound ≤ S.rhsCircuitSize :=
  Finset.le_sup (f := fun e => (S.equation e).circuitSizeBound) (Finset.mem_univ e)

end LocalSystem

/-! ## Query layout and circuit -/

/-- Query slots: one target and `K` RHS inputs for each equation, plus the final node. -/
abbrev LocalQueryIdx (E K : ℕ) : Type := (Fin E × (Unit ⊕ Fin K)) ⊕ Unit

/-- The number `E(K+1)+1` of query slots, the cardinality of `LocalQueryIdx E K`. -/
def localQueryCount (E K : ℕ) : ℕ := E * (K + 1) + 1

theorem card_localQueryIdx (E K : ℕ) : Fintype.card (LocalQueryIdx E K) =
    localQueryCount E K := by
  simp [LocalQueryIdx, localQueryCount, Nat.add_comm]

/-- An enumeration of the query slots by `Fin (localQueryCount E K)`. -/
def localQueryIdxEquiv (E K : ℕ) : LocalQueryIdx E K ≃ Fin (localQueryCount E K) :=
  Fintype.equivFinOfCardEq (card_localQueryIdx E K)

section Circuit

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {M N E K : ℕ}

/-- The point of `F^{M+1}` read by a query slot at the constraint point `x`: node `i` queried at
`y` is read as the bundled polynomial at `(fs i, y)`. Target slots read the target node at `x`,
RHS slots read the slot's node at its query point, and the final slot reads the final node at
`x`. -/
def localQueryPoint (S : LocalSystem F M N E K) (fs : Fin N → F) (x : Fin M → F) :
    LocalQueryIdx E K → (Fin (M + 1) → F)
  | Sum.inl (e, Sum.inl ()) => Fin.cons (fs (S.equation e).target) x
  | Sum.inl (e, Sum.inr k) =>
      Fin.cons (fs ((S.equation e).queryNode k)) ((S.equation e).queryPoint x k)
  | Sum.inr () => Fin.cons (fs S.finalNode) x

/-- The query points of the constraint at `x`, indexed by `Fin (localQueryCount E K)`. -/
def localConstraintQueryPoints (S : LocalSystem F M N E K) (fs : Fin N → F)
    (x : Fin M → F) : Fin (localQueryCount E K) → (Fin (M + 1) → F) :=
  fun i => localQueryPoint S fs x ((localQueryIdxEquiv E K).symm i)

@[simp] theorem localConstraintQueryPoints_apply (S : LocalSystem F M N E K)
    (fs : Fin N → F) (x : Fin M → F) (a : LocalQueryIdx E K) :
    localConstraintQueryPoints S fs x (localQueryIdxEquiv E K a) =
      localQueryPoint S fs x a := by
  simp [localConstraintQueryPoints]

/-- The input variable of the compiled circuit that holds the value queried in slot `a`. -/
def localQueryVar (a : LocalQueryIdx E K) : AlgCircuit F (localQueryCount E K) :=
  .var (localQueryIdxEquiv E K a)

@[simp] theorem eval_localQueryVar (a : LocalQueryIdx E K) (w : LocalQueryIdx E K → F) :
    (localQueryVar a).eval (fun i => w ((localQueryIdxEquiv E K).symm i)) = w a := by
  simp [localQueryVar, AlgCircuit.eval]

@[simp] theorem size_localQueryVar (a : LocalQueryIdx E K) :
    (localQueryVar (F := F) a).size = 1 := rfl

/-- The RHS circuit of equation `e` at `x`, with its inputs renamed to the slots `(e, k)`. -/
def localRhsCircuit (S : LocalSystem F M N E K) (x : Fin M → F) (e : Fin E) :
    AlgCircuit F (localQueryCount E K) :=
  AlgCircuit.mapVar
    (fun k => localQueryIdxEquiv E K (Sum.inl (e, Sum.inr k)))
    ((S.equation e).rhsCircuit x)

theorem eval_localRhsCircuit (S : LocalSystem F M N E K) (x : Fin M → F)
    (e : Fin E) (w : LocalQueryIdx E K → F) :
    (localRhsCircuit S x e).eval (fun i => w ((localQueryIdxEquiv E K).symm i)) =
      ((S.equation e).rhsCircuit x).eval (fun k => w (Sum.inl (e, Sum.inr k))) := by
  rw [localRhsCircuit, AlgCircuit.eval_mapVar]
  congr 1
  funext k
  simp

/-- The residual `target − RHS` of equation `e` at `x`, as a circuit on the queried values. -/
def localResidualCircuit (S : LocalSystem F M N E K) (x : Fin M → F) (e : Fin E) :
    AlgCircuit F (localQueryCount E K) :=
  .add (localQueryVar (Sum.inl (e, Sum.inl ())))
    (.mul (.const (-1)) (localRhsCircuit S x e))

/-- The list of residuals at `x`: the final-node value, followed by the residual of each
equation. -/
def localConstraintResiduals (S : LocalSystem F M N E K) (x : Fin M → F) :
    List (AlgCircuit F (localQueryCount E K)) :=
  localQueryVar (Sum.inr ()) ::
    (List.finRange E).map (localResidualCircuit S x)

/-- The constraint at `x` holds for the queried values `w`: the final node reads `0` and every
equation's target value equals its RHS circuit applied to its queried values. -/
def localConstraintHolds (S : LocalSystem F M N E K) (x : Fin M → F)
    (w : LocalQueryIdx E K → F) : Prop :=
  w (Sum.inr ()) = 0 ∧
    ∀ e : Fin E, w (Sum.inl (e, Sum.inl ())) =
      ((S.equation e).rhsCircuit x).eval (fun k => w (Sum.inl (e, Sum.inr k)))

/-- The constraint circuit at `x`: `1 − ∏ (1 − r^{q−1})` over the residuals `r`, which vanishes
exactly when every residual vanishes (`eval_localConstraintCircuit`). -/
def localConstraintCircuit (S : LocalSystem F M N E K) (x : Fin M → F) :
    AlgCircuit F (localQueryCount E K) :=
  .add (.const 1)
    (.mul (.const (-1))
      (allZeroCircuit (localQueryCount E K) (Fintype.card F)
        (localConstraintResiduals S x)))

theorem eval_localResidualCircuit (S : LocalSystem F M N E K) (x : Fin M → F)
    (e : Fin E) (w : LocalQueryIdx E K → F) :
    (localResidualCircuit S x e).eval
        (fun i => w ((localQueryIdxEquiv E K).symm i)) = 0 ↔
      w (Sum.inl (e, Sum.inl ())) =
        ((S.equation e).rhsCircuit x).eval (fun k => w (Sum.inl (e, Sum.inr k))) := by
  rw [localResidualCircuit, AlgCircuit.eval, AlgCircuit.eval, AlgCircuit.eval,
    eval_localQueryVar, eval_localRhsCircuit]
  simpa only [neg_one_mul, sub_eq_add_neg] using
    (sub_eq_zero :
      w (Sum.inl (e, Sum.inl ())) -
        ((S.equation e).rhsCircuit x).eval (fun k => w (Sum.inl (e, Sum.inr k))) = 0 ↔
      w (Sum.inl (e, Sum.inl ())) =
        ((S.equation e).rhsCircuit x).eval (fun k => w (Sum.inl (e, Sum.inr k))))

theorem eval_localConstraintCircuit (S : LocalSystem F M N E K) (x : Fin M → F)
    (w : LocalQueryIdx E K → F) :
    (localConstraintCircuit S x).eval
        (fun i => w ((localQueryIdxEquiv E K).symm i)) = 0 ↔
      localConstraintHolds S x w := by
  set val : Fin (localQueryCount E K) → F :=
    fun i => w ((localQueryIdxEquiv E K).symm i) with hval
  have hall :
      (∀ c ∈ localConstraintResiduals S x, c.eval val = 0) ↔
        localConstraintHolds S x w := by
    constructor
    · intro hc
      refine ⟨?_, fun e => ?_⟩
      · have hfinal := hc (localQueryVar (Sum.inr ())) (by simp [localConstraintResiduals])
        simpa [hval] using hfinal
      · have hmem : localResidualCircuit S x e ∈ localConstraintResiduals S x := by
          simp [localConstraintResiduals]
        exact (eval_localResidualCircuit S x e w).1 (hc _ hmem)
    · rintro ⟨hfinal, heq⟩ c hc
      simp only [localConstraintResiduals, List.mem_cons, List.mem_map] at hc
      rcases hc with rfl | ⟨e, _he, rfl⟩
      · simpa [hval] using hfinal
      · exact (eval_localResidualCircuit S x e w).2 (heq e)
  rw [localConstraintCircuit, AlgCircuit.eval, AlgCircuit.eval, AlgCircuit.eval,
    AlgCircuit.eval, eval_allZeroCircuit, ← hall]
  by_cases h : ∀ c ∈ localConstraintResiduals S x, c.eval val = 0
  · rw [ite_eq_left h]
    simpa using h
  · rw [ite_eq_right h]
    simpa using h

end Circuit

/-! ## Circuit size -/

section CircuitSize

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {M N E K : ℕ}

/-- An upper bound on the size of every constraint circuit `localConstraintCircuit S x`
(`size_localConstraintCircuit_le`). -/
def localCircuitSizeBound (S : LocalSystem F M N E K) : ℕ :=
  (E + 1) *
      (S.rhsCircuitSize + 5 + 5 * Nat.log 2 (Fintype.card F - 1) + 11) + 5

theorem size_localRhsCircuit_le (S : LocalSystem F M N E K) (x : Fin M → F)
    (e : Fin E) : (localRhsCircuit S x e).size ≤ S.rhsCircuitSize := by
  rw [localRhsCircuit, AlgCircuit.size_mapVar]
  exact (S.equation e).circuit_size_le x |>.trans (S.equation_circuitSize_le e)

theorem size_localResidualCircuit_le (S : LocalSystem F M N E K) (x : Fin M → F)
    (e : Fin E) : (localResidualCircuit S x e).size ≤ S.rhsCircuitSize + 5 := by
  simp only [localResidualCircuit, AlgCircuit.size, size_localQueryVar]
  have h := size_localRhsCircuit_le S x e
  omega

theorem size_localConstraintCircuit_le (S : LocalSystem F M N E K) (x : Fin M → F) :
    (localConstraintCircuit S x).size ≤ localCircuitSizeBound S := by
  have hres : ∀ c ∈ localConstraintResiduals S x,
      c.size ≤ S.rhsCircuitSize + 5 := by
    intro c hc
    simp only [localConstraintResiduals, List.mem_cons, List.mem_map] at hc
    rcases hc with rfl | ⟨e, _he, rfl⟩
    · simp
    · exact size_localResidualCircuit_le S x e
  have hlen : (localConstraintResiduals S x).length = E + 1 := by
    simp [localConstraintResiduals]
  have hall := size_allZeroCircuit_le (F := F) (localQueryCount E K)
    (Fintype.card F) (localConstraintResiduals S x) (S.rhsCircuitSize + 5) hres
  rw [hlen] at hall
  simp only [localConstraintCircuit, AlgCircuit.size, localCircuitSizeBound]
  omega

end CircuitSize

/-! ## The GapPCS instance -/

section Instance

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {M N E K : ℕ}

/-- The GapPCS instance compiled from the local system `S`, with node `i` placed on the slice
`X₀ = fs i`: one constraint `localConstraintCircuit S x` for each point `x ∈ F^M`. -/
def localSystemGapPCS (S : LocalSystem F M N E K) (fs : Fin N → F) :
    GapPCSInstance F (M + 1) (localQueryCount E K) (localCircuitSizeBound S)
      (Fintype.card F ^ M) where
  A j := localConstraintCircuit S ((pointEquiv M F).symm j)
  A_size_le j := size_localConstraintCircuit_le S ((pointEquiv M F).symm j)
  x j := localConstraintQueryPoints S fs ((pointEquiv M F).symm j)

/-- Node slice of a bundled GapPCS polynomial. -/
def localNodeSlice (fs : Fin N → F) (P : MvPolynomial (Fin (M + 1)) F) (i : Fin N) :
    MvPolynomial (Fin M) F :=
  sliceCoord (fs i) P

theorem eval_localNodeSlice (fs : Fin N → F) (P : MvPolynomial (Fin (M + 1)) F)
    (i : Fin N) (x : Fin M → F) :
    MvPolynomial.eval x (localNodeSlice fs P i) = MvPolynomial.eval (Fin.cons (fs i) x) P :=
  eval_sliceCoord _ _ _

theorem totalDegree_localNodeSlice_le (fs : Fin N → F)
    (P : MvPolynomial (Fin (M + 1)) F) (i : Fin N) :
    (localNodeSlice fs P i).totalDegree ≤ P.totalDegree :=
  totalDegree_sliceCoord_le _ _

theorem localSystemGapPCS_satisfiesAt_iff (S : LocalSystem F M N E K)
    (fs : Fin N → F) (P : MvPolynomial (Fin (M + 1)) F) (x : Fin M → F) :
    (localSystemGapPCS S fs).SatisfiesAt P ((pointEquiv M F) x) ↔
      localConstraintHolds S x
        (fun a => MvPolynomial.eval (localQueryPoint S fs x a) P) := by
  rw [GapPCSInstance.SatisfiesAt, localSystemGapPCS]
  simp only [Equiv.symm_apply_apply]
  change (localConstraintCircuit S x).eval
      (fun i => MvPolynomial.eval
        (localConstraintQueryPoints S fs x i) P) = 0 ↔ _
  have hvals :
      (fun i => MvPolynomial.eval (localConstraintQueryPoints S fs x i) P) =
        fun i => (fun a => MvPolynomial.eval (localQueryPoint S fs x a) P)
          ((localQueryIdxEquiv E K).symm i) := by
    funext i
    rfl
  rw [hvals]
  exact eval_localConstraintCircuit S x
    (fun a => MvPolynomial.eval (localQueryPoint S fs x a) P)

theorem localSystemGapPCS_satisfiedFraction_eq (S : LocalSystem F M N E K)
    (fs : Fin N → F) (P : MvPolynomial (Fin (M + 1)) F) :
    (localSystemGapPCS S fs).satisfiedFraction P =
      Probability.eventProb (fun x : Fin M → F =>
        localConstraintHolds S x
          (fun a => MvPolynomial.eval (localQueryPoint S fs x a) P)) := by
  refine (Probability.eventProb_equiv (pointEquiv M F)
    (fun x => localConstraintHolds S x
      (fun a => MvPolynomial.eval (localQueryPoint S fs x a) P))
    ((localSystemGapPCS S fs).SatisfiesAt P) ?_).symm
  intro x
  exact (localSystemGapPCS_satisfiesAt_iff S fs P x).symm

end Instance

/-! ## Arbitrary-node bundling -/

section Bundle

variable {F : Type*} [Field F] [DecidableEq F] {M N : ℕ}

/-- The Lagrange selector in the first variable,
`∏_{j ≠ i} (X₀ − fs j)/(fs i − fs j)`: it is `1` on the slice `X₀ = fs i` and `0` on the other
slices when `fs` is injective. -/
def localSelector (fs : Fin N → F) (i : Fin N) : MvPolynomial (Fin (M + 1)) F :=
  ∏ j ∈ Finset.univ.erase i,
    MvPolynomial.C (fs i - fs j)⁻¹ * (MvPolynomial.X 0 - MvPolynomial.C (fs j))

/-- The bundled polynomial `∑ᵢ selector_i(X₀) · p_i(X₁, …, X_M)`, whose slice at `X₀ = fs i` is
`p_i` (`localNodeSlice_bundleLocalNodes`). -/
def bundleLocalNodes (fs : Fin N → F) (p : Fin N → MvPolynomial (Fin M) F) :
    MvPolynomial (Fin (M + 1)) F :=
  ∑ i, localSelector fs i * MvPolynomial.rename Fin.succ (p i)

theorem sliceCoord_localSelector (fs : Fin N → F) (hfs : Function.Injective fs)
    (i i' : Fin N) :
    sliceCoord (fs i) (localSelector (M := M) fs i') = if i' = i then 1 else 0 := by
  classical
  have hprod : sliceCoord (fs i) (localSelector (M := M) fs i') =
      ∏ j ∈ Finset.univ.erase i',
        MvPolynomial.C ((fs i' - fs j)⁻¹ * (fs i - fs j)) := by
    rw [localSelector, sliceCoord, map_prod]
    refine Finset.prod_congr rfl fun j _ => ?_
    simp [sliceCoord, map_mul, map_sub, mul_comm, MvPolynomial.bind₁_X_right]
  rw [hprod]
  by_cases hii : i' = i
  · subst hii
    rw [ite_eq_left rfl]
    refine Finset.prod_eq_one fun j hj => ?_
    have hne : fs i' - fs j ≠ 0 := by
      intro h
      exact (Finset.ne_of_mem_erase hj) (hfs (sub_eq_zero.mp h)).symm
    rw [inv_mul_cancel₀ hne, map_one]
  · rw [ite_eq_right hii]
    refine Finset.prod_eq_zero (i := i)
      (Finset.mem_erase.mpr ⟨fun h => hii h.symm, by simp⟩) ?_
    simp

theorem localNodeSlice_bundleLocalNodes (fs : Fin N → F) (hfs : Function.Injective fs)
    (p : Fin N → MvPolynomial (Fin M) F) (i : Fin N) :
    localNodeSlice fs (bundleLocalNodes fs p) i = p i := by
  classical
  rw [localNodeSlice, bundleLocalNodes, sliceCoord, map_sum]
  have hterm : ∀ i' : Fin N,
      MvPolynomial.bind₁ (Fin.cases (MvPolynomial.C (fs i)) MvPolynomial.X)
          (localSelector (M := M) fs i' * MvPolynomial.rename Fin.succ (p i')) =
        (if i' = i then 1 else 0) * p i' := by
    intro i'
    rw [map_mul]
    congr 1
    · exact sliceCoord_localSelector fs hfs i i'
    · rw [MvPolynomial.bind₁_rename]
      have hX :
          (fun k : Fin M =>
            (Fin.cases (MvPolynomial.C (fs i)) MvPolynomial.X :
              Fin (M + 1) → MvPolynomial (Fin M) F) (Fin.succ k)) = MvPolynomial.X := by
        funext k
        simp
      rw [show ((Fin.cases (MvPolynomial.C (fs i)) MvPolynomial.X :
        Fin (M + 1) → MvPolynomial (Fin M) F) ∘ Fin.succ) = MvPolynomial.X from hX]
      simp [MvPolynomial.bind₁_X_left]
  rw [Finset.sum_congr rfl fun i' _ => hterm i']
  simp

theorem totalDegree_localSelector_le (fs : Fin N → F) (i : Fin N) :
    (localSelector (M := M) fs i).totalDegree ≤ N - 1 := by
  classical
  refine (MvPolynomial.totalDegree_finsetProd _ _).trans ?_
  have hfac : ∀ j ∈ Finset.univ.erase i,
      (MvPolynomial.C (fs i - fs j)⁻¹ *
        (MvPolynomial.X 0 - MvPolynomial.C (fs j)) :
          MvPolynomial (Fin (M + 1)) F).totalDegree ≤ 1 := by
    intro j _hj
    refine (MvPolynomial.totalDegree_mul _ _).trans ?_
    have hsub : (MvPolynomial.X 0 - MvPolynomial.C (fs j) :
        MvPolynomial (Fin (M + 1)) F).totalDegree ≤ 1 := by
      refine (MvPolynomial.totalDegree_sub _ _).trans ?_
      simp
    simpa using hsub
  calc
    ∑ j ∈ Finset.univ.erase i,
        (MvPolynomial.C (fs i - fs j)⁻¹ *
          (MvPolynomial.X 0 - MvPolynomial.C (fs j)) :
            MvPolynomial (Fin (M + 1)) F).totalDegree
      ≤ ∑ _j ∈ Finset.univ.erase i, 1 := Finset.sum_le_sum fun j hj => hfac j hj
    _ = N - 1 := by simp

theorem totalDegree_bundleLocalNodes_le (fs : Fin N → F)
    (p : Fin N → MvPolynomial (Fin M) F) (D : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ D) :
    (bundleLocalNodes fs p).totalDegree ≤ (N - 1) + D := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro i _hi
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hsel := totalDegree_localSelector_le (M := M) fs i
  have hrename := MvPolynomial.totalDegree_rename_le Fin.succ (p i)
  have hrenameD := hrename.trans (hp i)
  omega

end Bundle

/-! ## Exact recovery from high constraint agreement -/

section Soundness

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {M N E K : ℕ}

/-- Soundness: if a polynomial `P` of degree at most `D` satisfies more than a
`degreeThreshold D / |F|` fraction of the constraints of `localSystemGapPCS S fs`, then its node
slices satisfy the system exactly: the final slice is `0` and every equation holds as a polynomial
identity. -/
theorem localSystem_exact_of_high_agreement (S : LocalSystem F M N E K)
    (fs : Fin N → F) (P : MvPolynomial (Fin (M + 1)) F) (D : ℕ)
    (hP : P.totalDegree ≤ D)
    (hsat : (((S.degreeThreshold D : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
      (localSystemGapPCS S fs).satisfiedFraction P) :
    localNodeSlice fs P S.finalNode = 0 ∧
      ∀ e : Fin E,
        localNodeSlice fs P (S.equation e).target =
          (S.equation e).rhsPolynomial (localNodeSlice fs P) := by
  rw [localSystemGapPCS_satisfiedFraction_eq] at hsat
  have hnodes : ∀ i, (localNodeSlice fs P i).totalDegree ≤ D := by
    intro i
    exact (totalDegree_localNodeSlice_le fs P i).trans hP
  have hfinalProb : (((S.degreeThreshold D : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
      Probability.eventProb (fun x : Fin M → F =>
        MvPolynomial.eval x (localNodeSlice fs P S.finalNode) = 0) := by
    refine lt_of_lt_of_le hsat (Probability.eventProb_mono ?_)
    intro x hx
    simpa [localQueryPoint, eval_localNodeSlice] using hx.1
  have heqProb : ∀ e : Fin E,
      (((S.degreeThreshold D : ℕ) : ℝ) / (Fintype.card F : ℝ)) <
        Probability.eventProb (fun x : Fin M → F =>
          MvPolynomial.eval x (localNodeSlice fs P (S.equation e).target) =
            MvPolynomial.eval x
              ((S.equation e).rhsPolynomial (localNodeSlice fs P))) := by
    intro e
    refine lt_of_lt_of_le hsat (Probability.eventProb_mono ?_)
    intro x hx
    have he := hx.2 e
    simpa [localQueryPoint, eval_localNodeSlice, (S.equation e).eval_rhs] using he
  constructor
  · refine eq_zero_of_totalDegree_le_of_eventProb_lt _ ?_ hfinalProb
    exact (hnodes S.finalNode).trans (S.degree_le_threshold D)
  · intro e
    refine eq_of_totalDegree_sub_le_of_eventProb_lt _ _ ?_ (heqProb e)
    refine (MvPolynomial.totalDegree_sub _ _).trans (max_le ?_ ?_)
    · exact (hnodes (S.equation e).target).trans (S.degree_le_threshold D)
    · exact ((S.equation e).degree_le (localNodeSlice fs P) D hnodes).trans
        (S.equation_degree_le_threshold D e)

end Soundness

/-! ## Completeness from an exact node family -/

section Completeness

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {M N E K : ℕ}

/-- Completeness: a family of node polynomials of degree at most `D` that satisfies the system
exactly bundles into a polynomial of degree at most `(N − 1) + D` satisfying every constraint, so
the instance is a yes-instance at any degree `d ≥ (N − 1) + D`. -/
theorem localSystemGapPCS_isYes (S : LocalSystem F M N E K) (fs : Fin N → F)
    (hfs : Function.Injective fs) (p : Fin N → MvPolynomial (Fin M) F) (D d : ℕ)
    (hp : ∀ i, (p i).totalDegree ≤ D)
    (hd : (N - 1) + D ≤ d)
    (hfinal : p S.finalNode = 0)
    (heq : ∀ e : Fin E, p (S.equation e).target =
      (S.equation e).rhsPolynomial p) :
    (localSystemGapPCS S fs).IsYes d := by
  let P := bundleLocalNodes fs p
  refine ⟨P, (totalDegree_bundleLocalNodes_le fs p D hp).trans hd, ?_⟩
  intro idx
  let x := (pointEquiv M F).symm idx
  rw [show idx = (pointEquiv M F) x by simp [x],
    localSystemGapPCS_satisfiesAt_iff]
  constructor
  · change MvPolynomial.eval (Fin.cons (fs S.finalNode) x) P = 0
    rw [← eval_localNodeSlice, localNodeSlice_bundleLocalNodes fs hfs p, hfinal]
    simp
  · intro e
    change MvPolynomial.eval (Fin.cons (fs (S.equation e).target) x) P = _
    rw [← eval_localNodeSlice, localNodeSlice_bundleLocalNodes fs hfs p, heq e,
      (S.equation e).eval_rhs]
    congr 1
    funext k
    rw [show (fun a => MvPolynomial.eval (localQueryPoint S fs x a) P)
        (Sum.inl (e, Sum.inr k)) =
          MvPolynomial.eval
            (Fin.cons (fs ((S.equation e).queryNode k))
              ((S.equation e).queryPoint x k)) P by rfl]
    rw [← eval_localNodeSlice, localNodeSlice_bundleLocalNodes fs hfs p]

end Completeness

end

end
end PCP.HarshaSudan
