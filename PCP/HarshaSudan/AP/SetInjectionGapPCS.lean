import PCP.MRAlmostLinear.PowerSubstitution
import PCP.HarshaSudan.AP.SetInjectionReindex
import PCP.HarshaSudan.GapPCS.LocalDAG
import PCP.HarshaSudan.AP.Hardness

/-!
# The set-injection APPrime-to-GapPCS reduction

This is the replacement for the field-tower step in Harsha--Sudan Lemma 4.  The routing field
`H` is injected only as a finite set into the independently chosen constraint field `F`.
Assignment accesses are evaluated through binary unfold--reindex--fold equations, so the degree
growth is additive in `|H|`; no interpolation of a source-field multiplication map is composed
with the assignment polynomial.
-/

namespace PCP.HarshaSudan

open scoped BigOperators

open PCP.BGHSV05

open SetInjectionReindex

noncomputable section

/-! ## Rebuilding the concrete color predicate over the constraint field -/

section ReencodeColors

variable {P : DeBruijnColorProblem} {H F : Type*}
  [Field H] [Fintype H] [Field F] [Fintype F] [DecidableEq F]

/-- Rebuild the four concrete color predicates after a finite-set injection.  This construction
does not transport any source-field polynomial coefficients. -/
def reencodeColorArithmetization (j : H ↪ F) (CA : ColorArithmetization P H) :
    ColorArithmetization P F where
  emb₁ := fun c => j (CA.emb₁ c)
  emb₂ := fun c => j (CA.emb₂ c)
  emb₁_injective := j.injective.comp CA.emb₁_injective
  emb₂_injective := j.injective.comp CA.emb₂_injective
  deg := Fintype.card P.C₁ + 3 * Fintype.card P.C₂ + 1
  φ₁ := colorConstraintPoly P (fun c => j (CA.emb₁ c)) (fun c => j (CA.emb₂ c))
  φ₂ := MvPolynomial.X 0 - MvPolynomial.X 1
  φ₁_deg := (totalDegree_colorConstraintPoly_le P _ _).trans (by omega)
  φ₂_deg := by
    refine (MvPolynomial.totalDegree_sub _ _).trans ?_
    simp [MvPolynomial.totalDegree_X]
  φ₃_deg := (totalDegree_membershipPoly_le _ _).trans (by omega)
  φ₄_deg := (totalDegree_membershipPoly_le _ _).trans (by omega)
  φ₁_spec := fun t a b c =>
    eval_colorConstraintPoly P
      (j.injective.comp CA.emb₁_injective) (j.injective.comp CA.emb₂_injective) t a b c
  φ₂_spec := by
    intro a b
    simp [sub_eq_zero]

theorem reencodeColorArithmetization_degree_le (j : H ↪ F)
    (CA : ColorArithmetization P H) :
    (reencodeColorArithmetization j CA).deg ≤
      4 * (Fintype.card P.C₁ + Fintype.card P.C₂) + 1 := by
  dsimp [reencodeColorArithmetization]
  omega

/-- The rebuilt predicate preserves every genuine color branch under a bare set injection.  This
is the completeness substitute for mapping polynomial coefficients along a ring embedding. -/
theorem reencode_apPrimeBranch_zero (j : H ↪ F) (CA : ColorArithmetization P H)
    (v : Fin 7 → H) (ht : v 0 ∈ Set.range CA.emb₁)
    (ha : ∀ i : Fin 5, v i.castSucc.succ ∈ Set.range CA.emb₂)
    (hbranch : ∀ q : Fin 4, apPrimeBranch CA v q = 0) :
    ∀ q : Fin 4,
      apPrimeBranch (reencodeColorArithmetization j CA) (fun i => j (v i)) q = 0 := by
  intro q
  let CAF := reencodeColorArithmetization j CA
  fin_cases q
  · obtain ⟨t, ht⟩ := ht
    obtain ⟨a, hA0⟩ := ha 0
    obtain ⟨b, hA1⟩ := ha 1
    obtain ⟨c, hA2⟩ := ha 2
    have hA0' : CA.emb₂ a = v 1 := by simpa using hA0
    have hA1' : CA.emb₂ b = v 2 := by simpa using hA1
    have hA2' : CA.emb₂ c = v 3 := by simpa using hA2
    have hsource := hbranch 0
    change MvPolynomial.eval ![v 0, v 1, v 2, v 3] CA.φ₁ = 0 at hsource
    rw [← ht, ← hA0', ← hA1', ← hA2', CA.φ₁_spec] at hsource
    have hlocal : P.varphi t a b c = 0 := by
      by_contra hne
      rw [ite_eq_right hne] at hsource
      exact one_ne_zero hsource
    change MvPolynomial.eval ![j (v 0), j (v 1), j (v 2), j (v 3)] CAF.φ₁ = 0
    rw [← ht, ← hA0', ← hA1', ← hA2']
    change MvPolynomial.eval ![CAF.emb₁ t, CAF.emb₂ a, CAF.emb₂ b, CAF.emb₂ c]
      CAF.φ₁ = 0
    rw [CAF.φ₁_spec, ite_eq_left hlocal]
  · have hsource := hbranch 1
    change MvPolynomial.eval ![v 4, v 5] CA.φ₂ = 0 at hsource
    have heq : v 4 = v 5 := (CA.φ₂_spec _ _).1 hsource
    change MvPolynomial.eval ![j (v 4), j (v 5)] CAF.φ₂ = 0
    exact (CAF.φ₂_spec _ _).2 (congrArg j heq)
  · change MvPolynomial.eval ![j (v 1)] CAF.φ₃ = 0
    exact (CAF.φ₃_spec _).2 (by
      obtain ⟨a, ha⟩ := ha 0
      exact ⟨a, by simpa [CAF, reencodeColorArithmetization] using congrArg j ha⟩)
  · change MvPolynomial.eval ![j (v 0)] CAF.φ₄ = 0
    exact (CAF.φ₄_spec _).2 (by
      obtain ⟨t, ht⟩ := ht
      exact ⟨t, by simpa [CAF, reencodeColorArithmetization] using congrArg j ht⟩)

end ReencodeColors

/-! ## Transport between the sum-shaped workspace and `Fin` coordinates -/

section Pack

variable {F : Type*} [CommSemiring F] {n e : ℕ}

def packPolynomial (p : MvPolynomial (Fin n ⊕ Fin e) F) :
    MvPolynomial (Fin (n + e)) F :=
  MvPolynomial.rename finSumFinEquiv p

def unpackPolynomial (p : MvPolynomial (Fin (n + e)) F) :
    MvPolynomial (Fin n ⊕ Fin e) F :=
  MvPolynomial.rename finSumFinEquiv.symm p

def unpackPoint (x : Fin (n + e) → F) : Fin n ⊕ Fin e → F :=
  x ∘ finSumFinEquiv

def packPoint (x : Fin n ⊕ Fin e → F) : Fin (n + e) → F :=
  x ∘ finSumFinEquiv.symm

@[simp] theorem unpackPoint_packPoint (x : Fin n ⊕ Fin e → F) :
    unpackPoint (packPoint x) = x := by
  funext i
  simp [unpackPoint, packPoint]

@[simp] theorem packPoint_unpackPoint (x : Fin (n + e) → F) :
    packPoint (unpackPoint x) = x := by
  funext i
  simp [unpackPoint, packPoint]

theorem eval_packPolynomial (p : MvPolynomial (Fin n ⊕ Fin e) F)
    (x : Fin (n + e) → F) :
    MvPolynomial.eval x (packPolynomial p) = MvPolynomial.eval (unpackPoint x) p := by
  rw [packPolynomial, MvPolynomial.eval_rename]
  rfl

theorem eval_unpackPolynomial (p : MvPolynomial (Fin (n + e)) F)
    (x : Fin n ⊕ Fin e → F) :
    MvPolynomial.eval x (unpackPolynomial p) = MvPolynomial.eval (packPoint x) p := by
  rw [unpackPolynomial, MvPolynomial.eval_rename]
  rfl

@[simp] theorem packPolynomial_unpackPolynomial (p : MvPolynomial (Fin (n + e)) F) :
    packPolynomial (unpackPolynomial p) = p := by
  rw [packPolynomial, unpackPolynomial, MvPolynomial.rename_rename]
  have hfun : (finSumFinEquiv ∘ finSumFinEquiv.symm : Fin (n + e) → Fin (n + e)) = id := by
    funext i
    simp
  rw [hfun]
  simpa using congrArg (fun f : MvPolynomial (Fin (n + e)) F →ₐ[F]
    MvPolynomial (Fin (n + e)) F => f p) MvPolynomial.rename_id

@[simp] theorem unpackPolynomial_packPolynomial (p : MvPolynomial (Fin n ⊕ Fin e) F) :
    unpackPolynomial (packPolynomial p) = p := by
  rw [packPolynomial, unpackPolynomial, MvPolynomial.rename_rename]
  have hfun : (finSumFinEquiv.symm ∘ finSumFinEquiv : Fin n ⊕ Fin e → Fin n ⊕ Fin e) = id := by
    funext i
    simp
  rw [hfun]
  simpa using congrArg (fun f : MvPolynomial (Fin n ⊕ Fin e) F →ₐ[F]
    MvPolynomial (Fin n ⊕ Fin e) F => f p) MvPolynomial.rename_id

theorem totalDegree_packPolynomial_le (p : MvPolynomial (Fin n ⊕ Fin e) F) :
    (packPolynomial p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ _

theorem totalDegree_unpackPolynomial_le (p : MvPolynomial (Fin (n + e)) F) :
    (unpackPolynomial p).totalDegree ≤ p.totalDegree :=
  MvPolynomial.totalDegree_rename_le _ _

end Pack

/-! ## Bounded linear-combination circuits -/

section WeightedCircuit

variable {F : Type*} [CommRing F] {K : ℕ}

def weightedSumCircuit (coeff : Fin K → F) : List (Fin K) → AlgCircuit F K
  | [] => .const 0
  | i :: l => .add (.mul (.const (coeff i)) (.var i)) (weightedSumCircuit coeff l)

theorem eval_weightedSumCircuit (coeff : Fin K → F) (l : List (Fin K)) (w : Fin K → F) :
    (weightedSumCircuit coeff l).eval w = (l.map fun i => coeff i * w i).sum := by
  induction l with
  | nil => simp [weightedSumCircuit, AlgCircuit.eval]
  | cons i l ih => simp [weightedSumCircuit, AlgCircuit.eval, ih]

theorem size_weightedSumCircuit (coeff : Fin K → F) (l : List (Fin K)) :
    (weightedSumCircuit coeff l).size = 4 * l.length + 1 := by
  induction l with
  | nil => simp [weightedSumCircuit, AlgCircuit.size]
  | cons i l ih => simp [weightedSumCircuit, AlgCircuit.size, ih]; omega

end WeightedCircuit

/-! ## Local equations for unfold--reindex--fold -/

section LocalEquations

variable {H F : Type*} [Field H] [Fintype H] [Field F] [Fintype F] [DecidableEq F]
  {n e N : ℕ}

def sourceEnum (H : Type*) [Fintype H] : Fin (Fintype.card H) ≃ H :=
  (Fintype.equivFinOfCardEq rfl).symm

def sourceSlot (i : Fin (Fintype.card H)) : Fin (Fintype.card H + 5) :=
  Fin.castAdd 5 i

def sourceAtSlot (k : Fin (Fintype.card H + 5)) : H :=
  if hk : (k : ℕ) < Fintype.card H then sourceEnum H ⟨k, hk⟩ else 0

@[simp] theorem sourceAtSlot_sourceSlot (i : Fin (Fintype.card H)) :
    sourceAtSlot (sourceSlot (H := H) i) = sourceEnum H i := by
  simp [sourceAtSlot, sourceSlot]

def sourceSlotList (H : Type*) [Fintype H] : List (Fin (Fintype.card H + 5)) :=
  (List.finRange (Fintype.card H)).map sourceSlot

@[simp] theorem length_sourceSlotList (H : Type*) [Fintype H] :
    (sourceSlotList H).length = Fintype.card H := by
  simp [sourceSlotList]

variable (j : H ↪ F) (κ : ZMod 2 →+* F) (bits : H ≃ (Fin e → ZMod 2))

/-- One unfolding node, with exactly one query for each element of the routing field. -/
def unfoldLocalEquation (targetNode parentNode : Fin N) (targetCoord : Fin n) :
    LocalEquation F (n + e) N (Fintype.card H + 5) where
  target := targetNode
  queryNode := fun _ => parentNode
  queryPoint := fun x k =>
    let xu := unpackPoint x
    packPoint (Sum.elim
      (Function.update (fun i => xu (Sum.inl i)) targetCoord (j (sourceAtSlot k)))
      (0 : Fin e → F))
  rhsCircuit := fun x =>
    weightedSumCircuit
      (fun k => MvPolynomial.eval (unpackPoint x)
        (bitIndicator (σ := Fin n) κ bits (sourceAtSlot k)))
      (sourceSlotList H)
  rhsPolynomial := fun p =>
    packPolynomial
      (unfoldCoord (j := j) (κ := κ) bits targetCoord (unpackPolynomial (p parentNode)))
  eval_rhs := by
    intro p x
    rw [eval_packPolynomial]
    simp only [unfoldCoord, map_sum, map_mul, eval_weightedSumCircuit, sourceSlotList,
      List.map_map]
    rw [← Fin.sum_univ_def]
    symm
    refine Fintype.sum_equiv (sourceEnum H) _ _ (fun a => ?_)
    simp only [Function.comp_apply, sourceAtSlot_sourceSlot]
    rw [eval_substVar, eval_substRight, eval_unpackPolynomial]
    have hpoint :
        Sum.elim
            (fun i => Function.update (unpackPoint x) (Sum.inl targetCoord)
              (j (sourceEnum H a)) (Sum.inl i)) (0 : Fin e → F) =
          Sum.elim
            (Function.update (fun i => unpackPoint x (Sum.inl i)) targetCoord
              (j (sourceEnum H a))) (0 : Fin e → F) := by
      funext z
      cases z with
      | inl i => simp [Function.update]
      | inr k => rfl
    rw [hpoint]
  degreeBound := fun D => e + D
  degree_le := by
    intro p D hp
    refine (totalDegree_packPolynomial_le _).trans ?_
    refine (totalDegree_unfoldCoord_le j κ bits targetCoord _).trans ?_
    exact Nat.add_le_add_left
      ((totalDegree_unpackPolynomial_le _).trans (hp parentNode)) _
  circuitSizeBound := 4 * Fintype.card H + 1
  circuit_size_le := by
    intro x
    rw [size_weightedSumCircuit, length_sourceSlotList]

/-- One folding node, again with one query for each routing-field element. -/
def foldLocalEquation (targetNode parentNode : Fin N) (targetCoord : Fin n) :
    LocalEquation F (n + e) N (Fintype.card H + 5) where
  target := targetNode
  queryNode := fun _ => parentNode
  queryPoint := fun x k =>
    let xu := unpackPoint x
    packPoint (Sum.elim (fun i => xu (Sum.inl i))
      (fun r => κ (bits (sourceAtSlot k) r)))
  rhsCircuit := fun x =>
    weightedSumCircuit
      (fun k => MvPolynomial.eval (unpackPoint x)
        (sourceIndicator (e := e) j targetCoord (sourceAtSlot k)))
      (sourceSlotList H)
  rhsPolynomial := fun p =>
    packPolynomial
      (foldCoord (j := j) (κ := κ) bits targetCoord (unpackPolynomial (p parentNode)))
  eval_rhs := by
    intro p x
    rw [eval_packPolynomial]
    simp only [foldCoord, map_sum, map_mul, eval_weightedSumCircuit, sourceSlotList,
      List.map_map]
    rw [← Fin.sum_univ_def]
    symm
    refine Fintype.sum_equiv (sourceEnum H) _ _ (fun a => ?_)
    simp only [Function.comp_apply, sourceAtSlot_sourceSlot]
    rw [eval_substRight, eval_unpackPolynomial]
  degreeBound := fun D => (Fintype.card H - 1) + D
  degree_le := by
    intro p D hp
    refine (totalDegree_packPolynomial_le _).trans ?_
    refine (totalDegree_foldCoord_le j κ bits targetCoord _).trans ?_
    exact Nat.add_le_add_left
      ((totalDegree_unpackPolynomial_le _).trans (hp parentNode)) _
  circuitSizeBound := 4 * Fintype.card H + 1
  circuit_size_le := by
    intro x
    rw [size_weightedSumCircuit, length_sourceSlotList]

def firstSourceSlot : Fin (Fintype.card H + 5) :=
  sourceSlot ⟨0, Fintype.card_pos⟩

/-- A genuine binary-linear workspace change is a one-query local equation. -/
def linearWorkspaceLocalEquation (targetNode parentNode : Fin N)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) :
    LocalEquation F (n + e) N (Fintype.card H + 5) where
  target := targetNode
  queryNode := fun _ => parentNode
  queryPoint := fun x _ =>
    let xu := unpackPoint x
    packPoint (Sum.elim (fun i => xu (Sum.inl i))
      (fun i => ∑ k : Fin e, κ (A i k) * xu (Sum.inr k)))
  rhsCircuit := fun _ => .var firstSourceSlot
  rhsPolynomial := fun p =>
    packPolynomial (linearWorkspaceReindex κ A (unpackPolynomial (p parentNode)))
  eval_rhs := by
    intro p x
    rw [eval_packPolynomial, eval_linearWorkspaceReindex, eval_unpackPolynomial]
    rfl
  degreeBound := id
  degree_le := by
    intro p D hp
    exact (totalDegree_packPolynomial_le _).trans
      ((totalDegree_linearWorkspaceReindex_le κ A _).trans
        ((totalDegree_unpackPolynomial_le _).trans (hp parentNode)))
  circuitSizeBound := 1
  circuit_size_le := by
    intro x
    rfl

/-- A source-controlled affine binary workspace change. -/
def controlledWorkspaceLocalEquation (targetNode parentNode : Fin N) (control : Fin n)
    (A : Matrix (Fin e) (Fin e) (ZMod 2)) (offset : H → Fin e → ZMod 2) :
    LocalEquation F (n + e) N (Fintype.card H + 5) where
  target := targetNode
  queryNode := fun _ => parentNode
  queryPoint := fun x k =>
    let xu := unpackPoint x
    packPoint (Sum.elim (fun i => xu (Sum.inl i))
      (fun i => κ (offset (sourceAtSlot k) i) +
        ∑ r : Fin e, κ (A i r) * xu (Sum.inr r)))
  rhsCircuit := fun x =>
    weightedSumCircuit
      (fun k => MvPolynomial.eval (unpackPoint x)
        (sourceIndicator (e := e) j control (sourceAtSlot k)))
      (sourceSlotList H)
  rhsPolynomial := fun p =>
    packPolynomial
      (controlledWorkspaceReindex j κ control A offset (unpackPolynomial (p parentNode)))
  eval_rhs := by
    intro p x
    rw [eval_packPolynomial]
    simp only [controlledWorkspaceReindex, map_sum, map_mul, eval_weightedSumCircuit,
      sourceSlotList, List.map_map]
    rw [← Fin.sum_univ_def]
    symm
    refine Fintype.sum_equiv (sourceEnum H) _ _ (fun a => ?_)
    simp only [Function.comp_apply, sourceAtSlot_sourceSlot]
    rw [eval_affineWorkspaceReindex, eval_unpackPolynomial]
  degreeBound := fun D => (Fintype.card H - 1) + D
  degree_le := by
    intro p D hp
    refine (totalDegree_packPolynomial_le _).trans ?_
    refine (totalDegree_controlledWorkspaceReindex_le j κ control A offset _).trans ?_
    exact Nat.add_le_add_left
      ((totalDegree_unpackPolynomial_le _).trans (hp parentNode)) _
  circuitSizeBound := 4 * Fintype.card H + 1
  circuit_size_le := by
    intro x
    rw [size_weightedSumCircuit, length_sourceSlotList]

/-- A variable renaming (not assumed injective) is a one-query local equation. -/
def renameLocalEquation (targetNode parentNode : Fin N)
    (g : (Fin n ⊕ Fin e) → (Fin n ⊕ Fin e)) :
    LocalEquation F (n + e) N (Fintype.card H + 5) where
  target := targetNode
  queryNode := fun _ => parentNode
  queryPoint := fun x _ => packPoint (unpackPoint x ∘ g)
  rhsCircuit := fun _ => .var firstSourceSlot
  rhsPolynomial := fun p =>
    packPolynomial (MvPolynomial.rename g (unpackPolynomial (p parentNode)))
  eval_rhs := by
    intro p x
    rw [eval_packPolynomial, MvPolynomial.eval_rename, eval_unpackPolynomial]
    rfl
  degreeBound := id
  degree_le := by
    intro p D hp
    exact (totalDegree_packPolynomial_le _).trans
      ((MvPolynomial.totalDegree_rename_le g _).trans
        ((totalDegree_unpackPolynomial_le _).trans (hp parentNode)))
  circuitSizeBound := 1
  circuit_size_le := by
    intro x
    rfl

def sourceZeroAmplifyRule (coord : Fin n) (p : MvPolynomial (Fin n ⊕ Fin e) F) :
    MvPolynomial (Fin n ⊕ Fin e) F :=
  ∑ a : Fin (Fintype.card H),
    substVar (Sum.inl coord) (j (sourceEnum H a)) p *
      MvPolynomial.X (Sum.inl coord) ^ ((a : ℕ) + 1)

theorem eval_sourceZeroAmplifyRule (coord : Fin n) (p : MvPolynomial (Fin n ⊕ Fin e) F)
    (x : Fin n ⊕ Fin e → F) :
    MvPolynomial.eval x (sourceZeroAmplifyRule (H := H) j coord p) =
      ∑ a : Fin (Fintype.card H),
        MvPolynomial.eval (Function.update x (Sum.inl coord) (j (sourceEnum H a))) p *
          x (Sum.inl coord) ^ ((a : ℕ) + 1) := by
  classical
  simp [sourceZeroAmplifyRule, eval_substVar]

theorem totalDegree_sourceZeroAmplifyRule_le (coord : Fin n)
    (p : MvPolynomial (Fin n ⊕ Fin e) F) :
    (sourceZeroAmplifyRule (H := H) j coord p).totalDegree ≤
      p.totalDegree + Fintype.card H := by
  classical
  refine (MvPolynomial.totalDegree_finsetSum _ _).trans (Finset.sup_le ?_)
  intro a _ha
  refine (MvPolynomial.totalDegree_mul _ _).trans ?_
  have hsubst := totalDegree_substVar_le (Sum.inl coord) (j (sourceEnum H a)) p
  have hpow : (MvPolynomial.X (Sum.inl coord) ^ ((a : ℕ) + 1) :
      MvPolynomial (Fin n ⊕ Fin e) F).totalDegree ≤ (a : ℕ) + 1 := by
    refine (MvPolynomial.totalDegree_pow _ _).trans ?_
    simp
  omega

/-- The exact one-coordinate zero-set amplification equivalence from Harsha--Sudan Lemma 26.
The coordinate being amplified changes from the injected source grid `j(H)` to all of `F`; every
other coordinate, including the reusable binary workspace, keeps its current grid. -/
theorem sourceZeroAmplifyRule_vanishesOn_iff
    (coord : Fin n) (hHF : Fintype.card H < Fintype.card F)
    (G : (Fin n ⊕ Fin e) → Finset F) (hGi : G (Sum.inl coord) = imageGrid j)
    (p : MvPolynomial (Fin n ⊕ Fin e) F) :
    (∀ x ∈ Fintype.piFinset
          (Function.update G (Sum.inl coord) Finset.univ),
        MvPolynomial.eval x (sourceZeroAmplifyRule (H := H) j coord p) = 0) ↔
      ∀ x ∈ Fintype.piFinset G, MvPolynomial.eval x p = 0 := by
  classical
  constructor
  · intro hq y hy
    have hyi : y (Sum.inl coord) ∈ imageGrid j := by
      rw [← hGi]
      exact Fintype.mem_piFinset.mp hy (Sum.inl coord)
    obtain ⟨a, ha⟩ := (imageGridEquiv j).surjective ⟨y (Sum.inl coord), hyi⟩
    have ha' : j a = y (Sum.inl coord) := by
      exact congrArg Subtype.val ha
    have key : ∀ r : F,
        ∑ k : Fin (Fintype.card H),
          MvPolynomial.eval
              (Function.update y (Sum.inl coord) (j (sourceEnum H k))) p *
            r ^ ((k : ℕ) + 1) = 0 := by
      intro r
      have hmem : Function.update y (Sum.inl coord) r ∈
          Fintype.piFinset
            (Function.update G (Sum.inl coord) Finset.univ) := by
        rw [Fintype.mem_piFinset]
        intro i
        by_cases hi : i = Sum.inl coord
        · subst i
          simp
        · simpa [Function.update_of_ne hi] using
            Fintype.mem_piFinset.mp hy i
      have hz := hq _ hmem
      rw [eval_sourceZeroAmplifyRule] at hz
      simpa [Function.update_idem] using hz
    let k : Fin (Fintype.card H) := (sourceEnum H).symm a
    have hcoef := eq_zero_of_forall_sum_pow_eq_zero (F := F) hHF _ key k
    have hsource : j (sourceEnum H k) = y (Sum.inl coord) := by
      simp [k, ha']
    rw [hsource] at hcoef
    simpa using hcoef
  · intro hp x hx
    rw [eval_sourceZeroAmplifyRule]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hmem : Function.update x (Sum.inl coord) (j (sourceEnum H k)) ∈
        Fintype.piFinset G := by
      rw [Fintype.mem_piFinset]
      intro i
      by_cases hi : i = Sum.inl coord
      · subst i
        simp [hGi, mem_imageGrid]
      · have hxi := Fintype.mem_piFinset.mp hx i
        simpa [Function.update_of_ne hi] using hxi
    rw [hp _ hmem, zero_mul]

/-- One of the paper's zero-set amplification equations, applied only to an original source
coordinate; the reusable binary workspace remains live. -/
def zeroAmplifyLocalEquation (targetNode parentNode : Fin N) (coord : Fin n) :
    LocalEquation F (n + e) N (Fintype.card H + 5) where
  target := targetNode
  queryNode := fun _ => parentNode
  queryPoint := fun x k =>
    let xu := unpackPoint x
    packPoint (Function.update xu (Sum.inl coord) (j (sourceAtSlot k)))
  rhsCircuit := fun x =>
    weightedSumCircuit
      (fun k => (unpackPoint x (Sum.inl coord)) ^ ((k : ℕ) + 1))
      (sourceSlotList H)
  rhsPolynomial := fun p =>
    packPolynomial
      (sourceZeroAmplifyRule (H := H) j coord (unpackPolynomial (p parentNode)))
  eval_rhs := by
    intro p x
    rw [eval_packPolynomial, eval_sourceZeroAmplifyRule, eval_weightedSumCircuit]
    simp only [sourceSlotList, List.map_map]
    rw [← Fin.sum_univ_def]
    refine Finset.sum_congr rfl (fun a _ => ?_)
    simp only [Function.comp_apply, sourceAtSlot_sourceSlot]
    rw [eval_unpackPolynomial]
    simp [sourceSlot, mul_comm]
  degreeBound := fun D => D + Fintype.card H
  degree_le := by
    intro p D hp
    refine (totalDegree_packPolynomial_le _).trans ?_
    refine (totalDegree_sourceZeroAmplifyRule_le (H := H) j coord _).trans ?_
    exact Nat.add_le_add_right
      ((totalDegree_unpackPolynomial_le _).trans (hp parentNode)) _
  circuitSizeBound := 4 * Fintype.card H + 1
  circuit_size_le := by
    intro x
    rw [size_weightedSumCircuit, length_sourceSlotList]

end LocalEquations

/-! ## The concrete residual equation -/

section ResidualEquation

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]
  {h n e N : ℕ}

def predicateSlot (i : Fin 5) : Fin (h + 5) := Fin.natAdd h i

def predicateAtSlot (k : Fin (h + 5)) : Fin 5 :=
  if hk : h ≤ (k : ℕ) then ⟨(k : ℕ) - h, by omega⟩ else 0

@[simp] theorem predicateAtSlot_predicateSlot (i : Fin 5) :
    predicateAtSlot (predicateSlot (h := h) i) = i := by
  apply Fin.ext
  simp [predicateAtSlot, predicateSlot]

def concreteAccessNode (projNode falseNode trueNode : Fin N) : Fin 5 → Fin N :=
  ![projNode, falseNode, trueNode, projNode, projNode]

def concreteResidualSubst (projNode falseNode trueNode : Fin N)
    (That : MvPolynomial (Fin (n + e)) F) (tagCoord : Fin n)
    (p : Fin N → MvPolynomial (Fin (n + e)) F) :
    Fin 7 → MvPolynomial (Fin (n + e)) F :=
  Fin.cons That
    (Fin.snoc (fun i : Fin 5 => p (concreteAccessNode projNode falseNode trueNode i))
      (MvPolynomial.X (finSumFinEquiv (Sum.inl tagCoord))))

def concreteResidualPolynomial (projNode falseNode trueNode : Fin N)
    (That : MvPolynomial (Fin (n + e)) F) (psi : MvPolynomial (Fin 7) F)
    (tagCoord : Fin n) (p : Fin N → MvPolynomial (Fin (n + e)) F) :
    MvPolynomial (Fin (n + e)) F :=
  MvPolynomial.bind₁ (concreteResidualSubst projNode falseNode trueNode That tagCoord p) psi

def concreteResidualCircuit (That : MvPolynomial (Fin (n + e)) F)
    (psi : MvPolynomial (Fin 7) F) (tagCoord : Fin n) (x : Fin (n + e) → F) :
    AlgCircuit F (h + 5) :=
  polyCircuitIn psi
    (Fin.cons (.const (MvPolynomial.eval x That))
      (Fin.snoc (fun i : Fin 5 => .var (predicateSlot i))
        (.const (x (finSumFinEquiv (Sum.inl tagCoord))))))

theorem eval_concreteResidualCircuit
    (That : MvPolynomial (Fin (n + e)) F) (psi : MvPolynomial (Fin 7) F)
    (tagCoord : Fin n) (x : Fin (n + e) → F) (w : Fin (h + 5) → F) :
    (concreteResidualCircuit (h := h) That psi tagCoord x).eval w =
      MvPolynomial.eval
        (Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun i : Fin 5 => w (predicateSlot i))
            (x (finSumFinEquiv (Sum.inl tagCoord))))) psi := by
  rw [concreteResidualCircuit, eval_polyCircuitIn]
  let env : Fin 7 → AlgCircuit F (h + 5) :=
    Fin.cons (AlgCircuit.const (MvPolynomial.eval x That))
      (Fin.snoc (fun i : Fin 5 => AlgCircuit.var (predicateSlot i))
        (AlgCircuit.const (x (finSumFinEquiv (Sum.inl tagCoord)))))
  have henv :
      (fun i => (env i).eval w) =
        Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun i : Fin 5 => w (predicateSlot i))
            (x (finSumFinEquiv (Sum.inl tagCoord)))) := by
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro i
      induction i using Fin.lastCases with
      | last => rfl
      | cast k =>
          simp only [env, Fin.cons_succ, Fin.snoc_castSucc, AlgCircuit.eval]
  change MvPolynomial.eval (fun i => (env i).eval w) psi = _
  rw [henv]

theorem eval_concreteResidualPolynomial
    (projNode falseNode trueNode : Fin N) (That : MvPolynomial (Fin (n + e)) F)
    (psi : MvPolynomial (Fin 7) F) (tagCoord : Fin n)
    (p : Fin N → MvPolynomial (Fin (n + e)) F) (x : Fin (n + e) → F) :
    MvPolynomial.eval x
        (concreteResidualPolynomial projNode falseNode trueNode That psi tagCoord p) =
      MvPolynomial.eval
        (Fin.cons (MvPolynomial.eval x That)
          (Fin.snoc (fun i : Fin 5 =>
              MvPolynomial.eval x (p (concreteAccessNode projNode falseNode trueNode i)))
            (x (finSumFinEquiv (Sum.inl tagCoord))))) psi := by
  rw [concreteResidualPolynomial, eval_bind₁']
  apply congrArg (fun v => MvPolynomial.eval v psi)
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro i
    induction i using Fin.lastCases with
    | last =>
        simp only [concreteResidualSubst, Fin.cons_succ, Fin.snoc_last,
          MvPolynomial.eval_X]
    | cast k =>
        simp only [concreteResidualSubst, Fin.cons_succ, Fin.snoc_castSucc]

theorem totalDegree_concreteResidualPolynomial_le
    (projNode falseNode trueNode : Fin N) (That : MvPolynomial (Fin (n + e)) F)
    (psi : MvPolynomial (Fin 7) F) (tagCoord : Fin n)
    (p : Fin N → MvPolynomial (Fin (n + e)) F) (D T c : ℕ)
    (hp : (p projNode).totalDegree ≤ D ∧ (p falseNode).totalDegree ≤ D ∧
      (p trueNode).totalDegree ≤ D) (hT : That.totalDegree ≤ T)
    (hpsi : psi.totalDegree ≤ c) :
    (concreteResidualPolynomial projNode falseNode trueNode That psi tagCoord p).totalDegree ≤
      c * max D (max T 1) := by
  have hcoord : ∀ i : Fin 7,
      (concreteResidualSubst projNode falseNode trueNode That tagCoord p i).totalDegree ≤
        max D (max T 1) := by
    intro i
    refine Fin.cases ?_ ?_ i
    · exact hT.trans (le_max_of_le_right (le_max_left _ _))
    · intro i
      induction i using Fin.lastCases with
      | last =>
          simp only [concreteResidualSubst, Fin.cons_succ, Fin.snoc_last]
          exact (MvPolynomial.totalDegree_X _).le.trans
            (le_max_of_le_right (le_max_right _ _))
      | cast k =>
          simp only [concreteResidualSubst, Fin.cons_succ, Fin.snoc_castSucc]
          fin_cases k
          · exact hp.1.trans (le_max_left _ _)
          · exact hp.2.1.trans (le_max_left _ _)
          · exact hp.2.2.trans (le_max_left _ _)
          · exact hp.1.trans (le_max_left _ _)
          · exact hp.1.trans (le_max_left _ _)
  have h := PCP.MRAlmostLinear.totalDegree_aeval_le_mul_of_coordinate_totalDegree_le
    (R := F) (σ := Fin 7) (τ := Fin (n + e))
    (concreteResidualSubst projNode falseNode trueNode That tagCoord p)
    (D := max D (max T 1)) hcoord psi
  rw [MvPolynomial.aeval_eq_bind₁] at h
  exact h.trans (Nat.mul_le_mul_right _ hpsi)

def residualLocalEquation (targetNode projNode falseNode trueNode : Fin N)
    (That : MvPolynomial (Fin (n + e)) F) (T c : ℕ) (hT : That.totalDegree ≤ T)
    (psi : MvPolynomial (Fin 7) F) (hpsi : psi.totalDegree ≤ c) (tagCoord : Fin n) :
    LocalEquation F (n + e) N (h + 5) where
  target := targetNode
  queryNode := fun k => concreteAccessNode projNode falseNode trueNode (predicateAtSlot k)
  queryPoint := fun x _ => x
  rhsCircuit := concreteResidualCircuit That psi tagCoord
  rhsPolynomial := concreteResidualPolynomial projNode falseNode trueNode That psi tagCoord
  eval_rhs := by
    intro p x
    rw [eval_concreteResidualPolynomial, eval_concreteResidualCircuit]
    apply congrArg (fun v => MvPolynomial.eval v psi)
    funext i
    refine Fin.cases ?_ ?_ i
    · rfl
    · intro i
      induction i using Fin.lastCases with
      | last => rfl
      | cast k => simp
  degreeBound := fun D => c * max D (max T 1)
  degree_le := fun p D hp =>
    totalDegree_concreteResidualPolynomial_le projNode falseNode trueNode That psi tagCoord
      p D T c ⟨hp projNode, hp falseNode, hp trueNode⟩ hT hpsi
  circuitSizeBound := psi.support.card * (7 * (2 * c + 2) + 4) + 1
  circuit_size_le := by
    intro x
    apply size_polyCircuitIn_le psi
    · intro i
      refine Fin.cases ?_ ?_ i
      · rfl
      · intro i
        induction i using Fin.lastCases with
        | last => rfl
        | cast k => simp [AlgCircuit.size]
    · intro d hd i
      exact ((MvPolynomial.monomial_le_degreeOf i hd).trans
        (MvPolynomial.degreeOf_le_totalDegree _ i)).trans hpsi

end ResidualEquation

/-! ## The concrete access graph -/

inductive SetInjectionNode (mm : ℕ) where
  | base
  | scaleUnfold (i : Fin (mm + 1))
  | scaleLinear (i : Fin (mm + 1))
  | scaleFold (i : Fin (mm + 1))
  | falseAccess
  | trueUnfold
  | trueControlled
  | trueFold
  | residual
  | amplify (i : Fin (mm + 2))
deriving DecidableEq, Fintype

inductive SetInjectionEquation (mm : ℕ) where
  | baseNormalize
  | scaleUnfold (i : Fin (mm + 1))
  | scaleLinear (i : Fin (mm + 1))
  | scaleFold (i : Fin (mm + 1))
  | falseAccess
  | trueUnfold
  | trueControlled
  | trueFold
  | residual
  | amplify (i : Fin (mm + 2))
deriving DecidableEq, Fintype

def setInjectionNodeEquiv (mm : ℕ) :
    SetInjectionNode mm ≃ Fin (Fintype.card (SetInjectionNode mm)) :=
  Fintype.equivFinOfCardEq rfl

def setInjectionEquationEquiv (mm : ℕ) :
    SetInjectionEquation mm ≃ Fin (Fintype.card (SetInjectionEquation mm)) :=
  Fintype.equivFinOfCardEq rfl

def setInjectionNodeIndex {mm : ℕ} (i : SetInjectionNode mm) :
    Fin (Fintype.card (SetInjectionNode mm)) :=
  setInjectionNodeEquiv mm i

def setInjectionScaleParent {mm : ℕ} : Fin (mm + 1) → SetInjectionNode mm :=
  Fin.cases .base (fun i : Fin mm => .scaleFold i.castSucc)

def setInjectionAmplifyParent {mm : ℕ} : Fin (mm + 2) → SetInjectionNode mm :=
  Fin.cases .residual (fun i : Fin (mm + 1) => .amplify i.castSucc)

def falseAccessRename (mm e : ℕ) :
    (Fin (mm + 2) ⊕ Fin e) → (Fin (mm + 2) ⊕ Fin e)
  | Sum.inl i => Fin.lastCases (Sum.inl (Fin.last (mm + 1)))
      (fun k : Fin (mm + 1) => Sum.inl (stepSrc mm k)) i
  | Sum.inr k => Sum.inr k

section ConcreteSystem

variable {P : DeBruijnColorProblem} {H F : Type*}
  [Field H] [Fintype H] [DecidableEq H] [Algebra (ZMod 2) H]
  [Field F] [Fintype F] [DecidableEq F]
  {mm e : ℕ} [NeZero mm]

variable (j : H ↪ F) (κ : ZMod 2 →+* F) (B : Module.Basis (Fin e) (ZMod 2) H)
  (α : H)

def scaleMatrix (i : Fin (mm + 1)) : Matrix (Fin e) (Fin e) (ZMod 2) :=
  basisMatrix B (mulLinear (homogeneousStepCo α mm i))

def trueOffset (b : H) : Fin e → ZMod 2 :=
  basisBits B (α⁻¹ * b)

/-- Project an enlarged source/workspace point to the paper's actual `mm+1` assignment
coordinates by setting the selector coordinate and the reusable workspace to zero. -/
def baseNormalizePoint (x : Fin (mm + 2 + e) → F) : Fin (mm + 2 + e) → F :=
  packPoint (Function.update
    (Sum.elim (fun i => unpackPoint x (Sum.inl i)) (0 : Fin e → F))
    (Sum.inl (Fin.last (mm + 1))) 0)

/-- Polynomial restriction corresponding to `baseNormalizePoint`. -/
def baseNormalizePolynomial (p : MvPolynomial (Fin (mm + 2 + e)) F) :
    MvPolynomial (Fin (mm + 2 + e)) F :=
  packPolynomial (substRight 0
    (substVar (Sum.inl (Fin.last (mm + 1))) 0 (unpackPolynomial p)))

theorem eval_baseNormalizePolynomial
    (p : MvPolynomial (Fin (mm + 2 + e)) F) (x : Fin (mm + 2 + e) → F) :
    MvPolynomial.eval x (baseNormalizePolynomial (mm := mm) (e := e) p) =
      MvPolynomial.eval (baseNormalizePoint (mm := mm) (e := e) x) p := by
  rw [baseNormalizePolynomial, eval_packPolynomial, eval_substRight, eval_substVar,
    eval_unpackPolynomial]
  rfl

theorem totalDegree_baseNormalizePolynomial_le
    (p : MvPolynomial (Fin (mm + 2 + e)) F) :
    (baseNormalizePolynomial (mm := mm) (e := e) p).totalDegree ≤ p.totalDegree := by
  refine (totalDegree_packPolynomial_le _).trans ?_
  refine (totalDegree_substRight_le _ _).trans ?_
  refine (totalDegree_substVar_le _ _ _).trans ?_
  exact totalDegree_unpackPolynomial_le p

/-- One-query invariance equation making the uniform-carrier base node represent the paper's
smaller-domain assignment polynomial. -/
def baseNormalizeLocalEquation (baseNode : Fin N) :
    LocalEquation F (mm + 2 + e) N (Fintype.card H + 5) where
  target := baseNode
  queryNode := fun _ => baseNode
  queryPoint := fun x _ => baseNormalizePoint (mm := mm) (e := e) x
  rhsCircuit := fun _ => .var firstSourceSlot
  rhsPolynomial := fun p => baseNormalizePolynomial (mm := mm) (e := e) (p baseNode)
  eval_rhs := by
    intro p x
    rw [eval_baseNormalizePolynomial]
    rfl
  degreeBound := id
  degree_le := by
    intro p D hp
    exact (totalDegree_baseNormalizePolynomial_le (p baseNode)).trans (hp baseNode)
  circuitSizeBound := 1
  circuit_size_le := by
    intro x
    rfl

def accessEquationTarget : SetInjectionEquation mm → SetInjectionNode mm
  | .baseNormalize => .base
  | .scaleUnfold i => .scaleUnfold i
  | .scaleLinear i => .scaleLinear i
  | .scaleFold i => .scaleFold i
  | .falseAccess => .falseAccess
  | .trueUnfold => .trueUnfold
  | .trueControlled => .trueControlled
  | .trueFold => .trueFold
  | .residual => .residual
  | .amplify i => .amplify i

def setInjectionLocalEquation
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H) :
    SetInjectionEquation mm →
      LocalEquation F (mm + 2 + e) (Fintype.card (SetInjectionNode mm))
        (Fintype.card H + 5)
  | .baseNormalize =>
      baseNormalizeLocalEquation (H := H)
        (setInjectionNodeIndex (.base : SetInjectionNode mm))
  | .scaleUnfold i =>
      unfoldLocalEquation j κ (basisBits B)
        (setInjectionNodeIndex (.scaleUnfold i))
        (setInjectionNodeIndex (setInjectionScaleParent i)) i.castSucc
  | .scaleLinear i =>
      linearWorkspaceLocalEquation κ
        (setInjectionNodeIndex (.scaleLinear i))
        (setInjectionNodeIndex (.scaleUnfold i)) (scaleMatrix B α i)
  | .scaleFold i =>
      foldLocalEquation j κ (basisBits B)
        (setInjectionNodeIndex (.scaleFold i))
        (setInjectionNodeIndex (.scaleLinear i)) i.castSucc
  | .falseAccess =>
      renameLocalEquation (H := H)
        (setInjectionNodeIndex .falseAccess)
        (setInjectionNodeIndex (.scaleFold (Fin.last mm)))
        (falseAccessRename mm e)
  | .trueUnfold =>
      unfoldLocalEquation j κ (basisBits B)
        (setInjectionNodeIndex .trueUnfold)
        (setInjectionNodeIndex .falseAccess) 0
  | .trueControlled =>
      controlledWorkspaceLocalEquation j κ
        (setInjectionNodeIndex .trueControlled)
        (setInjectionNodeIndex .trueUnfold) ⟨mm, by omega⟩
        1 (trueOffset B α)
  | .trueFold =>
      foldLocalEquation j κ (basisBits B)
        (setInjectionNodeIndex .trueFold)
        (setInjectionNodeIndex .trueControlled) 0
  | .residual =>
      let CAF := reencodeColorArithmetization j CA
      let ThatSource := imageGridExtend j (fun y => j (TH y))
      let That : MvPolynomial (Fin (mm + 2 + e)) F :=
        packPolynomial (MvPolynomial.rename
          (fun i : Fin (mm + 1) => Sum.inl i.castSucc) ThatSource)
      residualLocalEquation
        (setInjectionNodeIndex .residual)
        (setInjectionNodeIndex .base)
        (setInjectionNodeIndex .falseAccess)
        (setInjectionNodeIndex .trueFold)
        That ((mm + 1) * (Fintype.card H - 1)) (CAF.deg + 4)
        (by
          refine (totalDegree_packPolynomial_le _).trans ?_
          refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
          exact totalDegree_imageGridExtend_le j _)
        (apPrimePsi (fun i => j (tag i)) CAF)
        (totalDegree_apPrimePsi_le _ _) (Fin.last (mm + 1))
  | .amplify i =>
      zeroAmplifyLocalEquation j
        (setInjectionNodeIndex (.amplify i))
        (setInjectionNodeIndex (setInjectionAmplifyParent i)) i

def setInjectionLocalSystem
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H) :
    LocalSystem F (mm + 2 + e) (Fintype.card (SetInjectionNode mm))
      (Fintype.card (SetInjectionEquation mm)) (Fintype.card H + 5) where
  equation := fun i => setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α) CA tag TH
    ((setInjectionEquationEquiv mm).symm i)
  finalNode := setInjectionNodeIndex (.amplify (Fin.last (mm + 1)))

/-! ### The honest polynomial family -/

def setInjectionBaseRaw (A : (Fin (mm + 1) → H) → H) :
    MvPolynomial (Fin (mm + 2) ⊕ Fin e) F :=
  MvPolynomial.rename (fun i : Fin (mm + 1) => Sum.inl i.castSucc)
    (imageGridExtend j (fun y => j (A y)))

theorem baseNormalizePolynomial_setInjectionBaseRaw
    (A : (Fin (mm + 1) → H) → H) :
    baseNormalizePolynomial (mm := mm) (e := e)
        (packPolynomial (setInjectionBaseRaw (e := e) j A)) =
      packPolynomial (setInjectionBaseRaw (e := e) j A) := by
  rw [baseNormalizePolynomial, unpackPolynomial_packPolynomial]
  apply congrArg packPolynomial
  rw [setInjectionBaseRaw, substRight, substVar, MvPolynomial.bind₁_rename,
    MvPolynomial.bind₁_bind₁, MvPolynomial.rename_eq_aeval,
    MvPolynomial.aeval_eq_bind₁]
  apply congrArg
    (fun f : Fin (mm + 1) → MvPolynomial (Fin (mm + 2) ⊕ Fin e) F =>
      MvPolynomial.bind₁ f (imageGridExtend j (fun y => j (A y))))
  funext i
  simp [Function.update, Fin.castSucc_ne_last]
  simp [Function.update, Fin.castSucc_ne_last, MvPolynomial.bind₁_X_right]
def setInjectionScaleState (A : (Fin (mm + 1) → H) → H) :
    ℕ → MvPolynomial (Fin (mm + 2) ⊕ Fin e) F
  | 0 => setInjectionBaseRaw j A
  | k + 1 => if hk : k < mm + 1 then
      linearReindexCoord j κ (basisBits B) (Fin.castSucc ⟨k, hk⟩)
        (scaleMatrix B α ⟨k, hk⟩) (setInjectionScaleState A k)
    else setInjectionScaleState A k

def setInjectionFalseRaw (A : (Fin (mm + 1) → H) → H) :
    MvPolynomial (Fin (mm + 2) ⊕ Fin e) F :=
  MvPolynomial.rename (falseAccessRename mm e)
    (setInjectionScaleState j κ B α A (mm + 1))

def setInjectionTrueUnfoldRaw (A : (Fin (mm + 1) → H) → H) :
    MvPolynomial (Fin (mm + 2) ⊕ Fin e) F :=
  unfoldCoord (j := j) (κ := κ) (basisBits B) 0 (setInjectionFalseRaw j κ B α A)

def setInjectionTrueControlledRaw (A : (Fin (mm + 1) → H) → H) :
    MvPolynomial (Fin (mm + 2) ⊕ Fin e) F :=
  controlledWorkspaceReindex j κ ⟨mm, by omega⟩ 1 (trueOffset B α)
    (setInjectionTrueUnfoldRaw j κ B α A)

def setInjectionTrueRaw (A : (Fin (mm + 1) → H) → H) :
    MvPolynomial (Fin (mm + 2) ⊕ Fin e) F :=
  foldCoord (j := j) (κ := κ) (basisBits B) 0
    (setInjectionTrueControlledRaw j κ B α A)

def setInjectionThat
    (TH : (Fin (mm + 1) → H) → H) : MvPolynomial (Fin (mm + 2 + e)) F :=
  packPolynomial (MvPolynomial.rename
    (fun i : Fin (mm + 1) => Sum.inl i.castSucc)
    (imageGridExtend j (fun y => j (TH y))))

def setInjectionResidual
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) : MvPolynomial (Fin (mm + 2 + e)) F :=
  let CAF := reencodeColorArithmetization j CA
  let access : Fin 5 → MvPolynomial (Fin (mm + 2 + e)) F :=
    ![packPolynomial (setInjectionBaseRaw j A),
      packPolynomial (setInjectionFalseRaw j κ B α A),
      packPolynomial (setInjectionTrueRaw j κ B α A),
      packPolynomial (setInjectionBaseRaw j A),
      packPolynomial (setInjectionBaseRaw j A)]
  MvPolynomial.bind₁
    (Fin.cons (setInjectionThat j TH)
      (Fin.snoc access (MvPolynomial.X (finSumFinEquiv (Sum.inl (Fin.last (mm + 1)))))))
    (apPrimePsi (fun i => j (tag i)) CAF)

/-- The product grid after `k` of the paper's coordinate-wise zero-amplification rules.  The
first `k` original coordinates range over all of `F`; later original coordinates remain on
`j(H)`, while the binary workspace always ranges over all of `F`. -/
def setInjectionAmplifyGrid (k : ℕ) : (Fin (mm + 2) ⊕ Fin e) → Finset F :=
  Sum.elim
    (fun i => if (i : ℕ) < k then Finset.univ else imageGrid j)
    (fun _ => Finset.univ)

theorem setInjectionAmplifyGrid_update (k : ℕ) (hk : k < mm + 2) :
    Function.update (setInjectionAmplifyGrid (j := j) (e := e) k)
        (Sum.inl (⟨k, hk⟩ : Fin (mm + 2))) Finset.univ =
      setInjectionAmplifyGrid (j := j) (e := e) (k + 1) := by
  let i : Fin (mm + 2) := ⟨k, hk⟩
  funext z
  cases z with
  | inl z =>
      by_cases hz : z = i
      · subst z
        simp [Function.update, setInjectionAmplifyGrid, i]
      · change z ≠ (⟨k, hk⟩ : Fin (mm + 2)) at hz
        simp only [Function.update, setInjectionAmplifyGrid, Sum.elim_inl]
        have hval : (z : ℕ) ≠ k := by
          intro h
          apply hz
          exact Fin.ext h
        by_cases hzk : (z : ℕ) < k
        · rw [ite_eq_left hzk, ite_eq_left (by omega)]
          simp
        · have hzks : ¬((z : ℕ) < k + 1) := by omega
          rw [ite_eq_right hzk, ite_eq_right hzks]
          simp
          exact fun h => (hz h).elim
  | inr z =>
      simp [Function.update, setInjectionAmplifyGrid]

def setInjectionAmplifyState
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    ℕ → MvPolynomial (Fin (mm + 2 + e)) F
  | 0 => setInjectionResidual j κ B α CA tag TH A
  | k + 1 => if hk : k < mm + 2 then
      packPolynomial (sourceZeroAmplifyRule (H := H) j ⟨k, hk⟩
        (unpackPolynomial (setInjectionAmplifyState CA tag TH A k)))
    else setInjectionAmplifyState CA tag TH A k

def setInjectionNodePolynomial
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    SetInjectionNode mm → MvPolynomial (Fin (mm + 2 + e)) F
  | .base => packPolynomial (setInjectionBaseRaw j A)
  | .scaleUnfold i => packPolynomial
      (unfoldCoord (j := j) (κ := κ) (basisBits B) i.castSucc
        (setInjectionScaleState j κ B α A i))
  | .scaleLinear i => packPolynomial
      (linearWorkspaceReindex κ (scaleMatrix B α i)
        (unfoldCoord (j := j) (κ := κ) (basisBits B) i.castSucc
          (setInjectionScaleState j κ B α A i)))
  | .scaleFold i => packPolynomial
      (linearReindexCoord j κ (basisBits B) i.castSucc (scaleMatrix B α i)
        (setInjectionScaleState j κ B α A i))
  | .falseAccess => packPolynomial (setInjectionFalseRaw j κ B α A)
  | .trueUnfold => packPolynomial (setInjectionTrueUnfoldRaw j κ B α A)
  | .trueControlled => packPolynomial (setInjectionTrueControlledRaw j κ B α A)
  | .trueFold => packPolynomial (setInjectionTrueRaw j κ B α A)
  | .residual => setInjectionResidual j κ B α CA tag TH A
  | .amplify i => setInjectionAmplifyState j κ B α CA tag TH A ((i : ℕ) + 1)

theorem setInjectionScaleState_succ (A : (Fin (mm + 1) → H) → H)
    (i : Fin (mm + 1)) :
    setInjectionScaleState j κ B α A ((i : ℕ) + 1) =
      linearReindexCoord j κ (basisBits B) i.castSucc
        (scaleMatrix B α i) (setInjectionScaleState j κ B α A i) := by
  simp only [setInjectionScaleState]
  rw [dite_eq_left i.isLt]

theorem setInjectionScaleParentPolynomial
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) (i : Fin (mm + 1)) :
    setInjectionNodePolynomial j κ B α CA tag TH A (setInjectionScaleParent i) =
      packPolynomial (setInjectionScaleState j κ B α A i) := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
      change packPolynomial
          (linearReindexCoord j κ (basisBits B) i.castSucc.castSucc
            (scaleMatrix B α i.castSucc) (setInjectionScaleState j κ B α A i)) =
        packPolynomial (setInjectionScaleState j κ B α A ((i : ℕ) + 1))
      exact congrArg packPolynomial
        (setInjectionScaleState_succ (j := j) (κ := κ) (B := B) (α := α)
          A i.castSucc).symm

theorem setInjectionAmplifyState_succ
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) (i : Fin (mm + 2)) :
    setInjectionAmplifyState j κ B α CA tag TH A ((i : ℕ) + 1) =
      packPolynomial (sourceZeroAmplifyRule (H := H) j i
        (unpackPolynomial (setInjectionAmplifyState j κ B α CA tag TH A i))) := by
  rw [setInjectionAmplifyState]
  simp [i.isLt]

/-- Iterating the genuine Harsha--Sudan amplification rule trades vanishing on the progressively
widened product grid for vanishing of the residual on the injected source grid. -/
theorem setInjectionAmplifyState_vanishesOn_iff
    (hHF : Fintype.card H < Fintype.card F)
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    ∀ k, k ≤ mm + 2 →
      ((∀ x ∈ Fintype.piFinset (setInjectionAmplifyGrid (j := j) (e := e) k),
          MvPolynomial.eval x
            (unpackPolynomial
              (setInjectionAmplifyState j κ B α CA tag TH A k)) = 0) ↔
        ∀ x ∈ Fintype.piFinset (setInjectionAmplifyGrid (j := j) (e := e) 0),
          MvPolynomial.eval x
            (unpackPolynomial (setInjectionResidual j κ B α CA tag TH A)) = 0) := by
  intro k
  induction k with
  | zero =>
      intro _
      rfl
  | succ k ih =>
      intro hk
      have hk' : k < mm + 2 := by omega
      let i : Fin (mm + 2) := ⟨k, hk'⟩
      rw [setInjectionAmplifyState_succ (j := j) (κ := κ) (B := B) (α := α)
        CA tag TH A i, unpackPolynomial_packPolynomial]
      have hGi : setInjectionAmplifyGrid (j := j) (e := e) k (Sum.inl i) =
          imageGrid j := by
        simp [setInjectionAmplifyGrid, i]
      have hamp := sourceZeroAmplifyRule_vanishesOn_iff j i hHF
        (setInjectionAmplifyGrid (j := j) (e := e) k) hGi
        (unpackPolynomial (setInjectionAmplifyState j κ B α CA tag TH A k))
      have hupdate := setInjectionAmplifyGrid_update (j := j) (e := e) k hk'
      rw [hupdate] at hamp
      exact hamp.trans (ih (by omega))

theorem setInjectionAmplifyParentPolynomial
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) (i : Fin (mm + 2)) :
    setInjectionNodePolynomial j κ B α CA tag TH A (setInjectionAmplifyParent i) =
      setInjectionAmplifyState j κ B α CA tag TH A i := by
  induction i using Fin.cases with
  | zero => rfl
  | succ i =>
      change setInjectionAmplifyState j κ B α CA tag TH A ((i : ℕ) + 1) =
        setInjectionAmplifyState j κ B α CA tag TH A ((i : ℕ) + 1)
      rfl

def setInjectionPolynomialFamily
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    Fin (Fintype.card (SetInjectionNode mm)) → MvPolynomial (Fin (mm + 2 + e)) F :=
  fun i => setInjectionNodePolynomial j κ B α CA tag TH A
    ((setInjectionNodeEquiv mm).symm i)

@[simp] theorem setInjectionPolynomialFamily_node
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) (i : SetInjectionNode mm) :
    setInjectionPolynomialFamily j κ B α CA tag TH A (setInjectionNodeIndex i) =
      setInjectionNodePolynomial j κ B α CA tag TH A i := by
  simp [setInjectionPolynomialFamily, setInjectionNodeIndex]

theorem setInjectionResidual_eq_concreteResidualPolynomial
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    setInjectionResidual j κ B α CA tag TH A =
      concreteResidualPolynomial
        (setInjectionNodeIndex (.base : SetInjectionNode mm))
        (setInjectionNodeIndex (.falseAccess : SetInjectionNode mm))
        (setInjectionNodeIndex (.trueFold : SetInjectionNode mm))
        (setInjectionThat j TH) (apPrimePsi (fun i => j (tag i))
          (reencodeColorArithmetization j CA)) (Fin.last (mm + 1))
        (setInjectionPolynomialFamily j κ B α CA tag TH A) := by
  rw [setInjectionResidual, concreteResidualPolynomial]
  apply congrArg (MvPolynomial.bind₁ ·
    (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA)))
  funext i
  refine Fin.cases ?_ ?_ i
  · rfl
  · intro i
    induction i using Fin.lastCases with
    | last => rfl
    | cast k =>
        simp only [concreteResidualSubst, Fin.cons_succ, Fin.snoc_castSucc,
          concreteAccessNode]
        fin_cases k <;>
          simp [setInjectionPolynomialFamily_node, setInjectionNodePolynomial]

theorem setInjectionNodePolynomial_equation
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) (q : SetInjectionEquation mm) :
    setInjectionPolynomialFamily j κ B α CA tag TH A
        (setInjectionNodeIndex (accessEquationTarget q)) =
      (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α) CA tag TH q).rhsPolynomial
        (setInjectionPolynomialFamily j κ B α CA tag TH A) := by
  cases q with
  | baseNormalize =>
      simp only [accessEquationTarget, setInjectionLocalEquation,
        baseNormalizeLocalEquation]
      rw [setInjectionPolynomialFamily_node]
      simp only [setInjectionNodePolynomial]
      exact (baseNormalizePolynomial_setInjectionBaseRaw (j := j) (e := e) A).symm
  | scaleUnfold i =>
      induction i using Fin.cases with
      | zero =>
          simp only [accessEquationTarget, setInjectionLocalEquation, unfoldLocalEquation]
          rw [setInjectionPolynomialFamily_node, setInjectionPolynomialFamily_node,
            setInjectionScaleParentPolynomial j κ B α CA tag TH A 0,
            unpackPolynomial_packPolynomial]
          rfl
      | succ i =>
          simp only [accessEquationTarget, setInjectionLocalEquation, unfoldLocalEquation]
          rw [setInjectionPolynomialFamily_node, setInjectionPolynomialFamily_node,
            setInjectionScaleParentPolynomial j κ B α CA tag TH A i.succ,
            unpackPolynomial_packPolynomial]
          rfl
  | scaleLinear i =>
      simp [accessEquationTarget, setInjectionLocalEquation,
        setInjectionPolynomialFamily_node, setInjectionNodePolynomial,
        linearWorkspaceLocalEquation]
  | scaleFold i =>
      simp [accessEquationTarget, setInjectionLocalEquation,
        setInjectionPolynomialFamily_node, setInjectionNodePolynomial,
        foldLocalEquation, linearReindexCoord]
  | falseAccess =>
      simp only [accessEquationTarget, setInjectionLocalEquation,
        setInjectionPolynomialFamily_node, setInjectionNodePolynomial,
        renameLocalEquation, setInjectionFalseRaw]
      rw [unpackPolynomial_packPolynomial]
      have hlast := setInjectionScaleState_succ (j := j) (κ := κ) (B := B) (α := α)
        A (Fin.last mm)
      rw [show ((Fin.last mm : Fin (mm + 1)) : ℕ) + 1 = mm + 1 by simp] at hlast
      rw [hlast]
  | trueUnfold =>
      simp only [accessEquationTarget, setInjectionLocalEquation, unfoldLocalEquation]
      rw [setInjectionPolynomialFamily_node, setInjectionPolynomialFamily_node]
      simp only [setInjectionNodePolynomial, setInjectionTrueUnfoldRaw,
        unpackPolynomial_packPolynomial]
  | trueControlled =>
      simp [accessEquationTarget, setInjectionLocalEquation,
        setInjectionPolynomialFamily_node, setInjectionNodePolynomial,
        controlledWorkspaceLocalEquation, setInjectionTrueControlledRaw]
  | trueFold =>
      simp [accessEquationTarget, setInjectionLocalEquation,
        setInjectionPolynomialFamily_node, setInjectionNodePolynomial,
        foldLocalEquation, setInjectionTrueRaw]
  | residual =>
      rw [setInjectionPolynomialFamily_node]
      change setInjectionResidual j κ B α CA tag TH A =
        concreteResidualPolynomial
          (setInjectionNodeIndex (.base : SetInjectionNode mm))
          (setInjectionNodeIndex (.falseAccess : SetInjectionNode mm))
          (setInjectionNodeIndex (.trueFold : SetInjectionNode mm))
          (setInjectionThat j TH)
          (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA))
          (Fin.last (mm + 1))
          (setInjectionPolynomialFamily j κ B α CA tag TH A)
      exact setInjectionResidual_eq_concreteResidualPolynomial j κ B α CA tag TH A
  | amplify i =>
      induction i using Fin.cases with
      | zero =>
          simp only [accessEquationTarget, setInjectionLocalEquation,
            zeroAmplifyLocalEquation]
          rw [setInjectionPolynomialFamily_node, setInjectionPolynomialFamily_node,
            setInjectionAmplifyParentPolynomial j κ B α CA tag TH A 0]
          simp only [setInjectionNodePolynomial]
          exact setInjectionAmplifyState_succ j κ B α CA tag TH A 0
      | succ i =>
          simp only [accessEquationTarget, setInjectionLocalEquation,
            zeroAmplifyLocalEquation]
          rw [setInjectionPolynomialFamily_node, setInjectionPolynomialFamily_node,
            setInjectionAmplifyParentPolynomial j κ B α CA tag TH A i.succ]
          simp only [setInjectionNodePolynomial]
          exact setInjectionAmplifyState_succ j κ B α CA tag TH A i.succ

theorem setInjectionLocalSystem_exact
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    ∀ q : Fin (Fintype.card (SetInjectionEquation mm)),
      setInjectionPolynomialFamily j κ B α CA tag TH A
          ((setInjectionLocalSystem j κ B α CA tag TH).equation q).target =
        ((setInjectionLocalSystem j κ B α CA tag TH).equation q).rhsPolynomial
          (setInjectionPolynomialFamily j κ B α CA tag TH A) := by
  intro q
  let q' := (setInjectionEquationEquiv mm).symm q
  change setInjectionPolynomialFamily j κ B α CA tag TH A
      ((setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
        CA tag TH q').target) =
    (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
      CA tag TH q').rhsPolynomial
      (setInjectionPolynomialFamily j κ B α CA tag TH A)
  have htarget :
      (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
        CA tag TH q').target = setInjectionNodeIndex (accessEquationTarget q') := by
    cases q' <;> rfl
  rw [htarget]
  exact setInjectionNodePolynomial_equation j κ B α CA tag TH A q'

/-! ### Honest degree bounds -/

/-- Degree of the initial interpolation on the `mm+1` source coordinates. -/
def setInjectionBaseDegree (mm h : ℕ) : ℕ :=
  (mm + 1) * (h - 1)

/-- Degree after all coordinatewise binary scale reindexes. -/
def setInjectionScaleDegree (mm e h : ℕ) : ℕ :=
  setInjectionBaseDegree mm h + (mm + 1) * (e + (h - 1))

/-- Uniform degree bound for the three assignment-access polynomials. -/
def setInjectionAccessDegree (mm e h : ℕ) : ℕ :=
  setInjectionScaleDegree mm e h + e + 2 * (h - 1)

theorem setInjectionScaleDegree_le_accessDegree (mm e h : ℕ) :
    setInjectionScaleDegree mm e h ≤ setInjectionAccessDegree mm e h := by
  exact (Nat.le_add_right _ e).trans (Nat.le_add_right _ (2 * (h - 1)))

theorem setInjectionBaseDegree_le_accessDegree (mm e h : ℕ) :
    setInjectionBaseDegree mm h ≤ setInjectionAccessDegree mm e h := by
  calc
    setInjectionBaseDegree mm h ≤ setInjectionScaleDegree mm e h :=
      Nat.le_add_right _ ((mm + 1) * (e + (h - 1)))
    _ ≤ setInjectionAccessDegree mm e h :=
      setInjectionScaleDegree_le_accessDegree mm e h

/-- Degree of the concrete color residual before zero amplification. -/
def setInjectionResidualDegree (mm e h c : ℕ) : ℕ :=
  c * max (setInjectionAccessDegree mm e h)
    (max (setInjectionBaseDegree mm h) 1)

/-- Uniform degree bound for every honest node in the concrete local system. -/
def setInjectionNodeDegree (mm e h c : ℕ) : ℕ :=
  max (setInjectionAccessDegree mm e h) (setInjectionResidualDegree mm e h c) +
    (mm + 2) * h

theorem setInjectionAccessDegree_le_nodeDegree (mm e h c : ℕ) :
    setInjectionAccessDegree mm e h ≤ setInjectionNodeDegree mm e h c := by
  exact (le_max_left _ _).trans (Nat.le_add_right _ _)

theorem setInjectionResidualDegree_le_nodeDegree (mm e h c : ℕ) :
    setInjectionResidualDegree mm e h c ≤ setInjectionNodeDegree mm e h c := by
  exact (le_max_right _ _).trans (Nat.le_add_right _ _)

theorem totalDegree_setInjectionBaseRaw_le
    (A : (Fin (mm + 1) → H) → H) :
    (setInjectionBaseRaw (e := e) j A).totalDegree ≤
      setInjectionBaseDegree mm (Fintype.card H) := by
  refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
  exact totalDegree_imageGridExtend_le j _

theorem totalDegree_setInjectionScaleState_le
    (A : (Fin (mm + 1) → H) → H) (k : ℕ) (hk : k ≤ mm + 1) :
    (setInjectionScaleState j κ B α A k).totalDegree ≤
      setInjectionBaseDegree mm (Fintype.card H) +
        k * (e + (Fintype.card H - 1)) := by
  induction k with
  | zero =>
      change (setInjectionBaseRaw (e := e) j A).totalDegree ≤ _
      simpa using totalDegree_setInjectionBaseRaw_le (e := e) j A
  | succ k ih =>
      let i : Fin (mm + 1) := ⟨k, by omega⟩
      rw [setInjectionScaleState_succ (j := j) (κ := κ) (B := B) (α := α) A i]
      refine (totalDegree_linearReindexCoord_le j κ (basisBits B) i.castSucc
        (scaleMatrix B α i) _).trans ?_
      have hprev := ih (by omega)
      calc
        (Fintype.card H - 1) +
              (e + (setInjectionScaleState j κ B α A k).totalDegree) ≤
            (Fintype.card H - 1) +
              (e + (setInjectionBaseDegree mm (Fintype.card H) +
                k * (e + (Fintype.card H - 1)))) := by gcongr
        _ = setInjectionBaseDegree mm (Fintype.card H) +
              (k + 1) * (e + (Fintype.card H - 1)) := by
            simp only [Nat.succ_mul]
            omega

theorem totalDegree_setInjectionScaleState_le_scaleDegree
    (A : (Fin (mm + 1) → H) → H) (k : ℕ) (hk : k ≤ mm + 1) :
    (setInjectionScaleState j κ B α A k).totalDegree ≤
      setInjectionScaleDegree mm e (Fintype.card H) := by
  refine (totalDegree_setInjectionScaleState_le j κ B α A k hk).trans ?_
  simp only [setInjectionScaleDegree]
  exact Nat.add_le_add_left
    (Nat.mul_le_mul_right (e + (Fintype.card H - 1)) hk) _

theorem totalDegree_setInjectionFalseRaw_le
    (A : (Fin (mm + 1) → H) → H) :
    (setInjectionFalseRaw j κ B α A).totalDegree ≤
      setInjectionScaleDegree mm e (Fintype.card H) := by
  rw [setInjectionFalseRaw]
  refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
  exact totalDegree_setInjectionScaleState_le_scaleDegree j κ B α A (mm + 1) le_rfl

theorem totalDegree_setInjectionTrueUnfoldRaw_le
    (A : (Fin (mm + 1) → H) → H) :
    (setInjectionTrueUnfoldRaw j κ B α A).totalDegree ≤
      e + setInjectionScaleDegree mm e (Fintype.card H) := by
  rw [setInjectionTrueUnfoldRaw]
  refine (totalDegree_unfoldCoord_le j κ (basisBits B) 0 _).trans ?_
  exact Nat.add_le_add_left (totalDegree_setInjectionFalseRaw_le j κ B α A) e

theorem totalDegree_setInjectionTrueControlledRaw_le
    (A : (Fin (mm + 1) → H) → H) :
    (setInjectionTrueControlledRaw j κ B α A).totalDegree ≤
      (Fintype.card H - 1) +
        (e + setInjectionScaleDegree mm e (Fintype.card H)) := by
  have hc := totalDegree_controlledWorkspaceReindex_le j κ ⟨mm, by omega⟩
    (1 : Matrix (Fin e) (Fin e) (ZMod 2)) (trueOffset B α)
    (setInjectionTrueUnfoldRaw j κ B α A)
  calc
    (setInjectionTrueControlledRaw j κ B α A).totalDegree ≤
        (Fintype.card H - 1) +
          (setInjectionTrueUnfoldRaw j κ B α A).totalDegree := by
      simpa only [setInjectionTrueControlledRaw] using hc
    _ ≤ (Fintype.card H - 1) +
          (e + setInjectionScaleDegree mm e (Fintype.card H)) :=
      Nat.add_le_add_left (totalDegree_setInjectionTrueUnfoldRaw_le j κ B α A) _

theorem totalDegree_setInjectionTrueRaw_le
    (A : (Fin (mm + 1) → H) → H) :
    (setInjectionTrueRaw j κ B α A).totalDegree ≤
      setInjectionAccessDegree mm e (Fintype.card H) := by
  rw [setInjectionTrueRaw]
  refine (totalDegree_foldCoord_le j κ (basisBits B) 0 _).trans ?_
  refine (Nat.add_le_add_left
    (totalDegree_setInjectionTrueControlledRaw_le j κ B α A) _).trans ?_
  simp only [setInjectionAccessDegree]
  omega

set_option maxHeartbeats 800000 in
theorem totalDegree_setInjectionResidual_le
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    (setInjectionResidual j κ B α CA tag TH A).totalDegree ≤
      setInjectionResidualDegree mm e (Fintype.card H)
        ((reencodeColorArithmetization j CA).deg + 4) := by
  rw [setInjectionResidual_eq_concreteResidualPolynomial]
  apply totalDegree_concreteResidualPolynomial_le
  · constructor
    · rw [setInjectionPolynomialFamily_node]
      simp only [setInjectionNodePolynomial]
      refine (totalDegree_packPolynomial_le _).trans ?_
      exact (totalDegree_setInjectionBaseRaw_le (e := e) j A).trans
        (setInjectionBaseDegree_le_accessDegree _ _ _)
    · constructor
      · rw [setInjectionPolynomialFamily_node]
        simp only [setInjectionNodePolynomial]
        refine (totalDegree_packPolynomial_le _).trans ?_
        exact (totalDegree_setInjectionFalseRaw_le j κ B α A).trans
          (setInjectionScaleDegree_le_accessDegree _ _ _)
      · rw [setInjectionPolynomialFamily_node]
        simp only [setInjectionNodePolynomial]
        refine (totalDegree_packPolynomial_le _).trans ?_
        exact totalDegree_setInjectionTrueRaw_le j κ B α A
  · refine (totalDegree_packPolynomial_le _).trans ?_
    refine (MvPolynomial.totalDegree_rename_le _ _).trans ?_
    exact totalDegree_imageGridExtend_le j _
  · exact totalDegree_apPrimePsi_le _ _

theorem totalDegree_setInjectionAmplifyState_le
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) (k : ℕ) (hk : k ≤ mm + 2) :
    (setInjectionAmplifyState j κ B α CA tag TH A k).totalDegree ≤
      setInjectionResidualDegree mm e (Fintype.card H)
          ((reencodeColorArithmetization j CA).deg + 4) +
        k * Fintype.card H := by
  induction k with
  | zero =>
      change (setInjectionResidual j κ B α CA tag TH A).totalDegree ≤ _
      simpa using totalDegree_setInjectionResidual_le j κ B α CA tag TH A
  | succ k ih =>
      let i : Fin (mm + 2) := ⟨k, by omega⟩
      rw [setInjectionAmplifyState_succ (j := j) (κ := κ) (B := B) (α := α)
        CA tag TH A i]
      refine (totalDegree_packPolynomial_le _).trans ?_
      refine (totalDegree_sourceZeroAmplifyRule_le (H := H) j i _).trans ?_
      have hprev := (totalDegree_unpackPolynomial_le _).trans (ih (by omega))
      calc
        (unpackPolynomial
              (setInjectionAmplifyState j κ B α CA tag TH A k)).totalDegree +
            Fintype.card H ≤
          (setInjectionResidualDegree mm e (Fintype.card H)
              ((reencodeColorArithmetization j CA).deg + 4) +
            k * Fintype.card H) + Fintype.card H := by gcongr
        _ = setInjectionResidualDegree mm e (Fintype.card H)
              ((reencodeColorArithmetization j CA).deg + 4) +
            (k + 1) * Fintype.card H := by
          simp [Nat.succ_mul, Nat.add_assoc]

set_option maxHeartbeats 800000 in
/-- Every honest node obeys one common additive degree bound.  This is the degree input consumed
directly by the single polynomial bundle in Proposition 30. -/
theorem totalDegree_setInjectionPolynomialFamily_le
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H) :
    ∀ i, (setInjectionPolynomialFamily j κ B α CA tag TH A i).totalDegree ≤
      setInjectionNodeDegree mm e (Fintype.card H)
        ((reencodeColorArithmetization j CA).deg + 4) := by
  intro i
  let i' := (setInjectionNodeEquiv mm).symm i
  change (setInjectionNodePolynomial j κ B α CA tag TH A i').totalDegree ≤ _
  cases i' with
  | base =>
      refine (totalDegree_packPolynomial_le _).trans
        ((totalDegree_setInjectionBaseRaw_le (e := e) j A).trans ?_)
      refine (setInjectionBaseDegree_le_accessDegree mm e (Fintype.card H)).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | scaleUnfold i =>
      refine (totalDegree_packPolynomial_le _).trans ?_
      refine (totalDegree_unfoldCoord_le j κ (basisBits B) i.castSucc _).trans ?_
      refine (Nat.add_le_add_left
        (totalDegree_setInjectionScaleState_le_scaleDegree j κ B α A i i.isLt.le) e).trans ?_
      refine (show e + setInjectionScaleDegree mm e (Fintype.card H) ≤
          setInjectionAccessDegree mm e (Fintype.card H) by
        simp [setInjectionAccessDegree]; omega).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | scaleLinear i =>
      refine (totalDegree_packPolynomial_le _).trans ?_
      refine (totalDegree_linearWorkspaceReindex_le κ (scaleMatrix B α i) _).trans ?_
      refine (totalDegree_unfoldCoord_le j κ (basisBits B) i.castSucc _).trans ?_
      refine (Nat.add_le_add_left
        (totalDegree_setInjectionScaleState_le_scaleDegree j κ B α A i i.isLt.le) e).trans ?_
      refine (show e + setInjectionScaleDegree mm e (Fintype.card H) ≤
          setInjectionAccessDegree mm e (Fintype.card H) by
        simp [setInjectionAccessDegree]; omega).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | scaleFold i =>
      refine (totalDegree_packPolynomial_le _).trans ?_
      rw [← setInjectionScaleState_succ (j := j) (κ := κ) (B := B) (α := α) A i]
      refine (totalDegree_setInjectionScaleState_le_scaleDegree j κ B α A
        ((i : ℕ) + 1) (by omega)).trans ?_
      refine (setInjectionScaleDegree_le_accessDegree mm e (Fintype.card H)).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | falseAccess =>
      refine (totalDegree_packPolynomial_le _).trans
        ((totalDegree_setInjectionFalseRaw_le j κ B α A).trans ?_)
      refine (setInjectionScaleDegree_le_accessDegree mm e (Fintype.card H)).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | trueUnfold =>
      refine (totalDegree_packPolynomial_le _).trans
        ((totalDegree_setInjectionTrueUnfoldRaw_le j κ B α A).trans ?_)
      refine (show e + setInjectionScaleDegree mm e (Fintype.card H) ≤
          setInjectionAccessDegree mm e (Fintype.card H) by
        simp [setInjectionAccessDegree]; omega).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | trueControlled =>
      refine (totalDegree_packPolynomial_le _).trans
        ((totalDegree_setInjectionTrueControlledRaw_le j κ B α A).trans ?_)
      refine (show (Fintype.card H - 1) +
          (e + setInjectionScaleDegree mm e (Fintype.card H)) ≤
            setInjectionAccessDegree mm e (Fintype.card H) by
          simp only [setInjectionAccessDegree]
          omega).trans ?_
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | trueFold =>
      refine (totalDegree_packPolynomial_le _).trans
        ((totalDegree_setInjectionTrueRaw_le j κ B α A).trans ?_)
      exact setInjectionAccessDegree_le_nodeDegree _ _ _ _
  | residual =>
      exact (totalDegree_setInjectionResidual_le j κ B α CA tag TH A).trans
        (setInjectionResidualDegree_le_nodeDegree _ _ _ _)
  | amplify i =>
      refine (totalDegree_setInjectionAmplifyState_le j κ B α CA tag TH A
        ((i : ℕ) + 1) (by omega)).trans ?_
      apply Nat.add_le_add
      · exact le_max_right _ _
      · exact Nat.mul_le_mul_right (Fintype.card H) (by omega)

/-! ### Recovery from an arbitrary exact local family -/

/-- One completed binary scale stage in an arbitrary exact family has the genuine source-field
evaluation semantics.  This is the soundness counterpart of the honest DAG construction. -/
theorem eval_exactSetInjectionScaleFold
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (i : Fin (mm + 1)) (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun r => j (x r)) u))
        (p (setInjectionNodeIndex (.scaleFold i))) =
      MvPolynomial.eval
        (packPoint (Sum.elim
          (fun r => j ((Function.update x i.castSucc
            (homogeneousStepCo α mm i * x i.castSucc)) r)) 0))
        (p (setInjectionNodeIndex (setInjectionScaleParent i))) := by
  have hfold := hp (.scaleFold i)
  have hlinear := hp (.scaleLinear i)
  have hunfold := hp (.scaleUnfold i)
  simp only [accessEquationTarget] at hfold hlinear hunfold
  rw [hfold]
  simp only [setInjectionLocalEquation, foldLocalEquation]
  rw [hlinear]
  simp only [setInjectionLocalEquation, linearWorkspaceLocalEquation]
  rw [unpackPolynomial_packPolynomial, hunfold]
  simp only [setInjectionLocalEquation, unfoldLocalEquation]
  rw [unpackPolynomial_packPolynomial]
  rw [eval_packPolynomial]
  have hmatrix : ∀ a,
      (scaleMatrix B α i).mulVec (basisBits B a) =
        basisBits B (homogeneousStepCo α mm i * a) := by
    intro a
    exact basisMatrix_mulVec_basisBits B
      (mulLinear (homogeneousStepCo α mm i)) a
  have hroute := eval_linearReindexCoord j κ (basisBits B) i.castSucc
    (scaleMatrix B α i) (fun a => homogeneousStepCo α mm i * a)
    hmatrix (unpackPolynomial
      (p (setInjectionNodeIndex (setInjectionScaleParent i))))
    (fun r => j (x r)) (x i.castSucc) u
  have hleft :
      Function.update (fun r => j (x r)) i.castSucc (j (x i.castSucc)) =
        fun r => j (x r) := by
    funext r
    by_cases hr : r = i.castSucc
    · subst r
      simp
    · simp [Function.update, hr]
  have hright :
      Function.update (fun r => j (x r)) i.castSucc
          (j (homogeneousStepCo α mm i * x i.castSucc)) =
        fun r => j ((Function.update x i.castSucc
          (homogeneousStepCo α mm i * x i.castSucc)) r) := by
    funext r
    by_cases hr : r = i.castSucc
    · subst r
      simp
    · simp [Function.update, hr]
  rw [hleft, hright] at hroute
  rw [eval_unpackPolynomial] at hroute
  simpa [linearReindexCoord] using hroute

/-- The source point after the first `i+1` coordinate scalings from Lemma 26. -/
def setInjectionScalePrefixPoint (α : H) (i : Fin (mm + 1))
    (x : Fin (mm + 2) → H) : Fin (mm + 2) → H :=
  fun r => if hri : (r : ℕ) ≤ (i : ℕ) then
    homogeneousStepCo α mm ⟨r, lt_of_le_of_lt hri i.isLt⟩ * x r
  else x r

/-- The first `i+1` scale stages of an exact family multiply exactly that prefix of source
coordinates, and evaluate the single normalized base node with cleared workspace. -/
theorem eval_exactSetInjectionScaleFold_prefix
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (i : Fin (mm + 1)) (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun r => j (x r)) u))
        (p (setInjectionNodeIndex (.scaleFold i))) =
      MvPolynomial.eval
        (packPoint (Sum.elim (fun r => j (setInjectionScalePrefixPoint α i x r)) 0))
        (p (setInjectionNodeIndex (.base : SetInjectionNode mm))) := by
  induction i using Fin.induction generalizing x u with
  | zero =>
      rw [eval_exactSetInjectionScaleFold j κ B α CA tag TH p hp 0 x u]
      have hpoint :
          Function.update x (0 : Fin (mm + 1)).castSucc
              (homogeneousStepCo α mm 0 * x (0 : Fin (mm + 1)).castSucc) =
            setInjectionScalePrefixPoint α 0 x := by
        funext r
        by_cases hr : r = 0
        · subst r
          simp [setInjectionScalePrefixPoint]
        · simp [setInjectionScalePrefixPoint, Function.update, hr]
      rw [hpoint]
      simp [setInjectionScaleParent]
  | succ i ih =>
      rw [eval_exactSetInjectionScaleFold j κ B α CA tag TH p hp i.succ x u]
      change MvPolynomial.eval _
          (p (setInjectionNodeIndex (.scaleFold i.castSucc))) = _
      rw [ih (Function.update x i.succ.castSucc
        (homogeneousStepCo α mm i.succ * x i.succ.castSucc)) 0]
      have hpoint :
          setInjectionScalePrefixPoint α i.castSucc
              (Function.update x i.succ.castSucc
                (homogeneousStepCo α mm i.succ * x i.succ.castSucc)) =
            setInjectionScalePrefixPoint α i.succ x := by
        funext r
        by_cases hr : r = i.succ.castSucc
        · subst r
          have hleft : ¬((i.succ.castSucc : Fin (mm + 2)).val ≤ i.castSucc.val) := by
            simp
          have hright :
              (i.succ.castSucc : Fin (mm + 2)).val ≤ i.succ.val := by
            rfl
          simp only [setInjectionScalePrefixPoint, dite_eq_right hleft, dite_eq_left hright]
          have hidx :
              (⟨(i.succ.castSucc : Fin (mm + 2)).val,
                lt_of_le_of_lt hright i.succ.isLt⟩ : Fin (mm + 1)) = i.succ := by
            apply Fin.ext
            rfl
          rw [Function.update_self, hidx]
        · by_cases hri : (r : ℕ) ≤ (i : ℕ)
          · have hleft : (r : ℕ) ≤ (i.castSucc : Fin (mm + 1)) := hri
            have hright : (r : ℕ) ≤ (i.succ : Fin (mm + 1)) := by
              change (r : ℕ) ≤ (i : ℕ) + 1
              omega
            have hrUpdate : r ≠ i.succ.castSucc := hr
            simp only [setInjectionScalePrefixPoint, dite_eq_left hleft, dite_eq_left hright]
            rw [Function.update_of_ne hrUpdate]
          · have hleft : ¬((r : ℕ) ≤ (i.castSucc : Fin (mm + 1))) := hri
            have hright : ¬((r : ℕ) ≤ (i.succ : Fin (mm + 1))) := by
              intro h
              apply hr
              apply Fin.ext
              change (r : ℕ) = (i : ℕ) + 1
              change (r : ℕ) ≤ (i : ℕ) + 1 at h
              omega
            have hrUpdate : r ≠ i.succ.castSucc := hr
            simp only [setInjectionScalePrefixPoint, dite_eq_right hleft, dite_eq_right hright]
            rw [Function.update_of_ne hrUpdate]
      rw [hpoint]

/-- The canonical normalized base point carrying an assignment location and no selector or
binary workspace. -/
def setInjectionBasePoint (y : Fin (mm + 1) → H) : Fin (mm + 2 + e) → F :=
  packPoint (Sum.elim (Fin.lastCases 0 (fun i => j (y i))) 0)

/-- The assignment value recovered from the single normalized base slice of an arbitrary exact
local family. -/
def setInjectionRecoveredValue
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (y : Fin (mm + 1) → H) : F :=
  MvPolynomial.eval (setInjectionBasePoint (e := e) j y)
    (p (setInjectionNodeIndex (.base : SetInjectionNode mm)))

/-- Exactness of the normalization equation makes every base evaluation equal to the recovered
assignment value at its first `mm+1` source coordinates. -/
theorem eval_exactSetInjectionBase
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun r => j (x r)) u))
        (p (setInjectionNodeIndex (.base : SetInjectionNode mm))) =
      setInjectionRecoveredValue (e := e) j p (fun i => x i.castSucc) := by
  have hbase := hp .baseNormalize
  simp only [accessEquationTarget] at hbase
  rw [hbase]
  simp only [setInjectionLocalEquation, baseNormalizeLocalEquation]
  rw [eval_baseNormalizePolynomial]
  apply congrArg (fun z => MvPolynomial.eval z
    (p (setInjectionNodeIndex (.base : SetInjectionNode mm))))
  rw [baseNormalizePoint, unpackPoint_packPoint]
  apply congrArg packPoint
  funext z
  cases z with
  | inl r =>
      induction r using Fin.lastCases with
      | last => simp
      | cast i => simp [Function.update, Fin.castSucc_ne_last]
  | inr r => simp

/-- In any exact local family, the false access node is the recovered assignment evaluated at
the paper's false homogeneous-step source. -/
theorem eval_exactSetInjectionFalseAccess
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun r => j (x r)) u))
        (p (setInjectionNodeIndex (.falseAccess : SetInjectionNode mm))) =
      setInjectionRecoveredValue (e := e) j p
        ((rhoHomogeneousStep α mm false).mulVec x) := by
  have hfalse := hp .falseAccess
  simp only [accessEquationTarget] at hfalse
  rw [hfalse]
  simp only [setInjectionLocalEquation, renameLocalEquation]
  rw [eval_packPolynomial, MvPolynomial.eval_rename, eval_unpackPolynomial,
    unpackPoint_packPoint]
  let x' : Fin (mm + 2) → H := fun r =>
    x (Fin.lastCases (Fin.last (mm + 1))
      (fun k : Fin (mm + 1) => stepSrc mm k) r)
  have hpoint :
      (Sum.elim (fun i => j (x i)) u) ∘ falseAccessRename mm e =
        Sum.elim (fun i => j (x' i)) u := by
    funext z
    cases z with
    | inl r =>
        induction r using Fin.lastCases with
        | last => simp [falseAccessRename, x']
        | cast k => simp [falseAccessRename, x']
    | inr r => rfl
  rw [hpoint,
    eval_exactSetInjectionScaleFold_prefix j κ B α CA tag TH p hp (Fin.last mm) x' u,
    eval_exactSetInjectionBase j κ B α CA tag TH p hp
      (setInjectionScalePrefixPoint α (Fin.last mm) x') 0]
  apply congrArg (setInjectionRecoveredValue (e := e) j p)
  rw [rhoHomogeneousStep, Matrix.add_mulVec, scaledSelect_mulVec, scaledSelect_mulVec]
  funext i
  simp only [Pi.add_apply, Bool.false_eq_true, false_and, ite_false, zero_mul, add_zero]
  simp [setInjectionScalePrefixPoint, x']
  omega

/-- The controlled source-coordinate shear turns the false homogeneous step into the true one. -/
theorem rhoHomogeneousStep_false_shear (x : Fin (mm + 2) → H) :
    (rhoHomogeneousStep α mm false).mulVec
        (Function.update x 0 (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) =
      (rhoHomogeneousStep α mm true).mulVec x := by
  rw [rhoHomogeneousStep, rhoHomogeneousStep]
  simp only [Matrix.add_mulVec, scaledSelect_mulVec]
  funext i
  by_cases hi : (i : ℕ) + 1 = mm
  · have hsrc : stepSrc mm i = 0 := by
      simp [stepSrc, hi]
      omega
    simp [homogeneousStepCo, hi, hsrc, Function.update]
    by_cases hα : α = 0
    · simp [hα]
    · field_simp
  · have hsrc : stepSrc mm i ≠ 0 := by
      intro hzero
      have hv := congrArg (fun z : Fin (mm + 2) => z.val) hzero
      by_cases him : (i : ℕ) = mm
      · simp [stepSrc, him] at hv
        exact NeZero.ne mm hv
      · simp [stepSrc, him, hi] at hv
    simp [homogeneousStepCo, hi, Function.update, hsrc]

/-- In any exact local family, the controlled binary shear node is the recovered assignment
evaluated at the paper's true homogeneous-step source. -/
theorem eval_exactSetInjectionTrueAccess
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun r => j (x r)) u))
        (p (setInjectionNodeIndex (.trueFold : SetInjectionNode mm))) =
      setInjectionRecoveredValue (e := e) j p
        ((rhoHomogeneousStep α mm true).mulVec x) := by
  have hfold := hp .trueFold
  have hcontrolled := hp .trueControlled
  have hunfold := hp .trueUnfold
  simp only [accessEquationTarget] at hfold hcontrolled hunfold
  rw [hfold]
  simp only [setInjectionLocalEquation, foldLocalEquation]
  rw [hcontrolled]
  simp only [setInjectionLocalEquation, controlledWorkspaceLocalEquation]
  rw [unpackPolynomial_packPolynomial, hunfold]
  simp only [setInjectionLocalEquation, unfoldLocalEquation]
  rw [unpackPolynomial_packPolynomial, eval_packPolynomial]
  rw [unpackPoint_packPoint]
  change MvPolynomial.eval (Sum.elim (fun r => j (x r)) u)
      (controlledReindexCoord j κ (basisBits B) 0 ⟨mm, by omega⟩ 1
        (trueOffset B α)
        (unpackPolynomial
          (p (setInjectionNodeIndex (.falseAccess : SetInjectionNode mm))))) = _
  have htc : (0 : Fin (mm + 2)) ≠ ⟨mm, by omega⟩ := by
    intro h
    have hzero : (0 : ℕ) = mm := congrArg Fin.val h
    exact (NeZero.ne mm) hzero.symm
  have hroute : ∀ a b : H,
      (fun i => ((1 : Matrix (Fin e) (Fin e) (ZMod 2)).mulVec (basisBits B a)) i +
        trueOffset B α b i) = basisBits B (a + α⁻¹ * b) := by
    intro a b
    rw [Matrix.one_mulVec]
    funext i
    change basisBits B a i + basisBits B (α⁻¹ * b) i = basisBits B (a + α⁻¹ * b) i
    exact (congrFun (basisBits_add B a (α⁻¹ * b)) i).symm
  have hrouteEval := eval_controlledReindexCoord j κ (basisBits B)
    0 ⟨mm, by omega⟩ htc 1 (trueOffset B α)
    (fun a b => a + α⁻¹ * b) hroute
    (unpackPolynomial
      (p (setInjectionNodeIndex (.falseAccess : SetInjectionNode mm))))
    (fun i => j (x i)) (x 0) (x ⟨mm, by omega⟩) u (by rfl) (by rfl)
  have hpoint :
      Function.update (fun i => j (x i)) 0 (j (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) =
        fun i => j ((Function.update x 0
          (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) i) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Function.update, hi]
  rw [hpoint, eval_unpackPolynomial] at hrouteEval
  rw [hrouteEval, eval_exactSetInjectionFalseAccess j κ B α CA tag TH p hp
    (Function.update x 0 (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) 0]
  rw [rhoHomogeneousStep_false_shear α x]

/-- The converse direction of the Lemma 26 amplification chain for an arbitrary exact family:
zero at the final amplified node forces the original residual to vanish on the injected source
grid. -/
theorem exactSetInjectionResidual_vanishesOn
    (hHF : Fintype.card H < Fintype.card F)
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (hfinal : p (setInjectionNodeIndex
      (.amplify (Fin.last (mm + 1)) : SetInjectionNode mm)) = 0) :
    ∀ x ∈ Fintype.piFinset (setInjectionAmplifyGrid (j := j) (e := e) 0),
      MvPolynomial.eval x
        (unpackPolynomial
          (p (setInjectionNodeIndex (.residual : SetInjectionNode mm)))) = 0 := by
  have hstage : ∀ i : Fin (mm + 2),
      (∀ x ∈ Fintype.piFinset
          (setInjectionAmplifyGrid (j := j) (e := e) ((i : ℕ) + 1)),
        MvPolynomial.eval x
          (unpackPolynomial
            (p (setInjectionNodeIndex (.amplify i : SetInjectionNode mm)))) = 0) →
      ∀ x ∈ Fintype.piFinset (setInjectionAmplifyGrid (j := j) (e := e) 0),
        MvPolynomial.eval x
          (unpackPolynomial
            (p (setInjectionNodeIndex (.residual : SetInjectionNode mm)))) = 0 := by
    intro i
    induction i using Fin.induction with
    | zero =>
        intro hzero
        have heq := hp (.amplify 0)
        simp only [accessEquationTarget] at heq
        rw [heq] at hzero
        simp only [setInjectionLocalEquation, zeroAmplifyLocalEquation,
          unpackPolynomial_packPolynomial] at hzero
        change ∀ x ∈ Fintype.piFinset
            (setInjectionAmplifyGrid (j := j) (e := e) 1),
          MvPolynomial.eval x
            (sourceZeroAmplifyRule (H := H) j 0
              (unpackPolynomial
                (p (setInjectionNodeIndex (.residual : SetInjectionNode mm))))) = 0 at hzero
        have hGi :
            setInjectionAmplifyGrid (j := j) (e := e) 0 (Sum.inl (0 : Fin (mm + 2))) =
              imageGrid j := by
          simp [setInjectionAmplifyGrid]
        have hamp := sourceZeroAmplifyRule_vanishesOn_iff
          (H := H) (F := F) (n := mm + 2) (e := e) j (0 : Fin (mm + 2)) hHF
          (setInjectionAmplifyGrid (j := j) (e := e) 0) hGi
          (unpackPolynomial (p (setInjectionNodeIndex
            (.residual : SetInjectionNode mm))))
        have hupdate := setInjectionAmplifyGrid_update
          (H := H) (F := F) (mm := mm) (j := j) (e := e) 0 (by omega)
        have hcoord : (⟨0, by omega⟩ : Fin (mm + 2)) = 0 := by
          apply Fin.ext
          rfl
        rw [hcoord] at hupdate
        rw [hupdate] at hamp
        exact hamp.1 hzero
    | succ i ih =>
        intro hsucc
        have heq := hp (.amplify i.succ)
        simp only [accessEquationTarget] at heq
        rw [heq] at hsucc
        simp only [setInjectionLocalEquation, zeroAmplifyLocalEquation,
          unpackPolynomial_packPolynomial] at hsucc
        change ∀ x ∈ Fintype.piFinset
            (setInjectionAmplifyGrid (j := j) (e := e) ((i : ℕ) + 2)),
          MvPolynomial.eval x
            (sourceZeroAmplifyRule (H := H) j i.succ
              (unpackPolynomial
                (p (setInjectionNodeIndex
                  (.amplify i.castSucc : SetInjectionNode mm))))) = 0 at hsucc
        have hGi : setInjectionAmplifyGrid (j := j) (e := e) ((i : ℕ) + 1)
            (Sum.inl i.succ) = imageGrid j := by
          simp [setInjectionAmplifyGrid]
        have hamp := sourceZeroAmplifyRule_vanishesOn_iff j i.succ hHF
          (setInjectionAmplifyGrid (j := j) (e := e) ((i : ℕ) + 1)) hGi
          (unpackPolynomial
            (p (setInjectionNodeIndex (.amplify i.castSucc : SetInjectionNode mm))))
        have hk : (i : ℕ) + 1 < mm + 2 := by omega
        have hupdate := setInjectionAmplifyGrid_update (j := j) (e := e)
          ((i : ℕ) + 1) hk
        have hcoord : (⟨(i : ℕ) + 1, hk⟩ : Fin (mm + 2)) = i.succ := by
          apply Fin.ext
          rfl
        rw [hcoord] at hupdate
        rw [hupdate] at hamp
        have hparent := hamp.1 hsucc
        exact ih hparent
  apply hstage (Fin.last (mm + 1))
  intro x hx
  rw [hfinal, unpackPolynomial]
  simp

/-- The seven arguments of the rebuilt constraint predicate obtained from an arbitrary exact
family and its normalized recovered assignment. -/
def setInjectionRecoveredArgs
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (x : Fin (mm + 2) → H) : Fin 7 → F :=
  let I := colorAPPrimeInstance TH tag CA α 0
  Fin.cons (j (I.T ((I.rho 0).mulVec x)))
    (Fin.snoc (fun i : Fin 5 =>
      setInjectionRecoveredValue (e := e) j p ((I.rho i).mulVec x))
      (j (I.rhoEval x)))

/-- Evaluation of the exact residual equation is the rebuilt APPrime predicate on the recovered
seven-argument vector. -/
theorem eval_exactSetInjectionResidual
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun r => j (x r)) u))
        (p (setInjectionNodeIndex (.residual : SetInjectionNode mm))) =
      MvPolynomial.eval (setInjectionRecoveredArgs j α CA tag TH p x)
        (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA)) := by
  have hres := hp .residual
  simp only [accessEquationTarget] at hres
  change p (setInjectionNodeIndex (.residual : SetInjectionNode mm)) =
      concreteResidualPolynomial
        (setInjectionNodeIndex (.base : SetInjectionNode mm))
        (setInjectionNodeIndex (.falseAccess : SetInjectionNode mm))
        (setInjectionNodeIndex (.trueFold : SetInjectionNode mm))
        (setInjectionThat j TH)
        (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA))
        (Fin.last (mm + 1)) p at hres
  rw [hres, eval_concreteResidualPolynomial]
  apply congrArg (fun v => MvPolynomial.eval v
    (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA)))
  simp only [setInjectionRecoveredArgs]
  rw [Fin.cons_inj, Fin.snoc_inj]
  refine ⟨?_, ?_, ?_⟩
  · rw [setInjectionThat, eval_packPolynomial, MvPolynomial.eval_rename]
    have hpoint :
        unpackPoint (packPoint (Sum.elim (fun i => j (x i)) u)) ∘
            (fun i : Fin (mm + 1) => Sum.inl i.castSucc) =
          fun i => j (x i.castSucc) := by
      funext i
      simp [unpackPoint, packPoint]
    rw [hpoint, eval_imageGridExtend]
    simp [colorAPPrimeInstance, rhoProj_mulVec]
  · funext q
    fin_cases q
    · simpa [concreteAccessNode, colorAPPrimeInstance, rhoProj_mulVec] using
        eval_exactSetInjectionBase j κ B α CA tag TH p hp x u
    · simpa [concreteAccessNode, colorAPPrimeInstance] using
        eval_exactSetInjectionFalseAccess j κ B α CA tag TH p hp x u
    · simpa [concreteAccessNode, colorAPPrimeInstance] using
        eval_exactSetInjectionTrueAccess j κ B α CA tag TH p hp x u
    · simpa [concreteAccessNode, colorAPPrimeInstance, rhoProj_mulVec] using
        eval_exactSetInjectionBase j κ B α CA tag TH p hp x u
    · simpa [concreteAccessNode, colorAPPrimeInstance, rhoProj_mulVec] using
        eval_exactSetInjectionBase j κ B α CA tag TH p hp x u
  · simp [packPoint, APPrimeInstance.rhoEval, colorAPPrimeInstance,
      rhoTag_dotProduct]

/-- Final amplified zero and exact local equations force the rebuilt APPrime predicate to vanish
at every injected source point. -/
theorem exactSetInjectionPredicate_zero
    (hHF : Fintype.card H < Fintype.card F)
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (hfinal : p (setInjectionNodeIndex
      (.amplify (Fin.last (mm + 1)) : SetInjectionNode mm)) = 0) :
    ∀ x : Fin (mm + 2) → H,
      MvPolynomial.eval (setInjectionRecoveredArgs j α CA tag TH p x)
        (apPrimePsi (fun i => j (tag i))
          (reencodeColorArithmetization j CA)) = 0 := by
  have hvanish := exactSetInjectionResidual_vanishesOn j κ B α hHF CA tag TH p hp hfinal
  intro x
  let xu : Fin (mm + 2) ⊕ Fin e → F := Sum.elim (fun r => j (x r)) 0
  have hxmem : xu ∈ Fintype.piFinset
      (setInjectionAmplifyGrid (j := j) (e := e) 0) := by
    rw [Fintype.mem_piFinset]
    intro z
    cases z with
    | inl r => simp [xu, setInjectionAmplifyGrid, mem_imageGrid]
    | inr r => simp [xu, setInjectionAmplifyGrid]
  have hzero := hvanish xu hxmem
  rw [eval_unpackPolynomial] at hzero
  rw [show packPoint xu = packPoint (Sum.elim (fun r => j (x r)) 0) by rfl,
    eval_exactSetInjectionResidual j κ B α CA tag TH p hp x 0] at hzero
  exact hzero

/-- The tag-3 membership branch of the rebuilt predicate forces every recovered assignment value
to be the injected encoding of a genuine `C₂` color. -/
theorem exactSetInjectionRecoveredValue_mem
    (hHF : Fintype.card H < Fintype.card F)
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (htag : Function.Injective tag)
    (TH : (Fin (mm + 1) → H) → H)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (hfinal : p (setInjectionNodeIndex
      (.amplify (Fin.last (mm + 1)) : SetInjectionNode mm)) = 0)
    (y : Fin (mm + 1) → H) :
    setInjectionRecoveredValue (e := e) j p y ∈
      Set.range (fun c => j (CA.emb₂ c)) := by
  let x : Fin (mm + 2) → H := Fin.snoc y (tag 2)
  let v : Fin 7 → F := setInjectionRecoveredArgs j α CA tag TH p x
  let CAF := reencodeColorArithmetization j CA
  have hzero : MvPolynomial.eval v
      (apPrimePsi (fun i => j (tag i)) CAF) = 0 := by
    exact exactSetInjectionPredicate_zero j κ B α hHF CA tag TH p hp hfinal x
  have hv6 : v 6 = j (tag 2) := by
    change (setInjectionRecoveredArgs j α CA tag TH p x) (Fin.last 6) = j (tag 2)
    simp only [setInjectionRecoveredArgs, Fin.cons_last, Fin.snoc_last]
    rw [APPrimeInstance.rhoEval, colorAPPrimeInstance_rhoLast,
      rhoTag_dotProduct]
    simp [x]
  have hbranch : apPrimeBranch CAF v 2 = 0 := by
    rw [← eval_apPrimePsi_tag (fun i => j (tag i))
      (j.injective.comp htag) CAF v 2 hv6]
    exact hzero
  have hv1 : v 1 = setInjectionRecoveredValue (e := e) j p y := by
    simp [v, setInjectionRecoveredArgs, colorAPPrimeInstance, rhoProj_mulVec, x]
  have hφ₃ : MvPolynomial.eval
      ![setInjectionRecoveredValue (e := e) j p y] CAF.φ₃ = 0 := by
    change MvPolynomial.eval ![v 1] CAF.φ₃ = 0 at hbranch
    simpa only [hv1] using hbranch
  simpa [CAF, reencodeColorArithmetization] using (CAF.φ₃_spec _).1 hφ₃

/-- Soundness of the set-injection constraint system: an exact family with zero final node
recovers a genuine `H`-valued satisfying assignment for the concrete APPrime instance. -/
theorem exactSetInjection_accepts
    (hHF : Fintype.card H < Fintype.card F)
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (htag : Function.Injective tag)
    (TH : (Fin (mm + 1) → H) → H)
    (hTH : ∀ y, TH y ∈ Set.range CA.emb₁)
    (p : Fin (Fintype.card (SetInjectionNode mm)) →
      MvPolynomial (Fin (mm + 2 + e)) F)
    (hp : ∀ q : SetInjectionEquation mm,
      p (setInjectionNodeIndex (accessEquationTarget q)) =
        (setInjectionLocalEquation (j := j) (κ := κ) (B := B) (α := α)
          CA tag TH q).rhsPolynomial p)
    (hfinal : p (setInjectionNodeIndex
      (.amplify (Fin.last (mm + 1)) : SetInjectionNode mm)) = 0) :
    (colorAPPrimeInstance TH tag CA α 0).Accepts := by
  classical
  let AF : (Fin (mm + 1) → H) → F :=
    setInjectionRecoveredValue (e := e) j p
  have hAFmem (y : Fin (mm + 1) → H) :
      AF y ∈ Set.range (fun c => j (CA.emb₂ c)) := by
    exact exactSetInjectionRecoveredValue_mem j κ B α hHF CA tag htag TH p hp hfinal y
  let AC : (Fin (mm + 1) → H) → P.C₂ := fun y => Classical.choose (hAFmem y)
  have hAC (y : Fin (mm + 1) → H) : j (CA.emb₂ (AC y)) = AF y := by
    exact Classical.choose_spec (hAFmem y)
  let TC : (Fin (mm + 1) → H) → P.C₁ := fun y => Classical.choose (hTH y)
  have hTC (y : Fin (mm + 1) → H) : CA.emb₁ (TC y) = TH y := by
    exact Classical.choose_spec (hTH y)
  let AH : (Fin (mm + 1) → H) → H := fun y => CA.emb₂ (AC y)
  have hpred := exactSetInjectionPredicate_zero j κ B α hHF CA tag TH p hp hfinal
  refine ⟨AH, ?_⟩
  intro x
  let y : Fin (mm + 1) → H := fun i => x i.castSucc
  let s₀ : Fin (mm + 1) → H := homogeneousBlockSucc α y false
  let s₁ : Fin (mm + 1) → H := homogeneousBlockSucc α y true
  let vH : Fin 7 → H := (colorAPPrimeInstance TH tag CA α 0).args AH x
  have hr0 : (rhoProj H mm).mulVec x = y := by
    simpa [y] using rhoProj_mulVec x
  have hrFalse : (rhoHomogeneousStep α mm false).mulVec x = s₀ := by
    simpa [s₀, y] using rhoHomogeneousStep_mulVec α false x
  have hrTrue : (rhoHomogeneousStep α mm true).mulVec x = s₁ := by
    simpa [s₁, y] using rhoHomogeneousStep_mulVec α true x
  have hav0 : vH 0 = TH y := by
    simp [vH, APPrimeInstance.args, colorAPPrimeInstance, hr0]
  have hav1 : vH 1 = AH y := by
    simp [vH, APPrimeInstance.args, colorAPPrimeInstance, hr0]
  have hav2 : vH 2 = AH s₀ := by
    change AH (((colorAPPrimeInstance TH tag CA α 0).rho 1).mulVec x) = _
    rw [colorAPPrimeInstance_rho_one, hrFalse]
  have hav3 : vH 3 = AH s₁ := by
    change AH (((colorAPPrimeInstance TH tag CA α 0).rho 2).mulVec x) = _
    rw [colorAPPrimeInstance_rho_two, hrTrue]
  have hav4 : vH 4 = AH y := by
    change AH (((colorAPPrimeInstance TH tag CA α 0).rho 3).mulVec x) = _
    rw [colorAPPrimeInstance_rho_three, hr0]
  have hav5 : vH 5 = AH y := by
    change AH (((colorAPPrimeInstance TH tag CA α 0).rho 4).mulVec x) = _
    rw [colorAPPrimeInstance_rho_four, hr0]
  apply eval_apPrimePsi_eq_zero tag CA vH
  intro q
  fin_cases q
  · let x₀ : Fin (mm + 2) → H := Fin.snoc y (tag 0)
    let vF : Fin 7 → F := setInjectionRecoveredArgs j α CA tag TH p x₀
    let CAF := reencodeColorArithmetization j CA
    have hzeroF : MvPolynomial.eval vF
        (apPrimePsi (fun i => j (tag i)) CAF) = 0 := hpred x₀
    have hvF6 : vF 6 = j (tag 0) := by
      change (setInjectionRecoveredArgs j α CA tag TH p x₀) (Fin.last 6) = j (tag 0)
      simp only [setInjectionRecoveredArgs, Fin.cons_last, Fin.snoc_last]
      rw [APPrimeInstance.rhoEval, colorAPPrimeInstance_rhoLast,
        rhoTag_dotProduct]
      simp [x₀]
    have hbranchF : apPrimeBranch CAF vF 0 = 0 := by
      rw [← eval_apPrimePsi_tag (fun i => j (tag i))
        (j.injective.comp htag) CAF vF 0 hvF6]
      exact hzeroF
    have hr0F : (rhoProj H mm).mulVec x₀ = y := by
      simpa [x₀] using rhoProj_mulVec x₀
    have hrFalseF : (rhoHomogeneousStep α mm false).mulVec x₀ = s₀ := by
      simpa [s₀, x₀] using rhoHomogeneousStep_mulVec α false x₀
    have hrTrueF : (rhoHomogeneousStep α mm true).mulVec x₀ = s₁ := by
      simpa [s₁, x₀] using rhoHomogeneousStep_mulVec α true x₀
    have hvF0 : vF 0 = j (CA.emb₁ (TC y)) := by
      simp [vF, setInjectionRecoveredArgs, colorAPPrimeInstance, hr0F, hTC]
    have hvF1 : vF 1 = j (CA.emb₂ (AC y)) := by
      simp [vF, setInjectionRecoveredArgs, colorAPPrimeInstance, hr0F, AF, hAC]
    have hvF2 : vF 2 = j (CA.emb₂ (AC s₀)) := by
      change AF ((rhoHomogeneousStep α mm false).mulVec x₀) = j (CA.emb₂ (AC s₀))
      rw [hrFalseF]
      exact (hAC s₀).symm
    have hvF3 : vF 3 = j (CA.emb₂ (AC s₁)) := by
      change AF ((rhoHomogeneousStep α mm true).mulVec x₀) = j (CA.emb₂ (AC s₁))
      rw [hrTrueF]
      exact (hAC s₁).symm
    have hφF : MvPolynomial.eval
        ![j (CA.emb₁ (TC y)), j (CA.emb₂ (AC y)),
          j (CA.emb₂ (AC s₀)), j (CA.emb₂ (AC s₁))] CAF.φ₁ = 0 := by
      change MvPolynomial.eval ![vF 0, vF 1, vF 2, vF 3] CAF.φ₁ = 0 at hbranchF
      simpa only [hvF0, hvF1, hvF2, hvF3] using hbranchF
    have hlocal : P.varphi (TC y) (AC y) (AC s₀) (AC s₁) = 0 := by
      by_contra hne
      change MvPolynomial.eval
          ![CAF.emb₁ (TC y), CAF.emb₂ (AC y), CAF.emb₂ (AC s₀),
            CAF.emb₂ (AC s₁)] CAF.φ₁ = 0 at hφF
      rw [CAF.φ₁_spec, ite_eq_right hne] at hφF
      exact one_ne_zero hφF
    change MvPolynomial.eval ![vH 0, vH 1, vH 2, vH 3] CA.φ₁ = 0
    rw [hav0, hav1, hav2, hav3]
    change MvPolynomial.eval
      ![TH y, CA.emb₂ (AC y), CA.emb₂ (AC s₀), CA.emb₂ (AC s₁)] CA.φ₁ = 0
    rw [← hTC y, CA.φ₁_spec, ite_eq_left hlocal]
  · change MvPolynomial.eval ![vH 4, vH 5] CA.φ₂ = 0
    rw [hav4, hav5]
    exact (CA.φ₂_spec _ _).2 rfl
  · change MvPolynomial.eval ![vH 1] CA.φ₃ = 0
    rw [hav1]
    change MvPolynomial.eval ![CA.emb₂ (AC y)] CA.φ₃ = 0
    exact (CA.φ₃_spec _).2 ⟨AC y, rfl⟩
  · change MvPolynomial.eval ![vH 0] CA.φ₄ = 0
    rw [hav0]
    rw [← hTC y]
    exact (CA.φ₄_spec _).2 ⟨TC y, rfl⟩

/-! ### Evaluation of the genuine assignment accesses -/

theorem eval_setInjectionBaseRaw
    (A : (Fin (mm + 1) → H) → H)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (Sum.elim (fun i => j (x i)) u)
        (setInjectionBaseRaw (e := e) j A) =
      j (A (fun i => x i.castSucc)) := by
  rw [setInjectionBaseRaw, MvPolynomial.eval_rename]
  exact eval_imageGridExtend j _ _

/-- After the first `k` binary reindex stages, precisely the first `k` assignment coordinates
have been multiplied by their homogeneous-step coefficients.  This is the induction used by the
false-access node, not a pointwise interpolation of multiplication in the target field. -/
theorem eval_setInjectionScaleState
    (A : (Fin (mm + 1) → H) → H)
    (k : ℕ) (hk : k ≤ mm + 1) (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (Sum.elim (fun i => j (x i)) u)
        (setInjectionScaleState j κ B α A k) =
      j (A (fun i =>
        if (i : ℕ) < k then homogeneousStepCo α mm i * x i.castSucc
        else x i.castSucc)) := by
  induction k generalizing x u with
  | zero =>
      change MvPolynomial.eval (Sum.elim (fun i => j (x i)) u)
          (setInjectionBaseRaw j A) = _
      simpa using eval_setInjectionBaseRaw (e := e) j A x u
  | succ k ih =>
      let i : Fin (mm + 1) := ⟨k, by omega⟩
      rw [setInjectionScaleState_succ (j := j) (κ := κ) (B := B) (α := α) A i]
      have hmatrix : ∀ a,
          (scaleMatrix B α i).mulVec (basisBits B a) =
            basisBits B (homogeneousStepCo α mm i * a) := by
        intro a
        exact basisMatrix_mulVec_basisBits B
          (mulLinear (homogeneousStepCo α mm i)) a
      have hroute := eval_linearReindexCoord j κ (basisBits B) i.castSucc
        (scaleMatrix B α i) (fun a => homogeneousStepCo α mm i * a)
        hmatrix (setInjectionScaleState j κ B α A k)
        (fun r => j (x r)) (x i.castSucc) u
      have hleft :
          Function.update (fun r => j (x r)) i.castSucc (j (x i.castSucc)) =
            fun r => j (x r) := by
        funext r
        by_cases hr : r = i.castSucc
        · subst r
          simp
        · simp [Function.update, hr]
      have hright :
          Function.update (fun r => j (x r)) i.castSucc
              (j (homogeneousStepCo α mm i * x i.castSucc)) =
            fun r => j ((Function.update x i.castSucc
              (homogeneousStepCo α mm i * x i.castSucc)) r) := by
        funext r
        by_cases hr : r = i.castSucc
        · subst r
          simp
        · simp [Function.update, hr]
      rw [hleft, hright] at hroute
      rw [hroute, ih (by omega)
        (Function.update x i.castSucc
          (homogeneousStepCo α mm i * x i.castSucc)) 0]
      apply congrArg j
      apply congrArg A
      funext r
      by_cases hr : r = i
      · subst r
        simp [i]
      · have hcast : r.castSucc ≠ i.castSucc := by
          intro h
          apply hr
          apply Fin.ext
          exact congrArg (fun z : Fin (mm + 2) => z.val) h
        by_cases hrk : (r : ℕ) < k
        · have hrks : (r : ℕ) < k + 1 := by omega
          simp [hrk, hrks, Function.update, hcast]
        · have hrks : ¬((r : ℕ) < k + 1) := by
            intro h
            have heq : (r : ℕ) = k := by omega
            apply hr
            apply Fin.ext
            simpa [i] using heq
          simp [hrk, hrks, Function.update, hcast]

/-- The completed scale-and-rename chain is exactly the paper's false homogeneous access. -/
theorem eval_setInjectionFalseRaw
    (A : (Fin (mm + 1) → H) → H)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (Sum.elim (fun i => j (x i)) u)
        (setInjectionFalseRaw j κ B α A) =
      j (A ((rhoHomogeneousStep α mm false).mulVec x)) := by
  rw [setInjectionFalseRaw, MvPolynomial.eval_rename]
  let x' : Fin (mm + 2) → H := fun r =>
    x (Fin.lastCases (Fin.last (mm + 1))
      (fun k : Fin (mm + 1) => stepSrc mm k) r)
  have hpoint :
      (Sum.elim (fun i => j (x i)) u) ∘ falseAccessRename mm e =
        Sum.elim (fun i => j (x' i)) u := by
    funext z
    cases z with
    | inl r =>
        induction r using Fin.lastCases with
        | last => simp [falseAccessRename, x']
        | cast k => simp [falseAccessRename, x']
    | inr r => rfl
  rw [hpoint, eval_setInjectionScaleState j κ B α A (mm + 1) (by omega) x' u]
  apply congrArg j
  apply congrArg A
  rw [rhoHomogeneousStep, Matrix.add_mulVec, scaledSelect_mulVec, scaledSelect_mulVec]
  funext i
  simp only [Pi.add_apply, Bool.false_eq_true, false_and, ite_false, zero_mul, add_zero]
  simp [x']
  omega

/-- The controlled shear of the false access is exactly the paper's true homogeneous access. -/
theorem eval_setInjectionTrueRaw
    (A : (Fin (mm + 1) → H) → H)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (Sum.elim (fun i => j (x i)) u)
        (setInjectionTrueRaw j κ B α A) =
      j (A ((rhoHomogeneousStep α mm true).mulVec x)) := by
  have htc : (0 : Fin (mm + 2)) ≠ ⟨mm, by omega⟩ := by
    intro h
    have hzero : (0 : ℕ) = mm := congrArg Fin.val h
    exact (NeZero.ne mm) hzero.symm
  have hroute : ∀ a b : H,
      (fun i => ((1 : Matrix (Fin e) (Fin e) (ZMod 2)).mulVec (basisBits B a)) i +
        trueOffset B α b i) = basisBits B (a + α⁻¹ * b) := by
    intro a b
    rw [Matrix.one_mulVec]
    funext i
    change basisBits B a i + basisBits B (α⁻¹ * b) i = basisBits B (a + α⁻¹ * b) i
    exact (congrFun (basisBits_add B a (α⁻¹ * b)) i).symm
  change MvPolynomial.eval (Sum.elim (fun i => j (x i)) u)
      (controlledReindexCoord j κ (basisBits B) 0 ⟨mm, by omega⟩ 1
        (trueOffset B α) (setInjectionFalseRaw j κ B α A)) = _
  rw [eval_controlledReindexCoord j κ (basisBits B) 0 ⟨mm, by omega⟩ htc
    1 (trueOffset B α) (fun a b => a + α⁻¹ * b) hroute
    (setInjectionFalseRaw j κ B α A) (fun i => j (x i)) (x 0) (x ⟨mm, by omega⟩)
    u (by rfl) (by rfl)]
  have hpoint :
      Function.update (fun i => j (x i)) 0 (j (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) =
        fun i => j ((Function.update x 0
          (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) i) := by
    funext i
    by_cases hi : i = 0
    · subst i
      simp
    · simp [Function.update, hi]
  rw [hpoint, eval_setInjectionFalseRaw j κ B α A
    (Function.update x 0 (x 0 + α⁻¹ * x ⟨mm, by omega⟩)) 0]
  apply congrArg j
  apply congrArg A
  exact rhoHomogeneousStep_false_shear α x

theorem eval_setInjectionThat
    (TH : (Fin (mm + 1) → H) → H)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun i => j (x i)) u))
        (setInjectionThat (e := e) j TH) =
      j (TH (fun i => x i.castSucc)) := by
  rw [setInjectionThat, eval_packPolynomial, MvPolynomial.eval_rename]
  have hpoint :
      unpackPoint (packPoint (Sum.elim (fun i => j (x i)) u)) ∘
          (fun i : Fin (mm + 1) => Sum.inl i.castSucc) =
        fun i => j (x i.castSucc) := by
    funext i
    simp [unpackPoint, packPoint]
  rw [hpoint, eval_imageGridExtend]

/-- On the injected source grid, the concrete residual is the rebuilt seven-argument APPrime
predicate evaluated at the genuine projection and homogeneous accesses. -/
theorem eval_setInjectionResidual
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (TH A : (Fin (mm + 1) → H) → H)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun i => j (x i)) u))
        (setInjectionResidual j κ B α CA tag TH A) =
      MvPolynomial.eval
        (fun i => j ((colorAPPrimeInstance TH tag CA α 0).args A x i))
        (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA)) := by
  rw [setInjectionResidual_eq_concreteResidualPolynomial,
    eval_concreteResidualPolynomial]
  apply congrArg (fun v => MvPolynomial.eval v
    (apPrimePsi (fun i => j (tag i)) (reencodeColorArithmetization j CA)))
  change _ = j ∘ (colorAPPrimeInstance TH tag CA α 0).args A x
  rw [APPrimeInstance.args, Fin.comp_cons, Fin.comp_snoc]
  rw [Fin.cons_inj, Fin.snoc_inj]
  refine ⟨?_, ?_, ?_⟩
  · simpa [colorAPPrimeInstance, rhoProj_mulVec] using
      eval_setInjectionThat j TH x u
  · funext q
    fin_cases q <;>
      simp [concreteAccessNode, setInjectionPolynomialFamily_node,
        setInjectionNodePolynomial, eval_packPolynomial, eval_setInjectionBaseRaw,
        eval_setInjectionFalseRaw, eval_setInjectionTrueRaw, rhoProj_mulVec,
        colorAPPrimeInstance]
  · simp [packPoint, APPrimeInstance.rhoEval, colorAPPrimeInstance,
      rhoTag_dotProduct]

/-- A satisfying concrete APPrime assignment makes the rebuilt residual vanish on every injected
source point, for every value of the reusable binary workspace. -/
theorem eval_setInjectionResidual_eq_zero_of_satisfies
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (htag : Function.Injective tag)
    (TH A : (Fin (mm + 1) → H) → H)
    (hTH : ∀ y, TH y ∈ Set.range CA.emb₁)
    (hA : (colorAPPrimeInstance TH tag CA α 0).Satisfies A)
    (x : Fin (mm + 2) → H) (u : Fin e → F) :
    MvPolynomial.eval (packPoint (Sum.elim (fun i => j (x i)) u))
        (setInjectionResidual j κ B α CA tag TH A) = 0 := by
  let I := colorAPPrimeInstance TH tag CA α 0
  have hbranches (z : Fin (mm + 2) → H) :
      ∀ q : Fin 4, apPrimeBranch CA (I.args A z) q = 0 := by
    intro q
    let zq : Fin (mm + 2) → H := Function.update z (Fin.last (mm + 1)) (tag q)
    have htagq : I.args A zq (Fin.last 6) = tag q := by
      rw [APPrimeInstance.args, Fin.cons_last, Fin.snoc_last,
        APPrimeInstance.rhoEval]
      simp [I, colorAPPrimeInstance, rhoTag_dotProduct, zq]
    have hzero := hA zq
    change MvPolynomial.eval (I.args A zq) (apPrimePsi tag CA) = 0 at hzero
    rw [eval_apPrimePsi_tag tag htag CA (I.args A zq) q htagq] at hzero
    have hprefix : (fun i : Fin (mm + 1) => zq i.castSucc) =
        fun i => z i.castSucc := by
      funext i
      simp [zq, Function.update, Fin.castSucc_ne_last]
    have hproj : (rhoProj H mm).mulVec zq = (rhoProj H mm).mulVec z := by
      rw [rhoProj_mulVec, rhoProj_mulVec, hprefix]
    have hfalse : (rhoHomogeneousStep α mm false).mulVec zq =
        (rhoHomogeneousStep α mm false).mulVec z := by
      rw [rhoHomogeneousStep_mulVec, rhoHomogeneousStep_mulVec, hprefix]
    have htrue : (rhoHomogeneousStep α mm true).mulVec zq =
        (rhoHomogeneousStep α mm true).mulVec z := by
      rw [rhoHomogeneousStep_mulVec, rhoHomogeneousStep_mulVec, hprefix]
    have hrho (i : Fin 5) : (I.rho i).mulVec zq = (I.rho i).mulVec z := by
      fin_cases i
      · simpa [I, colorAPPrimeInstance] using hproj
      · simpa [I, colorAPPrimeInstance] using hfalse
      · simpa [I, colorAPPrimeInstance] using htrue
      · simpa [I, colorAPPrimeInstance] using hproj
      · simpa [I, colorAPPrimeInstance] using hproj
    have hargs : I.args A zq =
        Function.update (I.args A z) (Fin.last 6) (tag q) := by
      funext k
      fin_cases k
      · change I.T ((I.rho 0).mulVec zq) = I.T ((I.rho 0).mulVec z)
        rw [hrho]
      · change A ((I.rho 0).mulVec zq) = A ((I.rho 0).mulVec z)
        rw [hrho]
      · change A ((I.rho 1).mulVec zq) = A ((I.rho 1).mulVec z)
        rw [hrho]
      · change A ((I.rho 2).mulVec zq) = A ((I.rho 2).mulVec z)
        rw [hrho]
      · change A ((I.rho 3).mulVec zq) = A ((I.rho 3).mulVec z)
        rw [hrho]
      · change A ((I.rho 4).mulVec zq) = A ((I.rho 4).mulVec z)
        rw [hrho]
      · simpa [Function.update] using htagq
    have heq : apPrimeBranch CA (I.args A zq) q = apPrimeBranch CA (I.args A z) q := by
      rw [hargs]
      fin_cases q <;> simp [apPrimeBranch, Function.update]
    rwa [heq] at hzero
  have hAmem (y : Fin (mm + 1) → H) : A y ∈ Set.range CA.emb₂ := by
    let z : Fin (mm + 2) → H := Fin.snoc y (tag 2)
    have hmem := hbranches z 2
    change MvPolynomial.eval ![I.args A z 1] CA.φ₃ = 0 at hmem
    have harg : I.args A z 1 = A y := by
      simp [I, APPrimeInstance.args, colorAPPrimeInstance, rhoProj_mulVec, z]
    rw [harg] at hmem
    exact (CA.φ₃_spec _).1 hmem
  rw [eval_setInjectionResidual]
  apply eval_apPrimePsi_eq_zero
  apply reencode_apPrimeBranch_zero j CA (I.args A x)
  · simpa [I, APPrimeInstance.args, colorAPPrimeInstance, rhoProj_mulVec] using
      hTH (fun i => x i.castSucc)
  · intro i
    simpa [APPrimeInstance.args] using hAmem ((I.rho i).mulVec x)
  · exact hbranches x

/-- After all `mm+2` paper amplification rules, a satisfying assignment produces the literal
zero final-node polynomial.  The strict degree hypothesis is used only for the final
finite-field polynomial-identity step. -/
theorem setInjectionPolynomialFamily_final_eq_zero_of_satisfies
    (hHF : Fintype.card H < Fintype.card F)
    (CA : ColorArithmetization P H) (tag : Fin 4 → H)
    (htag : Function.Injective tag)
    (TH A : (Fin (mm + 1) → H) → H)
    (hTH : ∀ y, TH y ∈ Set.range CA.emb₁)
    (hA : (colorAPPrimeInstance TH tag CA α 0).Satisfies A)
    (hdeg : setInjectionNodeDegree mm e (Fintype.card H)
        ((reencodeColorArithmetization j CA).deg + 4) < Fintype.card F) :
    setInjectionPolynomialFamily j κ B α CA tag TH A
        (setInjectionNodeIndex
          (.amplify (Fin.last (mm + 1)) : SetInjectionNode mm)) = 0 := by
  rw [setInjectionPolynomialFamily_node]
  change setInjectionAmplifyState j κ B α CA tag TH A
    (((Fin.last (mm + 1) : Fin (mm + 2)) : ℕ) + 1) = 0
  rw [show ((Fin.last (mm + 1) : Fin (mm + 2)) : ℕ) + 1 = mm + 2 by simp]
  have hres : ∀ xu ∈ Fintype.piFinset
      (setInjectionAmplifyGrid (j := j) (e := e) 0),
      MvPolynomial.eval xu
        (unpackPolynomial (setInjectionResidual j κ B α CA tag TH A)) = 0 := by
    intro xu hxu
    have hxu' := Fintype.mem_piFinset.mp hxu
    have hxmem (i : Fin (mm + 2)) : xu (Sum.inl i) ∈ imageGrid j := by
      simpa [setInjectionAmplifyGrid] using hxu' (Sum.inl i)
    let xH : Fin (mm + 2) → H := fun i =>
      (imageGridEquiv j).symm ⟨xu (Sum.inl i), hxmem i⟩
    have hxj (i : Fin (mm + 2)) : j (xH i) = xu (Sum.inl i) := by
      exact congrArg Subtype.val
        ((imageGridEquiv j).apply_symm_apply ⟨xu (Sum.inl i), hxmem i⟩)
    let uF : Fin e → F := fun r => xu (Sum.inr r)
    have hpoint : xu = Sum.elim (fun i => j (xH i)) uF := by
      funext z
      cases z with
      | inl i => exact (hxj i).symm
      | inr r => rfl
    rw [hpoint, eval_unpackPolynomial]
    exact eval_setInjectionResidual_eq_zero_of_satisfies j κ B α CA tag htag TH A
      hTH hA xH uF
  have hall := (setInjectionAmplifyState_vanishesOn_iff j κ B α hHF
    CA tag TH A (mm + 2) le_rfl).2 hres
  apply eq_zero_of_forall_eval_eq_zero_of_totalDegree_lt
  · exact (totalDegree_setInjectionAmplifyState_le j κ B α CA tag TH A
      (mm + 2) le_rfl).trans_lt (lt_of_le_of_lt (by
        apply Nat.add_le_add_right
        exact le_max_right _ _) hdeg)
  · intro xF
    have hxmem : unpackPoint xF ∈ Fintype.piFinset
        (setInjectionAmplifyGrid (j := j) (e := e) (mm + 2)) := by
      rw [Fintype.mem_piFinset]
      intro z
      cases z <;> simp [setInjectionAmplifyGrid]
    have hz := hall (unpackPoint xF) hxmem
    rw [eval_unpackPolynomial, packPoint_unpackPoint] at hz
    exact hz

end ConcreteSystem

end


end PCP.HarshaSudan
