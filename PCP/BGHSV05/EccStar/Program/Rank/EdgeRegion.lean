import Codes.Spielman.StrongRankDigits
import PCP.BGHSV05.EccStar.Program.Rank.BooleanRegion

/-! Affine comparisons for a quotient case of the strong Tanner edge order. -/

namespace PCP.BGHSV05

noncomputable section

open scoped Classical BigOperators

attribute [local instance] affineInequalityDecidable

abbrev AffineForm := ℤ × ℤ × ℤ
abbrev AffineDigits := Fin 4 → AffineForm

def affineFormEval (f : AffineForm) (x y : ℤ) : ℤ := f.1 * x + f.2.1 * y + f.2.2

def affineComparisonRow (f g : AffineForm) (strict : Bool := false) : AffineInequality :=
  (f.1 - g.1, f.2.1 - g.2.1, g.2.2 - f.2.2 - if strict then 1 else 0)

theorem affineComparisonRow_spec (f g : AffineForm) (strict : Bool) (x y : ℤ) :
    affineInequalityHolds (affineComparisonRow f g strict) x y ↔
      if strict then affineFormEval f x y < affineFormEval g x y
      else affineFormEval f x y ≤ affineFormEval g x y := by
  cases strict <;> simp [affineInequalityHolds, affineComparisonRow, affineFormEval, sub_mul] <;> omega

def rankDigitsLess (a b : Fin 4 → ℤ) : Prop :=
  ∃ i, a i < b i ∧ ∀ j, j < i → a j = b j

def rankDigitsEq (a b : Fin 4 → ℤ) : Prop := ∀ i, a i = b i

abbrev EdgeRankAtom := Fin 4 ⊕ (Fin 3 × Fin 4 × Bool)

def edgeComparisonPair (a b low high : AffineDigits) : Fin 3 → AffineDigits × AffineDigits :=
  ![(a, b), (a, low), (b, high)]

def edgeRankAtomRow (m : ℤ) (a b low high : AffineDigits) (idx : EdgeRankAtom) : AffineInequality :=
  match idx with
  | .inl i => ![
      affineComparisonRow (0, 0, 0) (b 0),
      affineComparisonRow (b 0) (0, 0, m) true,
      affineComparisonRow (0, 0, 0) (b 1),
      affineComparisonRow (b 1) (0, 0, m) true] i
  | .inr (group, digit, reverse) =>
    let pair := edgeComparisonPair a b low high group
    if reverse then affineComparisonRow (pair.2 digit) (pair.1 digit)
    else affineComparisonRow (pair.1 digit) (pair.2 digit)

def edgeRankAccept (truth : EdgeRankAtom → Bool) : Bool :=
  let eq := fun (g : Fin 3) (i : Fin 4) =>
    truth (.inr (g, i, false)) = true ∧ truth (.inr (g, i, true)) = true
  let lt := fun g => ∃ i, truth (.inr (g, i, true)) = false ∧ ∀ j, j < i → eq g j
  decide ((∀ i : Fin 4, truth (.inl i) = true) ∧
    lt 0 ∧ (lt 1 ∨ (∀ i, eq 1 i) ∧ lt 2))

theorem edgeRankAccept_spec (m x y : ℤ) (a b low high : AffineDigits) :
    edgeRankAccept (fun atom => decide (affineInequalityHolds (edgeRankAtomRow m a b low high atom) x y)) = true ↔
      let A := fun i => affineFormEval (a i) x y
      let B := fun i => affineFormEval (b i) x y
      let L := fun i => affineFormEval (low i) x y
      let H := fun i => affineFormEval (high i) x y
      (0 ≤ B 0 ∧ B 0 < m ∧ 0 ≤ B 1 ∧ B 1 < m) ∧
        rankDigitsLess A B ∧ (rankDigitsLess A L ∨ rankDigitsEq A L ∧ rankDigitsLess B H) := by
  dsimp only [edgeRankAccept]
  rw [decide_eq_true_eq]
  have hguard :
      (∀ i : Fin 4, affineInequalityHolds (edgeRankAtomRow m a b low high (.inl i)) x y) ↔
        (0 ≤ affineFormEval (b 0) x y ∧ affineFormEval (b 0) x y < m ∧
          0 ≤ affineFormEval (b 1) x y ∧ affineFormEval (b 1) x y < m) := by
    simp [Fin.forall_fin_succ, edgeRankAtomRow, affineComparisonRow_spec, affineFormEval]
  have hcmp (g : Fin 3) (i : Fin 4) :
      (affineInequalityHolds (edgeRankAtomRow m a b low high (.inr (g, i, false))) x y ∧
        affineInequalityHolds (edgeRankAtomRow m a b low high (.inr (g, i, true))) x y) ↔
        affineFormEval ((edgeComparisonPair a b low high g).1 i) x y =
          affineFormEval ((edgeComparisonPair a b low high g).2 i) x y := by
    change (affineInequalityHolds (affineComparisonRow
      ((edgeComparisonPair a b low high g).1 i) ((edgeComparisonPair a b low high g).2 i)) x y ∧
      affineInequalityHolds (affineComparisonRow
      ((edgeComparisonPair a b low high g).2 i) ((edgeComparisonPair a b low high g).1 i)) x y) ↔ _
    simp only [affineComparisonRow_spec, Bool.false_eq_true, ↓reduceIte]
    exact le_antisymm_iff.symm
  have hlt (g : Fin 3) (i : Fin 4) :
      (¬ affineInequalityHolds (edgeRankAtomRow m a b low high (.inr (g, i, true))) x y) ↔
        affineFormEval ((edgeComparisonPair a b low high g).1 i) x y <
          affineFormEval ((edgeComparisonPair a b low high g).2 i) x y := by
    simp [edgeRankAtomRow, affineComparisonRow_spec]
  have hzero : edgeComparisonPair a b low high 0 = (a, b) := rfl
  have hone : edgeComparisonPair a b low high 1 = (a, low) := rfl
  have htwo : edgeComparisonPair a b low high 2 = (b, high) := rfl
  simp only [decide_eq_true_eq, decide_eq_false_iff_not, hguard, hcmp, hlt,
    hzero, hone, htwo, rankDigitsLess, rankDigitsEq]

theorem rankDigitsLess_fin4 (a b : Fin 4 → ℤ) :
    rankDigitsLess a b ↔
      a 0 < b 0 ∨ a 0 = b 0 ∧
        (a 1 < b 1 ∨ a 1 = b 1 ∧ (a 2 < b 2 ∨ a 2 = b 2 ∧ a 3 < b 3)) := by
  have h₀ : (∀ j : Fin 4, j < 0 → a j = b j) := by simp
  have h₁ : (∀ j : Fin 4, j < 1 → a j = b j) ↔ a 0 = b 0 := by
    simp
  have h₂ : (∀ j : Fin 4, j < 2 → a j = b j) ↔ a 0 = b 0 ∧ a 1 = b 1 := by
    simp [Fin.forall_fin_succ]
  have h₃ : (∀ j : Fin 4, j < 3 → a j = b j) ↔ a 0 = b 0 ∧ a 1 = b 1 ∧ a 2 = b 2 := by
    simp [Fin.forall_fin_succ]
  unfold rankDigitsLess
  have hfin (p : Fin 4 → Prop) : (∃ i, p i) ↔ p 0 ∨ p 1 ∨ p 2 ∨ p 3 := by
    simp [Fin.exists_fin_succ]
  rw [hfin]
  simp only [h₁, h₂, h₃]
  tauto

open Codes.Spielman PCP.DinurReingold

def strongRankVertexDigits {m : ℕ} (v : MGGLift.LVtx m × StrongFiber) : Fin 4 → ℤ :=
  ![(v.1.1.val : ℤ), (v.1.2.1.val : ℤ), (v.1.2.2.val : ℤ), (strongFiberKey v.2 : ℤ)]

theorem rankDigitsLess_strongVertexKey {m : ℕ} [NeZero m]
    (v w : MGGLift.LVtx m × StrongFiber) :
    rankDigitsLess (strongRankVertexDigits v) (strongRankVertexDigits w) ↔
      strongVertexKey m v < strongVertexKey m w := by
  rw [rankDigitsLess_fin4, strongVertexKey_lt_iff_digits]
  have h (v : MGGLift.LVtx m × StrongFiber) :
      strongRankVertexDigits v 0 = v.1.1.val ∧
      strongRankVertexDigits v 1 = v.1.2.1.val ∧
      strongRankVertexDigits v 2 = v.1.2.2.val ∧
      strongRankVertexDigits v 3 = strongFiberKey v.2 :=
    ⟨rfl, rfl, rfl, rfl⟩
  simp only [(h v).1, (h v).2.1, (h v).2.2.1, (h v).2.2.2, (h w).1, (h w).2.1,
    (h w).2.2.1, (h w).2.2.2, Nat.cast_lt, Nat.cast_inj]

theorem rankDigitsEq_strongVertexKey {m : ℕ} [NeZero m]
    (v w : MGGLift.LVtx m × StrongFiber) :
    rankDigitsEq (strongRankVertexDigits v) (strongRankVertexDigits w) ↔
      strongVertexKey m v = strongVertexKey m w := by
  constructor
  · intro h
    rcases lt_trichotomy (strongVertexKey m v) (strongVertexKey m w) with hv | he | hw
    · obtain ⟨i, hi, _⟩ := (rankDigitsLess_strongVertexKey v w).mpr hv
      exact False.elim ((ne_of_lt hi) (h i))
    · exact he
    · obtain ⟨i, hi, _⟩ := (rankDigitsLess_strongVertexKey w v).mpr hw
      exact False.elim ((ne_of_lt hi) (h i).symm)
  · intro h
    rw [strongVertexKey_injective m h]
    exact fun _ => rfl

def sourceAffineDigits (z fiber : ℤ) : AffineDigits :=
  ![(1, 0, 0), (0, 1, 0), (0, 0, z), (0, 0, fiber)]

def endpointAffineDigits (a b : AffineForm) (m qx qy z fiber : ℤ) : AffineDigits :=
  ![(a.1, a.2.1, a.2.2 - qx * m), (b.1, b.2.1, b.2.2 - qy * m),
    (0, 0, z), (0, 0, fiber)]

def constantAffineDigits (digits : Fin 4 → ℤ) : AffineDigits :=
  fun i => (0, 0, digits i)

theorem sourceAffineDigits_eq {m : ℕ} (x y : ZMod m) (z : ZMod 5) (fiber : StrongFiber) :
    (fun i => affineFormEval (sourceAffineDigits z.val (strongFiberKey fiber) i) x.val y.val) =
      strongRankVertexDigits ((x, y, z), fiber) := by
  funext i
  fin_cases i <;> simp [sourceAffineDigits, affineFormEval, strongRankVertexDigits]

theorem constantAffineDigits_eq (digits : Fin 4 → ℤ) (x y : ℤ) :
    (fun i => affineFormEval (constantAffineDigits digits i) x y) = digits := by
  funext i
  simp [constantAffineDigits, affineFormEval]

theorem endpointAffineDigits_first (a b : AffineForm) (m qx qy z fiber x y : ℤ) :
    affineFormEval (endpointAffineDigits a b m qx qy z fiber 0) x y =
      affineFormEval a x y - qx * m := by
  change a.1 * x + a.2.1 * y + (a.2.2 - qx * m) = _
  unfold affineFormEval
  ring

theorem endpointAffineDigits_second (a b : AffineForm) (m qx qy z fiber x y : ℤ) :
    affineFormEval (endpointAffineDigits a b m qx qy z fiber 1) x y =
      affineFormEval b x y - qy * m := by
  change b.1 * x + b.2.1 * y + (b.2.2 - qy * m) = _
  unfold affineFormEval
  ring

theorem affineCoordinate_of_residue {m : ℕ} [NeZero m] (a : AffineForm)
    (q : ℤ) (x y : ZMod m) (h₀ : 0 ≤ affineFormEval a x.val y.val - q * m)
    (hm : affineFormEval a x.val y.val - q * m < m) :
    affineFormEval a x.val y.val - q * m = ((a.1 * x + a.2.1 * y + a.2.2 : ZMod m).val : ℤ) := by
  rw [strongAffineRow_val]
  change _ = affineFormEval a x.val y.val % m
  rw [← Int.sub_mul_emod_self_right (affineFormEval a x.val y.val) q (m : ℤ), Int.emod_eq_of_lt h₀ hm]

theorem endpointAffineDigits_eq {m : ℕ} [NeZero m] (a b : AffineForm)
    (qx qy : ℤ) (x y : ZMod m) (z shift : ZMod 5) (fiber : StrongFiber)
    (hx₀ : 0 ≤ affineFormEval a x.val y.val - qx * m)
    (hx₁ : affineFormEval a x.val y.val - qx * m < m)
    (hy₀ : 0 ≤ affineFormEval b x.val y.val - qy * m)
    (hy₁ : affineFormEval b x.val y.val - qy * m < m) :
    (fun i => affineFormEval
      (endpointAffineDigits a b m qx qy (z + shift).val (strongFiberKey fiber) i) x.val y.val) =
      strongRankVertexDigits (strongAffineAction a b shift (x, y, z), fiber) := by
  funext i
  fin_cases i
  · change affineFormEval (endpointAffineDigits a b m qx qy (z + shift).val
      (strongFiberKey fiber) 0) x.val y.val = _
    rw [endpointAffineDigits_first]
    exact affineCoordinate_of_residue a qx x y hx₀ hx₁
  · change affineFormEval (endpointAffineDigits a b m qx qy (z + shift).val
      (strongFiberKey fiber) 1) x.val y.val = _
    rw [endpointAffineDigits_second]
    exact affineCoordinate_of_residue b qy x y hy₀ hy₁
  · change affineFormEval (0, 0, (z + shift).val) x.val y.val = ((z + shift).val : ℤ)
    simp [affineFormEval]
  · change affineFormEval (0, 0, strongFiberKey fiber) x.val y.val = (strongFiberKey fiber : ℤ)
    simp [affineFormEval]

def strongRankCaseRows (a b : AffineForm) (m qx qy sz sf tz tf : ℤ)
    (low high : Fin 4 → ℤ) : EdgeRankAtom → AffineInequality :=
  edgeRankAtomRow m (sourceAffineDigits sz sf) (endpointAffineDigits a b m qx qy tz tf)
    (constantAffineDigits low) (constantAffineDigits high)

theorem strongRankCaseRows_slopes (a b : AffineForm) (m qx qy sz sf tz tf : ℤ)
    (low high : Fin 4 → ℤ) (atom : EdgeRankAtom) :
    let runtime := strongRankCaseRows a b m qx qy sz sf tz tf low high atom
    let fixed := strongRankCaseRows a b 0 0 0 0 0 0 0 (fun _ => 0) (fun _ => 0) atom
    (runtime.1, runtime.2.1) = (fixed.1, fixed.2.1) := by
  rcases atom with i | ⟨g, i, reverse⟩
  · fin_cases i <;> rfl
  · fin_cases g <;> fin_cases i <;> cases reverse <;> rfl

def strongRankCaseStride (a b : AffineForm) : ℤ :=
  affineFamilyStride (strongRankCaseRows a b 0 0 0 0 0 0 0 (fun _ => 0) (fun _ => 0))

def strongRankCaseDoubleCount (a b : AffineForm) (m qx qy sz sf tz tf : ℤ)
    (low high : Fin 4 → ℤ) : ℤ :=
  affineFamilyDoubleCount (strongRankCaseStride a b)
    (strongRankCaseRows a b m qx qy sz sf tz tf low high) edgeRankAccept
    (0, m - 1) (0, m - 1)

/-- A compact sum for the points surviving one endpoint quotient case. Its stride is
fixed by the word's slopes and is independent of all runtime digits. -/
theorem strongRankCaseDoubleCount_eq (a b : AffineForm) (m qx qy sz sf tz tf : ℤ)
    (low high : Fin 4 → ℤ) :
    strongRankCaseDoubleCount a b m qx qy sz sf tz tf low high =
      2 * (((Finset.Icc 0 (m - 1)).product (Finset.Icc 0 (m - 1)) |>.filter
        (fun p => edgeRankAccept (fun atom => decide
          (affineInequalityHolds (strongRankCaseRows a b m qx qy sz sf tz tf low high atom) p.1 p.2)))).card : ℤ) := by
  let family := strongRankCaseRows a b m qx qy sz sf tz tf low high
  let fixed := strongRankCaseRows a b 0 0 0 0 0 0 0 (fun _ => 0) (fun _ => 0)
  have hdiv (atom : EdgeRankAtom) :
      (family atom).2.1 ∣ strongRankCaseStride a b ∨ (family atom).2.1 = 0 := by
    have h : (family atom).2.1 = (fixed atom).2.1 :=
      congrArg Prod.snd (strongRankCaseRows_slopes a b m qx qy sz sf tz tf low high atom)
    rw [h]
    exact affineFamilyStride_dvd fixed atom
  exact affineFamilyDoubleCount_eq (strongRankCaseStride a b) (affineFamilyStride_pos fixed)
    family edgeRankAccept (0, m - 1) (0, m - 1) hdiv

def strongRankQuotientAccept {m : ℕ} (a b : AffineForm) (qx qy : ℤ)
    (z shift : ZMod 5) (sourceFiber targetFiber : StrongFiber)
    (low high : MGGLift.LVtx m × StrongFiber) (x y : ZMod m) : Bool :=
  edgeRankAccept (fun atom => decide
    (affineInequalityHolds (strongRankCaseRows a b m qx qy z.val (strongFiberKey sourceFiber)
      (z + shift).val (strongFiberKey targetFiber)
      (strongRankVertexDigits low) (strongRankVertexDigits high) atom) x.val y.val))

theorem strongRankQuotientAccept_spec {m : ℕ} [NeZero m] (a b : AffineForm) (qx qy : ℤ)
    (z shift : ZMod 5) (sourceFiber targetFiber : StrongFiber)
    (low high : MGGLift.LVtx m × StrongFiber) (x y : ZMod m) :
    strongRankQuotientAccept a b qx qy z shift sourceFiber targetFiber low high x y = true ↔
      let rx := affineFormEval a x.val y.val - qx * m
      let ry := affineFormEval b x.val y.val - qy * m
      let keyA := strongVertexKey m ((x, y, z), sourceFiber)
      let keyB := strongVertexKey m (strongAffineAction a b shift (x, y, z), targetFiber)
      (0 ≤ rx ∧ rx < m ∧ 0 ≤ ry ∧ ry < m) ∧ keyA < keyB ∧
        strongEdgeKeyRadix m * keyA + keyB <
          strongEdgeKeyRadix m * strongVertexKey m low + strongVertexKey m high := by
  unfold strongRankQuotientAccept strongRankCaseRows
  rw [edgeRankAccept_spec]
  dsimp only
  rw [endpointAffineDigits_first, endpointAffineDigits_second]
  rw [mul_add_lt_iff_digits (strongVertexKey_lt_edgeRadix m
    (strongAffineAction a b shift (x, y, z), targetFiber)) (strongVertexKey_lt_edgeRadix m high)]
  constructor <;> rintro ⟨⟨hx₀, hx₁, hy₀, hy₁⟩, h⟩
  all_goals
    refine ⟨⟨hx₀, hx₁, hy₀, hy₁⟩, ?_⟩
  · rw [sourceAffineDigits_eq, endpointAffineDigits_eq a b qx qy x y z shift
      targetFiber hx₀ hx₁ hy₀ hy₁, constantAffineDigits_eq, constantAffineDigits_eq] at h
    simpa only [rankDigitsLess_strongVertexKey, rankDigitsEq_strongVertexKey] using h
  · rw [sourceAffineDigits_eq, endpointAffineDigits_eq a b qx qy x y z shift
      targetFiber hx₀ hx₁ hy₀ hy₁, constantAffineDigits_eq, constantAffineDigits_eq]
    simpa only [rankDigitsLess_strongVertexKey, rankDigitsEq_strongVertexKey] using h

end

end PCP.BGHSV05
