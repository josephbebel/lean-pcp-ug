import PCP.BGHSV04.Bundle.PCPP.Completeness
import PCP.BGHSV04.Common.UniformCarrier

/-!
# Periodic extension for the bundled physical carrier

The bundled proof alphabet has one coordinate for every layer. When a circuit whose tables live
on a cycle of `l` layers (and `h` zero-propagation nodes) is run on a common carrier with `L`
layers (and `H` nodes), the extension used in "Robust PCPs of Proximity" (BGHSV04) repeats the
layer table periodically along the larger cycle. This file defines the layer, slot, node and
query projections from the common carrier to the original one, and proves the readback facts:
the periodic tables answer each projected query exactly as the original tables do, culminating
in `bundledPhysicalShortCanonicalView_periodic_projection` for the canonical local view.
-/

namespace PCP.BGHSV04
section

open PCP.MRLowDegree

noncomputable section

/-- The layer slot obtained by reducing a common-carrier layer to the real cycle. -/
def bundledPeriodicLayerSlot {L l : ℕ} (hl : 0 < l) (i : Fin L) : Fin l :=
  commonLayerMod hl i

/-- Periodically extend an assignment table from `l` layers to `L` layers. -/
def bundledPeriodicAssignment
    {F : Type*} {L l : ℕ} (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F) :
    Fin L → (Fin 1 → F) → F :=
  fun i x => assignment (bundledPeriodicLayerSlot hl i) x

/-- Periodically extend a two-bit constraint table from `l` layers to `L` layers. -/
def bundledPeriodicConstraint
    {F : Type*} {L l : ℕ} (hl : 0 < l)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F) :
    Fin L → Fin 2 → Fin 2 → (Fin 1 → F) → F :=
  fun i j b x => constraint (bundledPeriodicLayerSlot hl i) j b x

/-- Project a common bundled slot to the corresponding real-cycle slot. -/
def bundledPeriodicSlot
    {L l : ℕ} (hl : 0 < l) : proofOracleSlot L 1 → proofOracleSlot l 1
  | Sum.inl i => assignmentSlot (bundledPeriodicLayerSlot hl i)
  | Sum.inr (i, j, b) => constraintSlot (bundledPeriodicLayerSlot hl i) j b

/-- Embed a real-cycle bundled slot into the common carrier, keeping the layer index. -/
def bundledPeriodicEmbeddedSlot
    {L l : ℕ} (hle : l ≤ L) : proofOracleSlot l 1 → proofOracleSlot L 1
  | Sum.inl i => assignmentSlot (Fin.castLE hle i)
  | Sum.inr (i, j, b) => constraintSlot (Fin.castLE hle i) j b

/-- Restrict a common bundle symbol to the first `l` layers, giving a real-cycle bundle symbol. -/
def bundledPeriodicBundleProjection
    {F : Type*} {L l : ℕ} (hle : l ≤ L)
    (bundle : bundledProofAlphabet F L 1) : bundledProofAlphabet F l 1 :=
  fun q => bundle (bundledPeriodicEmbeddedSlot hle q)

theorem commonLayerMod_castLE
    {L l : ℕ} (hl : 0 < l) (hle : l ≤ L) (i : Fin l) :
    commonLayerMod hl (Fin.castLE hle i) = i := by
  apply Fin.ext
  simp only [commonLayerMod, Fin.val_castLE]
  exact Nat.mod_eq_of_lt i.isLt

/-- Project a common zero-propagation node to the local binary-block carrier. -/
def bundledPeriodicNodeSlot {h H : ℕ} (hh : 0 < h) (k : Fin H) : Fin h :=
  ⟨k.1 % h, Nat.mod_lt _ hh⟩

/-- Periodically lift the local node table to the common zero-propagation carrier. -/
def bundledPeriodicNodes {F : Type*} {h H : ℕ} (hh : 0 < h)
    (nodes : Fin h → F) : Fin H → F :=
  fun k => nodes (bundledPeriodicNodeSlot hh k)

/-- Project a common physical algebraic query to its local zero-node occurrence. -/
def bundledPeriodicAlgebraicSlot {F : Type*} {h H : ℕ} (hh : 0 < h) :
    bundledPhysicalAlgebraicQuerySlot F H → bundledPhysicalAlgebraicQuerySlot F h
  | Sum.inl t => Sum.inl t
  | Sum.inr (Sum.inl q) => Sum.inr (Sum.inl q)
  | Sum.inr (Sum.inr (Sum.inl (Sum.inl t))) =>
      Sum.inr (Sum.inr (Sum.inl (Sum.inl t)))
  | Sum.inr (Sum.inr (Sum.inl (Sum.inr k))) =>
      Sum.inr (Sum.inr (Sum.inl (Sum.inr (bundledPeriodicNodeSlot hh k))))
  | Sum.inr (Sum.inr (Sum.inr t)) => Sum.inr (Sum.inr (Sum.inr t))

/-- Project a common full-carrier query occurrence to the corresponding local occurrence. -/
def bundledPeriodicShortSlotProjection
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H K : ℕ} (hl : 0 < l) (hh : 0 < h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y L 0 H pivot) :
    bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
      bundledPhysicalShortQuerySlot direction pivot assignmentPoint
        (projectAlgebraicTestRandom (h := h) pivot hl r)
  | Sum.inl q => Sum.inl (bundledPeriodicAlgebraicSlot hh q)
  | Sum.inr q => Sum.inr q

theorem bundledPhysicalAlgebraicPoint_periodic
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H : ℕ} (hl : 0 < l) (hh : 0 < h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (q : bundledPhysicalAlgebraicQuerySlot F H) :
    bundledPhysicalAlgebraicPoint direction pivot (bundledPeriodicNodes hh nodes) r q =
      bundledPhysicalAlgebraicPoint direction pivot nodes
        (projectAlgebraicTestRandom (h := h) pivot hl r)
        (bundledPeriodicAlgebraicSlot hh q) := by
  cases q with
  | inl t => rfl
  | inr q =>
      cases q with
      | inl q => rfl
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl t => rfl
              | inr k => rfl
          | inr t => rfl

theorem bundledPhysicalShortQueryPosition_periodic
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H K : ℕ} (hl : 0 < l) (hh : 0 < h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (q : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) :
    bundledPhysicalShortQueryPosition direction pivot (bundledPeriodicNodes hh nodes)
        assignmentPoint r q =
      bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint
        (projectAlgebraicTestRandom (h := h) pivot hl r)
        (bundledPeriodicShortSlotProjection hl hh direction pivot assignmentPoint r q) := by
  cases q with
  | inl q =>
      change Fin.natAdd K
          (bundledPhysicalAlgebraicQueryPosition direction pivot
            (bundledPeriodicNodes hh nodes) r q) =
        Fin.natAdd K
          (bundledPhysicalAlgebraicQueryPosition direction pivot nodes
            (projectAlgebraicTestRandom (h := h) pivot hl r)
              (bundledPeriodicAlgebraicSlot hh q))
      congr 1
      unfold bundledPhysicalAlgebraicQueryPosition
      rw [bundledPhysicalAlgebraicPoint_periodic hl hh direction pivot nodes r q]
  | inr q =>
      cases q with
      | inl t => rfl
      | inr i => rfl

/-! ### Logical query and field-view projection -/

/-- Project a common logical algebraic query to the local layer and node carriers. -/
def bundledPeriodicAlgebraicQueryProjection
    {F : Type*} {l L h H : ℕ} (hl : 0 < l) (hh : 0 < h) :
    algebraicQuerySlot F L 0 H → algebraicQuerySlot F l 0 h
  | Sum.inl q =>
      match q with
      | Sum.inl ⟨i, t⟩ =>
          Sum.inl (Sum.inl (bundledPeriodicLayerSlot hl i, t))
      | Sum.inr ⟨i, j, b, t⟩ =>
          Sum.inl (Sum.inr (bundledPeriodicLayerSlot hl i, j, b, t))
  | Sum.inr (Sum.inl ⟨i, k, t⟩) =>
      Sum.inr (Sum.inl (bundledPeriodicLayerSlot hl i, k, t))
  | Sum.inr (Sum.inr (Sum.inl q)) =>
      Sum.inr (Sum.inr (Sum.inl (match q with
        | Sum.inl q => Sum.inl q
        | Sum.inr k => Sum.inr (bundledPeriodicNodeSlot hh k))))
  | Sum.inr (Sum.inr (Sum.inr ⟨i, b, t⟩)) =>
      Sum.inr (Sum.inr (Sum.inr (bundledPeriodicLayerSlot hl i, b, t)))

theorem algebraicTestFieldView_periodic_projection
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H : ℕ} (hl : 0 < l) (hh : 0 < h) (hL : 0 < L) (hdiv : l ∣ L)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (nodes : Fin h → F)
    (edgeNudge : Fin l → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (q : algebraicQuerySlot F L 0 H) :
    algebraicTestFieldView
        (bundledPeriodicAssignment hl assignment)
        (bundledPeriodicConstraint hl constraint)
        direction pivot (bundledPeriodicNodes hh nodes)
        (wrappedDeBruijnLayerSuccessor hL)
        edgeIdentityNeighbor
        (edgeNudgeNeighbor (fun i => edgeNudge (bundledPeriodicLayerSlot hl i))) r q =
      algebraicTestFieldView assignment constraint direction pivot nodes
        (wrappedDeBruijnLayerSuccessor hl)
        edgeIdentityNeighbor (edgeNudgeNeighbor edgeNudge)
        (projectAlgebraicTestRandom (h := h) pivot hl r)
        (bundledPeriodicAlgebraicQueryProjection hl hh q) := by
  cases q with
  | inl q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, t⟩
          rfl
      | inr q =>
          rcases q with ⟨i, j, b, t⟩
          rfl
  | inr q =>
      cases q with
      | inl q =>
          rcases q with ⟨i, k, t⟩
          have hnext := commonLayerMod_successor_of_dvd hl hL hdiv i
          have hedge :
              (projectAlgebraicTestRandom (h := h) pivot hl r).edgeFiber = r.edgeFiber := rfl
          fin_cases k <;>
            simp [algebraicTestFieldView, edgeConsistencyFieldView,
              bundledFieldOracle, bundledPeriodicAssignment, bundledPeriodicConstraint,
              bundledPeriodicLayerSlot, bundledPeriodicAlgebraicQueryProjection,
              assignmentSlot, constraintSlot, edgeIdentityNeighbor, hnext,
              hedge]; rfl
      | inr q =>
          cases q with
          | inl q =>
              cases q with
              | inl q =>
                  rcases q with ⟨side, t⟩
                  fin_cases side <;>
                    simp [algebraicTestFieldView, zeroPropagationFieldViewOfRandom,
                      zeroPropagationFieldView, bundledFieldOracle,
                      bundledPeriodicConstraint, bundledPeriodicLayerSlot,
                      bundledPeriodicAlgebraicQueryProjection, constraintSlot,
                      projectAlgebraicTestRandom]
              | inr k =>
                  simp [algebraicTestFieldView, zeroPropagationFieldViewOfRandom,
                    zeroPropagationFieldView, bundledFieldOracle,
                    bundledPeriodicConstraint,
                    bundledPeriodicNodes, bundledPeriodicLayerSlot,
                    bundledPeriodicNodeSlot, bundledPeriodicAlgebraicQueryProjection,
                    constraintSlot, projectAlgebraicTestRandom]
          | inr q =>
              rcases q with ⟨i, b, t⟩
              rfl

/-- The common bundle symbol at point `x` of the periodically extended assignment and constraint
tables. -/
def bundledPeriodicBundle
    {F : Type*} {L l : ℕ} (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) : bundledProofAlphabet F L 1 :=
  bundledFieldOracle (bundledPeriodicAssignment hl assignment)
    (bundledPeriodicConstraint hl constraint) x

theorem bundledPeriodicBundleProjection_periodic
    {F : Type*} {L l : ℕ} (hl : 0 < l) (hle : l ≤ L)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) :
    bundledPeriodicBundleProjection hle (bundledPeriodicBundle hl assignment constraint x) =
      bundledFieldOracle assignment constraint x := by
  funext q
  cases q with
  | inl i =>
      change assignment (commonLayerMod hl (Fin.castLE hle i)) x = assignment i x
      rw [commonLayerMod_castLE hl hle i]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      change constraint (commonLayerMod hl (Fin.castLE hle i)) j b x = constraint i j b x
      rw [commonLayerMod_castLE hl hle i]

theorem bundledPhysicalShortQueryCount_mono
    {F : Type*} [Fintype F] {h H : ℕ} (hh : h ≤ H) :
    bundledPhysicalShortQueryCount F h ≤ bundledPhysicalShortQueryCount F H := by
  change Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) + 2 * Fintype.card F ≤
    Fintype.card (bundledPhysicalAlgebraicQuerySlot F H) + 2 * Fintype.card F
  simp only [bundledPhysicalAlgebraicQuerySlot, Fintype.card_sum, Fintype.card_prod,
    Fintype.card_fin]
  omega

theorem bundledPhysicalShortQuerySlot_card_pos
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    0 < Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) := by
  classical
  let : Finite (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Finite.of_injective
      (proximityInputWitness (direction := direction) (pivot := pivot)
        (line := r.lowLine) (assignmentPoint := assignmentPoint))
      (proximityInputWitness_injective hinj)
  let : Fintype (proximityInputSlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  let : Finite (proximityQuerySlot direction pivot r.lowLine assignmentPoint) := by
    dsimp [proximityQuerySlot]
    infer_instance
  let : Fintype (proximityQuerySlot direction pivot r.lowLine assignmentPoint) :=
    Fintype.ofFinite _
  change 0 < Nat.card
    (bundledPhysicalAlgebraicQuerySlot F h ⊕
      proximityQuerySlot direction pivot r.lowLine assignmentPoint)
  rw [Nat.card_sum]
  simp only [Nat.card_eq_fintype_card]
  have hphys : 0 < Fintype.card (bundledPhysicalAlgebraicQuerySlot F h) := by
    change 0 < Fintype.card
      (F ⊕ ((Fin 2 × F) ⊕ ((F ⊕ Fin h) ⊕ F)))
    simp only [Fintype.card_sum]
    have hF : 0 < Fintype.card F := Fintype.card_pos
    omega
  omega

theorem bundledPhysicalShortQuerySlot_repeat_to_common
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h H : ℕ}
    (hh : h ≤ H)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint) :
    Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) *
        factorialQueryRepeat (bundledPhysicalShortQueryCount F H)
          (Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)) =
      factorialQueryCount (bundledPhysicalShortQueryCount F H) := by
  apply factorialQueryRepeat_spec
  · exact bundledPhysicalShortQuerySlot_card_pos direction pivot assignmentPoint r hinj
  · exact (bundledPhysicalShortQuerySlot_card_le direction pivot assignmentPoint r hinj).trans
      (bundledPhysicalShortQueryCount_mono hh)

/-- The physical query slot read by weighted query `q`: the `factorialQueryCount` weighted
positions are split into equal blocks, one per query slot, and `q` reads the slot of its block. -/
noncomputable def bundledPhysicalShortCommonQuerySlot
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h H : ℕ}
    (hh : h ≤ H)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F H))) :
    bundledPhysicalShortQuerySlot direction pivot assignmentPoint r := by
  let N := Nat.card (bundledPhysicalShortQuerySlot direction pivot assignmentPoint r)
  let hRepeat : N * factorialQueryRepeat
      (bundledPhysicalShortQueryCount F H) N =
      factorialQueryCount (bundledPhysicalShortQueryCount F H) := by
    exact bundledPhysicalShortQuerySlot_repeat_to_common hh direction pivot assignmentPoint r hinj
  exact (bundledPhysicalShortQuerySlot_equivFin direction pivot assignmentPoint r hinj).symm
    ((finProdFinEquiv.symm (Fin.cast hRepeat.symm q)).1)

/-- The query position (in the input or the bundled proof) read by weighted query `q`, via
`bundledPhysicalShortCommonQuerySlot`. -/
noncomputable def bundledPhysicalShortCommonQueryPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K l h H : ℕ}
    (hh : h ≤ H)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y l 0 h pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F H))) :
    Fin (K + bundledProofLength F 1) :=
  bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r
    (bundledPhysicalShortCommonQuerySlot hh direction pivot assignmentPoint r hinj q)

/-- The query position (in the input or the bundled proof) of weighted query `q` of the
common-carrier short verifier, before the local projection is applied. -/
noncomputable def bundledPhysicalShortCommonCarrierQueryPosition
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {K L H : ℕ}
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin H → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F H))) :
    Fin (K + bundledProofLength F 1) :=
  bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint r
    (bundledPhysicalShortCommonQuerySlot (hh := le_rfl) direction pivot assignmentPoint r hinj q)

theorem bundledPhysicalShortCommonCarrierQueryPosition_eq_projected
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H K : ℕ} [Algebra (ZMod 2) F]
    (hl : 0 < l) (hh : 0 < h)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (hinj : Function.Injective assignmentPoint)
    (q : Fin (factorialQueryCount (bundledPhysicalShortQueryCount F H))) :
    bundledPhysicalShortCommonCarrierQueryPosition direction pivot
        (bundledPeriodicNodes hh nodes) assignmentPoint r hinj q =
      bundledPhysicalShortQueryPosition direction pivot nodes assignmentPoint
        (projectAlgebraicTestRandom (h := h) pivot hl r)
        (bundledPeriodicShortSlotProjection hl hh direction pivot assignmentPoint r
          (bundledPhysicalShortCommonQuerySlot (hh := le_rfl) direction pivot assignmentPoint r
            hinj q)) := by
  exact bundledPhysicalShortQueryPosition_periodic hl hh direction pivot nodes assignmentPoint r
    (bundledPhysicalShortCommonQuerySlot (hh := le_rfl) direction pivot assignmentPoint r hinj q)

theorem bundledPeriodicLayerSlot_successor_of_dvd
    {L l : ℕ} (hl : 0 < l) (hL : 0 < L) (hdiv : l ∣ L) (i : Fin L) :
    bundledPeriodicLayerSlot hl (wrappedDeBruijnLayerSuccessor hL i) =
      wrappedDeBruijnLayerSuccessor hl (bundledPeriodicLayerSlot hl i) := by
  exact commonLayerMod_successor_of_dvd hl hL hdiv i

/-- The exact bundle alphabet size when the field has a `ZMod 2`-basis. -/
theorem bundledProofAlphabet_card_eq_two_pow
    {F : Type*} [Field F] [Fintype F] [Algebra (ZMod 2) F] {f h : ℕ}
    (basis : Module.Basis (Fin f) (ZMod 2) F) :
    Fintype.card (bundledProofAlphabet F (5 * h) 1) = 2 ^ (25 * f * h) := by
  have hcard : Fintype.card F = 2 ^ f := by
    have hfin : Fintype.card F = Fintype.card (ZMod 2) ^
        Module.finrank (ZMod 2) F := Module.card_eq_pow_finrank
    rw [Module.finrank_eq_card_basis basis] at hfin
    simpa using hfin
  rw [bundledProofAlphabet_card_eq, hcard]
  simp only [Nat.mul_one]
  have hexp : 5 * h + (5 * h + 5 * h) * 2 = 25 * h := by
    omega
  rw [hexp]
  rw [← Nat.pow_mul]
  simp only [Nat.mul_comm, Nat.mul_left_comm]

/-- At ambient dimension one, a periodic table has exactly the projected real-cycle reads. -/
theorem bundledPhysicalFieldOracle_periodic_at_ambient_one
    {F : Type*} {L l : ℕ} (hl : 0 < l)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) (q : proofOracleSlot L 1) :
    bundledPhysicalFieldOracle 1 (bundledPeriodicAssignment hl assignment)
        (bundledPeriodicConstraint hl constraint) x q =
      bundledFieldOracle assignment constraint x (bundledPeriodicSlot hl q) := by
  cases q with
  | inl i =>
      simp [bundledPhysicalFieldOracle, bundledPeriodicAssignment,
        bundledPeriodicSlot, rightCyclicShiftIterate_ambient_one]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      simp [bundledPhysicalFieldOracle, bundledPeriodicConstraint,
        bundledPeriodicSlot, rightCyclicShiftIterate_ambient_one]

theorem bundledPeriodicPhysicalBundleProjection_periodic
    {F : Type*} {L l : ℕ} (hl : 0 < l) (hle : l ≤ L)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) :
    bundledPeriodicBundleProjection hle
        (bundledPhysicalFieldOracle 1
          (bundledPeriodicAssignment hl assignment)
          (bundledPeriodicConstraint hl constraint) x) =
      bundledPhysicalFieldOracle 1 assignment constraint x := by
  funext q
  change bundledPhysicalFieldOracle 1
      (bundledPeriodicAssignment hl assignment)
      (bundledPeriodicConstraint hl constraint) x
      (bundledPeriodicEmbeddedSlot hle q) =
    bundledPhysicalFieldOracle 1 assignment constraint x q
  rw [bundledPhysicalFieldOracle_periodic_at_ambient_one hl assignment constraint x
    (bundledPeriodicEmbeddedSlot hle q)]
  rw [bundledPhysicalFieldOracle_ambient_one]
  cases q with
  | inl i =>
      change assignment (commonLayerMod hl (Fin.castLE hle i)) x = assignment i x
      rw [commonLayerMod_castLE hl hle i]
  | inr q =>
      rcases q with ⟨i, j, b⟩
      change constraint (commonLayerMod hl (Fin.castLE hle i)) j b x =
        constraint i j b x
      rw [commonLayerMod_castLE hl hle i]

/-- Decode a common binary bundle symbol, restrict it to the first `l` layers, and re-encode it;
an undecodable symbol is sent to `0`. -/
def bundledPeriodicBinarySymbolProjection
    {F : Type*} [Fintype F] {L l bundleBits : ℕ} (hle : l ≤ L)
    (hcard : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (z : Fin (2 ^ bundleBits)) : Fin (2 ^ bundleBits) :=
  match fieldSymbolDecode (F := bundledProofAlphabet F L 1) z with
  | some bundle => fieldSymbolEncode hcard (bundledPeriodicBundleProjection hle bundle)
  | none => 0

theorem bundledPeriodicPhysicalBinaryProof_projection
    {F : Type*} [Fintype F] {L l bundleBits : ℕ} (hl : 0 < l) (hle : l ≤ L)
    (hcardLocal : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hcardCommon : Fintype.card (bundledProofAlphabet F L 1) ≤ 2 ^ bundleBits)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (x : Fin 1 → F) :
    bundledPeriodicBinarySymbolProjection hle hcardLocal
        (bundledPhysicalBinaryProof hcardCommon 1
          (bundledPeriodicAssignment hl assignment)
          (bundledPeriodicConstraint hl constraint) (bundledProofPosition x)) =
      bundledPhysicalBinaryProof hcardLocal 1 assignment constraint
        (bundledProofPosition x) := by
  unfold bundledPeriodicBinarySymbolProjection
  rw [bundledPhysicalBinaryProof_at, bundledPhysicalBinaryProof_at]
  rw [fieldSymbolDecode_encode]
  exact congrArg (fieldSymbolEncode hcardLocal)
    (bundledPeriodicPhysicalBundleProjection_periodic hl hle assignment constraint x)

theorem bundledPhysicalBinaryProof_periodic_algebraicQuery
    {F Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H bundleBits : ℕ} (hl : 0 < l) (hh : 0 < h) (hle : l ≤ L)
    (hcardLocal : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hcardCommon : Fintype.card (bundledProofAlphabet F L 1) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (nodes : Fin h → F)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (q : bundledPhysicalAlgebraicQuerySlot F H) :
    bundledPeriodicBinarySymbolProjection hle hcardLocal
        (bundledPhysicalBinaryProof hcardCommon 1
          (bundledPeriodicAssignment hl assignment)
          (bundledPeriodicConstraint hl constraint)
          (bundledProofPosition
            (bundledPhysicalAlgebraicPoint direction pivot (bundledPeriodicNodes hh nodes) r q))) =
      bundledPhysicalBinaryProof hcardLocal 1 assignment constraint
        (bundledProofPosition
          (bundledPhysicalAlgebraicPoint direction pivot nodes
            (projectAlgebraicTestRandom (h := h) pivot hl r)
            (bundledPeriodicAlgebraicSlot hh q))) := by
  rw [bundledPhysicalAlgebraicPoint_periodic hl hh direction pivot nodes r q]
  exact bundledPeriodicPhysicalBinaryProof_projection hl hle hcardLocal hcardCommon assignment
    constraint _

/-- Project a common answer to the corresponding real-cycle answer: bundle symbols (algebraic and
line queries) are restricted with `bundledPeriodicBinarySymbolProjection`; input answers are
unchanged. -/
def bundledPeriodicShortAnswerProjection
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L H K bundleBits : ℕ}
    (hle : l ≤ L)
    (hcardLocal : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (r : AlgebraicTestRandom F Y L 0 H pivot) :
    bundledPhysicalShortQuerySlot direction pivot assignmentPoint r →
      Fin (2 ^ bundleBits) → Fin (2 ^ bundleBits)
  | Sum.inl _, z => bundledPeriodicBinarySymbolProjection hle hcardLocal z
  | Sum.inr (Sum.inl _), z => bundledPeriodicBinarySymbolProjection hle hcardLocal z
  | Sum.inr (Sum.inr _), z => z

/-- The canonical local view of the periodically extended tables, projected query by query to the
real cycle, equals the canonical local view of the original tables on the projected randomness
and projected query slot. -/
theorem bundledPhysicalShortCanonicalView_periodic_projection
    {F : Type} {Y : Type*} [Field F] [Fintype F] [DecidableEq F] [Fintype Y]
    {l L h H K bundleBits : ℕ}
    (hl : 0 < l) (hh : 0 < h) (hle : l ≤ L)
    (hcardLocal : Fintype.card (bundledProofAlphabet F l 1) ≤ 2 ^ bundleBits)
    (hcardCommon : Fintype.card (bundledProofAlphabet F L 1) ≤ 2 ^ bundleBits)
    (nodes : Fin h → F)
    (direction : Y → (Fin 1 → F))
    (pivot : Y → Fin 1)
    (assignment : Fin l → (Fin 1 → F) → F)
    (constraint : Fin l → Fin 2 → Fin 2 → (Fin 1 → F) → F)
    (assignmentPoint : Fin K → (Fin 1 → F))
    (input : Fin K → Fin (2 ^ bundleBits))
    (r : AlgebraicTestRandom F Y L 0 H pivot)
    (q : bundledPhysicalShortQuerySlot direction pivot assignmentPoint r) :
    bundledPeriodicShortAnswerProjection hle hcardLocal direction pivot assignmentPoint r q
        (bundledPhysicalShortCanonicalView hcardCommon (bundledPeriodicNodes hh nodes)
          direction pivot (bundledPeriodicAssignment hl assignment)
          (bundledPeriodicConstraint hl constraint) assignmentPoint input r q) =
      bundledPhysicalShortCanonicalView hcardLocal nodes direction pivot assignment constraint
        assignmentPoint input (projectAlgebraicTestRandom (h := h) pivot hl r)
          (bundledPeriodicShortSlotProjection hl hh direction pivot assignmentPoint r q) := by
  cases q with
  | inl q =>
      change bundledPeriodicBinarySymbolProjection hle hcardLocal
          (fieldSymbolEncode hcardCommon
            (bundledPhysicalFieldOracle 1
              (bundledPeriodicAssignment hl assignment)
              (bundledPeriodicConstraint hl constraint)
              (bundledPhysicalAlgebraicPoint direction pivot
                (bundledPeriodicNodes hh nodes) r q))) =
        fieldSymbolEncode hcardLocal
          (bundledPhysicalFieldOracle 1 assignment constraint
            (bundledPhysicalAlgebraicPoint direction pivot nodes
              (projectAlgebraicTestRandom (h := h) pivot hl r)
              (bundledPeriodicAlgebraicSlot hh q)))
      rw [bundledPhysicalAlgebraicPoint_periodic hl hh direction pivot nodes r q]
      unfold bundledPeriodicBinarySymbolProjection
      rw [fieldSymbolDecode_encode]
      exact congrArg (fieldSymbolEncode hcardLocal)
        (bundledPeriodicPhysicalBundleProjection_periodic hl hle assignment constraint _)
  | inr q =>
      cases q with
      | inl t =>
          change bundledPeriodicBinarySymbolProjection hle hcardLocal
              (fieldSymbolEncode hcardCommon
                (bundledPhysicalFieldOracle 1
                  (bundledPeriodicAssignment hl assignment)
                  (bundledPeriodicConstraint hl constraint)
                  (canonicalLinePoint direction pivot r.lowLine t))) =
            fieldSymbolEncode hcardLocal
              (bundledPhysicalFieldOracle 1 assignment constraint
                (canonicalLinePoint direction pivot
                  (projectAlgebraicTestRandom (h := h) pivot hl r).lowLine t))
          unfold bundledPeriodicBinarySymbolProjection
          rw [fieldSymbolDecode_encode]
          exact congrArg (fieldSymbolEncode hcardLocal)
            (bundledPeriodicPhysicalBundleProjection_periodic hl hle assignment constraint _)
      | inr i => rfl

end

end
end PCP.BGHSV04
