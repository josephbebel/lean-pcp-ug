import PCP.RobustLTC.Basic
import Codes.Spielman.Circuit

/-!
# Binary encoder circuits and Spielman's Tanner encoder

The finite objects of Spielman's construction in *Linear-time encodable and decodable
error-correcting codes*. A `BinaryEncoderCircuit` is a vector of Boolean circuits, one per output
bit, with total gate count `size`. `tannerEncode` is Spielman's Definition 16: the message
coordinates are retained, and every right vertex contributes the check coordinates of a fixed
local code applied to its ordered neighborhood. `tannerCircuit` is an explicit circuit for this
map, of size linear in the number of message bits when the number of right vertices is
(`tannerCircuit_size_le_linear`).

The recursive construction and Theorem 19 are in `Codes.Spielman.Family`.
-/

namespace Codes.Spielman

open PCP.RobustLTC
open scoped BigOperators

noncomputable section

/-- Binary words indexed by `ι`. -/
abbrev BinaryWord (ι : Type*) := ι → Bool

/-- A vector of `outputs` Boolean circuits on `inputs` input wires, one per output bit. Its
denotation is `eval` and its gate count is `size`. -/
structure BinaryEncoderCircuit (inputs outputs : ℕ) where
  output : Fin outputs → BoolCircuit inputs

namespace BinaryEncoderCircuit

variable {inputs outputs : ℕ}

/-- The total gate count: the sum of the sizes of the output circuits. -/
def size (C : BinaryEncoderCircuit inputs outputs) : ℕ :=
  ∑ j, (C.output j).size

/-- The Boolean function computed by the circuit vector. -/
def eval (C : BinaryEncoderCircuit inputs outputs) (x : Fin inputs → Bool) :
    Fin outputs → Bool :=
  fun j => (C.output j).eval x

/-- Graft one vector-valued circuit into the input wires of another vector-valued circuit.  This is
the circuit operation used when a recursive error-reduction layer takes a previously encoded block
as input. -/
def compose {middle outputs : ℕ}
    (C : BinaryEncoderCircuit inputs middle)
    (D : BinaryEncoderCircuit middle outputs) :
    BinaryEncoderCircuit inputs outputs where
  output := fun j => BoolCircuit.substitute C.output (D.output j)

theorem compose_eval {middle outputs : ℕ}
    (C : BinaryEncoderCircuit inputs middle)
    (D : BinaryEncoderCircuit middle outputs) (x : Fin inputs → Bool) :
    (compose C D).eval x = D.eval (C.eval x) := by
  funext j
  change (BoolCircuit.substitute C.output (D.output j)).eval x = _
  rw [BoolCircuit.eval_substitute]
  rfl

@[simp] theorem eval_apply (C : BinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (j : Fin outputs) :
    C.eval x j = (C.output j).eval x := rfl

theorem size_nonneg (C : BinaryEncoderCircuit inputs outputs) : 0 ≤ C.size :=
  Nat.zero_le _

end BinaryEncoderCircuit

/-- The local check portion of a systematic binary code with `messageLength` message bits. -/
structure LocalBinaryCode (messageLength checkLength : ℕ) where
  check : (Fin messageLength → Bool) → Fin checkLength → Bool
  /-- An explicit circuit for every check bit of the fixed local code. -/
  circuit : BinaryEncoderCircuit messageLength checkLength
  circuit_eval : ∀ x, circuit.eval x = check x

namespace LocalBinaryCode

variable {messageLength checkLength : ℕ} (S : LocalBinaryCode messageLength checkLength)

@[simp] theorem circuit_apply (x : Fin messageLength → Bool) (j : Fin checkLength) :
    (S.circuit.output j).eval x = S.check x j := by
  exact congrFun (S.circuit_eval x) j

end LocalBinaryCode

/-! ## Ordered Tanner neighborhoods -/

/-- An ordered `degree`-neighborhood for each right vertex of a bipartite graph. -/
structure OrderedTannerGraph (left right : Type*) (degree : ℕ) where
  neighborhood : right → Fin degree → left

namespace OrderedTannerGraph

variable {left right : Type*} {degree : ℕ}

/-- The restriction `(x (N(j) 0), …, x (N(j) (degree-1)))` of a left word `x` to the ordered
neighborhood of the right vertex `j`. -/
def view [Fintype left] (G : OrderedTannerGraph left right degree)
    (x : left → Bool) (j : right) : Fin degree → Bool :=
  fun i => x (G.neighborhood j i)

end OrderedTannerGraph

/-! ## Spielman's Definition 16 -/

/-- The Tanner/error-reduction encoder from Definition 16.

The output index is either an original message coordinate or a check coordinate `(right, local)`
in a cluster attached to a right vertex. -/
def tannerEncode {left right : Type*} [Fintype left] [Fintype right] {degree checkLength : ℕ}
    (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x : left → Bool) :
    left ⊕ (right × Fin checkLength) → Bool
  | Sum.inl i => x i
  | Sum.inr ⟨j, q⟩ => S.check (OrderedTannerGraph.view G x j) q

@[simp] theorem tannerEncode_message {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x : left → Bool) (i : left) :
    tannerEncode G S x (Sum.inl i) = x i := rfl

@[simp] theorem tannerEncode_check {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x : left → Bool)
    (j : right) (q : Fin checkLength) :
    tannerEncode G S x (Sum.inr (j, q)) =
      S.check (OrderedTannerGraph.view G x j) q := rfl

theorem tannerEncode_injective {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) :
    Function.Injective (tannerEncode G S) := by
  intro x y hxy
  funext i
  have h := congrFun hxy (Sum.inl i)
  simpa using h

/-- The Tanner encoder has `card left + card right * checkLength` output coordinates. -/
theorem tannerOutputCard {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (_G : OrderedTannerGraph left right degree) :
    Fintype.card (left ⊕ (right × Fin checkLength)) =
      Fintype.card left + Fintype.card right * checkLength := by
  simp only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]

/-- The Tanner encoder does not decrease Hamming distance, since it retains the message
coordinates. -/
theorem tanner_hammingDistance_ge {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x y : left → Bool) :
    hammingDistance x y ≤
      hammingDistance (tannerEncode G S x) (tannerEncode G S y) := by
  classical
  unfold hammingDistance
  let badMessage : Finset left :=
    (Finset.univ : Finset left).filter (fun i => x i ≠ y i)
  let badOutput : Finset (left ⊕ (right × Fin checkLength)) :=
    (Finset.univ : Finset (left ⊕ (right × Fin checkLength))).filter
      (fun i => tannerEncode G S x i ≠ tannerEncode G S y i)
  have hsub : badMessage.image Sum.inl ⊆ badOutput := by
    intro z hz
    rcases Finset.mem_image.mp hz with ⟨i, hi, rfl⟩
    have hi' : x i ≠ y i := by
      exact (Finset.mem_filter.mp hi).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    simpa only [tannerEncode_message] using hi'
  have hcard :
      (badMessage.image (Sum.inl : left → left ⊕ (right × Fin checkLength))).card =
        badMessage.card := by
    exact Finset.card_image_of_injective badMessage Sum.inl_injective
  change badMessage.card ≤ badOutput.card
  rw [← hcard]
  exact Finset.card_le_card hsub

/-! ### The explicit local-circuit substitution -/

/-- Output circuits for the Tanner encoder.  Message outputs are variables; check outputs are the
local check circuits with their wires renamed to the graph neighborhood. -/
def tannerCircuit {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) :
    BinaryEncoderCircuit (Fintype.card left) (Fintype.card (left ⊕ (right × Fin checkLength))) where
  output := fun i =>
    match i with
    | ⟨j, hj⟩ =>
        if h : j < Fintype.card left then
          BoolCircuit.var ⟨j, h⟩
        else
          let r : right × Fin checkLength :=
            (Fintype.equivFin (right × Fin checkLength)).symm ⟨j - Fintype.card left, by
              have hj' : j < Fintype.card left + Fintype.card right * checkLength := by
                simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using hj
              have hrest : j - Fintype.card left < Fintype.card right * checkLength := by
                omega
              simpa only [Fintype.card_prod, Fintype.card_fin] using hrest⟩
          BoolCircuit.mapVars
            (fun q => (Fintype.equivFin left) (G.neighborhood r.1 q))
            (S.circuit.output r.2)

/-- The canonical `Fin`-indexed form of the Tanner encoder.  The first block contains the
message coordinates and the remaining block contains the right-vertex clusters. -/
def tannerEncodeFin {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x : Fin (Fintype.card left) → Bool)
    (i : Fin (Fintype.card (left ⊕ (right × Fin checkLength)))) : Bool :=
  if h : (i : ℕ) < Fintype.card left then
    x ⟨i, h⟩
  else
    let r : right × Fin checkLength :=
      (Fintype.equivFin (right × Fin checkLength)).symm ⟨
        (i : ℕ) - Fintype.card left, by
          have hi : (i : ℕ) < Fintype.card left + Fintype.card right * checkLength := by
            simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using i.isLt
          have hrest : (i : ℕ) - Fintype.card left < Fintype.card right * checkLength := by
            omega
          simpa only [Fintype.card_prod, Fintype.card_fin] using hrest⟩
    S.check (OrderedTannerGraph.view G (fun j => x (Fintype.equivFin left j)) r.1) r.2

@[simp] theorem tannerEncodeFin_message {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x : Fin (Fintype.card left) → Bool)
    (i : Fin (Fintype.card left)) :
    tannerEncodeFin G S x ⟨i, by
      have hi : (i : ℕ) < Fintype.card left := i.isLt
      simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin]
        using (show (i : ℕ) < Fintype.card left + Fintype.card right * checkLength by omega)⟩ = x i := by
  unfold tannerEncodeFin
  rw [dite_eq_left i.isLt]

theorem tannerCircuit_eval {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (x : Fin (Fintype.card left) → Bool) :
    (tannerCircuit G S).eval x = tannerEncodeFin G S x := by
  funext i
  by_cases hi : (i : ℕ) < Fintype.card left
  · simp [tannerCircuit, BinaryEncoderCircuit.eval, tannerEncodeFin, BoolCircuit.eval, hi]
  · simp only [tannerCircuit, BinaryEncoderCircuit.eval, tannerEncodeFin, dite_eq_right hi]
    let r : right × Fin checkLength :=
      (Fintype.equivFin (right × Fin checkLength)).symm ⟨
        (i : ℕ) - Fintype.card left, by
          have hi' : (i : ℕ) < Fintype.card left + Fintype.card right * checkLength := by
            simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin] using i.isLt
          have hrest : (i : ℕ) - Fintype.card left < Fintype.card right * checkLength := by
            omega
          simpa only [Fintype.card_prod, Fintype.card_fin] using hrest⟩
    change (BoolCircuit.mapVars
        (fun q => (Fintype.equivFin left) (G.neighborhood r.1 q))
        (S.circuit.output r.2)).eval x = _
    rw [BoolCircuit.eval_mapVars, LocalBinaryCode.circuit_apply]
    rfl

theorem tannerCircuit_size_le {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) :
    (tannerCircuit G S).size ≤
      Fintype.card (left ⊕ (right × Fin checkLength)) * S.circuit.size := by
  classical
  unfold BinaryEncoderCircuit.size
  calc
    (∑ j, ((tannerCircuit G S).output j).size) ≤
        ∑ _j : Fin (Fintype.card (left ⊕ (right × Fin checkLength))), S.circuit.size := by
      apply Finset.sum_le_sum
      intro i hi
      simp only [tannerCircuit]
      split
      · simp [BoolCircuit.size]
      · simp only [BoolCircuit.size_mapVars]
        exact Finset.single_le_sum
          (f := fun j : Fin checkLength => (S.circuit.output j).size)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ _)
    _ = Fintype.card (left ⊕ (right × Fin checkLength)) * S.circuit.size := by
      simp

/-- Proposition 17's linear-size consequence for a bounded-degree-ratio Tanner family.

The local code and the two degrees are fixed constants in Spielman's construction. If the number
of right vertices is at most `κ` times the number of message vertices, the explicit circuit above
has size at most `(1 + κ * checkLength) * card left * S.circuit.size`.
-/
theorem tannerCircuit_size_le_linear {left right : Type*} [Fintype left] [Fintype right]
    {degree checkLength : ℕ} (G : OrderedTannerGraph left right degree)
    (S : LocalBinaryCode degree checkLength) (κ : ℕ)
    (hclusters : Fintype.card right ≤ κ * Fintype.card left) :
    (tannerCircuit G S).size ≤
      (1 + κ * checkLength) * Fintype.card left * S.circuit.size := by
  have hbase := tannerCircuit_size_le G S
  have hbase' : (tannerCircuit G S).size ≤
      (Fintype.card left + Fintype.card right * checkLength) * S.circuit.size := by
    calc
      (tannerCircuit G S).size ≤
          Fintype.card (left ⊕ (right × Fin checkLength)) * S.circuit.size := hbase
      _ = (Fintype.card left + Fintype.card right * checkLength) * S.circuit.size := by
        rw [tannerOutputCard G]
  have hright : Fintype.card right * checkLength ≤
      (κ * Fintype.card left) * checkLength :=
    Nat.mul_le_mul_right checkLength hclusters
  have hsum : Fintype.card left + Fintype.card right * checkLength ≤
      Fintype.card left + (κ * Fintype.card left) * checkLength :=
    Nat.add_le_add_left hright _
  have hmul := Nat.mul_le_mul_right S.circuit.size hsum
  calc
    (tannerCircuit G S).size ≤
        (Fintype.card left + Fintype.card right * checkLength) * S.circuit.size := hbase'
    _ ≤ (Fintype.card left + (κ * Fintype.card left) * checkLength) * S.circuit.size := hmul
    _ = (1 + κ * checkLength) * Fintype.card left * S.circuit.size := by ring

end

end Codes.Spielman
