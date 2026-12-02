import Grassmann.DegreeOne.Polar.RankThreeGeometry

/-!
# Integer reconstruction of rank-three incidence rows

The tables index the 105 coordinate two-spaces and reconstruct their
point-incidence rows from 35 selected rows. Each integer relation is
checked against all coordinate vectors, including the zero vector.
-/

namespace Grassmann.DegreeOne.Polar.RankThree

open Grassmann.Affine
open scoped BigOperators

/-- Decode the six coordinates in the order used by `code`. -/
def coordinatesOfCode (n : ℕ) : Coordinates :=
  let b (i : ℕ) : ZMod 2 := if n.testBit i then 1 else 0
  ((b 3, b 4, b 5), (b 0, b 1, b 2))

def planeCodes : Array (ℕ × ℕ) := #[
  (1, 2), (1, 4), (1, 6), (1, 16), (1, 20), (1, 32), (1, 34), (1, 48),
  (1, 54), (2, 4), (2, 5), (2, 8), (2, 12), (2, 32), (2, 33), (2, 40),
  (2, 45), (3, 4), (3, 5), (3, 24), (3, 28), (3, 32), (3, 33), (3, 56),
  (3, 61), (4, 8), (4, 10), (4, 16), (4, 17), (4, 24), (4, 27), (5, 16),
  (5, 17), (5, 40), (5, 42), (5, 56), (5, 59), (6, 8), (6, 10), (6, 48),
  (6, 49), (6, 56), (6, 59), (7, 24), (7, 27), (7, 40), (7, 42), (7, 48),
  (7, 49), (8, 16), (8, 20), (8, 32), (8, 34), (8, 48), (8, 54), (10, 17),
  (10, 21), (10, 32), (10, 34), (10, 49), (10, 55), (12, 16), (12, 20), (12, 33),
  (12, 35), (12, 49), (12, 55), (14, 17), (14, 21), (14, 33), (14, 35), (14, 48),
  (14, 54), (16, 32), (16, 33), (16, 40), (16, 45), (17, 32), (17, 33), (17, 42),
  (17, 47), (20, 34), (20, 35), (20, 42), (20, 47), (21, 34), (21, 35), (21, 40),
  (21, 45), (24, 32), (24, 35), (24, 40), (24, 47), (27, 32), (27, 35), (27, 42),
  (27, 45), (28, 33), (28, 34), (28, 42), (28, 45), (31, 33), (31, 34), (31, 40),
  (31, 47)]

def pairAt (i : Fin 105) : Coordinates × Coordinates :=
  let p := planeCodes[i.1]'(by simp [planeCodes])
  (coordinatesOfCode p.1, coordinatesOfCode p.2)

set_option maxRecDepth 8192 in
lemma pairAt_valid :
    ∀ i : Fin 105,
      0 < code (pairAt i).1 ∧ code (pairAt i).1 < code (pairAt i).2 ∧
      code (pairAt i).2 < code ((pairAt i).1 + (pairAt i).2) ∧
      quadratic (pairAt i).1 = 0 ∧ quadratic (pairAt i).2 = 0 ∧
      quadratic ((pairAt i).1 + (pairAt i).2) = 0 := by decide +kernel

def keyAt (i : Fin 105) : PlaneKey := ⟨pairAt i, pairAt_valid i⟩

set_option maxRecDepth 8192 in
lemma keyAt_lookup :
    ∀ i : Fin 105, planeCodes[i.1]'(by simp [planeCodes]) =
      (code (keyAt i).1.1, code (keyAt i).1.2) := by decide +kernel

lemma planeCodes_nodup : planeCodes.toList.Nodup := by decide +kernel

lemma keyAt_injective : Function.Injective keyAt := by
  intro i j h
  have h' := (keyAt_lookup i).trans ((congrArg (fun s : PlaneKey =>
    (code s.1.1, code s.1.2)) h).trans (keyAt_lookup j).symm)
  exact (List.nodup_iff_injective_getElem.mp planeCodes_nodup) h'

/-- The numbered rows enumerate all coordinate planes. -/
noncomputable def planeIndexEquiv : Fin 105 ≃ PlaneKey :=
  Equiv.ofBijective keyAt ⟨keyAt_injective,
    (Fintype.bijective_iff_injective_and_card keyAt).mpr ⟨keyAt_injective, by
      rw [Fintype.card_fin, card_planeKey]⟩ |>.2⟩

def selectedIndices : Array (Fin 105) := #[
  1, 90, 98, 6, 29, 103, 58, 12, 80, 41, 34, 52, 64,
  61, 75, 94, 45, 79, 99, 8, 31, 15, 20, 68, 69, 22,
  18, 40, 65, 62, 102, 60, 16, 51, 73]

def selectedIndex (i : Fin 35) : Fin 105 :=
  selectedIndices[i.1]'(by simp [selectedIndices])

/-- For every plane index, the nonzero integer coefficients on selected rows. -/
def relationTable : Array (ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) := #[
  (6815744, 0, 0, 262176, 0, 0), (1, 0, 0, 0, 0, 0),
  (74248, 0, 0, 20484, 0, 0), (8456, 0, 0, 4100, 0, 0),
  (561647620, 0, 0, 33826210, 0, 0), (8623498760, 0, 0, 67131396, 0, 0),
  (8, 0, 0, 0, 0, 0), (17254484052, 285736960, 0, 11953792387, 33816576, 0),
  (524288, 0, 0, 0, 0, 0), (1210060801, 0, 0, 268436520, 0, 0),
  (1147008, 0, 0, 8409088, 0, 0), (24676416, 0, 0, 42222632, 0, 0),
  (128, 0, 0, 0, 0, 0), (9831449728, 0, 0, 352323616, 0, 0),
  (19955712, 0, 0, 8406016, 0, 0), (2097152, 0, 0, 0, 0, 0),
  (4294967296, 0, 0, 0, 0, 0), (2290172290, 33816577, 0, 338853972, 17301504, 0),
  (67108864, 0, 0, 0, 0, 0), (41952514, 0, 0, 17960964, 0, 0),
  (4194304, 0, 0, 0, 0, 0), (10880042379, 33816576, 0, 338856020, 17301504, 0),
  (33554432, 0, 0, 0, 0, 0), (4870148, 0, 0, 270632, 0, 0),
  (2189705475, 0, 0, 18514000, 0, 0), (6145, 0, 0, 1032, 0, 0),
  (2323661186, 262145, 0, 355631124, 524288, 0), (3800043778, 134496256, 1, 85100136, 268959760, 0),
  (1183760, 0, 0, 9218, 0, 0), (16, 0, 0, 0, 0, 0),
  (1250173186, 1, 0, 354025500, 0, 0), (1048576, 0, 0, 0, 0, 0),
  (621969412, 0, 0, 41952770, 0, 0), (4630773768, 32, 0, 1214779392, 0, 0),
  (1024, 0, 0, 0, 0, 0), (354058260, 0, 0, 176431363, 0, 0),
  (7, 0, 0, 24, 0, 0), (83888128, 0, 0, 33555456, 0, 0),
  (8768, 0, 0, 16388, 0, 0), (17451620436, 84410368, 0, 10880311691, 33555456, 0),
  (134217728, 0, 0, 0, 0, 0), (512, 0, 0, 0, 0, 0),
  (1160384516, 0, 0, 33818024, 0, 0), (33892266, 0, 0, 86654976, 4100, 0),
  (106496, 0, 0, 20480, 0, 0), (65536, 0, 0, 0, 0, 0),
  (6450915203, 33554472, 262144, 1146257488, 18878468, 524288), (17533995060, 0, 0, 9840125187, 0, 0),
  (167838083, 262144, 0, 86642708, 0, 0), (10498, 0, 0, 135172, 0, 0),
  (612014080, 16777220, 0, 8659882, 33555456, 0), (8589934592, 0, 0, 0, 0, 0),
  (2048, 0, 0, 0, 0, 0), (17186164800, 336758804, 17301504, 11811176584, 142615811, 33816576),
  (264451, 0, 0, 132120, 0, 0), (41280, 0, 0, 20484, 0, 0),
  (5243456, 0, 0, 67125252, 0, 0), (10880033675, 33817600, 0, 271751184, 84410372, 0),
  (64, 0, 0, 0, 0, 0), (138412099, 0, 0, 67108920, 0, 0),
  (2147483648, 0, 0, 0, 0, 0), (8192, 0, 0, 0, 0, 0),
  (536870912, 0, 0, 0, 0, 0), (4597228040, 32, 0, 1214795780, 0, 0),
  (4096, 0, 0, 0, 0, 0), (268435456, 0, 0, 0, 0, 0),
  (659460, 0, 0, 262408, 0, 0), (262568, 0, 0, 2625540, 0, 0),
  (8388608, 0, 0, 0, 0, 0), (16777216, 0, 0, 0, 0, 0),
  (6484410755, 40, 262144, 1095929940, 2097152, 524288), (17532192804, 0, 0, 9831457792, 0, 0),
  (278656, 0, 0, 2105344, 0, 0), (17179869184, 0, 0, 0, 0, 0),
  (168042755, 0, 0, 67768340, 0, 0), (16384, 0, 0, 0, 0, 0),
  (6484418859, 262144, 0, 24285268, 524288, 0), (8757970312, 0, 0, 86513668, 0, 0),
  (17181968484, 337281040, 16777216, 11811168640, 176440323, 0), (131072, 0, 0, 0, 0, 0),
  (256, 0, 0, 0, 0, 0), (1745113093, 0, 0, 268445240, 0, 0),
  (2818854917, 0, 0, 268969552, 0, 0), (2860531970, 262145, 0, 353534016, 524304, 0),
  (1768570881, 4100, 0, 302262160, 40, 0), (1708052, 0, 0, 270595, 0, 0),
  (1314816, 0, 0, 9216, 0, 0), (356126740, 0, 0, 168043907, 0, 0),
  (4564582968, 0, 0, 1210065155, 0, 0), (8623489688, 1024, 0, 85989381, 0, 0),
  (2, 0, 0, 0, 0, 0), (17183180900, 352845840, 0, 11819574658, 168034305, 0),
  (525328, 0, 0, 262145, 0, 0), (9839846403, 0, 0, 353372216, 0, 0),
  (32768, 0, 0, 0, 0, 0), (176432387, 0, 0, 85594132, 0, 0),
  (4336918819, 262144, 0, 24776724, 0, 0), (339378196, 16777216, 0, 176440707, 0, 0),
  (4, 0, 0, 0, 0, 0), (262144, 0, 0, 0, 0, 0),
  (4563664936, 0, 0, 1076367360, 0, 0), (33825571, 0, 0, 67784724, 0, 0),
  (1073741824, 0, 0, 0, 0, 0), (32, 0, 0, 0, 0, 0),
  (17522923604, 17301504, 0, 10880050571, 33816576, 0)]

/-- The six masks for coefficients `1, 2, 3, -1, -2, -3`, in that order. -/
def relationMasks (i : Fin 105) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  relationTable[i.1]'(by simp [relationTable])

def relation (i : Fin 105) : List (Fin 35 × ℤ) :=
  let (p₁, p₂, p₃, n₁, n₂, n₃) := relationMasks i
  (List.finRange 35).filterMap (fun j =>
    if p₁.testBit j.1 then some (j, 1)
    else if p₂.testBit j.1 then some (j, 2)
    else if p₃.testBit j.1 then some (j, 3)
    else if n₁.testBit j.1 then some (j, -1)
    else if n₂.testBit j.1 then some (j, -2)
    else if n₃.testBit j.1 then some (j, -3)
    else none)

def incidence (i : Fin 105) (x : Coordinates) : ℤ :=
  if (keyAt i).contains x then 1 else 0

/-- Evaluate an integer row against values in a ring. -/
def weightedSum {R : Type*} [Ring R] : List (Fin 35 × ℤ) → (Fin 35 → R) → R
  | [], _ => 0
  | (j, c) :: rest, v => (c : R) * v j + weightedSum rest v

set_option maxRecDepth 8192 in
lemma relation_constant : ∀ i : Fin 105, weightedSum (relation i) (fun _ => (1 : ℤ)) = 1 := by
  decide +kernel

set_option maxRecDepth 8192 in
lemma relation_incidence :
    ∀ (i : Fin 105) (x : Coordinates), weightedSum (relation i)
      (fun j => incidence (selectedIndex j) x) = incidence i x := by
  decide +kernel

end Grassmann.DegreeOne.Polar.RankThree
