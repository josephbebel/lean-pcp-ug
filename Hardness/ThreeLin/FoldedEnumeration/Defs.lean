import Hardness.ThreeLin.GraphGame
import CslibFrontier.Computability.PCP.SelectedComposition
import ForMathlib.Combinatorics.FiniteEnumeration
import ForMathlib.Data.Nat.HornerDigits
import PCP.Hastad.FoldedMax3Lin
import Probability.FDist.Pi.Coordinatewise

/-!
# Enumerating the folded Håstad equations

For a constraint graph `G` over `SelectedAlphabet`, the equation list `rawJ G n R` represents
the folded Håstad verifier on the `n`-fold repeated graph game with noise rate `1/R`.
The value theorem is `rawJ_opt` in `Hardness.ThreeLin.FoldedEnumeration.Value`.

* The edge repair `repT` depends only on the edge relation and whether the edge is a loop.
  The game data use the same labels `c0` and `c1` for every graph.
* Questions are numbered by Horner's rule (`horner`) over per-coordinate numbers (`xNat`, `yNat`),
  and the per-coordinate projections by their index in `Fintype.equivFin (𝔸 × 𝔸 → 𝔸)`.
* Folding uses the explicit representative `canonAt p x` (the one of `x, -x` that is `false` at
  the fixed point `p`), and the sign `x p`.
* Noise `1/R` is realised by a uniform `w : Bn → Fin R`, flipped where `w = 0`.
* `loopSem` enumerates the `2m+1` slots at each repetition, updating three Horner accumulators,
  then emits one equation per gadget.
-/

namespace Hardness.ThreeLin.FoldedEnumeration

open Cslib.PCP Games PCP PCP.Hastad

noncomputable section

local notation "𝔸" => SelectedAlphabet

variable {vertices edges : ℕ}

set_option synthInstance.maxSize 2000

/-! ## The game data -/

/-- The all-false label used by the dummy slot and the first slot of a dead edge. -/
def c0 : 𝔸 := (false, fun _ => false)

/-- The label used by the second slot of a dead edge, with only its first bit true. -/
def c1 : 𝔸 := (true, fun _ => false)

theorem c0_ne_c1 : c0 ≠ c1 := by
  intro h
  have := congrArg Prod.fst h
  simp [c0, c1] at this

/-- A valid label pair satisfies the relation `r` and has equal coordinates on a loop. -/
def ValidT (r : 𝔸 → 𝔸 → Prop) (eq : Bool) (p : 𝔸 × 𝔸) : Prop :=
  r p.1 p.2 ∧ (eq = true → p.1 = p.2)

/-- A relation (with loop flag) admitting a valid pair. -/
def LiveT (r : 𝔸 → 𝔸 → Prop) (eq : Bool) : Prop := ∃ p, ValidT r eq p

open Classical in
/-- The repair table keeps each valid pair and replaces an invalid pair whenever a valid pair
exists. -/
def repT (r : 𝔸 → 𝔸 → Prop) (eq : Bool) (p : 𝔸 × 𝔸) : 𝔸 × 𝔸 :=
  if ValidT r eq p then p else if h : LiveT r eq then h.choose else p

theorem valid_iff (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) (e : Fin edges) (p : 𝔸 × 𝔸) :
    GraphGame.Valid G e p ↔ ValidT (G.rel e) (decide (G.src e = G.dst e)) p := by
  simp [GraphGame.Valid, ValidT]

theorem live_iff (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) (e : Fin edges) :
    GraphGame.Live G e ↔ LiveT (G.rel e) (decide (G.src e = G.dst e)) := by
  simp only [GraphGame.Live, LiveT, valid_iff]

/-- The game data use the repair table and the two fixed labels. -/
def data (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) : GraphGame.Data G where
  r e := repT (G.rel e) (decide (G.src e = G.dst e))
  c0 := c0
  c1 := c1
  c_ne := c0_ne_c1
  r_fix := by
    intro e p hp
    rw [valid_iff] at hp
    simp [repT, hp]
  r_valid := by
    classical
    intro e p hl
    rw [live_iff] at hl
    rw [valid_iff]
    by_cases hp : ValidT (G.rel e) (decide (G.src e = G.dst e)) p
    · simp [repT, hp]
    · simp only [repT, hp, ite_false, dite_eq_left hl]
      exact hl.choose_spec

/-- The `n`-fold parallel repetition of the projection game of `G` with data `data G`. -/
abbrev RG (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸) (n : ℕ) :=
  (GraphGame.game G (data G)).parallelRepeat n

/-! ## Cubes, folding representatives, gadgets -/

/-- Repeated left labels. -/
abbrev An (n : ℕ) := Fin n → 𝔸
/-- Repeated right labels. -/
abbrev Bn (n : ℕ) := Fin n → 𝔸 × 𝔸

/-- The left point `(c0, …, c0)`, at which left tables are folded. -/
def a0 (n : ℕ) : An n := fun _ => c0
/-- The right point `((c0, c0), …, (c0, c0))`, at which right tables are folded. -/
def b0 (n : ℕ) : Bn n := fun _ => (c0, c0)

/-- The folding representative is the one of `x, -x` that is `false` at `p`. -/
def canonAt {β : Type} (p : β) (x : BoolCube β) : BoolCube β :=
  if x p then BoolCube.neg x else x

theorem canonAt_apply {β : Type} (p : β) (x : BoolCube β) : canonAt p x p = false := by
  unfold canonAt
  cases h : x p <;> simp [h, BoolCube.neg]

theorem canonAt_neg {β : Type} (p : β) (x : BoolCube β) :
    canonAt p (BoolCube.neg x) = canonAt p x := by
  unfold canonAt
  cases h : x p <;> simp [h, BoolCube.neg]

theorem canonAt_of_false {β : Type} {p : β} {x : BoolCube β} (h : x p = false) :
    canonAt p x = x := by
  simp [canonAt, h]

theorem canonAt_of_true {β : Type} {p : β} {x : BoolCube β} (h : x p = true) :
    canonAt p x = BoolCube.neg x := by
  simp [canonAt, h]

/-- The index of a cube point under `Fintype.equivFin`. -/
def cubeIdx {β : Type} [Fintype β] [DecidableEq β] (x : BoolCube β) : ℕ :=
  (Fintype.equivFin (BoolCube β) x).val

theorem cubeIdx_lt {β : Type} [Fintype β] [DecidableEq β] (x : BoolCube β) :
    cubeIdx x < Fintype.card (BoolCube β) :=
  (Fintype.equivFin (BoolCube β) x).isLt

theorem cubeIdx_injective {β : Type} [Fintype β] [DecidableEq β] :
    Function.Injective (cubeIdx (β := β)) := by
  intro x y h
  exact (Fintype.equivFin (BoolCube β)).injective (Fin.ext h)

/-- Number of left cube points. -/
abbrev CA (n : ℕ) : ℕ := Fintype.card (BoolCube (An n))
/-- Number of right cube points. -/
abbrev CB (n : ℕ) : ℕ := Fintype.card (BoolCube (Bn n))

/-- A gadget comprises the two uniform long-code queries and the uniform noise seed. -/
abbrev Gad (n R : ℕ) := (BoolCube (Bn n) × BoolCube (An n)) × (Bn n → Fin R)

/-- The noise cube flips exactly the coordinates where the seed is zero. -/
def noiseOf {n R : ℕ} (w : Bn n → Fin R) : BoolCube (Bn n) := fun b => decide ((w b).val = 0)

/-- A tuple of per-coordinate projections. -/
abbrev Pt (n : ℕ) := Fin n → (𝔸 × 𝔸 → 𝔸)

/-- The third query multiplies the right query, the pullback of the left query along `pt`,
and the noise cube. -/
def wq {n R : ℕ} (pt : Pt n) (g : Gad n R) : BoolCube (Bn n) :=
  BoolCube.mul (BoolCube.mul g.1.1 (BoolCube.pullback (fun bs i => pt i (bs i)) g.1.2))
    (noiseOf g.2)

/-! ## Numbering -/

/-- The number of projection functions. -/
abbrev Cp : ℕ := Fintype.card (𝔸 × 𝔸 → 𝔸)

theorem Cp_pos : 0 < Cp := Fintype.card_pos

/-- The index of a projection function. -/
def pIdx (f : 𝔸 × 𝔸 → 𝔸) : ℕ := (Fintype.equivFin (𝔸 × 𝔸 → 𝔸) f).val

export ForMathlib (horner)

/-- Decode a Horner number of `n` projection indices. -/
def decodeP (n : ℕ) (c : ℕ) : Pt n := fun i =>
  (Fintype.equivFin (𝔸 × 𝔸 → 𝔸)).symm ⟨c / Cp ^ (n - 1 - i.val) % Cp, Nat.mod_lt _ Cp_pos⟩

variable (G : ConstraintGraph (Fin vertices) (Fin edges) 𝔸)

/-- Number of a left question. -/
def xNat : GraphGame.X G → ℕ
  | none => 0
  | some v => v.val + 1

/-- Number of a right question (or of a slot). -/
def yNat : GraphGame.Y G → ℕ
  | none => 0
  | some (e, t) => 1 + 2 * e.val + t.toNat

/-- The slot of a number below `2m+1`. -/
def slotOfNat (i : ℕ) : GraphGame.Slot G :=
  if i = 0 then none
  else if h : (i - 1) / 2 < edges then some (⟨(i - 1) / 2, h⟩, decide ((i - 1) % 2 = 1))
  else none

/-- Number of a left question tuple. -/
def Unum {n : ℕ} (u : Fin n → GraphGame.X G) : ℕ :=
  horner (vertices + 1) (List.ofFn fun i => xNat G (u i))

/-- Number of a right question tuple. -/
def Vnum {n : ℕ} (v : Fin n → GraphGame.Y G) : ℕ :=
  horner (2 * edges + 1) (List.ofFn fun i => yNat G (v i))

/-- The left variable of a question tuple number `U` and a cube point (an even number). -/
def iL {n : ℕ} (U : ℕ) (y : BoolCube (An n)) : ℕ := 2 * (U * CA n + cubeIdx y)

/-- The right variable of a question tuple number `V` and a cube point (an odd number). -/
def iR {n : ℕ} (V : ℕ) (x : BoolCube (Bn n)) : ℕ := 2 * (V * CB n + cubeIdx x) + 1

/-! ## Equation enumeration -/

/-- The three Horner accumulators (left questions, right questions, projections). -/
abbrev St := ℕ × ℕ × ℕ

/-- One slot's step of the accumulators. -/
def stepSl (st : St) (sl : GraphGame.Slot G) : St :=
  (st.1 * (vertices + 1) + xNat G (GraphGame.slotQ G sl).1,
    st.2.1 * (2 * edges + 1) + yNat G (GraphGame.slotQ G sl).2,
    st.2.2 * Cp + pIdx (GraphGame.proj G (data G) (GraphGame.slotQ G sl).1
      (GraphGame.slotQ G sl).2))

/-- The gadget's equation uses the variables of the three folded query representatives.
The right-hand side is the XOR of their folding signs. -/
def eqSem (n R : ℕ) (st : St) (g : Gad n R) : RawEq :=
  (iR st.2.1 (canonAt (b0 n) g.1.1),
    iL st.1 (canonAt (a0 n) g.1.2),
    iR st.2.1 (canonAt (b0 n) (wq (decodeP n st.2.2) g)),
    xor (g.1.1 (b0 n)) (xor (g.1.2 (a0 n)) (wq (decodeP n st.2.2) g (b0 n))))

/-- Enumerate the gadget equations for one slot tuple in the fixed gadget order. -/
def leafEquations (n R : ℕ) (st : St) : RawThreeLin :=
  List.ofFn fun g => eqSem n R st ((Fintype.equivFin (Gad n R)).symm g)

/-- Enumerate the remaining `k` repetitions by updating the accumulators for each slot.
At depth zero the list contains one equation per gadget. -/
def loopSem (n R : ℕ) : ℕ → St → RawThreeLin :=
  ForMathlib.enumerateAfterSteps
    (List.ofFn fun i : Fin (2 * edges + 1) => slotOfNat G i) (stepSl G)
    (leafEquations n R)

/-- The enumeration visits slot numbers in the order of `List.range` at every level. -/
theorem loopSem_succ (n R k : ℕ) (st : St) :
    loopSem G n R (k + 1) st = (List.range (2 * edges + 1)).flatMap fun i =>
      loopSem G n R k (stepSl G st (slotOfNat G i)) := by
  rw [loopSem, ForMathlib.enumerateAfterSteps, List.flatMap, List.map_ofFn]
  symm
  apply ForMathlib.flatMap_range_eq_flatten_ofFn
  intro i
  rfl

/-- The bit encoding of the equation list can be emitted at the leaves. -/
theorem encode_loopSem (n R k : ℕ) (st : St) :
    (loopSem G n R k st).encode = ForMathlib.enumerateAfterSteps
      (List.ofFn fun i : Fin (2 * edges + 1) => slotOfNat G i) (stepSl G)
      (fun z => (leafEquations n R z).encode)
      k st := by
  simp only [loopSem, RawThreeLin.encode, RawThreeLin.toNats, RawThreeLin.encNats,
    List.flatMap_assoc]
  exact ForMathlib.flatMap_enumerateAfterSteps _ _ _ _ k st

/-- The equation list for `G` with `n` repetitions and noise rate `1/R`, starting with zero
accumulators. -/
def rawJ (n R : ℕ) : RawThreeLin := loopSem G n R n (0, 0, 0)

end

end Hardness.ThreeLin.FoldedEnumeration
