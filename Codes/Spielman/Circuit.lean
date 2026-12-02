import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.WellFounded

/-!
# Fan-in-two Boolean circuits for Spielman's encoder

Two circuit models for the encoders of Spielman's construction (*Linear-time encodable and
decodable error-correcting codes*).

* `BoolCircuit n` is a small straight-line formula language over `n` input wires with gates
  `not`, `and`, `xor`; `letIn` binds a named intermediate wire. `mapVars` renames wires (it
  attaches a local code to a Tanner-graph neighborhood) and `substitute` plugs circuits into the
  input wires. Its `size` counts gates.
* `SharedBinaryEncoderCircuit` is an acyclic multi-output circuit DAG whose `size` counts each
  gate once, however many later gates and outputs use it. It has serial composition `compose`,
  wire selection `wireCircuit` and side-by-side assembly `parallel`, each with its evaluation
  and size identities.

The models do not depend on the circuit model of any PCP verifier. Both `PCP.BGHSV04`
(Ben-Sasson–Goldreich–Harsha–Sudan–Vadhan, *Robust PCPs of proximity, shorter PCPs and
applications to coding*) and `PCP.BGHSV05` (the same authors, *Short PCPs verifiable in
polylogarithmic time*) use them.
-/

namespace Codes.Spielman

/-- Boolean formulas over `n` input wires, with gates `not`, `and`, `xor`, constants, and
`letIn e b`, which evaluates `e` once and makes it available to `b` as the extra wire `n`. -/
inductive BoolCircuit : ℕ → Type
  | var {n : ℕ} : Fin n → BoolCircuit n
  | const {n : ℕ} : Bool → BoolCircuit n
  | not {n : ℕ} : BoolCircuit n → BoolCircuit n
  | and {n : ℕ} : BoolCircuit n → BoolCircuit n → BoolCircuit n
  | xor {n : ℕ} : BoolCircuit n → BoolCircuit n → BoolCircuit n
  | letIn {n : ℕ} : BoolCircuit n → BoolCircuit (n + 1) → BoolCircuit n

namespace BoolCircuit

/-- The Boolean value of a circuit on an assignment to its input wires. -/
def eval : {n : ℕ} → BoolCircuit n → (Fin n → Bool) → Bool
  | _, var i, x => x i
  | _, const b, _ => b
  | _, not a, x => !(eval a x)
  | _, and a b, x => eval a x && eval b x
  | _, xor a b, x => eval a x ^^ eval b x
  | _, letIn e b, x => eval b (Fin.snoc x (eval e x))

/-- The number of `not`, `and` and `xor` gates of a circuit; variables and constants are free, and
the bound expression of a `letIn` is counted once. -/
def size : {n : ℕ} → BoolCircuit n → ℕ
  | _, var _ => 0
  | _, const _ => 0
  | _, not a => size a + 1
  | _, and a b => size a + size b + 1
  | _, xor a b => size a + size b + 1
  | _, letIn e b => size e + size b

/-- The number of wire occurrences in a circuit expression.  This is separate from `size`:
wire fanout is free in a DAG, but substituting a nontrivial circuit for a wire duplicates its
expression in this formula representation. -/
def leaves : {n : ℕ} → BoolCircuit n → ℕ
  | _, var _ => 1
  | _, const _ => 1
  | _, not a => leaves a
  | _, and a b => leaves a + leaves b
  | _, xor a b => leaves a + leaves b
  | _, letIn e b => leaves e + leaves b

/-- Rename the input wires of a circuit along `f : Fin n → Fin m`, keeping the wire bound by each
`letIn` as the new last wire. -/
def mapVars : {n m : ℕ} → (Fin n → Fin m) → BoolCircuit n → BoolCircuit m
  | _, _, f, var i => var (f i)
  | _, _, _, const b => const b
  | _, _, f, not a => not (mapVars f a)
  | _, _, f, and a b => and (mapVars f a) (mapVars f b)
  | _, _, f, xor a b => xor (mapVars f a) (mapVars f b)
  | _, m, f, letIn e b =>
      letIn (mapVars f e)
        (mapVars (Fin.snoc (fun i => (f i).castSucc) (Fin.last m)) b)

@[simp] theorem size_mapVars {n m : ℕ} (f : Fin n → Fin m) (C : BoolCircuit n) :
    (mapVars f C).size = C.size := by
  induction C generalizing m with
  | var => rfl
  | const => rfl
  | not a ih => simp [mapVars, size, ih]
  | and a b iha ihb => simp [mapVars, size, iha, ihb]
  | xor a b iha ihb => simp [mapVars, size, iha, ihb]
  | letIn e b ihe ihb => simp [mapVars, size, ihe, ihb]

@[simp] theorem leaves_mapVars {n m : ℕ} (f : Fin n → Fin m) (C : BoolCircuit n) :
    (mapVars f C).leaves = C.leaves := by
  induction C generalizing m with
  | var => rfl
  | const => rfl
  | not a ih => simp [mapVars, leaves, ih]
  | and a b iha ihb => simp [mapVars, leaves, iha, ihb]
  | xor a b iha ihb => simp [mapVars, leaves, iha, ihb]
  | letIn e b ihe ihb => simp [mapVars, leaves, ihe, ihb]

theorem eval_mapVars {n m : ℕ} (f : Fin n → Fin m) (C : BoolCircuit n)
    (x : Fin m → Bool) :
    (mapVars f C).eval x = C.eval (x ∘ f) := by
  induction C generalizing m with
  | var => rfl
  | const => rfl
  | not a ih => simp [mapVars, eval, ih]
  | and a b iha ihb => simp [mapVars, eval, iha, ihb]
  | xor a b iha ihb => simp [mapVars, eval, iha, ihb]
  | letIn e b ihe ihb =>
      have hcomp :
          (Fin.snoc x ((mapVars f e).eval x) : Fin (m + 1) → Bool) ∘
              (Fin.snoc (fun i => (f i).castSucc) (Fin.last m)) =
            Fin.snoc (x ∘ f) (e.eval (x ∘ f)) := by
        funext i
        refine Fin.lastCases ?_ ?_ i
        · simp [ihe]
        · intro j
          simp
      simp only [mapVars, eval, ihb, hcomp]

/-! ### Substitution / circuit grafting

`mapVars` is sufficient for one Tanner layer, whose local inputs are wires.  The recursive
Spielman encoder also plugs an earlier encoded word into a later local circuit.  This operation
must preserve the `letIn` binding discipline: the freshly bound wire in the body is not one of the
free wires being substituted.
-/

/-- Substitute a circuit for each free input wire of a circuit. -/
def substitute {n m : ℕ} (s : Fin n → BoolCircuit m) :
    BoolCircuit n → BoolCircuit m
  | var i => s i
  | const b => const b
  | not a => not (substitute s a)
  | and a b => and (substitute s a) (substitute s b)
  | xor a b => xor (substitute s a) (substitute s b)
  | letIn e b =>
      let s' : Fin (n + 1) → BoolCircuit (m + 1) :=
        Fin.lastCases (var (Fin.last m))
          (fun i => mapVars Fin.castSucc (s i))
      letIn (substitute s e) (substitute s' b)

/-- Substitution evaluates to the original circuit with each free wire replaced by the
corresponding substituted value. -/
theorem eval_substitute {n m : ℕ} (s : Fin n → BoolCircuit m)
    (C : BoolCircuit n) (x : Fin m → Bool) :
    (substitute s C).eval x = C.eval (fun i => (s i).eval x) := by
  induction C generalizing m with
  | var i => rfl
  | const b => rfl
  | not a ih => simp [substitute, eval, ih]
  | and a b iha ihb => simp [substitute, eval, iha, ihb]
  | xor a b iha ihb => simp [substitute, eval, iha, ihb]
  | letIn e b ihe ihb =>
      let s' : Fin (_ + 1) → BoolCircuit (_ + 1) :=
        Fin.lastCases (var (Fin.last _))
          (fun i => mapVars Fin.castSucc (s i))
      simp only [substitute, eval]
      rw [ihb]
      have he : (substitute s e).eval x = e.eval (fun i => (s i).eval x) := ihe s x
      congr 1
      funext i
      refine Fin.lastCases ?_ ?_ i
      · simp [eval, he, Fin.snoc_last]
      · intro j
        simp [eval_mapVars]

/-! ### Size accounting for composition

The paper's encoder circuit uses shared intermediate wires.  Formula substitution is therefore
used only for fixed-degree local composition here; the theorem below charges every substituted
wire occurrence.  The shared-DAG model `SharedBinaryEncoderCircuit` below charges each
intermediate once.
-/

/-- Substituting circuits of size at most `B` into the wires of `C` costs at most `B` gates per
wire occurrence: `size (substitute s C) ≤ size C + B * leaves C`. -/
theorem size_substitute_le {n m : ℕ} (s : Fin n → BoolCircuit m) (B : ℕ)
    (hs : ∀ i, (s i).size ≤ B) (C : BoolCircuit n) :
    (substitute s C).size ≤ C.size + B * C.leaves := by
  induction C generalizing m with
  | var i =>
      simpa [substitute, size, leaves] using hs i
  | const b => simp [substitute, size, leaves]
  | not a ih =>
      simp only [substitute, size, leaves]
      have h := ih s hs
      calc
        (substitute s a).size + 1 ≤ a.size + B * a.leaves + 1 :=
          Nat.add_le_add_right h 1
        _ = (a.size + 1) + B * a.leaves := by omega
  | and a b iha ihb =>
      simp only [substitute, size, leaves]
      have ha := iha s hs
      have hb := ihb s hs
      calc
        (substitute s a).size + (substitute s b).size + 1 ≤
            (a.size + B * a.leaves) + (b.size + B * b.leaves) + 1 := by
          exact Nat.add_le_add_right (Nat.add_le_add ha hb) 1
        _ = (a.size + b.size + 1) + B * (a.leaves + b.leaves) := by
          simp only [Nat.mul_add]
          omega
  | xor a b iha ihb =>
      simp only [substitute, size, leaves]
      have ha := iha s hs
      have hb := ihb s hs
      calc
        (substitute s a).size + (substitute s b).size + 1 ≤
            (a.size + B * a.leaves) + (b.size + B * b.leaves) + 1 := by
          exact Nat.add_le_add_right (Nat.add_le_add ha hb) 1
        _ = (a.size + b.size + 1) + B * (a.leaves + b.leaves) := by
          simp only [Nat.mul_add]
          omega
  | letIn e b ihe ihb =>
      let s' : Fin (_ + 1) → BoolCircuit (_ + 1) :=
        Fin.lastCases (var (Fin.last m))
          (fun i => mapVars Fin.castSucc (s i))
      have hs' : ∀ i, (s' i).size ≤ B := by
        intro i
        refine Fin.lastCases ?_ ?_ i
        · simp [s', size]
        · intro j
          simp [s', hs j]
      have he := ihe s hs
      have hb := ihb s' hs'
      simp only [substitute, size, leaves]
      calc
        (substitute s e).size + (substitute s' b).size ≤
            (e.size + B * e.leaves) + (b.size + B * b.leaves) :=
          Nat.add_le_add he hb
        _ = (e.size + b.size) + B * (e.leaves + b.leaves) := by
          simp only [Nat.mul_add]
          omega

end BoolCircuit

/-! ## Shared multi-output circuits

Spielman's encoder circuit is a circuit with many outputs and fanout: an intermediate
value computed once may feed many later gates and output wires. A vector of independent formulas
does not model that sharing, so `BinaryECCFamily` uses the DAG model below. Nodes may refer to
any node index; the field `acyclic` gives the well-founded evaluation order.
-/

/-- A node of a shared circuit with `inputs` input wires and `nodes` nodes: an input wire, a
constant, a copy of another node, or a `not`/`and`/`xor` gate on other nodes. -/
inductive SharedNode (inputs nodes : ℕ)
  | var : Fin inputs → SharedNode inputs nodes
  | const : Bool → SharedNode inputs nodes
  /-- A non-gate wire alias.  This is what lets a composed circuit share an earlier output. -/
  | wire : Fin nodes → SharedNode inputs nodes
  | not : Fin nodes → SharedNode inputs nodes
  | and : Fin nodes → Fin nodes → SharedNode inputs nodes
  | xor : Fin nodes → Fin nodes → SharedNode inputs nodes

namespace SharedNode

/-- The node is a gate (`not`, `and` or `xor`), so it counts towards the circuit size. -/
def isGate {inputs nodes : ℕ} : SharedNode inputs nodes → Prop
  | var _ => False
  | const _ => False
  | wire _ => False
  | not _ => True
  | and _ _ => True
  | xor _ _ => True

/-- `u` is a direct argument of the node `v`. -/
def edgeTo {inputs nodes : ℕ} (node : Fin nodes → SharedNode inputs nodes)
    (u v : Fin nodes) : Prop :=
  match node v with
  | wire w => u = w
  | not w => u = w
  | and l r => u = l ∨ u = r
  | xor l r => u = l ∨ u = r
  | _ => False

end SharedNode

/-- A finite acyclic Boolean circuit with a vector of output wires.  Its `gates` field is exact,
so `size` counts shared gates once rather than once per output. -/
structure SharedBinaryEncoderCircuit (inputs outputs : ℕ) where
  nNodes : ℕ
  node : Fin nNodes → SharedNode inputs nNodes
  gates : Finset (Fin nNodes)
  outputs : Fin outputs → Fin nNodes
  gates_are_gates : ∀ g ∈ gates, (node g).isGate
  gates_complete : ∀ g, (node g).isGate → g ∈ gates
  acyclic : ∀ g, ¬ Relation.TransGen (SharedNode.edgeTo node) g g

namespace SharedBinaryEncoderCircuit

/-! ### Disjoint node embeddings -/

/-- The embedding of the first block `Fin left` into `Fin (left + right)`. -/
def leftNode {left right : ℕ} (i : Fin left) : Fin (left + right) := Fin.castAdd right i

/-- The embedding of the second block `Fin right` into `Fin (left + right)`, shifted by `left`. -/
def rightNode {left right : ℕ} (i : Fin right) : Fin (left + right) := Fin.natAdd left i

@[simp] theorem leftNode_val {left right : ℕ} (i : Fin left) :
    (leftNode (right := right) i : ℕ) = i := rfl

@[simp] theorem rightNode_val {left right : ℕ} (i : Fin right) :
    (rightNode (left := left) i : ℕ) = left + i := rfl

theorem leftNode_injective {left right : ℕ} :
    Function.Injective (leftNode (left := left) (right := right)) := by
  intro i j h
  apply Fin.ext
  simpa [leftNode] using congrArg Fin.val h

theorem rightNode_injective {left right : ℕ} :
    Function.Injective (rightNode (left := left) (right := right)) := by
  intro i j h
  apply Fin.ext
  have hv := congrArg Fin.val h
  simpa [rightNode] using hv

theorem leftNode_ne_rightNode {left right : ℕ} (i : Fin left) (j : Fin right) :
    leftNode (right := right) i ≠ rightNode (left := left) j := by
  intro h
  have hv := congrArg Fin.val h
  simp [leftNode, rightNode] at hv
  omega

@[simp] theorem leftNode_eq_leftNode {left right : ℕ} (i j : Fin left) :
    leftNode (right := right) i = leftNode (right := right) j ↔ i = j := by
  constructor
  · intro h
    exact leftNode_injective (left := left) (right := right) h
  · intro h
    simp [h]

@[simp] theorem rightNode_eq_rightNode {left right : ℕ} (i j : Fin right) :
    rightNode (left := left) i = rightNode (left := left) j ↔ i = j := by
  constructor
  · intro h
    exact rightNode_injective (left := left) (right := right) h
  · intro h
    simp [h]

@[simp] theorem rightNode_ne_leftNode {left right : ℕ} (i : Fin right) (j : Fin left) :
    rightNode (left := left) i ≠ leftNode (right := right) j := by
  intro h
  exact leftNode_ne_rightNode j i h.symm

/-- Node `i` of `C`, as a node of `compose C D` (its arguments embedded by `leftNode`). -/
def composeLeftNode {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (i : Fin C.nNodes) : SharedNode inputs (C.nNodes + D.nNodes) :=
  match C.node i with
  | SharedNode.var k => SharedNode.var k
  | SharedNode.const b => SharedNode.const b
  | SharedNode.wire w => SharedNode.wire (leftNode w)
  | SharedNode.not w => SharedNode.not (leftNode w)
  | SharedNode.and l r => SharedNode.and (leftNode l) (leftNode r)
  | SharedNode.xor l r => SharedNode.xor (leftNode l) (leftNode r)

/-- Node `j` of `D`, as a node of `compose C D`: an input node `k` of `D` becomes a copy of output
`k` of `C`, and other arguments are embedded by `rightNode`. -/
def composeRightNode {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (j : Fin D.nNodes) : SharedNode inputs (C.nNodes + D.nNodes) :=
  match D.node j with
  | SharedNode.var k => SharedNode.wire (leftNode (C.outputs k))
  | SharedNode.const b => SharedNode.const b
  | SharedNode.wire w => SharedNode.wire (rightNode w)
  | SharedNode.not w => SharedNode.not (rightNode w)
  | SharedNode.and l r => SharedNode.and (rightNode l) (rightNode r)
  | SharedNode.xor l r => SharedNode.xor (rightNode l) (rightNode r)

/-- The node table of `compose C D`: the nodes of `C` followed by the nodes of `D`. -/
def composeNode {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    Fin (C.nNodes + D.nNodes) → SharedNode inputs (C.nNodes + D.nNodes) :=
  Fin.addCases (composeLeftNode C D) (composeRightNode C D)

theorem composeLeftNode_isGate {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (i : Fin C.nNodes) :
    (composeLeftNode C D i).isGate ↔ (C.node i).isGate := by
  cases h : C.node i <;> simp [composeLeftNode, h, SharedNode.isGate]

theorem composeRightNode_isGate {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (j : Fin D.nNodes) :
    (composeRightNode C D j).isGate ↔ (D.node j).isGate := by
  cases h : D.node j <;> simp [composeRightNode, h, SharedNode.isGate]

/-- `u` is a direct argument of node `v` in `C`. -/
def edgeTo {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (u v : Fin C.nNodes) : Prop := SharedNode.edgeTo C.node u v

theorem wellFounded {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    WellFounded (Relation.TransGen C.edgeTo) := by
  have h_irrefl : Std.Irrefl (Relation.TransGen C.edgeTo) :=
    ⟨fun g hgg => C.acyclic g hgg⟩
  let : Std.Irrefl (Relation.TransGen C.edgeTo) := h_irrefl
  exact Finite.wellFounded_of_trans_of_irrefl (Relation.TransGen C.edgeTo)

@[simp] theorem composeNode_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (i : Fin C.nNodes) :
    composeNode C D (leftNode (right := D.nNodes) i) = composeLeftNode C D i := by
  exact Fin.addCases_left _

@[simp] theorem composeNode_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) (j : Fin D.nNodes) :
    composeNode C D (rightNode (left := C.nNodes) j) = composeRightNode C D j := by
  exact Fin.addCases_right _

/-- The argument relation of `compose C D`. -/
def composeEdgeTo {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (u v : Fin (C.nNodes + D.nNodes)) : Prop :=
  SharedNode.edgeTo (composeNode C D) u v

theorem composeEdgeTo_left_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (u v : Fin C.nNodes) :
    composeEdgeTo C D (leftNode (right := D.nNodes) u) (leftNode (right := D.nNodes) v) ↔
      C.edgeTo u v := by
  change SharedNode.edgeTo (composeNode C D)
      (leftNode (right := D.nNodes) u) (leftNode (right := D.nNodes) v) ↔ C.edgeTo u v
  simp only [SharedNode.edgeTo]
  rw [composeNode_left]
  cases h : C.node v <;>
    simp [ composeLeftNode, edgeTo, SharedNode.edgeTo, h,
      leftNode_eq_leftNode]

theorem composeEdgeTo_right_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (u v : Fin D.nNodes) :
    composeEdgeTo C D (rightNode (left := C.nNodes) u) (rightNode (left := C.nNodes) v) ↔
      D.edgeTo u v := by
  change SharedNode.edgeTo (composeNode C D)
      (rightNode (left := C.nNodes) u) (rightNode (left := C.nNodes) v) ↔ D.edgeTo u v
  simp only [SharedNode.edgeTo]
  rw [composeNode_right]
  cases h : D.node v <;>
    simp [ composeRightNode, edgeTo, SharedNode.edgeTo, h,
      rightNode_eq_rightNode]

theorem composeEdgeTo_right_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (u : Fin D.nNodes) (v : Fin C.nNodes) :
    ¬ composeEdgeTo C D (rightNode (left := C.nNodes) u)
        (leftNode (right := D.nNodes) v) := by
  change ¬ SharedNode.edgeTo (composeNode C D)
      (rightNode (left := C.nNodes) u) (leftNode (right := D.nNodes) v)
  simp only [SharedNode.edgeTo]
  rw [composeNode_left]
  cases h : C.node v <;>
    simp [ composeLeftNode,   h,
      rightNode_ne_leftNode]

/-- Splits a node of `compose C D` into a node of `C` or a node of `D`. -/
def composeTag {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    Fin (C.nNodes + D.nNodes) → Fin C.nNodes ⊕ Fin D.nNodes :=
  Fin.addCases Sum.inl Sum.inr

/-- A well-founded order on the nodes of `compose C D`: reachability within `C` or within `D`, and
every node of `C` below every node of `D`. -/
def composeRankRel {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    (Fin C.nNodes ⊕ Fin D.nNodes) → (Fin C.nNodes ⊕ Fin D.nNodes) → Prop
  | Sum.inl u, Sum.inl v => Relation.TransGen C.edgeTo u v
  | Sum.inl _, Sum.inr _ => True
  | Sum.inr _, Sum.inl _ => False
  | Sum.inr u, Sum.inr v => Relation.TransGen D.edgeTo u v

theorem composeRankRel_wellFounded {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    WellFounded (composeRankRel C D) := by
  let leftAcc : ∀ u : Fin C.nNodes, Acc (composeRankRel C D) (Sum.inl u) :=
    fun u => Acc.recOn (C.wellFounded.apply u)
      (fun u _ ih =>
        Acc.intro (Sum.inl u) (fun t ht =>
          match t with
          | Sum.inl v => ih v ht
          | Sum.inr v => False.elim ht))
  let rightAcc : ∀ v : Fin D.nNodes, Acc (composeRankRel C D) (Sum.inr v) :=
    fun v => Acc.recOn (D.wellFounded.apply v)
      (fun v _ ih =>
        Acc.intro (Sum.inr v) (fun t ht =>
          match t with
          | Sum.inl u => leftAcc u
          | Sum.inr u => ih u ht))
  have hsum : ∀ s : Fin C.nNodes ⊕ Fin D.nNodes, Acc (composeRankRel C D) s := by
    intro s
    cases s with
    | inl u => exact leftAcc u
    | inr u => exact rightAcc u
  exact ⟨hsum⟩

theorem composeEdgeTo_rankRel {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    {u v : Fin (C.nNodes + D.nNodes)} (h : composeEdgeTo C D u v) :
    composeRankRel C D (composeTag C D u) (composeTag C D v) := by
  induction u using Fin.addCases with
  | left u =>
    induction v using Fin.addCases with
    | left v =>
      simpa [composeTag, composeRankRel] using
        (Relation.TransGen.single ((composeEdgeTo_left_left C D u v).mp h))
    | right v =>
      simp [composeTag, composeRankRel]
  | right u =>
    induction v using Fin.addCases with
    | left v =>
      exact (composeEdgeTo_right_left C D u v h).elim
    | right v =>
      simpa [composeTag, composeRankRel] using
        (Relation.TransGen.single ((composeEdgeTo_right_right C D u v).mp h))

theorem composeEdgeTo_wellFounded {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    WellFounded (composeEdgeTo C D) := by
  apply WellFounded.mono
    (WellFounded.onFun (f := composeTag C D) (composeRankRel_wellFounded C D))
  intro u v h
  exact composeEdgeTo_rankRel C D h

/-- The gates of `compose C D`: the embedded gates of `C` and of `D`. -/
def composeGates {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) : Finset (Fin (C.nNodes + D.nNodes)) :=
  C.gates.image (leftNode (right := D.nNodes)) ∪
    D.gates.image (rightNode (left := C.nNodes))

/-- Compose two shared circuits by placing their node DAGs side by side and redirecting every
`D` input node to the corresponding output wire of `C`.  The two gate sets remain disjoint, so a
gate already computed by `C` is charged only once even when several `D` gates use it. -/
def compose {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    SharedBinaryEncoderCircuit inputs outputs where
  nNodes := C.nNodes + D.nNodes
  node := composeNode C D
  gates := composeGates C D
  outputs := fun j => rightNode (left := C.nNodes) (D.outputs j)
  gates_are_gates := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
      rw [composeNode_left]
      exact (composeLeftNode_isGate C D u).2 (C.gates_are_gates u hu)
    · rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
      rw [composeNode_right]
      exact (composeRightNode_isGate C D u).2 (D.gates_are_gates u hu)
  gates_complete := by
    intro g hg
    induction g using Fin.addCases with
    | left g =>
        have hnode : composeNode C D (Fin.castAdd D.nNodes g) = composeLeftNode C D g :=
          composeNode_left C D g
        rw [hnode] at hg
        have hgc : g ∈ C.gates := C.gates_complete g
          ((composeLeftNode_isGate C D g).1 hg)
        apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr ⟨g, hgc, rfl⟩
    | right g =>
        have hnode : composeNode C D (Fin.natAdd C.nNodes g) = composeRightNode C D g :=
          composeNode_right C D g
        rw [hnode] at hg
        have hgd : g ∈ D.gates := D.gates_complete g
          ((composeRightNode_isGate C D g).1 hg)
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨g, hgd, rfl⟩
  acyclic := by
    intro g hcycle
    change Relation.TransGen (composeEdgeTo C D) g g at hcycle
    exact (composeEdgeTo_wellFounded C D).transGen.irrefl.irrefl g hcycle

@[simp] theorem compose_nNodes {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    (compose C D).nNodes = C.nNodes + D.nNodes := rfl

/-- The value of node `g` of `C` on input `x`, by well-founded recursion along the argument
relation. -/
noncomputable def eval {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (g : Fin C.nNodes) : Bool :=
  WellFounded.fix (C.wellFounded)
    (fun g' rec =>
      match h : C.node g' with
      | SharedNode.var i => x i
      | SharedNode.const b => b
      | SharedNode.wire w => rec w (Relation.TransGen.single (by
          simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]))
      | SharedNode.not w =>
          let h_edge : C.edgeTo w g' := by
            simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
          !(rec w (Relation.TransGen.single h_edge))
      | SharedNode.and l r =>
          let l_edge : C.edgeTo l g' := by
            simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
          let r_edge : C.edgeTo r g' := by
            simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
          (rec l (Relation.TransGen.single l_edge)) &&
            (rec r (Relation.TransGen.single r_edge))
      | SharedNode.xor l r =>
          let l_edge : C.edgeTo l g' := by
            simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
          let r_edge : C.edgeTo r g' := by
            simp [SharedBinaryEncoderCircuit.edgeTo, SharedNode.edgeTo, h]
          (rec l (Relation.TransGen.single l_edge)) ^^
            (rec r (Relation.TransGen.single r_edge))
    ) g

theorem eval_eq {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (g : Fin C.nNodes) :
    C.eval x g = match C.node g with
      | SharedNode.var i => x i
      | SharedNode.const b => b
      | SharedNode.wire w => C.eval x w
      | SharedNode.not w => !(C.eval x w)
      | SharedNode.and l r => C.eval x l && C.eval x r
      | SharedNode.xor l r => C.eval x l ^^ C.eval x r := by
  unfold eval
  rw [WellFounded.fix_eq]
  split <;> simp_all

theorem eval_compose_left {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (x : Fin inputs → Bool) (i : Fin C.nNodes) :
    (compose C D).eval x (leftNode (right := D.nNodes) i) = C.eval x i := by
  apply WellFounded.induction C.wellFounded i
  intro i ih
  change (compose C D).eval x
      (Fin.cast (by rfl) (leftNode (right := D.nNodes) i)) = C.eval x i
  rw [eval_eq (C := compose C D), eval_eq (C := C)]
  have hnode :
      (compose C D).node
          (Fin.cast (by rfl) (leftNode (right := D.nNodes) i)) =
        composeLeftNode C D i := by
    exact composeNode_left C D i
  rw [hnode]
  cases h : C.node i with
  | var j => simp [composeLeftNode, h]
  | const b => simp [composeLeftNode, h]
  | wire w =>
      have hw : C.edgeTo w i := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeLeftNode, h]
      exact ih w (Relation.TransGen.single hw)
  | not w =>
      have hw : C.edgeTo w i := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeLeftNode, h]
      rw [ih w (Relation.TransGen.single hw)]
  | and l r =>
      have hl : C.edgeTo l i := by
        simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeLeftNode, h,
        ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : C.edgeTo l i := by
        simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeLeftNode, h,
        ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

/-- The values of the output wires of `C` on input `x`. -/
noncomputable def evalOutputs {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) : Fin outputs → Bool :=
  fun j => C.eval x (C.outputs j)

@[simp] theorem evalOutputs_apply {inputs outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs)
    (x : Fin inputs → Bool) (j : Fin outputs) :
    C.evalOutputs x j = C.eval x (C.outputs j) := rfl

theorem eval_compose_right {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (x : Fin inputs → Bool) (j : Fin D.nNodes) :
    (compose C D).eval x (rightNode (left := C.nNodes) j) =
      D.eval (C.evalOutputs x) j := by
  apply WellFounded.induction D.wellFounded j
  intro j ih
  change (compose C D).eval x
      (Fin.cast (by rfl) (rightNode (left := C.nNodes) j)) =
    D.eval (C.evalOutputs x) j
  rw [eval_eq (C := compose C D), eval_eq (C := D)]
  have hnode :
      (compose C D).node
          (Fin.cast (by rfl) (rightNode (left := C.nNodes) j)) =
        composeRightNode C D j := by
    exact composeNode_right C D j
  rw [hnode]
  cases h : D.node j with
  | var k =>
      simpa [composeRightNode, h, evalOutputs] using
        (eval_compose_left C D x (C.outputs k))
  | const b => simp [composeRightNode, h]
  | wire w =>
      have hw : D.edgeTo w j := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeRightNode, h]
      exact ih w (Relation.TransGen.single hw)
  | not w =>
      have hw : D.edgeTo w j := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeRightNode, h]
      rw [ih w (Relation.TransGen.single hw)]
  | and l r =>
      have hl : D.edgeTo l j := by
        simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeRightNode, h,
        ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : D.edgeTo l j := by
        simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by
        simp [edgeTo, h, SharedNode.edgeTo]
      simp [composeRightNode, h,
        ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

/-- Serial composition computes the composite map: `compose C D` outputs `D (C x)`. -/
theorem compose_evalOutputs {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs)
    (x : Fin inputs → Bool) :
    (compose C D).evalOutputs x = D.evalOutputs (C.evalOutputs x) := by
  funext j
  simpa [evalOutputs, compose] using
    (eval_compose_right C D x (D.outputs j))

/-- The number of gates of a shared circuit, each counted once. -/
def size {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) : ℕ :=
  C.gates.card

theorem size_nonneg {inputs outputs : ℕ} (C : SharedBinaryEncoderCircuit inputs outputs) :
    0 ≤ C.size := Nat.zero_le _

/-- Serial composition adds gate counts: `size (compose C D) = size C + size D`. -/
theorem compose_size {inputs middle outputs : ℕ}
    (C : SharedBinaryEncoderCircuit inputs middle)
    (D : SharedBinaryEncoderCircuit middle outputs) :
    (compose C D).size = C.size + D.size := by
  unfold SharedBinaryEncoderCircuit.size compose composeGates
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · exact rightNode_injective (left := C.nNodes) (right := D.nNodes)
    · exact leftNode_injective (left := C.nNodes) (right := D.nNodes)
  · rw [Finset.disjoint_left]
    intro g hgC hgD
    rcases Finset.mem_image.mp hgC with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hgD with ⟨v, _, h⟩
    exact rightNode_ne_leftNode v u h

/-! ### Wire and parallel assembly

The recursive encoder needs two structural operations in addition to serial composition.  A wire
circuit selects existing input wires without introducing gates, and parallel assembly puts two
circuits with the same input block side by side.  Both operations preserve the shared-DAG
accounting: selectors have size zero and parallel assembly takes the disjoint union of gate sets.
-/

/-- The gate-free circuit whose output `j` is the input wire `f j`. -/
def wireCircuit {inputs outputs : ℕ} (f : Fin outputs → Fin inputs) :
    SharedBinaryEncoderCircuit inputs outputs where
  nNodes := inputs
  node := fun i => SharedNode.var i
  gates := ∅
  outputs := f
  gates_are_gates := by simp
  gates_complete := by
    intro g hg
    simp [SharedNode.isGate] at hg
  acyclic := by
    intro g hcycle
    have hfalse : ∀ u v : Fin inputs,
        ¬ SharedNode.edgeTo (fun i : Fin inputs => SharedNode.var i) u v := by
      intro u v h
      simp [SharedNode.edgeTo] at h
    have no_path : ∀ (u v : Fin inputs),
        Relation.TransGen (SharedNode.edgeTo
          (fun i : Fin inputs => SharedNode.var i)) u v → False := by
      intro u v h
      induction h with
      | single h => exact hfalse _ _ h
      | tail h _ ih => exact ih
    exact no_path g g hcycle

@[simp] theorem wireCircuit_nNodes {inputs outputs : ℕ} (f : Fin outputs → Fin inputs) :
    (wireCircuit f).nNodes = inputs := rfl

theorem wireCircuit_size {inputs outputs : ℕ} (f : Fin outputs → Fin inputs) :
    (wireCircuit f).size = 0 := by
  rfl

theorem wireCircuit_evalOutputs {inputs outputs : ℕ} (f : Fin outputs → Fin inputs)
    (x : Fin inputs → Bool) :
    (wireCircuit f).evalOutputs x = fun j => x (f j) := by
  funext j
  change (wireCircuit f).eval x
      (Fin.cast (wireCircuit_nNodes f).symm (f j)) = x (f j)
  rw [eval_eq]
  simp [wireCircuit]

/-- Node `i` of `C`, as a node of `parallel C D` (its arguments embedded by `leftNode`). -/
def parallelLeftNode {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (i : Fin C.nNodes) : SharedNode inputs (C.nNodes + D.nNodes) :=
  match C.node i with
  | SharedNode.var k => SharedNode.var k
  | SharedNode.const b => SharedNode.const b
  | SharedNode.wire w => SharedNode.wire (leftNode w)
  | SharedNode.not w => SharedNode.not (leftNode w)
  | SharedNode.and l r => SharedNode.and (leftNode l) (leftNode r)
  | SharedNode.xor l r => SharedNode.xor (leftNode l) (leftNode r)

/-- Node `j` of `D`, as a node of `parallel C D` (its arguments embedded by `rightNode`; input
nodes stay input nodes). -/
def parallelRightNode {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (j : Fin D.nNodes) : SharedNode inputs (C.nNodes + D.nNodes) :=
  match D.node j with
  | SharedNode.var k => SharedNode.var k
  | SharedNode.const b => SharedNode.const b
  | SharedNode.wire w => SharedNode.wire (rightNode w)
  | SharedNode.not w => SharedNode.not (rightNode w)
  | SharedNode.and l r => SharedNode.and (rightNode l) (rightNode r)
  | SharedNode.xor l r => SharedNode.xor (rightNode l) (rightNode r)

/-- The node table of `parallel C D`: the nodes of `C` followed by the nodes of `D`. -/
def parallelNode {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    Fin (C.nNodes + D.nNodes) → SharedNode inputs (C.nNodes + D.nNodes) :=
  Fin.addCases (parallelLeftNode C D) (parallelRightNode C D)

@[simp] theorem parallelNode_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (i : Fin C.nNodes) :
    parallelNode C D (leftNode (right := D.nNodes) i) = parallelLeftNode C D i := by
  exact Fin.addCases_left _

@[simp] theorem parallelNode_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (j : Fin D.nNodes) :
    parallelNode C D (rightNode (left := C.nNodes) j) = parallelRightNode C D j := by
  exact Fin.addCases_right _

theorem parallelLeftNode_isGate {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (i : Fin C.nNodes) :
    (parallelLeftNode C D i).isGate ↔ (C.node i).isGate := by
  cases h : C.node i <;> simp [parallelLeftNode, h, SharedNode.isGate]

theorem parallelRightNode_isGate {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) (j : Fin D.nNodes) :
    (parallelRightNode C D j).isGate ↔ (D.node j).isGate := by
  cases h : D.node j <;> simp [parallelRightNode, h, SharedNode.isGate]

/-- The argument relation of `parallel C D`. -/
def parallelEdgeTo {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (u v : Fin (C.nNodes + D.nNodes)) : Prop :=
  SharedNode.edgeTo (parallelNode C D) u v

theorem parallelEdgeTo_left_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (u v : Fin C.nNodes) :
    parallelEdgeTo C D (leftNode (right := D.nNodes) u) (leftNode (right := D.nNodes) v) ↔
      C.edgeTo u v := by
  unfold parallelEdgeTo
  have hv : parallelNode C D (leftNode (right := D.nNodes) v) = parallelLeftNode C D v :=
    parallelNode_left C D v
  simp only [SharedNode.edgeTo]
  rw [hv]
  cases h : C.node v <;>
    simp [parallelLeftNode, edgeTo, SharedNode.edgeTo, h, leftNode_eq_leftNode]

theorem parallelEdgeTo_right_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (u v : Fin D.nNodes) :
    parallelEdgeTo C D (rightNode (left := C.nNodes) u) (rightNode (left := C.nNodes) v) ↔
      D.edgeTo u v := by
  unfold parallelEdgeTo
  have hv : parallelNode C D (rightNode (left := C.nNodes) v) = parallelRightNode C D v :=
    parallelNode_right C D v
  simp only [SharedNode.edgeTo]
  rw [hv]
  cases h : D.node v <;>
    simp [parallelRightNode, edgeTo, SharedNode.edgeTo, h, rightNode_eq_rightNode]

theorem parallelEdgeTo_cross {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (u : Fin C.nNodes) (v : Fin D.nNodes) :
    ¬ parallelEdgeTo C D (leftNode (right := D.nNodes) u)
        (rightNode (left := C.nNodes) v) ∧
      ¬ parallelEdgeTo C D (rightNode (left := C.nNodes) v)
        (leftNode (right := D.nNodes) u) := by
  constructor <;> intro h
  · unfold parallelEdgeTo at h
    have hv : parallelNode C D (rightNode (left := C.nNodes) v) = parallelRightNode C D v :=
      parallelNode_right C D v
    simp only [SharedNode.edgeTo] at h
    rw [hv] at h
    cases hv : D.node v <;>
      simp [parallelRightNode,   hv, leftNode_ne_rightNode] at h
  · unfold parallelEdgeTo at h
    have hu : parallelNode C D (leftNode (right := D.nNodes) u) = parallelLeftNode C D u :=
      parallelNode_left C D u
    simp only [SharedNode.edgeTo] at h
    rw [hu] at h
    cases hu : C.node u <;>
      simp [parallelLeftNode,   hu, rightNode_ne_leftNode] at h

/-- A well-founded order on the nodes of `parallel C D`: reachability within `C` or within `D`;
nodes of different blocks are incomparable. -/
def parallelRankRel {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    (Fin C.nNodes ⊕ Fin D.nNodes) → (Fin C.nNodes ⊕ Fin D.nNodes) → Prop
  | Sum.inl u, Sum.inl v => Relation.TransGen C.edgeTo u v
  | Sum.inr u, Sum.inr v => Relation.TransGen D.edgeTo u v
  | _, _ => False

theorem parallelRankRel_wellFounded {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    WellFounded (parallelRankRel C D) := by
  let leftAcc : ∀ u : Fin C.nNodes, Acc (parallelRankRel C D) (Sum.inl u) :=
    fun u => Acc.recOn (C.wellFounded.apply u)
      (fun u _ ih => Acc.intro (Sum.inl u) (fun t ht =>
        match t with
        | Sum.inl v => ih v ht
        | Sum.inr v => False.elim ht))
  let rightAcc : ∀ v : Fin D.nNodes, Acc (parallelRankRel C D) (Sum.inr v) :=
    fun v => Acc.recOn (D.wellFounded.apply v)
      (fun v _ ih => Acc.intro (Sum.inr v) (fun t ht =>
        match t with
        | Sum.inl u => False.elim ht
        | Sum.inr u => ih u ht))
  refine ⟨fun s => ?_⟩
  cases s with
  | inl u => exact leftAcc u
  | inr v => exact rightAcc v

theorem parallelEdgeTo_rankRel {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    {u v : Fin (C.nNodes + D.nNodes)} (h : parallelEdgeTo C D u v) :
    parallelRankRel C D
        (Fin.addCases Sum.inl Sum.inr u) (Fin.addCases Sum.inl Sum.inr v) := by
  induction u using Fin.addCases with
  | left u =>
      induction v using Fin.addCases with
      | left v =>
          simpa [parallelRankRel] using
            (Relation.TransGen.single ((parallelEdgeTo_left_left C D u v).mp h))
      | right v => exact False.elim ((parallelEdgeTo_cross C D u v).1 h)
  | right u =>
      induction v using Fin.addCases with
      | left v => exact False.elim ((parallelEdgeTo_cross C D v u).2 h)
      | right v =>
          simpa [parallelRankRel] using
            (Relation.TransGen.single ((parallelEdgeTo_right_right C D u v).mp h))

/-- The gates of `parallel C D`: the embedded gates of `C` and of `D`. -/
def parallelGates {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) : Finset (Fin (C.nNodes + D.nNodes)) :=
  C.gates.image (leftNode (right := D.nNodes)) ∪
    D.gates.image (rightNode (left := C.nNodes))

/-- Two circuits on the same inputs side by side, with the outputs of `C` followed by those of
`D`. -/
def parallel {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    SharedBinaryEncoderCircuit inputs (outputs₁ + outputs₂) where
  nNodes := C.nNodes + D.nNodes
  node := parallelNode C D
  gates := parallelGates C D
  outputs := Fin.append
    (fun i => leftNode (right := D.nNodes) (C.outputs i))
    (fun j => rightNode (left := C.nNodes) (D.outputs j))
  gates_are_gates := by
    intro g hg
    rcases Finset.mem_union.mp hg with hg | hg
    · rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
      rw [parallelNode_left]
      exact (parallelLeftNode_isGate C D u).2 (C.gates_are_gates u hu)
    · rcases Finset.mem_image.mp hg with ⟨u, hu, rfl⟩
      rw [parallelNode_right]
      exact (parallelRightNode_isGate C D u).2 (D.gates_are_gates u hu)
  gates_complete := by
    intro g hg
    induction g using Fin.addCases with
    | left g =>
        change (parallelNode C D (leftNode (right := D.nNodes) g)).isGate at hg
        rw [parallelNode_left] at hg
        apply Finset.mem_union.mpr
        left
        exact Finset.mem_image.mpr ⟨g, C.gates_complete g
          ((parallelLeftNode_isGate C D g).1 hg), rfl⟩
    | right g =>
        change (parallelNode C D (rightNode (left := C.nNodes) g)).isGate at hg
        rw [parallelNode_right] at hg
        apply Finset.mem_union.mpr
        right
        exact Finset.mem_image.mpr ⟨g, D.gates_complete g
          ((parallelRightNode_isGate C D g).1 hg), rfl⟩
  acyclic := by
    intro g hcycle
    exact (WellFounded.mono
      (WellFounded.onFun (f := fun u => Fin.addCases Sum.inl Sum.inr u)
        (parallelRankRel_wellFounded C D))
      (fun u v h => parallelEdgeTo_rankRel C D h)).transGen.irrefl.irrefl g hcycle

@[simp] theorem parallel_nNodes {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    (parallel C D).nNodes = C.nNodes + D.nNodes := rfl

theorem eval_parallel_left {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (x : Fin inputs → Bool) (i : Fin C.nNodes) :
    (parallel C D).eval x
        (Fin.cast (parallel_nNodes C D).symm (leftNode (right := D.nNodes) i)) = C.eval x i := by
  let hnodes : (parallel C D).nNodes = C.nNodes + D.nNodes := parallel_nNodes C D
  change (parallel C D).eval x
      (Fin.cast hnodes.symm (leftNode (right := D.nNodes) i)) = C.eval x i
  apply WellFounded.induction C.wellFounded i
  intro i ih
  rw [eval_eq (C := parallel C D), eval_eq (C := C)]
  have hnode : (parallel C D).node
      (Fin.cast hnodes.symm (leftNode (right := D.nNodes) i)) = parallelLeftNode C D i := by
    exact parallelNode_left C D i
  rw [hnode]
  cases h : C.node i with
  | var j => simp [parallelLeftNode, h]
  | const b => simp [parallelLeftNode, h]
  | wire w =>
      have hw : C.edgeTo w i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelLeftNode, h]
      simpa using ih w (Relation.TransGen.single hw)
  | not w =>
      have hw : C.edgeTo w i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelLeftNode, h]
      change (parallel C D).eval x
          (Fin.cast hnodes.symm (leftNode (right := D.nNodes) w)) = C.eval x w
      exact ih w (Relation.TransGen.single hw)
  | and l r =>
      have hl : C.edgeTo l i := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelLeftNode, h]
      change
        ((parallel C D).eval x (Fin.cast hnodes.symm (leftNode (right := D.nNodes) l)) &&
          (parallel C D).eval x (Fin.cast hnodes.symm (leftNode (right := D.nNodes) r))) =
          (C.eval x l && C.eval x r)
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : C.edgeTo l i := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : C.edgeTo r i := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelLeftNode, h]
      change
        ((parallel C D).eval x (Fin.cast hnodes.symm (leftNode (right := D.nNodes) l)) ^^
          (parallel C D).eval x (Fin.cast hnodes.symm (leftNode (right := D.nNodes) r))) =
          (C.eval x l ^^ C.eval x r)
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

theorem eval_parallel_right {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (x : Fin inputs → Bool) (j : Fin D.nNodes) :
    (parallel C D).eval x
        (Fin.cast (parallel_nNodes C D).symm (rightNode (left := C.nNodes) j)) = D.eval x j := by
  let hnodes : (parallel C D).nNodes = C.nNodes + D.nNodes := parallel_nNodes C D
  change (parallel C D).eval x
      (Fin.cast hnodes.symm (rightNode (left := C.nNodes) j)) = D.eval x j
  apply WellFounded.induction D.wellFounded j
  intro j ih
  rw [eval_eq (C := parallel C D), eval_eq (C := D)]
  have hnode : (parallel C D).node
      (Fin.cast hnodes.symm (rightNode (left := C.nNodes) j)) = parallelRightNode C D j := by
    exact parallelNode_right C D j
  rw [hnode]
  cases h : D.node j with
  | var k => simp [parallelRightNode, h]
  | const b => simp [parallelRightNode, h]
  | wire w =>
      have hw : D.edgeTo w j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelRightNode, h]
      simpa using ih w (Relation.TransGen.single hw)
  | not w =>
      have hw : D.edgeTo w j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelRightNode, h]
      change (parallel C D).eval x
          (Fin.cast hnodes.symm (rightNode (left := C.nNodes) w)) = D.eval x w
      exact ih w (Relation.TransGen.single hw)
  | and l r =>
      have hl : D.edgeTo l j := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelRightNode, h]
      change
        ((parallel C D).eval x (Fin.cast hnodes.symm (rightNode (left := C.nNodes) l)) &&
          (parallel C D).eval x (Fin.cast hnodes.symm (rightNode (left := C.nNodes) r))) =
          (D.eval x l && D.eval x r)
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]
  | xor l r =>
      have hl : D.edgeTo l j := by simp [edgeTo, h, SharedNode.edgeTo]
      have hr : D.edgeTo r j := by simp [edgeTo, h, SharedNode.edgeTo]
      simp [parallelRightNode, h]
      change
        ((parallel C D).eval x (Fin.cast hnodes.symm (rightNode (left := C.nNodes) l)) ^^
          (parallel C D).eval x (Fin.cast hnodes.symm (rightNode (left := C.nNodes) r))) =
          (D.eval x l ^^ D.eval x r)
      rw [ih l (Relation.TransGen.single hl), ih r (Relation.TransGen.single hr)]

/-- `parallel C D` outputs `C x` followed by `D x`. -/
theorem parallel_evalOutputs {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂)
    (x : Fin inputs → Bool) :
    (parallel C D).evalOutputs x = Fin.append (C.evalOutputs x) (D.evalOutputs x) := by
  unfold evalOutputs
  funext j
  induction j using Fin.addCases with
  | left j =>
      have hleft : (parallel C D).outputs (Fin.castAdd outputs₂ j) =
          Fin.cast (parallel_nNodes C D).symm
            (leftNode (right := D.nNodes) (C.outputs j)) := by
        simp [parallel, Fin.append_left]
      rw [hleft, Fin.append_left]
      exact eval_parallel_left C D x (C.outputs j)
  | right j =>
      have hright : (parallel C D).outputs (Fin.natAdd outputs₁ j) =
          Fin.cast (parallel_nNodes C D).symm
            (rightNode (left := C.nNodes) (D.outputs j)) := by
        simp [parallel, Fin.append_right]
      rw [hright, Fin.append_right]
      exact eval_parallel_right C D x (D.outputs j)

/-- Parallel assembly adds gate counts: `size (parallel C D) = size C + size D`. -/
theorem parallel_size {inputs outputs₁ outputs₂ : ℕ}
    (C : SharedBinaryEncoderCircuit inputs outputs₁)
    (D : SharedBinaryEncoderCircuit inputs outputs₂) :
    (parallel C D).size = C.size + D.size := by
  unfold SharedBinaryEncoderCircuit.size parallel parallelGates
  rw [Finset.card_union_of_disjoint]
  · rw [Finset.card_image_of_injective, Finset.card_image_of_injective]
    · exact rightNode_injective (left := C.nNodes) (right := D.nNodes)
    · exact leftNode_injective (left := C.nNodes) (right := D.nNodes)
  · rw [Finset.disjoint_left]
    intro g hgC hgD
    rcases Finset.mem_image.mp hgC with ⟨u, _, rfl⟩
    rcases Finset.mem_image.mp hgD with ⟨v, _, h⟩
    exact rightNode_ne_leftNode v u h

end SharedBinaryEncoderCircuit

end Codes.Spielman
