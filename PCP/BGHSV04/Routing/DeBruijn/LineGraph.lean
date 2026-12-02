import PCP.BGHSV04.Routing.Butterfly.Wrapped
import PCP.BGHSV04.Routing.DeBruijn.Bridge
import PCP.BGHSV04.Routing.DeBruijn.Edge

/-!
# De Bruijn line-graph projection (§6.1)

The `(n + 1)`-dimensional de Bruijn network is the line graph of the `n`-dimensional one: a node
`w = w₀ ⋯ wₙ` corresponds to the edge from `w₀ ⋯ wₙ₋₁` (`lineGraphSource`) with label
`w₀ ≠ wₙ` (`lineGraphBranch`), whose target is `w₁ ⋯ wₙ`. Hence an edge-disjoint routing in
the `n`-dimensional network can be read off from vertex-disjoint paths in the
`(n + 1)`-dimensional one. This file proves the local identities behind that projection:
de Bruijn neighbors commute with the projection (`ordinaryLineGraphNeighbor`), the projection is
injective (`lineGraphSource_branch_injective`), and its transport to the wrapped graphs maps
targets to targets (`lineGraphProjectedWrappedEdge_target`, with the wrap-around from the last
layer handled by `lineGraphProjectedFinalWrap_target`) and is injective on layered edge families
(`lineGraphProjectedWrappedEdge_injective_of_source`). No routing theorem is stated here; the
layer counts of the paths are left to the statements that use these identities.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The source of the line-graph edge represented by an `(n + 1)`-bit node `w`: its first `n`
bits `w₀ ⋯ wₙ₋₁`, as a bit string indexed by `ZMod n`. -/
def lineGraphSource {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) : ZMod n → ZMod 2 :=
  fun q => w ((deBruijnIndexFin hN q).1 : ZMod (n + 1))

/-- The label of the line-graph edge represented by an `(n + 1)`-bit node `w`: whether its first
and last bits `w₀` and `wₙ` differ. -/
def lineGraphBranch {n : ℕ} (w : ZMod (n + 1) → ZMod 2) : Bool :=
  decide (w 0 ≠ w (n : ZMod (n + 1)))

lemma zmod2_one_add_one : (1 : ZMod 2) + 1 = 0 := by
  rw [← ZMod.natCast_self 2]
  norm_num

lemma lineGraphBranch_value {n : ℕ}
    (w : ZMod (n + 1) → ZMod 2) :
    (if lineGraphBranch w then w 0 + 1 else w 0) =
      w (n : ZMod (n + 1)) := by
  rcases zmodTwo_cases (w 0) with h0 | h0 <;>
    rcases zmodTwo_cases (w (n : ZMod (n + 1))) with hn | hn <;>
    simp [lineGraphBranch, h0, hn, zmod2_one_add_one]

lemma lineGraphSource_finSnoc {n : ℕ} (hN : 0 < n)
    (x : Fin n → ZMod 2) (b : ZMod 2) :
    lineGraphSource hN
        (finToDeBruijnBits (Nat.succ_pos n) (Fin.snoc x b)) =
      finToDeBruijnBits hN x := by
  let : NeZero n := ⟨Nat.ne_of_gt hN⟩
  funext q
  have hq : q.val < n := ZMod.val_lt q
  have hidx :
      deBruijnIndexFin (Nat.succ_pos n)
          ((deBruijnIndexFin hN q).val : ZMod (n + 1)) =
        (deBruijnIndexFin hN q).castSucc := by
    apply Fin.ext
    change q.val % (n + 1) = q.val
    exact Nat.mod_eq_of_lt (by omega)
  simp only [lineGraphSource, finToDeBruijnBits]
  change (Fin.snoc x b : Fin (n + 1) → ZMod 2)
      (deBruijnIndexFin (Nat.succ_pos n)
        ((deBruijnIndexFin hN q).val : ZMod (n + 1))) =
    x (deBruijnIndexFin hN q)
  rw [hidx, Fin.snoc_castSucc]

lemma lineGraphBranch_finSnoc {n : ℕ} (hN : 0 < n)
    (x : Fin n → ZMod 2) (b : ZMod 2) :
    lineGraphBranch
        (finToDeBruijnBits (Nat.succ_pos n) (Fin.snoc x b)) =
      decide (x ⟨0, by omega⟩ ≠ b) := by
  let : NeZero n := ⟨Nat.ne_of_gt hN⟩
  change decide (
      (Fin.snoc x b : Fin (n + 1) → ZMod 2)
          (deBruijnIndexFin (Nat.succ_pos n) (0 : ZMod (n + 1))) ≠
        (Fin.snoc x b : Fin (n + 1) → ZMod 2)
          (deBruijnIndexFin (Nat.succ_pos n) (n : ZMod (n + 1)))) =
    decide (x ⟨0, by omega⟩ ≠ b)
  have hzero :
      deBruijnIndexFin (Nat.succ_pos n) (0 : ZMod (n + 1)) =
        (⟨0, by omega⟩ : Fin (n + 1)) := by
    apply Fin.ext
    simp [deBruijnIndexFin]
  have hlast :
      deBruijnIndexFin (Nat.succ_pos n) (n : ZMod (n + 1)) =
        Fin.last n := by
    apply Fin.ext
    simp [deBruijnIndexFin]
  have hzero' :
      (⟨0, by omega⟩ : Fin (n + 1)) =
        (⟨0, by omega⟩ : Fin n).castSucc := by
    apply Fin.ext
    rfl
  rw [hzero, hlast, hzero', Fin.snoc_castSucc, Fin.snoc_last]

/-- The underlying map of `lineGraphTwoPermutationLift`: apply `q` (if the last bit is set) or
`p` (otherwise) to the first `n` bits, keeping the last bit. -/
def lineGraphTwoPermutationLiftFun {n : ℕ}
    (p q : (Fin n → Bool) ≃ (Fin n → Bool))
    (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (if w (Fin.last n) then q (Fin.init w) else p (Fin.init w))
    (w (Fin.last n))

/-- The inverse map of `lineGraphTwoPermutationLift`. -/
def lineGraphTwoPermutationLiftInvFun {n : ℕ}
    (p q : (Fin n → Bool) ≃ (Fin n → Bool))
    (w : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (if w (Fin.last n) then q.symm (Fin.init w) else p.symm (Fin.init w))
    (w (Fin.last n))

/-- Two permutations `p` and `q` of `n`-bit words, combined into one permutation of
`(n + 1)`-bit words that applies `p` or `q` to the first `n` bits according to the last bit. -/
def lineGraphTwoPermutationLift {n : ℕ}
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := lineGraphTwoPermutationLiftFun p q
  invFun := lineGraphTwoPermutationLiftInvFun p q
  left_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [lineGraphTwoPermutationLiftFun, lineGraphTwoPermutationLiftInvFun]
    · simp only [lineGraphTwoPermutationLiftFun, lineGraphTwoPermutationLiftInvFun,
        Fin.snoc_castSucc, Fin.snoc_last]
      cases hb : w (Fin.last n) <;> simp [Fin.init_snoc] <;> rfl
  right_inv w := by
    funext i
    refine Fin.lastCases ?_ (fun j => ?_) i
    · simp [lineGraphTwoPermutationLiftFun, lineGraphTwoPermutationLiftInvFun]
    · simp only [lineGraphTwoPermutationLiftFun, lineGraphTwoPermutationLiftInvFun,
        Fin.snoc_castSucc, Fin.snoc_last]
      cases hb : w (Fin.last n) <;> simp [Fin.init_snoc] <;> rfl

lemma lineGraphTwoPermutationLift_apply_false {n : ℕ}
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) (x : Fin n → Bool) :
    lineGraphTwoPermutationLift p q (Fin.snoc x false) = Fin.snoc (p x) false := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lineGraphTwoPermutationLift, lineGraphTwoPermutationLiftFun, Fin.init_snoc]
  · simp [lineGraphTwoPermutationLift, lineGraphTwoPermutationLiftFun, Fin.init_snoc]

lemma lineGraphTwoPermutationLift_apply_true {n : ℕ}
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) (x : Fin n → Bool) :
    lineGraphTwoPermutationLift p q (Fin.snoc x true) = Fin.snoc (q x) true := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [lineGraphTwoPermutationLift, lineGraphTwoPermutationLiftFun, Fin.init_snoc]
  · simp [lineGraphTwoPermutationLift, lineGraphTwoPermutationLiftFun, Fin.init_snoc]

/-- The cyclic shift `i ↦ x (i - a)` of an `(n + 1)`-bit word `x`, indices taken modulo
`n + 1`. -/
def lineGraphCoordinateShiftWord {n : ℕ} (a : ℕ)
    (x : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => x (deBruijnIndexFin (Nat.succ_pos n)
    ((i.1 : ZMod (n + 1)) - (a : ZMod (n + 1))))

/-- The inverse cyclic shift `i ↦ x (i + a)` of an `(n + 1)`-bit word. -/
def lineGraphCoordinateShiftWordInv {n : ℕ} (a : ℕ)
    (x : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  fun i => x (deBruijnIndexFin (Nat.succ_pos n)
    ((i.1 : ZMod (n + 1)) + (a : ZMod (n + 1))))

/-- The cyclic shift by `a` of `(n + 1)`-bit words, as a permutation. -/
def lineGraphCoordinateShiftEquiv {n : ℕ} (a : ℕ) :
    (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) where
  toFun := lineGraphCoordinateShiftWord a
  invFun := lineGraphCoordinateShiftWordInv a
  left_inv x := by
    let : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    funext i
    simp only [lineGraphCoordinateShiftWord, lineGraphCoordinateShiftWordInv]
    congr 1
    have hidx :
        ((deBruijnIndexFin (Nat.succ_pos n)
          ((i.1 : ZMod (n + 1)) + (a : ZMod (n + 1)))).1 : ZMod (n + 1)) =
          (i.1 : ZMod (n + 1)) + (a : ZMod (n + 1)) := by
      apply ZMod.val_injective (n + 1)
      simp [deBruijnIndexFin]
    have hself : deBruijnIndexFin (Nat.succ_pos n)
        (i.1 : ZMod (n + 1)) = i := by
      apply Fin.ext
      simp [deBruijnIndexFin, Nat.mod_eq_of_lt i.isLt]
    rw [hidx, add_sub_cancel_right, hself]
  right_inv x := by
    let : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
    funext i
    simp only [lineGraphCoordinateShiftWord, lineGraphCoordinateShiftWordInv]
    congr 1
    have hidx :
        ((deBruijnIndexFin (Nat.succ_pos n)
          ((i.1 : ZMod (n + 1)) - (a : ZMod (n + 1)))).1 : ZMod (n + 1)) =
          (i.1 : ZMod (n + 1)) - (a : ZMod (n + 1)) := by
      apply ZMod.val_injective (n + 1)
      simp [deBruijnIndexFin]
    have hself : deBruijnIndexFin (Nat.succ_pos n)
        (i.1 : ZMod (n + 1)) = i := by
      apply Fin.ext
      simp [deBruijnIndexFin, Nat.mod_eq_of_lt i.isLt]
    rw [hidx, sub_add_cancel, hself]

lemma lineGraphCoordinateShiftWord_coordinate {n : ℕ} (a : ℕ)
    (x : Fin (n + 1) → Bool) :
    deBruijnLayerCoordinate (Nat.succ_pos n) a
        (boolWordToZMod2 (lineGraphCoordinateShiftWord a x)) =
      finToDeBruijnBits (Nat.succ_pos n) (boolWordToZMod2 x) := by
  let : NeZero (n + 1) := ⟨Nat.succ_ne_zero n⟩
  funext q
  change boolToZMod2
      (lineGraphCoordinateShiftWord a x
        (deBruijnIndexFin (Nat.succ_pos n) (q + (a : ZMod (n + 1))))) =
    boolToZMod2 (x (deBruijnIndexFin (Nat.succ_pos n) q))
  congr 1
  simp only [lineGraphCoordinateShiftWord]
  have hidx :
      ((deBruijnIndexFin (Nat.succ_pos n)
        (q + (a : ZMod (n + 1)))).1 : ZMod (n + 1)) =
        q + (a : ZMod (n + 1)) := by
    apply ZMod.val_injective (n + 1)
    simp [deBruijnIndexFin]
  rw [hidx]
  simp

lemma boolWordToZMod2_finSnoc {n : ℕ} (x : Fin n → Bool) (b : Bool) :
    boolWordToZMod2 (Fin.snoc x b) =
      Fin.snoc (boolWordToZMod2 x) (boolToZMod2 b) := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp [boolWordToZMod2, boolToZMod2]
  · simp [boolWordToZMod2, boolToZMod2]

/-- `lineGraphTwoPermutationLift p q` followed by the cyclic shift by `5 * n`, which undoes the
reindexing of the layer-`5n` coordinates (`lineGraphCoordinateShiftWord_coordinate`). -/
def lineGraphTwoPermutationEndpointLift {n : ℕ}
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) :
    (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
  (lineGraphTwoPermutationLift p q).trans
    (lineGraphCoordinateShiftEquiv (5 * n))

lemma lineGraphTwoPermutationEndpointLift_source_false {n : ℕ} (hN : 0 < n)
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) (x : Fin n → Bool) :
    deBruijnBitsToFin (lineGraphSource hN
        (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
          (boolWordToZMod2
            (lineGraphTwoPermutationEndpointLift p q (Fin.snoc x false))))) =
      boolWordToZMod2 (p x) := by
  change deBruijnBitsToFin (lineGraphSource hN
      (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
        (boolWordToZMod2
          (lineGraphCoordinateShiftWord (5 * n)
            (lineGraphTwoPermutationLift p q (Fin.snoc x false)))))) =
    boolWordToZMod2 (p x)
  rw [lineGraphCoordinateShiftWord_coordinate (5 * n),
    lineGraphTwoPermutationLift_apply_false, boolWordToZMod2_finSnoc,
    lineGraphSource_finSnoc]
  exact deBruijnBitsToFin_finToDeBruijnBits hN _

lemma lineGraphTwoPermutationEndpointLift_source_true {n : ℕ} (hN : 0 < n)
    (p q : (Fin n → Bool) ≃ (Fin n → Bool)) (x : Fin n → Bool) :
    deBruijnBitsToFin (lineGraphSource hN
        (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
          (boolWordToZMod2
            (lineGraphTwoPermutationEndpointLift p q (Fin.snoc x true))))) =
      boolWordToZMod2 (q x) := by
  change deBruijnBitsToFin (lineGraphSource hN
      (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n)
        (boolWordToZMod2
          (lineGraphCoordinateShiftWord (5 * n)
            (lineGraphTwoPermutationLift p q (Fin.snoc x true)))))) =
    boolWordToZMod2 (q x)
  rw [lineGraphCoordinateShiftWord_coordinate (5 * n),
    lineGraphTwoPermutationLift_apply_true, boolWordToZMod2_finSnoc,
    lineGraphSource_finSnoc]
  exact deBruijnBitsToFin_finToDeBruijnBits hN _

lemma zmod_val_neg_one_of_pos {n : ℕ} (hN : 0 < n) :
    (-1 : ZMod n).val = n - 1 := by
  have h : (-1 : ZMod (n - 1 + 1)).val = n - 1 :=
    ZMod.val_neg_one (n - 1)
  have heq : n - 1 + 1 = n := Nat.sub_add_cancel hN
  rw [← heq]
  exact h

lemma lineGraphSource_at_minus_one {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) :
    lineGraphSource hN w (-1) = w (n - 1 : ℕ) := by
  let : NeZero n := ⟨Nat.ne_of_gt hN⟩
  have hval := zmod_val_neg_one_of_pos hN
  simp [lineGraphSource, deBruijnIndexFin, hval]

lemma lineGraphSource_zero {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) :
    lineGraphSource hN w 0 = w 0 := by
  simp [lineGraphSource, deBruijnIndexFin]

lemma add_val_of_ne_minus_one {n : ℕ} (hN : 0 < n)
    (q : ZMod n) (hq : q ≠ -1) :
    (q + 1).val = q.val + 1 := by
  by_cases hn : n = 1
  · subst n
    exact (hq (Subsingleton.elim q (-1))).elim
  · have hn2 : 2 ≤ n := by omega
    let : NeZero n := ⟨by omega⟩
    let : Fact (1 < n) := ⟨by omega⟩
    have hqval' : q.val ≠ n - 1 := by
      intro h
      apply hq
      apply ZMod.val_injective n
      have hval := zmod_val_neg_one_of_pos (by omega : 0 < n)
      exact h.trans hval.symm
    have hqval : q.val + 1 < n := by
      have hlt := ZMod.val_lt q
      omega
    have hqval' : q.val + (1 : ZMod n).val < n := by
      rw [ZMod.val_one n]
      exact hqval
    rw [ZMod.val_add_of_lt hqval']
    rw [ZMod.val_one n]

lemma lineGraphSource_neighbor_of_ne_minus_one {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) (q : ZMod n) (hq : q ≠ -1) :
    lineGraphSource hN w (q + 1) =
      w ((deBruijnIndexFin hN q).1 + 1 : ZMod (n + 1)) := by
  have hqadd := add_val_of_ne_minus_one hN q hq
  simp only [lineGraphSource, deBruijnIndexFin]
  rw [hqadd]
  norm_num

lemma ordinaryDeBruijnNeighbor_at_pred {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) (b : Bool) :
    ordinaryDeBruijnNeighbor b w
        ((n - 1 : ℕ) : ZMod (n + 1)) =
      w (n : ZMod (n + 1)) := by
  have hne : ((n - 1 : ℕ) : ZMod (n + 1)) ≠ -1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [ZMod.val_neg_one n] at hv
    simp only [ZMod.val_natCast] at hv
    have hlt : n - 1 < n + 1 := by omega
    rw [Nat.mod_eq_of_lt hlt] at hv
    omega
  have hcast : ((n - 1 : ℕ) : ZMod (n + 1)).val = n - 1 := by
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n - 1 < n + 1)]
  let : Fact (1 < n + 1) := ⟨by omega⟩
  have hnext :
      ((n - 1 : ℕ) : ZMod (n + 1)) + 1 = (n : ZMod (n + 1)) := by
    apply ZMod.val_injective (n + 1)
    have hsum :
        ((n - 1 : ℕ) : ZMod (n + 1)).val + (1 : ZMod (n + 1)).val < n + 1 := by
      rw [hcast, ZMod.val_one (n + 1)]
      omega
    rw [ZMod.val_add_of_lt hsum, hcast, ZMod.val_one (n + 1)]
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n < n + 1)]
    exact Nat.sub_add_cancel hN
  cases b <;>
    simp [ordinaryDeBruijnNeighbor, ordinaryDeBruijnNeighborOne,
      ordinaryDeBruijnNeighborZero, hne, hnext]

lemma lineGraphSource_of_neighbor_at_minus_one {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) (b : Bool) :
    lineGraphSource hN
        (ordinaryDeBruijnNeighbor b w) (-1) =
      w (n : ZMod (n + 1)) := by
  rw [lineGraphSource_at_minus_one]
  exact ordinaryDeBruijnNeighbor_at_pred hN w b

lemma lineGraphSource_index_ne_minus_one {n : ℕ} (hN : 0 < n)
    (q : ZMod n) :
    ((deBruijnIndexFin hN q).1 : ZMod (n + 1)) ≠ -1 := by
  let : NeZero n := ⟨Nat.ne_of_gt hN⟩
  intro h
  have hv := congrArg ZMod.val h
  rw [ZMod.val_neg_one n] at hv
  have hq := ZMod.val_lt q
  have hmod : q.val % (n + 1) = q.val :=
    Nat.mod_eq_of_lt (by omega)
  simp only [deBruijnIndexFin, ZMod.val_natCast] at hv
  rw [hmod] at hv
  omega

/-- Line-graph projection commutes with de Bruijn neighbors: the source of any neighbor of `w`
is the neighbor of the source of `w` along the label `lineGraphBranch w`. -/
theorem ordinaryLineGraphNeighbor {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) (b : Bool) :
    lineGraphSource hN
        (ordinaryDeBruijnNeighbor b w) =
      ordinaryDeBruijnNeighbor (lineGraphBranch w)
        (lineGraphSource hN w) := by
  funext q
  by_cases hq : q = -1
  · subst q
    rw [lineGraphSource_of_neighbor_at_minus_one]
    cases hbranch : lineGraphBranch w
    · simpa [ordinaryDeBruijnNeighbor, ordinaryDeBruijnNeighborOne,
        ordinaryDeBruijnNeighborZero, hbranch, lineGraphSource_zero] using
        (lineGraphBranch_value w).symm
    · simpa [ordinaryDeBruijnNeighbor, ordinaryDeBruijnNeighborOne,
        ordinaryDeBruijnNeighborZero, hbranch, lineGraphSource_zero] using
        (lineGraphBranch_value w).symm
  · have hidx := lineGraphSource_index_ne_minus_one hN q
    have hright : lineGraphSource hN w (q + 1) =
        w ((deBruijnIndexFin hN q).1 + 1 : ZMod (n + 1)) :=
      lineGraphSource_neighbor_of_ne_minus_one hN w q hq
    have hright' :
        ordinaryDeBruijnNeighbor (lineGraphBranch w)
            (lineGraphSource hN w) q =
          lineGraphSource hN w (q + 1) := by
      cases hbranch : lineGraphBranch w <;>
        simp [ordinaryDeBruijnNeighbor, ordinaryDeBruijnNeighborOne,
          ordinaryDeBruijnNeighborZero, hq]
    rw [hright', hright]
    cases b <;>
      simp [lineGraphSource, ordinaryDeBruijnNeighbor,
        ordinaryDeBruijnNeighborOne, ordinaryDeBruijnNeighborZero,
        Function.update_of_ne hidx]

/-- The wrapped de Bruijn node in layer `i` whose layer-`i` coordinates are the line-graph source
of `w` (`lineGraphWrappedState_coordinate`). -/
def lineGraphWrappedState {n : ℕ} (hN : 0 < n) (i : ℕ)
    (w : ZMod (n + 1) → ZMod 2) : Fin n → ZMod 2 :=
  deBruijnBitsToFin (fun q => lineGraphSource hN w (q - (i : ZMod n)))

lemma lineGraphWrappedState_coordinate {n : ℕ} (hN : 0 < n) (i : ℕ)
    (w : ZMod (n + 1) → ZMod 2) :
    deBruijnLayerCoordinate hN i (lineGraphWrappedState hN i w) =
      lineGraphSource hN w := by
  have hbits := finToDeBruijnBits_deBruijnBitsToFin hN
    (fun q => lineGraphSource hN w (q - (i : ZMod n)))
  funext q
  change finToDeBruijnBits hN
      (lineGraphWrappedState hN i w) (q + (i : ZMod n)) =
    lineGraphSource hN w q
  simp only [lineGraphWrappedState]
  rw [hbits]
  ring_nf

/-- The wrapped de Bruijn edge in layer `i` represented by the `(n + 1)`-bit node `w`: source
`lineGraphWrappedState i w` and label `lineGraphBranch w`. -/
def lineGraphWrappedEdge {n l : ℕ} (hN : 0 < n)
    (i : Fin l) (w : ZMod (n + 1) → ZMod 2) :
    WrappedDeBruijnEdge n l :=
  ((i, lineGraphWrappedState hN i.1 w), lineGraphBranch w)

lemma lineGraphWrappedEdge_coordinate {n l : ℕ} (hN : 0 < n)
    (i : Fin l) (w : ZMod (n + 1) → ZMod 2) :
    deBruijnLayerCoordinate hN i.1
        (lineGraphWrappedEdge hN i w).1.2 =
      lineGraphSource hN w := by
  exact lineGraphWrappedState_coordinate hN i.1 w

lemma lineGraphSource_at_nonlast {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) (q : ZMod (n + 1))
    (hq : q ≠ (n : ZMod (n + 1))) :
    lineGraphSource hN w (q.val : ZMod n) = w q := by
  let : NeZero n := ⟨Nat.ne_of_gt hN⟩
  have hqval : q.val < n := by
    have hlt := ZMod.val_lt q
    have hneq : q.val ≠ n := by
      intro h
      apply hq
      apply ZMod.val_injective (n + 1)
      have hcast : (n : ZMod (n + 1)).val = n := by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : n < n + 1)]
      rw [hcast]
      exact h
    omega
  have hqcast : (q.val : ZMod (n + 1)) = q := by
    apply ZMod.val_injective (n + 1)
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by omega : q.val < n + 1)]
  simp only [lineGraphSource]
  rw [deBruijnIndexFin_natCast hN q.val]
  simp only [deBruijnFinIndex]
  rw [Nat.mod_eq_of_lt hqval]
  exact congrArg w hqcast

/-- An `(n + 1)`-bit node is determined by the source and label of its line-graph edge. -/
theorem lineGraphSource_branch_injective {n : ℕ} (hN : 0 < n) :
    Function.Injective (fun w : ZMod (n + 1) → ZMod 2 =>
      (lineGraphSource hN w, lineGraphBranch w)) := by
  intro w w' h
  have hsource : lineGraphSource hN w = lineGraphSource hN w' :=
    congrArg Prod.fst h
  have hbranch : lineGraphBranch w = lineGraphBranch w' :=
    congrArg Prod.snd h
  funext q
  by_cases hq : q = (n : ZMod (n + 1))
  · subst q
    have hzero : w 0 = w' 0 := by
      have hzero' := congrFun hsource (0 : ZMod n)
      simpa [lineGraphSource_zero hN] using hzero'
    cases hb : lineGraphBranch w
    · have hb' : lineGraphBranch w' = false := hbranch.symm ▸ hb
      calc
        w (n : ZMod (n + 1)) = w 0 := by
          simpa [hb] using (lineGraphBranch_value w).symm
        _ = w' 0 := hzero
        _ = w' (n : ZMod (n + 1)) := by
          simpa [hb'] using lineGraphBranch_value w'
    · have hb' : lineGraphBranch w' = true := hbranch.symm ▸ hb
      calc
        w (n : ZMod (n + 1)) = w 0 + 1 := by
          simpa [hb] using (lineGraphBranch_value w).symm
        _ = w' 0 + 1 := by rw [hzero]
        _ = w' (n : ZMod (n + 1)) := by
          simpa [hb'] using lineGraphBranch_value w'
  · have hcoord := congrFun hsource (q.val : ZMod n)
    calc
      w q = lineGraphSource hN w (q.val : ZMod n) :=
        (lineGraphSource_at_nonlast hN w q hq).symm
      _ = lineGraphSource hN w' (q.val : ZMod n) := hcoord
      _ = w' q := lineGraphSource_at_nonlast hN w' q hq

/-- Within one layer, distinct `(n + 1)`-bit nodes represent distinct wrapped edges. -/
theorem lineGraphWrappedEdge_injective {n l : ℕ} (hN : 0 < n)
    (i : Fin l) :
    Function.Injective (fun w : ZMod (n + 1) → ZMod 2 =>
      lineGraphWrappedEdge hN i w) := by
  intro w w' h
  have hstate :
      (lineGraphWrappedEdge hN i w).1.2 =
        (lineGraphWrappedEdge hN i w').1.2 :=
    congrArg (fun e : WrappedDeBruijnEdge n l => e.1.2) h
  have hsource : lineGraphSource hN w = lineGraphSource hN w' := by
    calc
      lineGraphSource hN w =
          deBruijnLayerCoordinate hN i.1
            (lineGraphWrappedEdge hN i w).1.2 :=
        (lineGraphWrappedEdge_coordinate hN i w).symm
      _ = deBruijnLayerCoordinate hN i.1
            (lineGraphWrappedEdge hN i w').1.2 :=
        congrArg (deBruijnLayerCoordinate hN i.1) hstate
      _ = lineGraphSource hN w' :=
        lineGraphWrappedEdge_coordinate hN i w'
  have hbranch : lineGraphBranch w = lineGraphBranch w' :=
    congrArg (fun e : WrappedDeBruijnEdge n l => e.2) h
  apply lineGraphSource_branch_injective hN
  exact Prod.ext hsource hbranch

/-- Away from the last layer, the target of the wrapped edge represented by `w` in layer `i` is the
source of the wrapped edge represented by any de Bruijn neighbor of `w` in layer `i + 1`. -/
theorem lineGraphWrappedEdge_target {n l : ℕ} (hN : 0 < n) (hl : 0 < l)
    (i : Fin l) (w : ZMod (n + 1) → ZMod 2) (b : Bool)
    (hi : i.1 + 1 < l) :
    wrappedDeBruijnEdgeTarget hN hl (lineGraphWrappedEdge hN i w) =
      (lineGraphWrappedEdge hN ⟨i.1 + 1, hi⟩
        (ordinaryDeBruijnNeighbor b w)).1 := by
  let next : Fin l := ⟨i.1 + 1, hi⟩
  let e := lineGraphWrappedEdge hN i w
  have htransport := wrappedVertexToLayeredDeBruijn_neighbor hN hl e hi
  have hsuc :
      (wrappedDeBruijnLayerSuccessor hl e.1.1).1 = i.1 + 1 := by
    change (i.1 + 1) % l = i.1 + 1
    exact Nat.mod_eq_of_lt hi
  have htgt :
      (wrappedDeBruijnEdgeTarget hN hl e).1.1 = i.1 + 1 := by
    change (i.1 + 1) % l = i.1 + 1
    exact Nat.mod_eq_of_lt hi
  have hleft :
      deBruijnLayerCoordinate hN (i.1 + 1)
          (wrappedDeBruijnEdgeTarget hN hl e).2 =
        ordinaryDeBruijnNeighbor e.2
          (deBruijnLayerCoordinate hN i.1 e.1.2) := by
    have hsnd := congrArg Prod.snd htransport
    simp only [wrappedVertexToLayeredDeBruijn] at hsnd
    rw [htgt] at hsnd
    simpa [e, wrappedVertexToLayeredDeBruijn,
      lineGraphWrappedEdge] using hsnd
  have hright :
      deBruijnLayerCoordinate hN (i.1 + 1)
          (lineGraphWrappedEdge hN next
            (ordinaryDeBruijnNeighbor b w)).1.2 =
        lineGraphSource hN
          (ordinaryDeBruijnNeighbor b w) := by
    exact lineGraphWrappedEdge_coordinate hN next _
  have hcoord :
      deBruijnLayerCoordinate hN (i.1 + 1)
          (wrappedDeBruijnEdgeTarget hN hl e).2 =
        deBruijnLayerCoordinate hN (i.1 + 1)
          (lineGraphWrappedEdge hN next
            (ordinaryDeBruijnNeighbor b w)).1.2 := by
    rw [hleft, hright]
    have hstart :
        deBruijnLayerCoordinate hN i.1 e.1.2 = lineGraphSource hN w := by
      simpa [e] using lineGraphWrappedEdge_coordinate hN i w
    rw [hstart]
    exact (ordinaryLineGraphNeighbor hN w b).symm
  have hstate :
      (wrappedDeBruijnEdgeTarget hN hl e).2 =
        (lineGraphWrappedEdge hN next
          (ordinaryDeBruijnNeighbor b w)).1.2 :=
    deBruijnLayerCoordinate_injective hN (i.1 + 1) hcoord
  apply Prod.ext
  · apply Fin.ext
    change (i.1 + 1) % l = i.1 + 1
    exact Nat.mod_eq_of_lt hi
  · exact hstate

/-- The projection of a vertex `(i, v)` of the `(n + 1)`-dimensional wrapped graph to an edge of
the `n`-dimensional wrapped graph in the same layer: the edge represented by the layer-`i`
coordinates of `v`. -/
def lineGraphProjectedWrappedEdge {n l : ℕ} (hN : 0 < n)
    (v : WrappedDeBruijnVertex (n + 1) l) : WrappedDeBruijnEdge n l :=
  lineGraphWrappedEdge hN v.1
    (deBruijnLayerCoordinate (Nat.succ_pos n) v.1.1 v.2)

/-- Away from the last layer, projection carries edge targets to edge sources: the target of the
projected source of `e` is the source of the projected target of `e`. -/
theorem lineGraphProjectedWrappedEdge_target {n l : ℕ} (hN : 0 < n) (hl : 0 < l)
    (e : WrappedDeBruijnEdge (n + 1) l)
    (hi : e.1.1.1 + 1 < l) :
    wrappedDeBruijnEdgeTarget hN hl (lineGraphProjectedWrappedEdge hN e.1) =
      (lineGraphProjectedWrappedEdge hN
        (wrappedDeBruijnEdgeTarget (Nat.succ_pos n) hl e)).1 := by
  let w : ZMod (n + 1) → ZMod 2 :=
    deBruijnLayerCoordinate (Nat.succ_pos n) e.1.1.1 e.1.2
  have hline := lineGraphWrappedEdge_target hN hl e.1.1 w e.2 hi
  have htransport := wrappedVertexToLayeredDeBruijn_neighbor
    (Nat.succ_pos n) hl e hi
  have hlayer :
      (wrappedDeBruijnEdgeTarget (Nat.succ_pos n) hl e).1 =
        (⟨e.1.1.1 + 1, hi⟩ : Fin l) := by
    apply Fin.ext
    change (e.1.1.1 + 1) % l = e.1.1.1 + 1
    exact Nat.mod_eq_of_lt hi
  have hcoord :
      deBruijnLayerCoordinate (Nat.succ_pos n)
          (wrappedDeBruijnEdgeTarget (Nat.succ_pos n) hl e).1.1
          (wrappedDeBruijnEdgeTarget (Nat.succ_pos n) hl e).2 =
        ordinaryDeBruijnNeighbor e.2 w := by
    have hsnd := congrArg Prod.snd htransport
    simpa [w, wrappedVertexToLayeredDeBruijn] using hsnd
  have hcoord' := hcoord
  rw [hlayer] at hcoord'
  rw [lineGraphProjectedWrappedEdge, lineGraphProjectedWrappedEdge]
  rw [hline, hlayer, hcoord']

/-- The wrap-around from the last layer `5n - 1`: the target of the projected edge at `(5n - 1, v)`
is the layer-`0` node whose coordinates are the line-graph source of the layer-`5n` coordinates of
`v`. -/
theorem lineGraphProjectedFinalWrap_target {n : ℕ} (hN : 0 < n)
    (v : Fin (n + 1) → ZMod 2) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphProjectedWrappedEdge (by omega)
          ((⟨⟨5 * n - 1, by omega⟩, v⟩ :
            WrappedDeBruijnVertex (n + 1) (5 * n)))) =
      (⟨0, by omega⟩,
        lineGraphWrappedState hN 0
          (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v)) := by
  let w : ZMod (n + 1) → ZMod 2 :=
    deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n - 1) v
  let wNext : ZMod (n + 1) → ZMod 2 :=
    deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v
  let e : WrappedDeBruijnEdge n (5 * n) :=
    lineGraphWrappedEdge (by omega) ⟨5 * n - 1, by omega⟩ w
  have hperiod (u : Fin n → ZMod 2) :
      deBruijnLayerCoordinate hN 0 u =
        deBruijnLayerCoordinate hN (5 * n) u := by
    funext q
    simp [deBruijnLayerCoordinate]
  have hnext : wNext = ordinaryDeBruijnNeighbor false w := by
    change deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n) v =
      ordinaryDeBruijnNeighbor false
        (deBruijnLayerCoordinate (Nat.succ_pos n) (5 * n - 1) v)
    rw [show 5 * n = (5 * n - 1) + 1 by omega]
    funext q
    simpa [wrappedDeBruijnNeighborZero, ordinaryDeBruijnNeighbor,
      ordinaryDeBruijnNeighborZero] using
      (deBruijnLayerCoordinate_wrappedNeighborZero
        (Nat.succ_pos n) (5 * n - 1) v q)
  apply Prod.ext
  · apply Fin.ext
    change (5 * n - 1 + 1) % (5 * n) = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  · apply deBruijnLayerCoordinate_injective hN 0
    change deBruijnLayerCoordinate hN 0
      (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
      deBruijnLayerCoordinate hN 0 (lineGraphWrappedState hN 0 wNext)
    have hcoordTarget :
        deBruijnLayerCoordinate hN (5 * n)
            (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
          ordinaryDeBruijnNeighbor (lineGraphBranch w)
            (deBruijnLayerCoordinate hN (5 * n - 1) e.1.2) := by
      cases hb : lineGraphBranch w with
      | false =>
          funext q
          simpa [e, wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
            lineGraphWrappedEdge, hb, ordinaryDeBruijnNeighbor,
            ordinaryDeBruijnNeighborZero,
            show 5 * n - 1 + 1 = 5 * n by omega] using
            (deBruijnLayerCoordinate_wrappedNeighborZero hN (5 * n - 1)
              e.1.2 q)
      | true =>
          funext q
          simpa [e, wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
            lineGraphWrappedEdge, hb, ordinaryDeBruijnNeighbor,
            ordinaryDeBruijnNeighborOne,
            show 5 * n - 1 + 1 = 5 * n by omega] using
            (deBruijnLayerCoordinate_wrappedNeighborOne hN (5 * n - 1)
              e.1.2 q)
    have hsourceCoord :
        deBruijnLayerCoordinate hN (5 * n - 1) e.1.2 =
          lineGraphSource hN w := by
      exact lineGraphWrappedEdge_coordinate hN ⟨5 * n - 1, by omega⟩ w
    have hcoord :
        deBruijnLayerCoordinate hN 0
            (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
          deBruijnLayerCoordinate hN 0 (lineGraphWrappedState hN 0 wNext) := by
      calc
        deBruijnLayerCoordinate hN 0
            (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
            deBruijnLayerCoordinate hN (5 * n)
              (wrappedDeBruijnEdgeTarget hN (by omega) e).2 := hperiod _
        _ = ordinaryDeBruijnNeighbor (lineGraphBranch w)
              (deBruijnLayerCoordinate hN (5 * n - 1) e.1.2) :=
          hcoordTarget
        _ = ordinaryDeBruijnNeighbor (lineGraphBranch w)
              (lineGraphSource hN w) := by rw [hsourceCoord]
        _ = lineGraphSource hN
              (ordinaryDeBruijnNeighbor false w) :=
          (ordinaryLineGraphNeighbor hN w false).symm
        _ = lineGraphSource hN wNext := by rw [hnext]
        _ = deBruijnLayerCoordinate hN 0
              (lineGraphWrappedState hN 0 wNext) :=
          (lineGraphWrappedState_coordinate hN 0 wNext).symm
    exact hcoord

/-- The wrap-around from the last layer `5n - 1`, in terms of `w`: the target of the edge
represented by `w` is the layer-`0` node whose coordinates are the line-graph source of any de
Bruijn neighbor of `w`. -/
theorem lineGraphProjectedFinalWrap_target_branch {n : ℕ} (hN : 0 < n)
    (w : ZMod (n + 1) → ZMod 2) (b : Bool) :
    wrappedDeBruijnEdgeTarget hN (by omega)
        (lineGraphWrappedEdge (by omega)
          (⟨5 * n - 1, by
            exact Nat.sub_lt (by positivity) (by omega)⟩ : Fin (5 * n)) w) =
      (⟨0, by
          have h : 0 < 5 * n := by positivity
          omega⟩,
        lineGraphWrappedState hN 0
          (ordinaryDeBruijnNeighbor b w)) := by
  let wNext : ZMod (n + 1) → ZMod 2 :=
    ordinaryDeBruijnNeighbor b w
  let e : WrappedDeBruijnEdge n (5 * n) :=
    lineGraphWrappedEdge (by omega) ⟨5 * n - 1, by omega⟩ w
  have hperiod (u : Fin n → ZMod 2) :
      deBruijnLayerCoordinate hN 0 u =
        deBruijnLayerCoordinate hN (5 * n) u := by
    funext q
    simp [deBruijnLayerCoordinate]
  have hcoordTarget :
      deBruijnLayerCoordinate hN (5 * n)
          (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
        ordinaryDeBruijnNeighbor (lineGraphBranch w)
          (deBruijnLayerCoordinate hN (5 * n - 1) e.1.2) := by
    cases hb : lineGraphBranch w with
    | false =>
        funext q
        simpa [e, wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
          lineGraphWrappedEdge, hb, ordinaryDeBruijnNeighbor,
          ordinaryDeBruijnNeighborZero,
          show 5 * n - 1 + 1 = 5 * n by omega] using
          (deBruijnLayerCoordinate_wrappedNeighborZero hN (5 * n - 1)
            e.1.2 q)
    | true =>
        funext q
        simpa [e, wrappedDeBruijnEdgeTarget, wrappedDeBruijnNeighbor,
          lineGraphWrappedEdge, hb, ordinaryDeBruijnNeighbor,
          ordinaryDeBruijnNeighborOne,
          show 5 * n - 1 + 1 = 5 * n by omega] using
          (deBruijnLayerCoordinate_wrappedNeighborOne hN (5 * n - 1)
            e.1.2 q)
  have hsourceCoord :
      deBruijnLayerCoordinate hN (5 * n - 1) e.1.2 =
        lineGraphSource hN w := by
    exact lineGraphWrappedEdge_coordinate (by omega)
      ⟨5 * n - 1, by omega⟩ w
  have hcoord :
      deBruijnLayerCoordinate hN 0
          (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
        deBruijnLayerCoordinate hN 0 (lineGraphWrappedState hN 0 wNext) := by
    calc
      deBruijnLayerCoordinate hN 0
          (wrappedDeBruijnEdgeTarget hN (by omega) e).2 =
          deBruijnLayerCoordinate hN (5 * n)
            (wrappedDeBruijnEdgeTarget hN (by omega) e).2 := hperiod _
      _ = ordinaryDeBruijnNeighbor (lineGraphBranch w)
            (deBruijnLayerCoordinate hN (5 * n - 1) e.1.2) :=
          hcoordTarget
      _ = ordinaryDeBruijnNeighbor (lineGraphBranch w)
            (lineGraphSource hN w) := by rw [hsourceCoord]
      _ = lineGraphSource hN wNext :=
        (ordinaryLineGraphNeighbor hN w b).symm
      _ = deBruijnLayerCoordinate hN 0
            (lineGraphWrappedState hN 0 wNext) :=
          (lineGraphWrappedState_coordinate hN 0 wNext).symm
  apply Prod.ext
  · apply Fin.ext
    change (5 * n - 1 + 1) % (5 * n) = 0
    rw [Nat.sub_add_cancel (by omega), Nat.mod_self]
  · apply deBruijnLayerCoordinate_injective hN 0
    exact hcoord

/-- Projection preserves injectivity of a layered edge family: if `E p s` lies in layer `s` and
`(p, s) ↦ source of E p s` is injective, then so is `(p, s) ↦` the projected edge. -/
theorem lineGraphProjectedWrappedEdge_injective_of_source
    {n l : ℕ} (hN : 0 < n) {P : Type*}
    (E : P → Fin l → WrappedDeBruijnEdge (n + 1) l)
    (hLayer : ∀ z : P × Fin l, (E z.1 z.2).1.1 = z.2)
    (hE : Function.Injective (fun z : P × Fin l =>
      (E z.1 z.2).1)) :
    Function.Injective (fun z : P × Fin l =>
      lineGraphProjectedWrappedEdge hN (E z.1 z.2).1) := by
  intro z z' h
  rcases z with ⟨p, s⟩
  rcases z' with ⟨p', s'⟩
  have hstage : s = s' := by
    have hlayer := congrArg (fun e : WrappedDeBruijnEdge n l => e.1.1) h
    calc
      s = (E p s).1.1 := (hLayer (p, s)).symm
      _ = (E p' s').1.1 := by
        simpa [lineGraphProjectedWrappedEdge, lineGraphWrappedEdge] using hlayer
      _ = s' := hLayer (p', s')
  subst s'
  have hword :
      deBruijnLayerCoordinate (Nat.succ_pos n) s.1 (E p s).1.2 =
        deBruijnLayerCoordinate (Nat.succ_pos n) s.1 (E p' s).1.2 := by
    apply lineGraphWrappedEdge_injective hN s
    simpa [lineGraphProjectedWrappedEdge, hLayer (p, s), hLayer (p', s)] using h
  have hstate : (E p s).1.2 = (E p' s).1.2 := by
    exact deBruijnLayerCoordinate_injective (Nat.succ_pos n) s.1 hword
  apply hE
  apply Prod.ext
  · exact (hLayer (p, s)).trans (hLayer (p', s)).symm
  · exact hstate

/-- The version of `lineGraphProjectedWrappedEdge_injective_of_source` for a family indexed by
the first `k ≤ l` layers. -/
theorem lineGraphProjectedWrappedEdge_injective_of_prefix
    {n l k : ℕ} (hN : 0 < n) (hK : k ≤ l) {P : Type*}
    (E : P → Fin k → WrappedDeBruijnEdge (n + 1) l)
    (hLayer : ∀ z : P × Fin k, (E z.1 z.2).1.1 = ⟨z.2.1, by omega⟩)
    (hE : Function.Injective (fun z : P × Fin k =>
      (E z.1 z.2).1)) :
    Function.Injective (fun z : P × Fin k =>
      lineGraphProjectedWrappedEdge hN (E z.1 z.2).1) := by
  intro z z'
  rcases z with ⟨p, s⟩
  rcases z' with ⟨p', s'⟩
  intro h
  have hlayer : (E p s).1.1 = (E p' s').1.1 := by
    have hprojected := congrArg (fun e : WrappedDeBruijnEdge n l => e.1.1) h
    simpa [lineGraphProjectedWrappedEdge, lineGraphWrappedEdge] using hprojected
  have hstage_val : s.1 = s'.1 := by
    have hstage : (⟨s.1, by omega⟩ : Fin l) = ⟨s'.1, by omega⟩ := by
      calc
        (⟨s.1, by omega⟩ : Fin l) = (E p s).1.1 := (hLayer (p, s)).symm
        _ = (E p' s').1.1 := hlayer
        _ = ⟨s'.1, by omega⟩ := hLayer (p', s')
    simpa using congrArg (fun u : Fin l => u.1) hstage
  have hstage : s = s' := Fin.ext hstage_val
  subst s'
  have hword :
      deBruijnLayerCoordinate (Nat.succ_pos n) (⟨s.1, by omega⟩ : Fin l)
          (E p s).1.2 =
        deBruijnLayerCoordinate (Nat.succ_pos n) (⟨s.1, by omega⟩ : Fin l)
          (E p' s).1.2 := by
    let si : Fin l := ⟨s.1, by omega⟩
    apply lineGraphWrappedEdge_injective (n := n) (l := l) hN si
    simpa [lineGraphProjectedWrappedEdge, hLayer (p, s), hLayer (p', s)] using h
  have hstate : (E p s).1.2 = (E p' s).1.2 := by
    exact deBruijnLayerCoordinate_injective (Nat.succ_pos n)
      (⟨s.1, by omega⟩ : Fin l) hword
  apply hE
  exact Prod.ext ((hLayer (p, s)).trans (hLayer (p', s)).symm) hstate

end

end
end PCP.BGHSV04
