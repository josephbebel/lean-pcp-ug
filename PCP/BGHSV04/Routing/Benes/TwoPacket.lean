import PCP.BGHSV04.Routing.Benes.RouteTable
import PCP.BGHSV04.Routing.Demand

namespace PCP.BGHSV04
section

/-!
# Two-packet Beneš routing

The Beneš network on `n`-bit words with `2n` stages, flipping the coordinates
`0, 1, …, n - 1, n - 1, …, 1, 0` in turn (the middle stage is duplicated), routes two packets
out of every word vertex to any demand in which every word receives at most two packets.  This is
the standard packet-routing fact for which Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan refer to
Leighton, *Introduction to Parallel Algorithms and Architectures* [Lei92].  The proof is the recursion on `n`: the demand is split into two permutations
(`PCP.BGHSV04.exists_twoPermutationRoutingDemand_of_equiv`), each packet is colored by the
permutation it follows, and the first and last switches send the packets of each color through
one of two half-size subnetworks on the tail coordinates.

The main result is `exists_benes_twoPacketEdgeDisjointRouteTable`.
-/

/-- The Boolean value of a bit in `Fin 2`: `0 ↦ false`, `1 ↦ true`. -/
def finTwoToBool (j : Fin 2) : Bool :=
  if j = 0 then false else true

/-- The bit in `Fin 2` of a Boolean: `false ↦ 0`, `true ↦ 1`. -/
def boolToFinTwo (b : Bool) : Fin 2 :=
  if b then 1 else 0

lemma finTwoToBool_boolToFinTwo (b : Bool) :
    finTwoToBool (boolToFinTwo b) = b := by
  cases b <;> simp [boolToFinTwo, finTwoToBool]

lemma boolToFinTwo_finTwoToBool (j : Fin 2) :
    boolToFinTwo (finTwoToBool j) = j := by
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> decide

/-- The `n + 1`-bit word with tail `z.1` and first bit `z.2`. -/
def benesPacketWord {n : ℕ} (z : (Fin n → Bool) × Fin 2) : Fin (n + 1) → Bool :=
  Fin.cons (finTwoToBool z.2) z.1

lemma benesPacketWord_injective {n : ℕ} :
    Function.Injective (benesPacketWord (n := n)) := by
  rintro ⟨z, j⟩ ⟨w, k⟩ h
  apply Prod.ext
  · have ht := congrArg (fun x : Fin (n + 1) → Bool => Fin.tail x) h
    simpa [benesPacketWord] using ht
  · have hh := congrArg (fun x : Fin (n + 1) → Bool => x 0) h
    change j = k
    simpa [benesPacketWord, boolToFinTwo_finTwoToBool] using congrArg boolToFinTwo hh

lemma benesPacketWord_surjective {n : ℕ} :
    Function.Surjective (benesPacketWord (n := n)) := by
  intro x
  let j : Fin 2 := boolToFinTwo (x 0)
  refine ⟨(Fin.tail x, j), ?_⟩
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · simp [benesPacketWord, j, finTwoToBool_boolToFinTwo]
  · change (Fin.tail x) i = x i.succ
    rfl

/-- `benesPacketWord` as an equivalence between `n`-bit words with a packet index and
`n + 1`-bit words. -/
def benesPacketWordEquiv {n : ℕ} :
    ((Fin n → Bool) × Fin 2) ≃ (Fin (n + 1) → Bool) where
  toFun := benesPacketWord
  invFun x := (Fin.tail x, boolToFinTwo (x 0))
  left_inv z := by
    apply Prod.ext
    · simp [benesPacketWord]
    · exact boolToFinTwo_finTwoToBool z.2
  right_inv x := by
    funext q
    refine Fin.cases ?_ (fun i => ?_) q
    · simp [benesPacketWord, finTwoToBool_boolToFinTwo]
    · change (Fin.tail x) i = x i.succ
      rfl

lemma fin_cons_head_tail {n : ℕ} (x : Fin (n + 1) → Bool) :
    Fin.cons (x 0) (Fin.tail x) = x := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · rfl
  · rfl

lemma benesTailFiber_card_eq_two {n : ℕ}
    (p : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool))
    (w : Fin n → Bool) :
    (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      Fin.tail (p (benesPacketWord z)) = w)).card = 2 := by
  let S : Finset ((Fin n → Bool) × Fin 2) :=
    Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      Fin.tail (p (benesPacketWord z)) = w)
  let f : ((Fin n → Bool) × Fin 2) → Bool :=
    fun z => (p (benesPacketWord z)) 0
  have heq : S.card = (Finset.univ : Finset Bool).card := by
    apply Finset.card_bij (s := S) (t := (Finset.univ : Finset Bool))
      (fun z _ => f z)
    · intro z hz
      exact Finset.mem_univ _
    · intro z₁ hz₁ z₂ hz₂ hheads
      have htail₁ := (Finset.mem_filter.mp (show z₁ ∈ S from hz₁)).2
      have htail₂ := (Finset.mem_filter.mp (show z₂ ∈ S from hz₂)).2
      have hvalues : p (benesPacketWord z₁) = p (benesPacketWord z₂) := by
        funext q
        refine Fin.cases ?_ (fun i => ?_) q
        · exact hheads
        · simpa only [Fin.tail] using
            (congrFun htail₁ i).trans (congrFun htail₂ i).symm
      have hpackets : benesPacketWord z₁ = benesPacketWord z₂ :=
        p.injective hvalues
      exact benesPacketWord_injective hpackets
    · intro b hb
      let y : Fin (n + 1) → Bool := Fin.cons b w
      let x := p.symm y
      let z : (Fin n → Bool) × Fin 2 :=
        (Fin.tail x, boolToFinTwo (x 0))
      have hzword : benesPacketWord z = x := by
        change Fin.cons (finTwoToBool (boolToFinTwo (x 0))) (Fin.tail x) = x
        rw [finTwoToBool_boolToFinTwo]
        exact fin_cons_head_tail x
      have hzmem : z ∈ S := by
        apply Finset.mem_filter.mpr
        refine ⟨Finset.mem_univ _, ?_⟩
        rw [hzword]
        simp [x, y]
      refine ⟨z, hzmem, ?_⟩
      dsimp [f]
      rw [hzword]
      simp [x, y]
  change S.card = 2
  calc
    S.card = (Finset.univ : Finset Bool).card := heq
    _ = 2 := by simp

/-- The coordinate switched at stage `s` of the `2n`-stage network: `s` for `s < n`, and
`2n - 1 - s` afterwards. -/
def benesTwoStageCoordinate {n : ℕ} (s : Fin (2 * n)) : Fin n :=
  if hs : s.1 < n then ⟨s.1, hs⟩ else ⟨2 * n - 1 - s.1, by omega⟩

/-- The edge of stage `s` taken with switch bit `b`: flip the coordinate
`benesTwoStageCoordinate s` of `x` if `b` is `true`, keep `x` otherwise. -/
def benesTwoStageStep {n : ℕ} (s : Fin (2 * n))
    (b : Bool) (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x (benesTwoStageCoordinate s)
    (if b then !(x (benesTwoStageCoordinate s))
      else x (benesTwoStageCoordinate s))

lemma benesTwoStageStep_apply {n : ℕ} (s : Fin (2 * n))
    (b : Bool) (x : Fin n → Bool) (q : Fin n) :
    benesTwoStageStep s b x q =
      if q = benesTwoStageCoordinate s then
        if b then !(x q) else x q else x q := by
  by_cases hq : q = benesTwoStageCoordinate s
  · subst q
    cases b <;> simp [benesTwoStageStep]
  · simp [benesTwoStageStep, hq]

lemma benesTwoStageCoordinate_succ {n : ℕ}
    (s : Fin (2 * n)) :
    benesTwoStageCoordinate (n := n + 1)
        ⟨s.1 + 1, by omega⟩ =
      Fin.succ (benesTwoStageCoordinate s) := by
  apply Fin.ext
  by_cases hs : s.1 < n
  · have hs' : s.1 + 1 < n + 1 := by omega
    simp [benesTwoStageCoordinate, hs, hs']
  · have hs' : ¬ s.1 + 1 < n + 1 := by omega
    simp [benesTwoStageCoordinate, hs, hs']
    omega

lemma benesTwoStageStep_succ_cons {n : ℕ}
    (s : Fin (2 * n)) (b : Bool) (a : Bool) (x : Fin n → Bool) :
    benesTwoStageStep (n := n + 1) ⟨s.1 + 1, by omega⟩ b
        (Fin.cons a x) = Fin.cons a (benesTwoStageStep s b x) := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · change benesTwoStageStep (n := n + 1)
      ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) 0 =
      (Fin.cons (α := fun _ : Fin (n + 1) => Bool)
        a (benesTwoStageStep s b x)) 0
    rw [benesTwoStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) ≠
        benesTwoStageCoordinate (n := n + 1)
          ⟨s.1 + 1, by omega⟩ := by
      rw [benesTwoStageCoordinate_succ s]
      intro h
      have hval := congrArg Fin.val h
      simp at hval
    simp [hcoord]
  · change benesTwoStageStep (n := n + 1)
      ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) i.succ =
      benesTwoStageStep s b x i
    rw [benesTwoStageStep_apply (n := n + 1)
      ⟨s.1 + 1, by omega⟩ b (Fin.cons a x) i.succ,
      benesTwoStageStep_apply s b x i, benesTwoStageCoordinate_succ s]
    simp

/-- The vertex reached from `x` after the first `k` stages, following the switch bits `branch`. -/
def benesTwoStageWalk {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ 2 * n → (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)
  | 0, _, _, x => x
  | k + 1, hk, branch, x =>
      benesTwoStageStep ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
          (benesTwoStageWalk hN k (by omega)
          (fun i => branch i.castSucc) x)

lemma benesTwoStageWalk_cast {n : ℕ} (hN : 0 < n)
    {k l : ℕ} (hkl : k = l) (hk : k ≤ 2 * n) (hl : l ≤ 2 * n)
    (branch : Fin k → Bool) (x : Fin n → Bool) :
    benesTwoStageWalk hN k hk branch x =
      benesTwoStageWalk hN l hl
        (fun i => branch (Fin.cast hkl.symm i)) x := by
  subst l
  rfl

/-- The vertex at which the route of packet `z` enters stage `s`. -/
def benesTwoStagePrefix {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) : Fin n → Bool :=
  benesTwoStageWalk hN s.1 (by omega)
    (fun i => route z ⟨i.1, by omega⟩) z.1

/-- The edge used at stage `s` by the route of packet `z`: the stage, the vertex entering it, and
the switch bit. -/
def benesTwoRouteEdge {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    (Fin (2 * n) × (Fin n → Bool)) × Bool :=
  ((s, benesTwoStagePrefix hN route z s), route z s)

lemma benesTwoStagePrefix_step {n : ℕ} (hN : 0 < n)
    (route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin n → Bool) × Fin 2) (s : Fin (2 * n)) :
    benesTwoStageStep s (route z s) (benesTwoStagePrefix hN route z s) =
      benesTwoStageWalk hN (s.1 + 1) (by omega)
        (fun i => route z ⟨i.1, by omega⟩) z.1 := by
  simp [benesTwoStagePrefix, benesTwoStageWalk]

/-- The switch sequence with `first` prepended. -/
def benesTwoStageShiftBranch {k : ℕ} (first : Bool) (branch : Fin k → Bool) :
    Fin (k + 1) → Bool :=
  Fin.cases first (fun i => branch i)

lemma benesTwoStageShiftBranch_castSucc {k : ℕ} (first : Bool)
    (branch : Fin (k + 1) → Bool) :
    (fun i : Fin (k + 1) => benesTwoStageShiftBranch first branch i.castSucc) =
      benesTwoStageShiftBranch first (fun i : Fin k => branch i.castSucc) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i <;> rfl

lemma benesTwoStageWalk_succ_cons {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ 2 * n) (a b : Bool)
    (branch : Fin k → Bool) (x : Fin n → Bool) :
    benesTwoStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
      (benesTwoStageShiftBranch (benesToggleBranch a b) branch) (Fin.cons a x) =
      Fin.cons b (benesTwoStageWalk hN k hk branch x) := by
  induction k with
  | zero =>
      change benesTwoStageStep (n := n + 1) ⟨0, by omega⟩
          (benesToggleBranch a b) (Fin.cons a x) = Fin.cons b x
      funext q
      refine Fin.cases ?_ (fun i => ?_) q
      · simp [benesTwoStageStep, benesTwoStageCoordinate, benesToggleBranch]
        by_cases hab : a = b
        · simp [hab]
        · cases a <;> cases b <;> simp_all
      · simp [benesTwoStageStep, benesTwoStageCoordinate]
  | succ k ih =>
      change benesTwoStageStep (n := n + 1) ⟨k + 1, by omega⟩
          (benesTwoStageShiftBranch (benesToggleBranch a b) branch
            ⟨k + 1, by omega⟩)
          (benesTwoStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
            (fun i => benesTwoStageShiftBranch (benesToggleBranch a b) branch
              i.castSucc) (Fin.cons a x)) =
        Fin.cons b
          (benesTwoStageStep ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
            (benesTwoStageWalk hN k (by omega)
              (fun i => branch i.castSucc) x))
      rw [benesTwoStageShiftBranch_castSucc]
      rw [ih (by omega) (fun i => branch i.castSucc)]
      have hbranch :
          benesTwoStageShiftBranch (benesToggleBranch a b) branch
              ⟨k + 1, by omega⟩ = branch ⟨k, by omega⟩ := by
        rfl
      rw [hbranch]
      simpa using benesTwoStageStep_succ_cons ⟨k, by omega⟩
        (branch ⟨k, by omega⟩) b
        (benesTwoStageWalk hN k (by omega)
          (fun i => branch i.castSucc) x)

lemma benesTwoStageStep_last_cons_toggle {n : ℕ}
    (a b : Bool) (x : Fin n → Bool) :
    benesTwoStageStep (n := n + 1) ⟨2 * n + 1, by omega⟩
        (benesToggleBranch a b) (Fin.cons b x) = Fin.cons a x := by
  funext q
  refine Fin.cases ?_ (fun i => ?_) q
  · change benesTwoStageStep (n := n + 1)
      ⟨2 * n + 1, by omega⟩ (benesToggleBranch a b) (Fin.cons b x) 0 = a
    rw [benesTwoStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) =
        benesTwoStageCoordinate (n := n + 1)
          ⟨2 * n + 1, by omega⟩ := by
      have hlt : ¬ 2 * n + 1 < n + 1 := by omega
      simp [benesTwoStageCoordinate, hlt]
      omega
    rw [← hcoord]
    simp [benesToggleBranch]
    by_cases hab : a = b
    · simp [hab]
    · cases a <;> cases b <;> simp_all
  · change benesTwoStageStep (n := n + 1)
      ⟨2 * n + 1, by omega⟩ (benesToggleBranch a b) (Fin.cons b x) i.succ = x i
    rw [benesTwoStageStep_apply]
    have hcoord : (0 : Fin (n + 1)) =
        benesTwoStageCoordinate (n := n + 1)
          ⟨2 * n + 1, by omega⟩ := by
      have hlt : ¬ 2 * n + 1 < n + 1 := by omega
      simp [benesTwoStageCoordinate, hlt]
      omega
    rw [← hcoord]
    simp

/-- The color of packet `z`: `false` if it is the packet `slot z.1` routed along the first
permutation, `true` if it is the other packet. -/
def benesPacketColor {n : ℕ} (slot : (Fin n → Bool) → Fin 2)
    (z : (Fin n → Bool) × Fin 2) : Bool :=
  if z.2 = slot z.1 then false else true

lemma benesPacketColor_selected {n : ℕ} (slot : (Fin n → Bool) → Fin 2)
    (x : Fin n → Bool) :
    benesPacketColor slot (x, slot x) = false := by
  simp [benesPacketColor]

lemma benesPacketColor_other {n : ℕ} (slot : (Fin n → Bool) → Fin 2)
    (x : Fin n → Bool) :
    benesPacketColor slot (x, PCP.BGHSV04.routingDemandOtherBranch (slot x)) = true := by
  have hne := PCP.BGHSV04.routingDemandOtherBranch_ne (slot x)
  simp [benesPacketColor, hne]

lemma benesPacketColor_slot_injective {n : ℕ}
    (slot : (Fin n → Bool) → Fin 2) (x : Fin n → Bool)
    {j k : Fin 2}
    (h : benesPacketColor slot (x, j) = benesPacketColor slot (x, k)) :
    j = k := by
  have hs : slot x = 0 ∨ slot x = 1 := by omega
  rcases hs with hs | hs <;>
    fin_cases j <;> fin_cases k <;>
      simp [benesPacketColor, hs] at h ⊢

/-- The packet index of the packet of color `b` leaving the word `x`. -/
def benesColorSlot {n : ℕ} (slot : (Fin n → Bool) → Fin 2)
    (b : Bool) (x : Fin n → Bool) : Fin 2 :=
  if b then PCP.BGHSV04.routingDemandOtherBranch (slot x) else slot x

lemma benesColorSlot_color {n : ℕ} (slot : (Fin n → Bool) → Fin 2)
    (b : Bool) (x : Fin n → Bool) :
    benesPacketColor slot (x, benesColorSlot slot b x) = b := by
  cases b
  · simp [benesColorSlot, benesPacketColor]
  · simp [benesColorSlot, benesPacketColor, PCP.BGHSV04.routingDemandOtherBranch_ne]

/-- The permutation followed by the packets of color `b`: `p` for `false`, `q` for `true`. -/
def benesColorPermutation {n : ℕ}
    (p q : (Fin n → Bool) → (Fin n → Bool)) (b : Bool) :
    (Fin n → Bool) → (Fin n → Bool) :=
  if b then q else p

lemma benesColorPermutation_bijective {n : ℕ}
    (p q : (Fin n → Bool) → (Fin n → Bool))
    (hp : Function.Bijective p) (hq : Function.Bijective q) (b : Bool) :
    Function.Bijective (benesColorPermutation p q b) := by
  cases b
  · simpa [benesColorPermutation] using hp
  · simpa [benesColorPermutation] using hq

/-- The destination of packet `z` under the split of the demand into the permutations `p` and `q`.
-/
def benesTwoPermutationTarget {n : ℕ}
    (p q : (Fin n → Bool) → (Fin n → Bool))
    (slot : (Fin n → Bool) → Fin 2)
    (z : (Fin n → Bool) × Fin 2) : Fin n → Bool :=
  if z.2 = slot z.1 then p z.1 else q z.1

lemma benesTwoPermutationTarget_eq_colorPermutation {n : ℕ}
    (p q : (Fin n → Bool) → (Fin n → Bool))
    (slot : (Fin n → Bool) → Fin 2)
    (z : (Fin n → Bool) × Fin 2) (b : Bool)
    (hb : benesPacketColor slot z = b) :
    benesTwoPermutationTarget p q slot z =
      benesColorPermutation p q b z.1 := by
  by_cases hz : z.2 = slot z.1
  · simp [benesPacketColor, benesTwoPermutationTarget, benesColorPermutation, hz] at hb ⊢
    cases b <;> simp_all
  · simp [benesPacketColor, benesTwoPermutationTarget, benesColorPermutation, hz] at hb ⊢
    cases b <;> simp_all

/-- The demand routed by the half-size subnetwork of color `b`: the packet with tail `y` and packet
index `j` goes to the tail of the image of the word `j :: y` under the color-`b` permutation. -/
def benesTwoSubDemand {n : ℕ}
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool)) (b : Bool)
    (y : Fin n → Bool) (j : Fin 2) : Fin n → Bool :=
  Fin.tail (benesColorPermutation p q b (benesPacketWord (y, j)))

lemma benesTwoSubDemand_degree {n : ℕ}
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (hp : Function.Bijective p) (hq : Function.Bijective q) (b : Bool)
    (w : Fin n → Bool) :
    (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      benesTwoSubDemand p q b z.1 z.2 = w)).card = 2 := by
  let r : (Fin (n + 1) → Bool) ≃ (Fin (n + 1) → Bool) :=
    Equiv.ofBijective (benesColorPermutation p q b)
      (benesColorPermutation_bijective p q hp hq b)
  have hfiber := benesTailFiber_card_eq_two r w
  simpa [benesTwoSubDemand, r] using hfiber

/-- The recursive two-packet route on `n + 1`-bit words: the first stage sets the first bit to the
packet's color, the middle stages follow the subnetwork route of that color on the tail
coordinates, and the last stage sets the first bit to that of the packet's destination. -/
def benesTwoRecursiveRoute {n : ℕ}
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (slot : (Fin (n + 1) → Bool) → Fin 2)
    (subroute : Bool →
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin (n + 1) → Bool) × Fin 2) (s : Fin (2 * (n + 1))) : Bool :=
  let x := z.1
  let b := benesPacketColor slot z
  if hzero : s.1 = 0 then
    benesToggleBranch (x 0) b
  else if hlast : s.1 = 2 * n + 1 then
    benesToggleBranch
      ((benesTwoPermutationTarget p q slot z) 0) b
  else
    subroute b (Fin.tail x, boolToFinTwo (x 0)) ⟨s.1 - 1, by omega⟩

lemma benesTwoRecursiveRoute_prefix {n : ℕ}
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (slot : (Fin (n + 1) → Bool) → Fin 2)
    (subroute : Bool →
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin (n + 1) → Bool) × Fin 2) :
    (fun i : Fin (2 * n + 1) =>
      benesTwoRecursiveRoute p q slot subroute z ⟨i.1, by omega⟩) =
      benesTwoStageShiftBranch
        (benesToggleBranch (z.1 0) (benesPacketColor slot z))
        (fun i : Fin (2 * n) =>
          subroute (benesPacketColor slot z)
            (Fin.tail z.1, boolToFinTwo (z.1 0))
            ⟨i.1, by omega⟩) := by
  funext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [benesTwoRecursiveRoute, benesTwoStageShiftBranch]
  · have hzero : ¬ j.1 + 1 = 0 := by omega
    have hj : j.1 < 2 * n := j.isLt
    have hlast : ¬ j.1 + 1 = 2 * n + 1 := by omega
    simp [benesTwoRecursiveRoute, benesTwoStageShiftBranch, ]
    omega

lemma benesTwoRecursiveRoute_endpoint {n : ℕ} (hN : 0 < n)
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (slot : (Fin (n + 1) → Bool) → Fin 2)
    (subroute : Bool →
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hsub : ∀ b y j,
      benesTwoStageWalk hN (2 * n) (by omega)
        (subroute b (y, j)) (y, j).1 =
        benesTwoSubDemand p q b y j) :
    ∀ z, benesTwoStageWalk (n := n + 1) (by omega) (2 * (n + 1)) (by omega)
      (fun s => benesTwoRecursiveRoute p q slot subroute z s) z.1 =
      benesTwoPermutationTarget p q slot z := by
  intro z
  let x := z.1
  let b := benesPacketColor slot z
  let j := boolToFinTwo (x 0)
  have hpacket : benesPacketWord (Fin.tail x, j) = x := by
    change Fin.cons (finTwoToBool (boolToFinTwo (x 0))) (Fin.tail x) = x
    rw [finTwoToBool_boolToFinTwo]
    exact fin_cons_head_tail x
  have hfirst :
      benesTwoStageWalk (n := n + 1) (by omega) (2 * n + 1) (by omega)
          (fun i => benesTwoRecursiveRoute p q slot subroute z
            ⟨i.1, by omega⟩) x =
        Fin.cons b
          (benesTwoStageWalk hN (2 * n) (by omega)
            (subroute b (Fin.tail x, j)) (Fin.tail x)) := by
    rw [benesTwoRecursiveRoute_prefix p q slot subroute z]
    simpa only [Fin.cons_self_tail] using
      benesTwoStageWalk_succ_cons hN (2 * n) (by omega)
        (x 0) b (subroute b (Fin.tail x, j)) (Fin.tail x)
  have hsubroute := hsub b (Fin.tail x) j
  rw [hsubroute] at hfirst
  have hsubtarget : benesTwoSubDemand p q b (Fin.tail x) j =
      Fin.tail (benesTwoPermutationTarget p q slot z) := by
    rw [benesTwoSubDemand, hpacket]
    rw [benesTwoPermutationTarget_eq_colorPermutation p q slot z b]
    rfl
  rw [hsubtarget] at hfirst
  change benesTwoStageStep (n := n + 1) ⟨2 * n + 1, by omega⟩
      (benesTwoRecursiveRoute p q slot subroute z ⟨2 * n + 1, by omega⟩)
      (benesTwoStageWalk (n := n + 1) (by omega) (2 * n + 1) (by omega)
      (fun i => benesTwoRecursiveRoute p q slot subroute z
          ⟨i.1, by omega⟩) x) =
      benesTwoPermutationTarget p q slot z
  have hlast : benesTwoRecursiveRoute p q slot subroute z
      ⟨2 * n + 1, by omega⟩ =
      benesToggleBranch ((benesTwoPermutationTarget p q slot z) 0) b := by
    simp [benesTwoRecursiveRoute, b]
  rw [hlast]
  rw [hfirst]
  simpa only [Fin.cons_self_tail] using benesTwoStageStep_last_cons_toggle
    ((benesTwoPermutationTarget p q slot z) 0) b
    (Fin.tail (benesTwoPermutationTarget p q slot z))

lemma benesTwoRecursiveRoute_prefix_internal {n : ℕ} (hN : 0 < n)
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (slot : (Fin (n + 1) → Bool) → Fin 2)
    (subroute : Bool →
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (z : (Fin (n + 1) → Bool) × Fin 2)
    (s : Fin (2 * (n + 1))) (hzero : s.1 ≠ 0)
    (hlast : s.1 ≠ 2 * n + 1) :
    benesTwoStagePrefix (n := n + 1) (by omega)
        (fun u r => benesTwoRecursiveRoute p q slot subroute u r) z s =
      Fin.cons (benesPacketColor slot z)
        (benesTwoStagePrefix hN
          (fun u r => subroute (benesPacketColor slot z) u r)
          (Fin.tail z.1, boolToFinTwo (z.1 0))
          ⟨s.1 - 1, by omega⟩) := by
  let k : ℕ := s.1 - 1
  have hk : k ≤ 2 * n := by
    dsimp [k]
    omega
  have hsk : k + 1 = s.1 := by
    dsimp [k]
    omega
  have hbranch :
      (fun i : Fin (k + 1) =>
        benesTwoRecursiveRoute p q slot subroute z ⟨i.1, by omega⟩) =
      benesTwoStageShiftBranch
        (benesToggleBranch (z.1 0) (benesPacketColor slot z))
        (fun j : Fin k =>
          subroute (benesPacketColor slot z)
            (Fin.tail z.1, boolToFinTwo (z.1 0))
            ⟨j.1, by omega⟩) := by
    funext i
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [benesTwoRecursiveRoute, benesTwoStageShiftBranch]
    · have hi0 : ¬ j.1 + 1 = 0 := by omega
      have hilast : ¬ j.1 + 1 = 2 * n + 1 := by omega
      have hminus : j.1 + 1 - 1 = j.1 := by omega
      have hjlast : ¬ j.1 = 2 * n := by omega
      simp [benesTwoRecursiveRoute, benesTwoStageShiftBranch,
          hminus, hjlast]
  change benesTwoStageWalk (n := n + 1) (by omega) s.1 (by omega)
      (fun i => benesTwoRecursiveRoute p q slot subroute z
        ⟨i.1, by omega⟩) z.1 = _
  calc
    benesTwoStageWalk (n := n + 1) (by omega) s.1 (by omega)
        (fun i => benesTwoRecursiveRoute p q slot subroute z
          ⟨i.1, by omega⟩) z.1 =
        benesTwoStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
          (fun i : Fin (k + 1) =>
            benesTwoRecursiveRoute p q slot subroute z
              ⟨(Fin.cast hsk i).1, by omega⟩) z.1 := by
      exact benesTwoStageWalk_cast (n := n + 1) (by omega) hsk.symm
        (by omega) (by omega)
        (fun i : Fin s.1 => benesTwoRecursiveRoute p q slot subroute z
          ⟨i.1, by omega⟩) z.1
    _ = benesTwoStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
          (fun i : Fin (k + 1) =>
            benesTwoRecursiveRoute p q slot subroute z
              ⟨i.1, by omega⟩) z.1 := by
      congr 1
    _ = benesTwoStageWalk (n := n + 1) (by omega) (k + 1) (by omega)
          (benesTwoStageShiftBranch
            (benesToggleBranch (z.1 0) (benesPacketColor slot z))
            (fun j : Fin k =>
              subroute (benesPacketColor slot z)
                (Fin.tail z.1, boolToFinTwo (z.1 0))
                ⟨j.1, by omega⟩)) z.1 := by
      rw [hbranch]
    _ = _ := by
      simpa [benesTwoStagePrefix, k] using
        benesTwoStageWalk_succ_cons hN k hk (z.1 0)
          (benesPacketColor slot z)
          (fun j : Fin k =>
            subroute (benesPacketColor slot z)
              (Fin.tail z.1, boolToFinTwo (z.1 0))
              ⟨j.1, by omega⟩) (Fin.tail z.1)

lemma benesPacketWord_tail_head {n : ℕ} (x : Fin (n + 1) → Bool) :
    benesPacketWord (Fin.tail x, boolToFinTwo (x 0)) = x := by
  change Fin.cons (finTwoToBool (boolToFinTwo (x 0))) (Fin.tail x) = x
  rw [finTwoToBool_boolToFinTwo]
  exact fin_cons_head_tail x

lemma benesToggleBranch_right_injective (a : Bool)
    {b c : Bool}
    (h : benesToggleBranch a b = benesToggleBranch a c) : b = c := by
  cases a <;> cases b <;> cases c <;> simp [benesToggleBranch] at h ⊢

lemma benesToggleBranch_left_injective (b : Bool)
    {a c : Bool}
    (h : benesToggleBranch a b = benesToggleBranch c b) : a = c := by
  cases a <;> cases b <;> cases c <;> simp [benesToggleBranch] at h ⊢

lemma benesTwoPermutationTarget_same_color_injective {n : ℕ}
    (p q : (Fin n → Bool) → (Fin n → Bool))
    (hp : Function.Bijective p) (hq : Function.Bijective q)
    (slot : (Fin n → Bool) → Fin 2)
    {z w : (Fin n → Bool) × Fin 2}
    (hcolor : benesPacketColor slot z = benesPacketColor slot w)
    (htarget : benesTwoPermutationTarget p q slot z =
      benesTwoPermutationTarget p q slot w) : z = w := by
  have hz := benesTwoPermutationTarget_eq_colorPermutation p q slot z
    (benesPacketColor slot z) rfl
  have hw := benesTwoPermutationTarget_eq_colorPermutation p q slot w
    (benesPacketColor slot w) rfl
  have hsource : z.1 = w.1 := by
    have hperm :
        benesColorPermutation p q (benesPacketColor slot z) z.1 =
          benesColorPermutation p q (benesPacketColor slot z) w.1 := by
      calc
        benesColorPermutation p q (benesPacketColor slot z) z.1 =
            benesTwoPermutationTarget p q slot z := hz.symm
        _ = benesTwoPermutationTarget p q slot w := htarget
        _ = benesColorPermutation p q (benesPacketColor slot w) w.1 := hw
        _ = benesColorPermutation p q (benesPacketColor slot z) w.1 := by
          rw [hcolor]
    exact (benesColorPermutation_bijective p q hp hq
      (benesPacketColor slot z)).1 hperm
  apply Prod.ext hsource
  apply benesPacketColor_slot_injective slot z.1
  have hcolor' : benesPacketColor slot (z.1, z.2) =
      benesPacketColor slot (z.1, w.2) := by
    calc
      benesPacketColor slot (z.1, z.2) = benesPacketColor slot z := rfl
      _ = benesPacketColor slot w := hcolor
      _ = benesPacketColor slot (z.1, w.2) := by rw [hsource]
  exact hcolor'

lemma benesTwoRecursiveRoute_prefix_last {n : ℕ} (hN : 0 < n)
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (slot : (Fin (n + 1) → Bool) → Fin 2)
    (subroute : Bool →
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hsub : ∀ b y j,
      benesTwoStageWalk hN (2 * n) (by omega)
        (subroute b (y, j)) (y, j).1 =
        benesTwoSubDemand p q b y j) :
    ∀ z, benesTwoStagePrefix (n := n + 1) (by omega)
      (fun u r => benesTwoRecursiveRoute p q slot subroute u r) z
      ⟨2 * n + 1, by omega⟩ =
      Fin.cons (benesPacketColor slot z)
        (Fin.tail (benesTwoPermutationTarget p q slot z)) := by
  intro z
  let x := z.1
  let b := benesPacketColor slot z
  let j := boolToFinTwo (x 0)
  have hfirst :
      benesTwoStageWalk (n := n + 1) (by omega) (2 * n + 1) (by omega)
          (fun i => benesTwoRecursiveRoute p q slot subroute z
            ⟨i.1, by omega⟩) x =
        Fin.cons b
          (benesTwoStageWalk hN (2 * n) (by omega)
            (subroute b (Fin.tail x, j)) (Fin.tail x)) := by
    rw [benesTwoRecursiveRoute_prefix p q slot subroute z]
    simpa only [Fin.cons_self_tail] using
      benesTwoStageWalk_succ_cons hN (2 * n) (by omega)
        (x 0) b (subroute b (Fin.tail x, j)) (Fin.tail x)
  have hsubroute := hsub b (Fin.tail x) j
  rw [hsubroute] at hfirst
  have hpacket : benesPacketWord (Fin.tail x, j) = x := by
    exact benesPacketWord_tail_head x
  have hsubtarget : benesTwoSubDemand p q b (Fin.tail x) j =
      Fin.tail (benesTwoPermutationTarget p q slot z) := by
    rw [benesTwoSubDemand, hpacket]
    rw [benesTwoPermutationTarget_eq_colorPermutation p q slot z b]
    rfl
  rw [hsubtarget] at hfirst
  simpa [benesTwoStagePrefix] using hfirst

lemma benesTwoRecursiveRoute_edge_injective {n : ℕ} (hN : 0 < n)
    (p q : (Fin (n + 1) → Bool) → (Fin (n + 1) → Bool))
    (hp : Function.Bijective p) (hq : Function.Bijective q)
    (slot : (Fin (n + 1) → Bool) → Fin 2)
    (subroute : Bool →
      ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool))
    (hsub : ∀ b y j,
      benesTwoStageWalk hN (2 * n) (by omega)
        (subroute b (y, j)) (y, j).1 =
        benesTwoSubDemand p q b y j)
    (hsub_inj : ∀ b, Function.Injective (fun z :
      ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
      benesTwoRouteEdge hN (fun y r => subroute b y r) z.1 z.2)) :
    Function.Injective (fun z :
      ((Fin (n + 1) → Bool) × Fin 2) × Fin (2 * (n + 1)) =>
      benesTwoRouteEdge (n := n + 1) (by omega)
        (fun y r => benesTwoRecursiveRoute p q slot subroute y r) z.1 z.2) := by
  rintro ⟨z, s⟩ ⟨w, t⟩ h
  change benesTwoRouteEdge (n := n + 1) (by omega)
      (fun y r => benesTwoRecursiveRoute p q slot subroute y r) z s =
    benesTwoRouteEdge (n := n + 1) (by omega)
      (fun y r => benesTwoRecursiveRoute p q slot subroute y r) w t at h
  have hstage : s = t := by
    exact congrArg
      (fun e : (Fin (2 * (n + 1)) × (Fin (n + 1) → Bool)) × Bool => e.1.1) h
  subst t
  have hvertex :
      benesTwoStagePrefix (n := n + 1) (by omega)
        (fun y r => benesTwoRecursiveRoute p q slot subroute y r) z s =
      benesTwoStagePrefix (n := n + 1) (by omega)
        (fun y r => benesTwoRecursiveRoute p q slot subroute y r) w s := by
    exact congrArg
      (fun e : (Fin (2 * (n + 1)) × (Fin (n + 1) → Bool)) × Bool => e.1.2) h
  have hbranch :
      benesTwoRecursiveRoute p q slot subroute z s =
      benesTwoRecursiveRoute p q slot subroute w s := by
    exact congrArg (fun e : (Fin (2 * (n + 1)) × (Fin (n + 1) → Bool)) × Bool => e.2) h
  by_cases hzero : s.1 = 0
  · have hsource : z.1 = w.1 := by
      have hs : s = 0 := by
        apply Fin.ext
        exact hzero
      subst s
      simpa [benesTwoStagePrefix, benesTwoStageWalk, hzero] using hvertex
    have hcolor : benesPacketColor slot z = benesPacketColor slot w := by
      have htoggle : benesToggleBranch (w.1 0) (benesPacketColor slot z) =
          benesToggleBranch (w.1 0) (benesPacketColor slot w) := by
        simpa [benesTwoRecursiveRoute, hzero, hsource] using hbranch
      exact benesToggleBranch_right_injective (w.1 0) htoggle
    have hcolor' : benesPacketColor slot (z.1, z.2) =
        benesPacketColor slot (z.1, w.2) := by
      calc
        benesPacketColor slot (z.1, z.2) = benesPacketColor slot z := rfl
        _ = benesPacketColor slot w := hcolor
        _ = benesPacketColor slot (z.1, w.2) := by rw [hsource]
    have hslot : z.2 = w.2 :=
      benesPacketColor_slot_injective slot z.1 hcolor'
    exact Prod.ext (Prod.ext hsource hslot) rfl
  by_cases hlast : s.1 = 2 * n + 1
  · have hprefix_z := benesTwoRecursiveRoute_prefix_last hN p q slot subroute hsub z
    have hprefix_w := benesTwoRecursiveRoute_prefix_last hN p q slot subroute hsub w
    have hs : s = ⟨2 * n + 1, by omega⟩ := by
      apply Fin.ext
      exact hlast
    rw [hs] at hvertex
    rw [hprefix_z, hprefix_w] at hvertex
    have hcolor : benesPacketColor slot z = benesPacketColor slot w := by
      exact congrArg (fun x : Fin (n + 1) → Bool => x 0) hvertex
    have htailtarget :
        Fin.tail (benesTwoPermutationTarget p q slot z) =
          Fin.tail (benesTwoPermutationTarget p q slot w) := by
      funext i
      have hi := congrArg
        (fun x : Fin (n + 1) → Bool => x i.succ) hvertex
      simpa using hi
    have hheadtarget :
        (benesTwoPermutationTarget p q slot z) 0 =
          (benesTwoPermutationTarget p q slot w) 0 := by
      have hroute := congrArg
        (fun e : (Fin (2 * (n + 1)) × (Fin (n + 1) → Bool)) × Bool => e.2) h
      change benesTwoRecursiveRoute p q slot subroute z s =
        benesTwoRecursiveRoute p q slot subroute w s at hroute
      have htoggle : benesToggleBranch
            ((benesTwoPermutationTarget p q slot z) 0)
            (benesPacketColor slot w) =
          benesToggleBranch
            ((benesTwoPermutationTarget p q slot w) 0)
            (benesPacketColor slot w) := by
        simpa [benesTwoRecursiveRoute, hzero, hlast, hcolor] using hroute
      exact benesToggleBranch_left_injective _ htoggle
    have htarget : benesTwoPermutationTarget p q slot z =
        benesTwoPermutationTarget p q slot w := by
      funext i
      refine Fin.cases hheadtarget (fun j => ?_) i
      exact congrFun htailtarget j
    have hzw := benesTwoPermutationTarget_same_color_injective p q hp hq
      slot hcolor htarget
    exact Prod.ext hzw rfl
  have hprefix_z := benesTwoRecursiveRoute_prefix_internal hN p q slot subroute z s
    hzero hlast
  have hprefix_w := benesTwoRecursiveRoute_prefix_internal hN p q slot subroute w s
    hzero hlast
  rw [hprefix_z, hprefix_w] at hvertex
  have hcolor : benesPacketColor slot z = benesPacketColor slot w := by
    exact congrArg (fun x : Fin (n + 1) → Bool => x 0) hvertex
  have hsubvertex :
      benesTwoStagePrefix hN
          (fun y r => subroute (benesPacketColor slot z) y r)
          (Fin.tail z.1, boolToFinTwo (z.1 0))
          ⟨s.1 - 1, by omega⟩ =
        benesTwoStagePrefix hN
          (fun y r => subroute (benesPacketColor slot z) y r)
          (Fin.tail w.1, boolToFinTwo (w.1 0))
          ⟨s.1 - 1, by omega⟩ := by
    have := congrArg (fun x : Fin (n + 1) → Bool => Fin.tail x) hvertex
    simpa [hcolor] using this
  have hsubbranch :
      subroute (benesPacketColor slot z)
          (Fin.tail z.1, boolToFinTwo (z.1 0))
          ⟨s.1 - 1, by omega⟩ =
        subroute (benesPacketColor slot z)
          (Fin.tail w.1, boolToFinTwo (w.1 0))
          ⟨s.1 - 1, by omega⟩ := by
    simpa [benesTwoRecursiveRoute, hzero, hlast, hcolor] using hbranch
  let r : Fin (2 * n) := ⟨s.1 - 1, by omega⟩
  have hinner :
      benesTwoRouteEdge hN
          (fun y u => subroute (benesPacketColor slot z) y u)
          (Fin.tail z.1, boolToFinTwo (z.1 0)) r =
        benesTwoRouteEdge hN
          (fun y u => subroute (benesPacketColor slot z) y u)
          (Fin.tail w.1, boolToFinTwo (w.1 0)) r := by
    apply Prod.ext
    · apply Prod.ext
      · rfl
      · exact hsubvertex
    · exact hsubbranch
  have hpackets :
      ((Fin.tail z.1, boolToFinTwo (z.1 0)), r) =
        ((Fin.tail w.1, boolToFinTwo (w.1 0)), r) := by
    apply hsub_inj (benesPacketColor slot z)
    exact hinner
  have hsource : z.1 = w.1 := by
    have hz := benesPacketWord_tail_head z.1
    have hw := benesPacketWord_tail_head w.1
    have hpair := congrArg Prod.fst hpackets
    have hword := congrArg benesPacketWord hpair
    rw [hz, hw] at hword
    exact hword
  have hcolor' : benesPacketColor slot (z.1, z.2) =
      benesPacketColor slot (z.1, w.2) := by
    calc
      benesPacketColor slot (z.1, z.2) = benesPacketColor slot z := rfl
      _ = benesPacketColor slot w := hcolor
      _ = benesPacketColor slot (z.1, w.2) := by rw [hsource]
  have hslot : z.2 = w.2 :=
    benesPacketColor_slot_injective slot z.1 hcolor'
  exact Prod.ext (Prod.ext hsource hslot) rfl

/-- **Two-packet Beneš routing.**  For `n ≥ 1` and every demand `d` sending two packets out of each
`n`-bit word, in which every word receives at most two packets, there is a route table on the
`2n`-stage Beneš network whose route for packet `z` ends at `d z.1 z.2` and whose routes are
edge-disjoint. -/
theorem exists_benes_twoPacketEdgeDisjointRouteTable {n : ℕ}
    (hN : 0 < n)
    (d : (Fin n → Bool) → Fin 2 → (Fin n → Bool))
    (hbound : ∀ y, (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      d z.1 z.2 = y)).card ≤ 2) :
    ∃ route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool),
      (∀ z, benesTwoStageWalk hN (2 * n) (by omega)
        (route z) z.1 = d z.1 z.2) ∧
      Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route z.1 z.2) := by
  induction n with
  | zero =>
      omega
  | succ n ih =>
      by_cases hn : n = 0
      · subst n
        obtain ⟨p, q, hp, hq, slot, hpspec, hqspec⟩ :=
          PCP.BGHSV04.exists_twoPermutationRoutingDemand_of_equiv
            (Fintype.equivFin _) (Fintype.equivFin _) d hbound
        let route : ((Fin 1 → Bool) × Fin 2) → (Fin 2 → Bool) :=
          fun z s => if s.1 = 0 then
            benesToggleBranch (z.1 0) (benesPacketColor slot z)
          else
            benesToggleBranch
              ((benesTwoPermutationTarget p q slot z) 0)
              (benesPacketColor slot z)
        refine ⟨route, ?_, ?_⟩
        · intro z
          by_cases hz : z.2 = slot z.1
          · have hd : d z.1 z.2 = p z.1 := by
              rw [← hpspec z.1, hz]
            rw [hd]
            funext i
            fin_cases i
            cases hx : z.1 0 <;> cases ht : (p z.1) 0 <;>
              simp [route, benesTwoStageWalk, benesTwoStageStep,
                benesTwoStageCoordinate, benesTwoPermutationTarget,
                benesPacketColor, benesToggleBranch, hz, hx, ht]
          · have hd : d z.1 z.2 = q z.1 := by
              have hslot : z.2 = PCP.BGHSV04.routingDemandOtherBranch (slot z.1) := by
                by_cases hs : slot z.1 = 0
                · have hz1 : z.2 = 1 := by omega
                  simp [PCP.BGHSV04.routingDemandOtherBranch, hs, hz1]
                · have hs1 : slot z.1 = 1 := by omega
                  have hz0 : z.2 = 0 := by omega
                  simp [PCP.BGHSV04.routingDemandOtherBranch, hs1, hz0]
              rw [hslot, hqspec]
            rw [hd]
            funext i
            fin_cases i
            cases hx : z.1 0 <;> cases ht : (q z.1) 0 <;>
              simp [route, benesTwoStageWalk, benesTwoStageStep,
                benesTwoStageCoordinate, benesTwoPermutationTarget,
                benesPacketColor, benesToggleBranch, hz, hx, ht]
        · rintro ⟨z, s⟩ ⟨w, t⟩ h
          change benesTwoRouteEdge hN route z s =
            benesTwoRouteEdge hN route w t at h
          have hstage : s = t := by
            exact congrArg
              (fun e : (Fin 2 × (Fin 1 → Bool)) × Bool => e.1.1) h
          subst t
          fin_cases s
          · have hsource : z.1 = w.1 := by
              have hv := congrArg
                (fun e : (Fin 2 × (Fin 1 → Bool)) × Bool => e.1.2) h
              simpa [benesTwoRouteEdge, benesTwoStagePrefix,
                benesTwoStageWalk] using hv
            have hcolor : benesPacketColor slot z =
                benesPacketColor slot w := by
              have hb := congrArg
                (fun e : (Fin 2 × (Fin 1 → Bool)) × Bool => e.2) h
              have htoggle : benesToggleBranch (w.1 0)
                    (benesPacketColor slot z) =
                  benesToggleBranch (w.1 0)
                    (benesPacketColor slot w) := by
                change route z 0 = route w 0 at hb
                simpa [route, hsource] using hb
              exact benesToggleBranch_right_injective (w.1 0) htoggle
            have hcolor' : benesPacketColor slot (z.1, z.2) =
                benesPacketColor slot (z.1, w.2) := by
              calc
                benesPacketColor slot (z.1, z.2) = benesPacketColor slot z := rfl
                _ = benesPacketColor slot w := hcolor
                _ = benesPacketColor slot (z.1, w.2) := by rw [hsource]
            have hslot := benesPacketColor_slot_injective slot z.1 hcolor'
            exact Prod.ext (Prod.ext hsource hslot) rfl
          · have hvertex := congrArg
                (fun e : (Fin 2 × (Fin 1 → Bool)) × Bool => e.1.2) h
            have hprefix_z : benesTwoStagePrefix hN route z
                ⟨1, by omega⟩ =
                (fun _ => benesPacketColor slot z) := by
              funext i
              fin_cases i
              cases hx : z.1 0 <;>
                cases hc : benesPacketColor slot z <;>
                  simp [benesTwoStagePrefix, benesTwoStageWalk,
                    benesTwoStageStep, benesTwoStageCoordinate, route,
                    benesToggleBranch, hx, hc]
            have hprefix_w : benesTwoStagePrefix hN route w
                ⟨1, by omega⟩ =
                (fun _ => benesPacketColor slot w) := by
              funext i
              fin_cases i
              cases hx : w.1 0 <;>
                cases hc : benesPacketColor slot w <;>
                  simp [benesTwoStagePrefix, benesTwoStageWalk,
                    benesTwoStageStep, benesTwoStageCoordinate, route,
                    benesToggleBranch, hx, hc]
            change benesTwoStagePrefix hN route z ⟨1, by omega⟩ =
              benesTwoStagePrefix hN route w ⟨1, by omega⟩ at hvertex
            rw [hprefix_z, hprefix_w] at hvertex
            have hcolor : benesPacketColor slot z =
                benesPacketColor slot w := by
              exact congrArg (fun x : Fin 1 → Bool => x 0) hvertex
            have hbranch := congrArg
                (fun e : (Fin 2 × (Fin 1 → Bool)) × Bool => e.2) h
            change route z 1 = route w 1 at hbranch
            have hhead : (benesTwoPermutationTarget p q slot z) 0 =
                (benesTwoPermutationTarget p q slot w) 0 := by
              have htoggle : benesToggleBranch
                    ((benesTwoPermutationTarget p q slot z) 0)
                    (benesPacketColor slot z) =
                  benesToggleBranch
                    ((benesTwoPermutationTarget p q slot w) 0)
                    (benesPacketColor slot w) := by
                simpa [route] using hbranch
              rw [hcolor] at htoggle
              exact benesToggleBranch_left_injective _ htoggle
            have htarget : benesTwoPermutationTarget p q slot z =
                benesTwoPermutationTarget p q slot w := by
              funext q'
              have hq' : q' = 0 := Fin.eq_zero q'
              subst q'
              exact hhead
            have hzw := benesTwoPermutationTarget_same_color_injective p q hp hq
              slot hcolor htarget
            exact Prod.ext hzw rfl
      · have htail : 0 < n := Nat.pos_of_ne_zero hn
        obtain ⟨p, q, hp, hq, slot, hpspec, hqspec⟩ :=
          PCP.BGHSV04.exists_twoPermutationRoutingDemand_of_equiv
            (Fintype.equivFin _) (Fintype.equivFin _) d hbound
        have hsub_exists : ∀ b : Bool, ∃ subroute :
            ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool),
            (∀ z, benesTwoStageWalk (by omega) (2 * n) (by omega)
              (subroute z) z.1 = benesTwoSubDemand p q b z.1 z.2) ∧
            Function.Injective (fun z :
              ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
              benesTwoRouteEdge (by omega) subroute z.1 z.2) := by
          intro b
          apply ih htail (benesTwoSubDemand p q b)
          intro y
          exact (benesTwoSubDemand_degree p q hp hq b y).le
        choose subroute hsubPair hsub_inj using hsub_exists
        have hsub : ∀ b y j,
            benesTwoStageWalk htail (2 * n) (by omega)
                (subroute b (y, j)) (y, j).1 =
              benesTwoSubDemand p q b y j := by
          intro b y j
          exact hsubPair b (y, j)
        let route : ((Fin (n + 1) → Bool) × Fin 2) →
            (Fin (2 * (n + 1)) → Bool) :=
          fun z s => benesTwoRecursiveRoute p q slot subroute z s
        refine ⟨route, ?_, ?_⟩
        · intro z
          have htarget : benesTwoPermutationTarget p q slot z =
              d z.1 z.2 := by
            by_cases hz : z.2 = slot z.1
            · simp [benesTwoPermutationTarget, hz, hpspec]
            · have hslot : z.2 =
                  PCP.BGHSV04.routingDemandOtherBranch (slot z.1) := by
                by_cases hs : slot z.1 = 0
                · have hz1 : z.2 = 1 := by omega
                  simp [PCP.BGHSV04.routingDemandOtherBranch, hs, hz1]
                · have hs1 : slot z.1 = 1 := by omega
                  have hz0 : z.2 = 0 := by omega
                  simp [PCP.BGHSV04.routingDemandOtherBranch, hs1, hz0]
              have hne := PCP.BGHSV04.routingDemandOtherBranch_ne (slot z.1)
              simp [benesTwoPermutationTarget, hslot, hqspec, hne]
          rw [← htarget]
          simpa [route] using
            benesTwoRecursiveRoute_endpoint htail p q slot subroute hsub z
        · simpa [route] using
            benesTwoRecursiveRoute_edge_injective htail p q hp hq slot
              subroute hsub hsub_inj

end
end PCP.BGHSV04
