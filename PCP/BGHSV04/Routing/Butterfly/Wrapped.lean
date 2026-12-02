import PCP.BGHSV04.Routing.Butterfly.BitReverse
import PCP.BGHSV04.Routing.Butterfly.Forward

/-!
# Boolean butterfly walks as walks in the wrapped `ZMod 2` graph

The routing construction is written with Boolean words, while the wrapped de Bruijn graph of
§6.1 has vertices `Fin N → ZMod 2`. This file transports Boolean butterfly walks to wrapped
de Bruijn walks, one butterfly coordinate at a time and then for whole forward passes. The main
results are `fiveForwardButterflyWordWalk_to_wrappedWalk` (the five-pass forward simulation of a
reversed butterfly is a wrapped walk of length `5 * n`) and `exists_fourForward_twoSlotEndpoint`
(Claim A.10 of Ben-Sasson, Chiesa, Genkin and Tromer [BSCGT13] for demands with two packets per
source). The file does not assert edge-disjointness of the wrapped walks.
-/

namespace PCP.BGHSV04
section



noncomputable section

/-- The bit `b` as an element of `ZMod 2`. -/
def boolToZMod2 (b : Bool) : ZMod 2 :=
  if b then 1 else 0

/-- A Boolean word as a vertex label `Fin n → ZMod 2` of the wrapped de Bruijn graph. -/
def boolWordToZMod2 {n : ℕ} (x : Fin n → Bool) : Fin n → ZMod 2 :=
  fun q => boolToZMod2 (x q)

lemma boolToZMod2_not (b : Bool) :
    boolToZMod2 (!b) = boolToZMod2 b + 1 := by
  cases b
  · rfl
  · change (0 : ZMod 2) = 1 + 1
    rw [← ZMod.natCast_self 2]
    norm_num

lemma boolWordToZMod2_update {n : ℕ} (x : Fin n → Bool)
    (c : Fin n) (b : Bool) :
    boolWordToZMod2 (Function.update x c b) =
      Function.update (boolWordToZMod2 x) c (boolToZMod2 b) := by
  funext q
  by_cases hq : q = c
  · subst q
    simp [boolWordToZMod2, boolToZMod2]
  · simp [boolWordToZMod2, hq]

lemma boolWordToZMod2_injective {n : ℕ} :
    Function.Injective (boolWordToZMod2 (n := n)) := by
  intro x y hxy
  funext q
  have hq := congrFun hxy q
  cases hx : x q <;> cases hy : y q <;>
    simp [boolWordToZMod2, boolToZMod2, hx, hy] at hq ⊢

/-- A Boolean butterfly switch at coordinate `c` corresponds to the `ZMod 2` forward butterfly
step at stage `c`. -/
theorem butterflyCoordinateStep_to_forwardButterflyStep
    {n : ℕ} (hN : 0 < n) (c : Fin n) (b : Bool) (x : Fin n → Bool) :
    boolWordToZMod2 (butterflyCoordinateStep c b x) =
      forwardButterflyStep hN c.1 b (boolWordToZMod2 x) := by
  have hcoord :
      (⟨c.1 % n, Nat.mod_lt _ hN⟩ : Fin n) = c := by
    apply Fin.ext
    exact Nat.mod_eq_of_lt c.isLt
  cases b with
  | false =>
      simp [butterflyCoordinateStep, forwardButterflyStep]
  | true =>
      change boolWordToZMod2 (Function.update x c (!(x c))) =
        forwardButterflyStep hN c.1 true (boolWordToZMod2 x)
      rw [boolWordToZMod2_update]
      funext q
      by_cases hq : q = c
      · subst q
        simp [forwardButterflyStep, boolWordToZMod2, hcoord, boolToZMod2_not]
      · simp [forwardButterflyStep, hcoord, hq]

/-- Branch labels indexed by `Fin n`, extended to all stages `s : ℕ` by `false` for `s ≥ n`. -/
def finBranchToNat {n : ℕ} (branch : Fin n → Bool) (s : ℕ) : Bool :=
  if hs : s < n then branch ⟨s, hs⟩ else false

lemma finBranchToNat_at_lt {n : ℕ} (branch : Fin n → Bool)
    {s : ℕ} (hs : s < n) :
    finBranchToNat branch s = branch ⟨s, hs⟩ := by
  simp [finBranchToNat, hs]

/-- A forward butterfly walk splits at any length `a` that is a multiple of `N`: the remaining
steps form a forward butterfly walk with the shifted branch sequence. -/
theorem forwardButterflyWalk_add_of_period {N : ℕ} (hN : 0 < N)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool)
    (a b : ℕ) (hperiod : a % N = 0) :
    forwardButterflyWalk hN source branch (a + b) =
      forwardButterflyWalk hN
        (forwardButterflyWalk hN source branch a)
        (fun s => branch (a + s)) b := by
  induction b with
  | zero =>
      simp [forwardButterflyWalk]
  | succ b ih =>
      simp only [ forwardButterflyWalk]
      have hstate :
          forwardButterflyWalk hN source branch (a + b) =
            forwardButterflyWalk hN
              (forwardButterflyWalk hN source branch a)
              (fun s => branch (a + s)) b := ih
      calc
        forwardButterflyStep hN (a + b) (branch (a + b))
            (forwardButterflyWalk hN source branch (a + b)) =
            forwardButterflyStep hN (a + b) (branch (a + b))
              (forwardButterflyWalk hN
                (forwardButterflyWalk hN source branch a)
                (fun s => branch (a + s)) b) :=
          congrArg (fun v =>
            forwardButterflyStep hN (a + b) (branch (a + b)) v) hstate
        _ = forwardButterflyStep hN b (branch (a + b))
              (forwardButterflyWalk hN
                (forwardButterflyWalk hN source branch a)
                (fun s => branch (a + s)) b) := by
          simp [forwardButterflyStep, Nat.add_mod, hperiod]
        _ = forwardButterflyStep hN b (branch (a + b))
              (forwardButterflyWalk hN
                (forwardButterflyWalk hN source branch a)
                (fun s => branch (a + s)) b) := rfl

/-- Forward butterfly walks of length `k` depend only on the first `k` branch labels. -/
theorem forwardButterflyWalk_eq_of_prefix {N : ℕ} (hN : 0 < N)
    (source : Fin N → ZMod 2) (branch branch' : ℕ → Bool)
    (k : ℕ)
    (hbranch : ∀ s, s < k → branch s = branch' s) :
    forwardButterflyWalk hN source branch k =
      forwardButterflyWalk hN source branch' k := by
  induction k generalizing branch branch' with
  | zero =>
      rfl
  | succ k ih =>
      simp only [forwardButterflyWalk]
      rw [ih branch branch' (fun s hs => hbranch s (by omega))]
      rw [hbranch k (Nat.lt_succ_self k)]

/-- Concatenation of two `n`-stage branch sequences, followed by `false` from stage `2n` on. -/
def twoSegmentBranch {n : ℕ} (first second : Fin n → Bool) (s : ℕ) : Bool :=
  if hs : s < n then first ⟨s, hs⟩
  else if hs' : s < 2 * n then second ⟨s - n, by omega⟩
  else false

theorem forwardButterflyWalk_twoSegments {n : ℕ} (hN : 0 < n)
    (source : Fin n → ZMod 2) (first second : Fin n → Bool) :
    forwardButterflyWalk hN source (twoSegmentBranch first second) (2 * n) =
      forwardButterflyWalk hN
        (forwardButterflyWalk hN source (finBranchToNat first) n)
        (finBranchToNat second) n := by
  let branch := twoSegmentBranch first second
  have hconcat := forwardButterflyWalk_add_of_period hN source branch n n
    (Nat.mod_self n)
  have hfirst :
      forwardButterflyWalk hN source branch n =
        forwardButterflyWalk hN source (finBranchToNat first) n := by
    apply forwardButterflyWalk_eq_of_prefix hN source branch
      (finBranchToNat first) n
    intro s hs
    simp [branch, twoSegmentBranch, finBranchToNat, hs]
  have hsecond :
      forwardButterflyWalk hN
          (forwardButterflyWalk hN source branch n)
          (fun s => branch (n + s)) n =
        forwardButterflyWalk hN
          (forwardButterflyWalk hN source branch n)
          (finBranchToNat second) n := by
    apply forwardButterflyWalk_eq_of_prefix hN _
      (fun s => branch (n + s)) (finBranchToNat second) n
    intro s hs
    have hsn : n + s < 2 * n := by omega
    simp [branch, twoSegmentBranch, finBranchToNat, hs, hsn]
  calc
    forwardButterflyWalk hN source (twoSegmentBranch first second) (2 * n) =
        forwardButterflyWalk hN source branch (n + n) := by
      simp [branch, two_mul]
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN source branch n)
          (fun s => branch (n + s)) n := hconcat
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN source branch n)
          (finBranchToNat second) n := hsecond
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN source (finBranchToNat first) n)
          (finBranchToNat second) n :=
      congrArg (fun v => forwardButterflyWalk hN v (finBranchToNat second) n)
        hfirst

/-- A Boolean forward pass of `k ≤ n` stages becomes the `ZMod 2` forward butterfly walk. -/
theorem boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
    {n : ℕ} (hN : 0 < n) (k : ℕ) (hk : k ≤ n)
    (branch : Fin n → Bool) (x : Fin n → Bool) :
    boolWordToZMod2
        (forwardButterflyWordWalkFull hN k hk branch x) =
      forwardButterflyWalk hN (boolWordToZMod2 x)
        (finBranchToNat branch) k := by
  induction k with
  | zero =>
      rfl
  | succ k ih =>
      have hklt : k < n := by omega
      simp only [forwardButterflyWordWalkFull, forwardButterflyWalk]
      rw [← ih (by omega)]
      rw [finBranchToNat_at_lt branch hklt]
      exact butterflyCoordinateStep_to_forwardButterflyStep hN
        ⟨k, hklt⟩ (branch ⟨k, hklt⟩)
        (forwardButterflyWordWalkFull hN k (by omega) branch x)

/-- The two-pass bit-reversal route is a `ZMod 2` forward butterfly walk of length `2n`. -/
theorem foldBitReverseRouteWalk_to_forwardButterflyWalk {n : ℕ}
    (hN : 0 < n) (x : Fin n → Bool) :
    boolWordToZMod2 (foldBitReverseRouteWalk hN x) =
      forwardButterflyWalk hN (boolWordToZMod2 x)
        (twoSegmentBranch
          (foldLeftRightBranch x)
          (foldLeftBranch (foldRightWord (foldLeftWord x)))) (2 * n) := by
  let firstBranch : Fin n → Bool := foldLeftRightBranch x
  let secondBranch : Fin n → Bool :=
    foldLeftBranch (foldRightWord (foldLeftWord x))
  have hfirst := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
    hN n (by omega) firstBranch x
  have hsecond := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
    hN n (by omega) secondBranch
      (forwardButterflyWordWalkFull hN n (by omega) firstBranch x)
  calc
    boolWordToZMod2 (foldBitReverseRouteWalk hN x) =
        boolWordToZMod2
          (forwardButterflyWordWalkFull hN n (by omega) secondBranch
            (forwardButterflyWordWalkFull hN n (by omega) firstBranch x)) := by
      rfl
    _ = forwardButterflyWalk hN
          (boolWordToZMod2
            (forwardButterflyWordWalkFull hN n (by omega) firstBranch x))
          (finBranchToNat secondBranch) n := hsecond
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x)
            (finBranchToNat firstBranch) n)
          (finBranchToNat secondBranch) n := by
      rw [hfirst]
    _ = forwardButterflyWalk hN (boolWordToZMod2 x)
          (twoSegmentBranch firstBranch secondBranch) (2 * n) := by
      symm
      exact forwardButterflyWalk_twoSegments hN (boolWordToZMod2 x)
        firstBranch secondBranch

/-- The branch schedule, of length `5n`, of the five-pass walk `fiveForwardButterflyWordWalk`:
the two-pass bit reversal of `x`, the middle pass `middleBranch x`, and the two-pass bit reversal
of the middle endpoint; `false` from stage `5n` on. -/
def fiveForwardButterflyBranch {n : ℕ} (hN : 0 < n)
    (middleBranch : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) (s : ℕ) : Bool :=
  let firstRoute := twoSegmentBranch
    (foldLeftRightBranch x)
    (foldLeftBranch (foldRightWord (foldLeftWord x)))
  let middleState :=
    forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
      (foldBitReverseRouteWalk hN x)
  let finalRoute := twoSegmentBranch
    (foldLeftRightBranch middleState)
    (foldLeftBranch (foldRightWord (foldLeftWord middleState)))
  if hs : s < 2 * n then firstRoute s
  else if hs' : s < 3 * n then
    middleBranch x ⟨s - 2 * n, by omega⟩
  else if hs'' : s < 5 * n then finalRoute (s - 3 * n)
  else false

/-- The Boolean five-pass walk is the `ZMod 2` forward butterfly walk of length `5n` with the
schedule `fiveForwardButterflyBranch`. -/
theorem fiveForwardButterflyWordWalk_to_forwardButterflyWalk
    {n : ℕ} (hN : 0 < n)
    (middleBranch : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) :
    boolWordToZMod2 (fiveForwardButterflyWordWalk hN middleBranch x) =
      forwardButterflyWalk hN (boolWordToZMod2 x)
        (fiveForwardButterflyBranch hN middleBranch x) (5 * n) := by
  let firstRoute := twoSegmentBranch
    (foldLeftRightBranch x)
    (foldLeftBranch (foldRightWord (foldLeftWord x)))
  let middleState :=
    forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
      (foldBitReverseRouteWalk hN x)
  let middleRoute := finBranchToNat (middleBranch x)
  let finalRoute := twoSegmentBranch
    (foldLeftRightBranch middleState)
    (foldLeftBranch (foldRightWord (foldLeftWord middleState)))
  let schedule := fiveForwardButterflyBranch hN middleBranch x
  have hfirst :
      forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n) =
        forwardButterflyWalk hN (boolWordToZMod2 x) firstRoute (2 * n) := by
    apply forwardButterflyWalk_eq_of_prefix hN _ schedule firstRoute (2 * n)
    intro s hs
    simp [schedule, fiveForwardButterflyBranch, firstRoute, hs]
  have hmiddle :
      forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
          (fun s => schedule (2 * n + s)) n =
        forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
          middleRoute n := by
    apply forwardButterflyWalk_eq_of_prefix hN _
      (fun s => schedule (2 * n + s)) middleRoute n
    intro s hs
    have hs3 : 2 * n + s < 3 * n := by omega
    simp [schedule, fiveForwardButterflyBranch, middleRoute,  hs3]
    simpa [middleRoute] using
      (finBranchToNat_at_lt (middleBranch x) hs).symm
  have hfinal :
      forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
            (fun s => schedule (2 * n + s)) n)
          (fun s => schedule (2 * n + n + s)) (2 * n) =
        forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
            (fun s => schedule (2 * n + s)) n)
          finalRoute (2 * n) := by
    apply forwardButterflyWalk_eq_of_prefix hN _
      (fun s => schedule (2 * n + n + s)) finalRoute (2 * n)
    intro s hs
    have hs5 : 3 * n + s < 5 * n := by omega
    have hs2 : ¬ 2 * n + n + s < 2 * n := by omega
    have hs3 : ¬ 2 * n + n + s < 3 * n := by omega
    have hs5' : 2 * n + n + s < 5 * n := by omega
    have hlocal : 2 * n + n + s - 3 * n = s := by omega
    simp [schedule, fiveForwardButterflyBranch, finalRoute, middleState,  hs2,
      hs3,  hs5', hlocal]
  have hsplit1 := forwardButterflyWalk_add_of_period hN
    (boolWordToZMod2 x) schedule (2 * n) (3 * n) (by simp)
  have hsplit2 := forwardButterflyWalk_add_of_period hN
    (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
    (fun s => schedule (2 * n + s)) n (2 * n) (by simp)
  have hfold := foldBitReverseRouteWalk_to_forwardButterflyWalk hN x
  have hmiddleState := boolForwardButterflyWordWalkFull_to_forwardButterflyWalk
    hN n (by omega) (middleBranch x) (foldBitReverseRouteWalk hN x)
  have hfinalState := foldBitReverseRouteWalk_to_forwardButterflyWalk hN middleState
  calc
    boolWordToZMod2 (fiveForwardButterflyWordWalk hN middleBranch x) =
        boolWordToZMod2 (foldBitReverseRouteWalk hN middleState) := by
      rfl
    _ = forwardButterflyWalk hN (boolWordToZMod2 middleState)
          finalRoute (2 * n) := hfinalState
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (boolWordToZMod2 (foldBitReverseRouteWalk hN x))
            middleRoute n)
          finalRoute (2 * n) := by
      rw [hmiddleState]
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x) firstRoute (2 * n))
            middleRoute n)
          finalRoute (2 * n) := by
      rw [hfold]
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
            middleRoute n)
          finalRoute (2 * n) := by
      rw [hfirst]
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
            (fun s => schedule (2 * n + s)) n)
          finalRoute (2 * n) := by
      exact congrArg (fun (v : Fin n → ZMod 2) =>
        forwardButterflyWalk hN v finalRoute (2 * n)) hmiddle.symm
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN
            (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
            (fun s => schedule (2 * n + s)) n)
          (fun s => schedule (2 * n + n + s)) (2 * n) := by
      exact hfinal.symm
    _ = forwardButterflyWalk hN
          (forwardButterflyWalk hN (boolWordToZMod2 x) schedule (2 * n))
          (fun s => schedule (2 * n + s)) (3 * n) := by
      symm
      have hlen : n + 2 * n = 3 * n := by omega
      simpa [hlen, Nat.add_assoc] using hsplit2
    _ = forwardButterflyWalk hN (boolWordToZMod2 x) schedule (5 * n) := by
      symm
      have hlen : 2 * n + 3 * n = 5 * n := by omega
      simpa [hlen] using hsplit1

/-- When `5 * n ≤ l`, the Boolean five-pass walk is the bit-string coordinate of the wrapped
de Bruijn walk of length `5n` started at layer `0`. -/
theorem fiveForwardButterflyWordWalk_to_wrappedWalk
    {n l : ℕ} (hN : 0 < n) (hl : 0 < l) (hspan : 5 * n ≤ l)
    (middleBranch : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) :
    boolWordToZMod2 (fiveForwardButterflyWordWalk hN middleBranch x) =
      (wrappedDeBruijnWalk (N := n) (l := l) hN hl
        (⟨0, by omega⟩, boolWordToZMod2 x)
        (fiveForwardButterflyBranch hN middleBranch x) (5 * n)).2 := by
  calc
    boolWordToZMod2 (fiveForwardButterflyWordWalk hN middleBranch x) =
        forwardButterflyWalk hN (boolWordToZMod2 x)
          (fiveForwardButterflyBranch hN middleBranch x) (5 * n) :=
      fiveForwardButterflyWordWalk_to_forwardButterflyWalk hN middleBranch x
    _ = (wrappedDeBruijnWalk (N := n) (l := l) hN hl
        (⟨0, by omega⟩, boolWordToZMod2 x)
        (fiveForwardButterflyBranch hN middleBranch x) (5 * n)).2 :=
      (forwardButterflyWalk_eq_wrappedWalk hN hl (boolWordToZMod2 x)
        (fiveForwardButterflyBranch hN middleBranch x) (by omega)).symm

/-- The four-forward simulation of a Beneš branch table: a forward pass with the first `n` labels,
the two-pass bit reversal, and a forward pass with the last `n` labels. Its endpoint is the bit
reversal of the Beneš endpoint
(`fourForwardButterflyFromBenesBranch_eq_bitReverse_benesTwoStageWalk`). -/
def fourForwardButterflyFromBenesBranch {n : ℕ} (hN : 0 < n)
    (branch : Fin (2 * n) → Bool) (x : Fin n → Bool) : Fin n → Bool :=
  let firstBranch : Fin n → Bool := fun i => branch ⟨i.1, by omega⟩
  let secondBranch : Fin n → Bool := fun i => branch ⟨n + i.1, by omega⟩
  let midpoint :=
    forwardButterflyWordWalkFull hN n (by omega) firstBranch x
  forwardButterflyWordWalkFull hN n (by omega) secondBranch
    (foldBitReverseRouteWalk hN midpoint)

/-- The four-forward simulation ends at the bit reversal of the Beneš endpoint. -/
theorem fourForwardButterflyFromBenesBranch_eq_bitReverse_benesTwoStageWalk
    {n : ℕ} (hN : 0 < n) (branch : Fin (2 * n) → Bool)
    (x : Fin n → Bool) :
    fourForwardButterflyFromBenesBranch hN branch x =
      bitReverseWord
        (benesTwoStageWalk hN (2 * n) (by omega) branch x) := by
  let four := fourForwardButterflyFromBenesBranch hN branch x
  have hfold : foldBitReverseRouteWalk hN four = bitReverseWord four := by
    exact (foldBitReverseRoute_correct hN).1 four
  have hendpoint := fiveForwardButterflyFromBenesBranch_eq_benesTwoStageWalk
    hN branch x
  calc
    fourForwardButterflyFromBenesBranch hN branch x =
        bitReverseWord (bitReverseWord four) := by
      rw [bitReverseWord_involutive four]
    _ = bitReverseWord (foldBitReverseRouteWalk hN four) := by
      rw [hfold]
    _ = bitReverseWord (fiveForwardButterflyFromBenesBranch hN branch x) := by
      rfl
    _ = bitReverseWord
          (benesTwoStageWalk hN (2 * n) (by omega) branch x) := by
      exact congrArg (bitReverseWord) hendpoint

/-- Claim A.10 of [BSCGT13] for a two-slot demand. If every word is the target `d x j` of at most
two pairs `(x, j)`, there is a Beneš route table `route` such that the four-forward simulation
`fourForwardButterflyFromBenesBranch` of each route `route (x, j)` from `x` ends at `d x j`, and
the routes are pairwise edge-disjoint as Beneš routes (`benesTwoRouteEdge`). The table routes the
bit-reversed demand in the Beneš network. Edge-disjointness of the corresponding four-forward
walks is not part of this statement. -/
theorem exists_fourForward_twoSlotEndpoint
    {n : ℕ} (hN : 0 < n)
    (d : (Fin n → Bool) → Fin 2 → (Fin n → Bool))
    (hbound : ∀ y, (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      d z.1 z.2 = y)).card ≤ 2) :
    ∃ route : ((Fin n → Bool) × Fin 2) → (Fin (2 * n) → Bool),
      (∀ z, fourForwardButterflyFromBenesBranch hN (route z) z.1 = d z.1 z.2) ∧
      Function.Injective (fun z :
        ((Fin n → Bool) × Fin 2) × Fin (2 * n) =>
        benesTwoRouteEdge hN route z.1 z.2) := by
  have hbound' : ∀ y, (Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
      bitReverseWord (d z.1 z.2) = y)).card ≤ 2 := by
    intro y
    have hfilter :
        Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
            bitReverseWord (d z.1 z.2) = y) =
          Finset.univ.filter (fun z : (Fin n → Bool) × Fin 2 =>
            d z.1 z.2 = bitReverseWord y) := by
      ext z
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hz
        have hz' := congrArg (bitReverseWord) hz
        simpa only [bitReverseWord_involutive] using hz'
      · intro hz
        have hz' := congrArg (bitReverseWord) hz
        simpa only [bitReverseWord_involutive] using hz'
    rw [hfilter]
    exact hbound (bitReverseWord y)
  obtain ⟨route, hroute, hinj⟩ :=
    exists_benes_twoPacketEdgeDisjointRouteTable hN
      (fun x j => bitReverseWord (d x j)) hbound'
  refine ⟨route, ?_, hinj⟩
  intro z
  rw [fourForwardButterflyFromBenesBranch_eq_bitReverse_benesTwoStageWalk
    hN (route z) z.1, hroute z]
  exact bitReverseWord_involutive (d z.1 z.2)

/-- When `N ≤ l`, a Boolean forward pass of `k ≤ N` stages is the bit-string coordinate of the
wrapped de Bruijn walk of length `k` started at layer `0`. -/
theorem boolForwardButterflyWordWalkFull_to_wrappedWalk
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l)
    (hNl : N ≤ l) (k : ℕ) (hk : k ≤ N)
    (branch : Fin N → Bool) (x : Fin N → Bool) :
    boolWordToZMod2
        (forwardButterflyWordWalkFull hN k hk branch x) =
      (wrappedDeBruijnWalk (N := N) (l := l) hN hl
        (⟨0, by omega⟩, boolWordToZMod2 x) (finBranchToNat branch) k).2 := by
  calc
    boolWordToZMod2
        (forwardButterflyWordWalkFull hN k hk branch x) =
        forwardButterflyWalk hN (boolWordToZMod2 x)
          (finBranchToNat branch) k :=
      boolForwardButterflyWordWalkFull_to_forwardButterflyWalk hN k hk branch x
    _ = (wrappedDeBruijnWalk (N := N) (l := l) hN hl
        (⟨0, by omega⟩, boolWordToZMod2 x) (finBranchToNat branch) k).2 :=
      (forwardButterflyWalk_eq_wrappedWalk hN hl
        (boolWordToZMod2 x) (finBranchToNat branch) (by omega)).symm

/-- A wrapped de Bruijn walk started at a layer `start` that is a multiple of `N`, with
`start + N ≤ l`, has the forward butterfly walk as its bit-string coordinate for its first `N`
steps. -/
theorem forwardButterflyWalk_eq_wrappedWalk_from_aligned_start
    {N l : ℕ} (hN : 0 < N) (hl : 0 < l) (start : Fin l)
    (hperiod : start.1 % N = 0) (hspan : start.1 + N ≤ l)
    (source : Fin N → ZMod 2) (branch : ℕ → Bool)
    {s : ℕ} (hs : s ≤ N) :
    (wrappedDeBruijnWalk (N := N) (l := l) hN hl
      (start, source) branch s).2 =
      forwardButterflyWalk hN source branch s := by
  induction s with
  | zero =>
      rfl
  | succ s ih =>
      have hslt : s < N := by omega
      have hlayer :
          (wrappedDeBruijnWalk (N := N) (l := l) hN hl
            (start, source) branch s).1 =
            ⟨start.1 + s, by omega⟩ := by
        rw [wrappedDeBruijnWalk_layer]
        apply Fin.ext
        simp only []
        exact Nat.mod_eq_of_lt (by omega)
      have hmod : (start.1 + s) % N = s := by
        calc
          (start.1 + s) % N = (start.1 % N + s % N) % N := by
            rw [Nat.add_mod]
          _ = s := by
            simp [hperiod, Nat.mod_eq_of_lt hslt]
      have hcoord :
          (⟨(start.1 + s) % N, Nat.mod_lt _ hN⟩ : Fin N) =
            ⟨s, hslt⟩ := by
        apply Fin.ext
        exact hmod
      simp only [wrappedDeBruijnWalk, forwardButterflyWalk]
      rw [ih (by omega), hlayer]
      calc
        (wrappedDeBruijnNeighbor hN hl ⟨start.1 + s, by omega⟩
            (branch s)
            (forwardButterflyWalk hN source branch s)).2 =
            forwardButterflyStep hN (start.1 + s) (branch s)
              (forwardButterflyWalk hN source branch s) :=
          wrappedNeighbor_second_eq_forwardButterflyStep hN hl
            ⟨start.1 + s, by omega⟩ (branch s)
            (forwardButterflyWalk hN source branch s)
        _ = forwardButterflyStep hN s (branch s)
              (forwardButterflyWalk hN source branch s) := by
          simp [forwardButterflyStep, hcoord, Nat.mod_eq_of_lt hslt]

end

end
end PCP.BGHSV04
