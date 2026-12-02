import PCP.BGHSV04.Routing.Benes.TwoPacket

/-!
# Bit reversal turns the reversed butterfly half into forward passes

A Beneš network on `n`-bit words is a forward butterfly (stage `k` may flip bit `k`) followed by
a reversed butterfly (stage `k` may flip bit `n - 1 - k`). The wrapped de Bruijn graph of §6.1
has only forward stages. Following the directed routing construction of Appendix A of
Ben-Sasson, Chiesa, Genkin and Tromer [BSCGT13] (Claim A.9), used for the packet-routing step of
Proposition 6.5 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, the reversed half is
conjugated by the bit-reversal map `q ↦ n - 1 - q` into a forward pass, and the bit reversal
itself is carried out by two forward passes.

## Main results

* `reverseButterflyWordWalk_bitReverse`: bit reversal conjugates a reversed butterfly pass to a
  forward pass with the same branch labels.
* `foldBitReverseRoute_correct`: two forward passes, built from three XOR folds of mirrored
  coordinate pairs, compute `bitReverseWord`, and the routes from distinct sources use pairwise
  distinct edges.
* `fiveForwardButterflyWordWalk_eq_reverseButterflyWordWalk`: bit reversal, a forward pass and
  bit reversal again (five forward passes in all) compute the reversed butterfly pass.
* `fiveForwardButterflyFromBenesBranch_eq_benesTwoStageWalk`: a Beneš walk is computed by
  forward passes only.

Connectors that keep track of two packets sharing a Beneš midpoint are in
`PCP.BGHSV04.Routing.Butterfly.Channel`.

## References

* E. Ben-Sasson, A. Chiesa, D. Genkin, E. Tromer [BSCGT13], Appendix A.
-/

namespace PCP.BGHSV04
section

/-- One butterfly switch on Boolean words: flip coordinate `c` of `x` when `b` is `true`, and
leave `x` unchanged otherwise. -/
def butterflyCoordinateStep {n : ℕ} (c : Fin n) (b : Bool)
    (x : Fin n → Bool) : Fin n → Bool :=
  Function.update x c (if b then !(x c) else x c)

/-- The index reversal `q ↦ n - 1 - q` on `Fin n`. -/
def bitReverseIndex {n : ℕ} (q : Fin n) : Fin n :=
  ⟨n - 1 - q.1, by omega⟩

/-- The word `x` read backwards: `bitReverseWord x q = x (n - 1 - q)`. -/
def bitReverseWord {n : ℕ}
    (x : Fin n → Bool) : Fin n → Bool :=
  fun q => x (bitReverseIndex q)

/-- Branch labels that carry `x` to `bitReverseWord x` in one forward pass: switch `q` flips
exactly when `x q` differs from `x (n - 1 - q)` (`forwardButterflyWordWalk_bitReverse`). -/
def bitReverseButterflyBranch {n : ℕ}
    (x : Fin n → Bool) (q : Fin n) : Bool :=
  benesToggleBranch (x q) (bitReverseWord x q)

lemma bitReverseIndex_involutive {n : ℕ} (q : Fin n) :
    bitReverseIndex (bitReverseIndex q) = q := by
  apply Fin.ext
  simp only [bitReverseIndex, Fin.val_mk]
  omega

lemma bitReverseWord_involutive {n : ℕ} (x : Fin n → Bool) :
    bitReverseWord (bitReverseWord x) = x := by
  funext q
  simp only [bitReverseWord]
  rw [bitReverseIndex_involutive q]

lemma bitReverseIndex_rev_stage {n : ℕ}
    {k : ℕ} (hk : k < n) :
    bitReverseIndex ⟨n - 1 - k, by omega⟩ = ⟨k, hk⟩ := by
  apply Fin.ext
  simp only [bitReverseIndex, Fin.val_mk]
  omega

lemma bitReverseWord_coordinateStep {n : ℕ}
    (c : Fin n) (b : Bool) (x : Fin n → Bool) :
    bitReverseWord (butterflyCoordinateStep c b x) =
      butterflyCoordinateStep (bitReverseIndex c) b
        (bitReverseWord x) := by
  funext q
  by_cases hqc : bitReverseIndex q = c
  · have hq : q = bitReverseIndex c := by
      apply Fin.ext
      have h := congrArg (bitReverseIndex) hqc
      simpa only [bitReverseIndex_involutive] using congrArg Fin.val h
    simp [bitReverseWord, butterflyCoordinateStep, hq,
      bitReverseIndex_involutive c]
  · have hq : q ≠ bitReverseIndex c := by
      intro h
      apply hqc
      have h' := congrArg (bitReverseIndex) h
      simpa only [bitReverseIndex_involutive] using h'
    simp [bitReverseWord, butterflyCoordinateStep, hqc, hq]

/-- The first `k` stages of a forward butterfly on `n`-bit words: stage `i` applies
`butterflyCoordinateStep i (branch i)`. -/
def forwardButterflyWordWalk {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ n → (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)
  | 0, _, _, x => x
  | k + 1, hk, branch, x =>
      butterflyCoordinateStep ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
        (forwardButterflyWordWalk hN k (by omega)
          (fun i => branch i.castSucc) x)

/-- The first `k` stages of a reversed butterfly on `n`-bit words: stage `i` may flip coordinate
`n - 1 - i`, as decided by `branch i`. -/
def reverseButterflyWordWalk {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ n → (Fin k → Bool) → (Fin n → Bool) → (Fin n → Bool)
  | 0, _, _, x => x
  | k + 1, hk, branch, x =>
      butterflyCoordinateStep ⟨n - 1 - k, by omega⟩ (branch ⟨k, by omega⟩)
          (reverseButterflyWordWalk hN k (by omega)
          (fun i => branch i.castSucc) x)

/-- `forwardButterflyWordWalk` with the branch labels indexed by `Fin n` rather than `Fin k`;
the first `k` labels are used (`forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk`). -/
def forwardButterflyWordWalkFull {n : ℕ} (hN : 0 < n) :
    (k : ℕ) → k ≤ n → (Fin n → Bool) → (Fin n → Bool) → (Fin n → Bool)
  | 0, _, _, x => x
  | k + 1, hk, branch, x =>
      butterflyCoordinateStep ⟨k, by omega⟩ (branch ⟨k, by omega⟩)
        (forwardButterflyWordWalkFull hN k (by omega) branch x)

lemma forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk
    {n : ℕ} (hN : 0 < n) (k : ℕ) (hk : k ≤ n)
    (branch : Fin n → Bool) (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN k hk branch x =
      forwardButterflyWordWalk hN k hk
        (fun i : Fin k => branch ⟨i.1, by omega⟩) x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [forwardButterflyWordWalkFull, forwardButterflyWordWalk]
      rw [ih (by omega)]
      rfl

/-- `⌈n / 2⌉`: coordinates `q ≥ foldHalf n` form the right half in the two-pass bit reversal.
For odd `n` the middle coordinate belongs to neither half. -/
def foldHalf (n : ℕ) : ℕ := (n + 1) / 2

lemma foldHalf_le (n : ℕ) : foldHalf n ≤ n := by
  simp only [foldHalf]
  omega

lemma foldHalf_ge_floor (n : ℕ) : n / 2 ≤ foldHalf n := by
  simp only [foldHalf]
  omega

lemma foldHalf_eq_floor_or_succ (n : ℕ) :
    foldHalf n = n / 2 ∨ foldHalf n = n / 2 + 1 := by
  simp only [foldHalf]
  omega

/-- The left XOR fold: each coordinate `q < n / 2` is replaced by `x q ^^ x (n - 1 - q)`; the
other coordinates are unchanged. -/
def foldLeftWord {n : ℕ}
    (x : Fin n → Bool) : Fin n → Bool :=
  fun q => if q.1 < n / 2 then
    x q ^^ x (bitReverseIndex q) else x q

/-- The right XOR fold: each coordinate `q ≥ ⌈n / 2⌉` is replaced by `x q ^^ x (n - 1 - q)`; the
other coordinates are unchanged. -/
def foldRightWord {n : ℕ}
    (x : Fin n → Bool) : Fin n → Bool :=
  fun q => if foldHalf n ≤ q.1 then
    x q ^^ x (bitReverseIndex q) else x q

/-- Branch labels that compute `foldLeftWord x` in one forward pass: switch `q < n / 2` flips
when the mirror bit `x (n - 1 - q)` is set, and the other switches stay straight
(`forwardButterflyWordWalk_foldLeft`). -/
def foldLeftBranch {n : ℕ}
    (x : Fin n → Bool) (q : Fin n) : Bool :=
  if q.1 < n / 2 then x (bitReverseIndex q) else false

/-- Branch labels for the right XOR fold: switch `q ≥ ⌈n / 2⌉` flips when the mirror bit
`x (n - 1 - q)` is set, and the other switches stay straight. -/
def foldRightBranch {n : ℕ}
    (x : Fin n → Bool) (q : Fin n) : Bool :=
  if foldHalf n ≤ q.1 then x (bitReverseIndex q) else false

lemma bitReverseIndex_eq_self_of_both_lt_foldHalf {n : ℕ}
    (q : Fin n)
    (hq : q.1 < foldHalf n)
    (hr : (bitReverseIndex q).1 < foldHalf n) :
    bitReverseIndex q = q := by
  apply Fin.ext
  change n - 1 - q.1 = q.1
  change q.1 < (n + 1) / 2 at hq
  change n - 1 - q.1 < (n + 1) / 2 at hr
  omega

lemma bitReverseIndex_lt_foldHalf_of_ge {n : ℕ}
    (q : Fin n) (hq : foldHalf n ≤ q.1) :
    (bitReverseIndex q).1 < foldHalf n := by
  change (n + 1) / 2 ≤ q.1 at hq
  change n - 1 - q.1 < (n + 1) / 2
  omega

lemma bitReverseIndex_ge_foldHalf_of_lt {n : ℕ}
    (q : Fin n) (hq : q.1 < n / 2) :
    foldHalf n ≤ (bitReverseIndex q).1 := by
  rcases foldHalf_eq_floor_or_succ n with hhalf | hhalf
  · rw [hhalf]
    dsimp [bitReverseIndex]
    omega
  · rw [hhalf]
    dsimp [bitReverseIndex]
    have hhalf' : (n + 1) / 2 = n / 2 + 1 := by
      simpa [foldHalf] using hhalf
    omega

lemma bitReverseIndex_lt_floor_of_ge_foldHalf {n : ℕ}
    (q : Fin n) (hq : foldHalf n ≤ q.1) :
    (bitReverseIndex q).1 < n / 2 := by
  rcases foldHalf_eq_floor_or_succ n with hhalf | hhalf
  · rw [hhalf] at hq
    dsimp [bitReverseIndex]
    have hhalf' : (n + 1) / 2 = n / 2 := by
      simpa [foldHalf] using hhalf
    rw [← hhalf']
    omega
  · rw [hhalf] at hq
    dsimp [bitReverseIndex]
    have hhalf' : (n + 1) / 2 = n / 2 + 1 := by
      simpa [foldHalf] using hhalf
    omega

lemma bitReverseIndex_eq_self_of_both_ge_half {n : ℕ}
    (q : Fin n) (hq : n / 2 ≤ q.1)
    (hr : n / 2 ≤ (bitReverseIndex q).1) :
    bitReverseIndex q = q := by
  apply Fin.ext
  change n - 1 - q.1 = q.1
  change n / 2 ≤ q.1 at hq
  change n / 2 ≤ n - 1 - q.1 at hr
  omega

lemma foldLeft_foldRight_foldLeft_eq_bitReverseWord {n : ℕ}
    (x : Fin n → Bool) :
    foldLeftWord (foldRightWord (foldLeftWord x)) =
      bitReverseWord x := by
  funext q
  let r : Fin n := bitReverseIndex q
  have hr_inv : bitReverseIndex r = q := by
    dsimp [r]
    exact bitReverseIndex_involutive q
  by_cases hq_left : q.1 < n / 2
  · have hq_not_right : ¬ foldHalf n ≤ q.1 := by
      exact Nat.not_le_of_gt (lt_of_lt_of_le hq_left (foldHalf_ge_floor n))
    have hr_right : foldHalf n ≤ r.1 := by
      rcases foldHalf_eq_floor_or_succ n with hhalf | hhalf
      · rw [hhalf]
        dsimp [r]
        simp only [bitReverseIndex, Fin.val_mk]
        have hhalf' : (n + 1) / 2 = n / 2 := by
          simpa [foldHalf] using hhalf
        omega
      · rw [hhalf]
        dsimp [r]
        simp only [bitReverseIndex, Fin.val_mk]
        have hhalf' : (n + 1) / 2 = n / 2 + 1 := by
          simpa [foldHalf] using hhalf
        omega
    have hr_not_left : ¬ r.1 < n / 2 := by
      exact not_lt_of_ge (le_trans (foldHalf_ge_floor n) hr_right)
    cases hxq : x q <;> cases hxr : x (bitReverseIndex q) <;>
      simp [foldLeftWord, foldRightWord, r, hr_inv, hq_left,
        hq_not_right, hr_right, hr_not_left, bitReverseWord, hxq, hxr,
         Bool.xor_comm]
  · have hq_ge : n / 2 ≤ q.1 := Nat.le_of_not_gt hq_left
    by_cases hr_left : r.1 < n / 2
    · have hq_right : foldHalf n ≤ q.1 := by
        rcases foldHalf_eq_floor_or_succ n with hhalf | hhalf
        · rw [hhalf]
          change n - 1 - q.1 < n / 2 at hr_left
          exact hq_ge
        · rw [hhalf]
          change n - 1 - q.1 < n / 2 at hr_left
          have hhalf' : (n + 1) / 2 = n / 2 + 1 := by
            simpa [foldHalf] using hhalf
          omega
      have hr_not_right : ¬ foldHalf n ≤ r.1 := by
        exact Nat.not_le_of_gt (lt_of_lt_of_le hr_left (foldHalf_ge_floor n))
      cases hxq : x q <;> cases hxr : x (bitReverseIndex q) <;>
        simp [foldLeftWord, foldRightWord, r, hr_inv, hq_left,
           hr_left, hq_right,  bitReverseWord, hxq, hxr,
           Bool.xor_comm]
    · have hr_ge : n / 2 ≤ r.1 := Nat.le_of_not_gt hr_left
      have hqr : r = q := by
        exact bitReverseIndex_eq_self_of_both_ge_half q hq_ge hr_ge
      have hq_lt_right : q.1 < foldHalf n := by
        have hqr' : bitReverseIndex q = q := by
          simpa [r] using hqr
        have hqr_val := congrArg Fin.val hqr'
        simp only [bitReverseIndex, Fin.val_mk] at hqr_val
        change q.1 < (n + 1) / 2
        omega
      have hq_not_right : ¬ foldHalf n ≤ q.1 := Nat.not_le_of_gt hq_lt_right
      simp [foldLeftWord, foldRightWord, r, hqr, hq_left,
         hq_not_right, bitReverseWord,
         ]

lemma butterflyCoordinateStep_apply_xor {n : ℕ} (c : Fin n) (b : Bool)
    (x : Fin n → Bool) :
    butterflyCoordinateStep c b x c = x c ^^ b := by
  cases b <;> simp [butterflyCoordinateStep]

lemma butterflyCoordinateStep_injective {n : ℕ} (c : Fin n) (b : Bool) :
    Function.Injective (butterflyCoordinateStep c b) := by
  intro x y hxy
  funext q
  by_cases hq : q = c
  · subst q
    have h := congrFun hxy c
    cases b <;> simpa [butterflyCoordinateStep] using h
  · have h := congrFun hxy q
    simpa [butterflyCoordinateStep, hq] using h

lemma forwardButterflyWordWalk_foldLeft_prefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    forwardButterflyWordWalkFull hN k hk
        (foldLeftBranch x) x =
      (fun q : Fin n => if q.1 < k ∧ q.1 < n / 2 then
        x q ^^ x (bitReverseIndex q) else x q) := by
  induction k with
  | zero =>
      funext q
      simp [forwardButterflyWordWalkFull]
  | succ k ih =>
      have hklt : k < n := by omega
      have hprev := ih (by omega)
      simp only [forwardButterflyWordWalkFull]
      have hprev' :
          forwardButterflyWordWalkFull hN k (by omega)
              (foldLeftBranch x) x =
            (fun q : Fin n => if q.1 < k ∧ q.1 < n / 2 then
              x q ^^ x (bitReverseIndex q) else x q) := by
        simpa using hprev
      rw [hprev']
      funext q
      have hkltN : k < n := hklt
      by_cases hq : q = ⟨k, hkltN⟩
      · subst q
        by_cases hkhalf : k < n / 2
        · cases hxr : x (bitReverseIndex ⟨k, hkltN⟩) <;>
            simp [butterflyCoordinateStep, foldLeftBranch,
              hkhalf, hxr]
        · simp [butterflyCoordinateStep, foldLeftBranch,  hkhalf]
      · by_cases hq_lt : q.1 < k
        · by_cases hq_half : q.1 < n / 2
          · have hqc : (⟨k, hkltN⟩ : Fin n) ≠ q := Ne.symm hq
            have hq_succ : q.1 < k + 1 := by omega
            simp [butterflyCoordinateStep, hq,  hq_lt,
              hq_half, hq_succ]
          · have hqc : (⟨k, hkltN⟩ : Fin n) ≠ q := Ne.symm hq
            have hq_succ : q.1 < k + 1 := by omega
            simp [butterflyCoordinateStep, hq,  hq_lt,
              hq_half, hq_succ]
        · have hq' : q.1 ≠ k := by
            intro h
            apply hq
            apply Fin.ext
            exact h
          have hq_gt : k < q.1 :=
            lt_of_le_of_ne (Nat.le_of_not_gt hq_lt) (Ne.symm hq')
          have hqc : (⟨k, hkltN⟩ : Fin n) ≠ q := Ne.symm hq
          simp [butterflyCoordinateStep, hq,   hq_lt, hq_gt]

lemma forwardButterflyWordWalk_foldLeft {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega)
        (foldLeftBranch x) x =
      foldLeftWord x := by
  have hprefix := forwardButterflyWordWalk_foldLeft_prefix hN x
    n (by omega)
  funext q
  have hq := congrFun hprefix q
  by_cases hq_left : q.1 < n / 2
  · have hq_half : q.1 < foldHalf n := by
      simp only [foldHalf]
      omega
    simpa [foldLeftWord, hq_left, hq_half] using hq
  · simpa [foldLeftWord, hq_left] using hq

lemma forwardButterflyWordWalk_foldLeft_prefix_injective {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) :
    Function.Injective (fun x : Fin n → Bool =>
      forwardButterflyWordWalkFull hN k hk (foldLeftBranch x) x) := by
  revert hk
  induction k with
  | zero =>
      intro hk x y hxy
      simpa [forwardButterflyWordWalkFull] using hxy
  | succ k ih =>
      intro hk x y hxy
      have hklt : k < n := by omega
      have hstep :
          butterflyCoordinateStep ⟨k, by omega⟩
              (foldLeftBranch x ⟨k, by omega⟩)
              (forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftBranch x) x) =
            butterflyCoordinateStep ⟨k, by omega⟩
              (foldLeftBranch y ⟨k, by omega⟩)
              (forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftBranch y) y) := by
        simpa only [forwardButterflyWordWalkFull] using hxy
      by_cases hk_left : k < n / 2
      · let r : Fin n := bitReverseIndex ⟨k, by omega⟩
        have hr_ge : foldHalf n ≤ r.1 := by
          dsimp [r]
          exact bitReverseIndex_ge_foldHalf_of_lt ⟨k, by omega⟩ hk_left
        have hr_not_half : ¬ r.1 < n / 2 := by
          exact not_lt_of_ge (le_trans (foldHalf_ge_floor n) hr_ge)
        have hr_not_lt_k : ¬ r.1 < k := by
          have hk_lt_foldHalf : k < foldHalf n :=
            lt_of_lt_of_le hk_left (foldHalf_ge_floor n)
          exact Nat.not_lt_of_ge (le_trans (le_of_lt hk_lt_foldHalf) hr_ge)
        have hrc : r ≠ (⟨k, by omega⟩ : Fin n) := by
          intro h
          have hval := congrArg Fin.val h
          dsimp [r, bitReverseIndex] at hval
          omega
        have hxr := congrFun
          (forwardButterflyWordWalk_foldLeft_prefix hN x k (by omega)) r
        have hyr := congrFun
          (forwardButterflyWordWalk_foldLeft_prefix hN y k (by omega)) r
        have hxr' :
            forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftBranch x) x r = x r := by
          simpa [hr_not_half, hr_not_lt_k] using hxr
        have hyr' :
            forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftBranch y) y r = y r := by
          simpa [hr_not_half, hr_not_lt_k] using hyr
        have h_at_r := congrFun hxy r
        simp only [forwardButterflyWordWalkFull] at h_at_r
        have h_at_r' :
            forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftBranch x) x r =
              forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftBranch y) y r := by
          simpa [butterflyCoordinateStep, hrc] using h_at_r
        rw [hxr', hyr'] at h_at_r'
        have hbranch : foldLeftBranch x ⟨k, by omega⟩ =
            foldLeftBranch y ⟨k, by omega⟩ := by
          simpa [foldLeftBranch, hk_left, r] using h_at_r'
        have hstep' :
            butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftBranch x ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftBranch x) x) =
              butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftBranch x ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftBranch y) y) := by
          calc
            _ = butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftBranch y ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftBranch y) y) := hstep
            _ = _ := by rw [hbranch]
        have hprev := butterflyCoordinateStep_injective
          (⟨k, by omega⟩ : Fin n) (foldLeftBranch x ⟨k, by omega⟩) hstep'
        exact ih (by omega) hprev
      · have hbranch : foldLeftBranch x ⟨k, by omega⟩ =
            foldLeftBranch y ⟨k, by omega⟩ := by
          simp [foldLeftBranch, hk_left]
        have hstep' :
            butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftBranch x ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftBranch x) x) =
              butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftBranch x ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftBranch y) y) := by
          calc
            _ = butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftBranch y ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftBranch y) y) := hstep
            _ = _ := by rw [hbranch]
        have hprev := butterflyCoordinateStep_injective
          (⟨k, by omega⟩ : Fin n) (foldLeftBranch x ⟨k, by omega⟩) hstep'
        exact ih (by omega) hprev

lemma forwardButterflyWordWalk_foldRight_prefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    forwardButterflyWordWalkFull hN k hk (foldRightBranch x) x =
      (fun q : Fin n => if q.1 < foldHalf n then x q
        else if q.1 < k then
          x q ^^ x (bitReverseIndex q) else x q) := by
  induction k with
  | zero =>
      funext q
      simp [forwardButterflyWordWalkFull]
  | succ k ih =>
      have hklt : k < n := by omega
      have hprev := ih (by omega)
      simp only [forwardButterflyWordWalkFull]
      have hprev' :
          forwardButterflyWordWalkFull hN k (by omega) (foldRightBranch x) x =
            (fun q : Fin n => if q.1 < foldHalf n then x q
              else if q.1 < k then
                x q ^^ x (bitReverseIndex q) else x q) := by
        simpa using hprev
      rw [hprev']
      funext q
      by_cases hq : q = ⟨k, by omega⟩
      · subst q
        by_cases hkhalf : k < foldHalf n
        · simp [butterflyCoordinateStep, foldRightBranch, hkhalf]
        · have hkge : foldHalf n ≤ k := Nat.le_of_not_gt hkhalf
          cases hxr : x (bitReverseIndex ⟨k, by omega⟩) <;>
            simp [butterflyCoordinateStep, foldRightBranch,
              hkhalf, hkge, hxr]
      · have hqc : (⟨k, by omega⟩ : Fin n) ≠ q := Ne.symm hq
        by_cases hq_half : q.1 < foldHalf n
        · simp [butterflyCoordinateStep, hq,  hq_half]
        · by_cases hq_lt : q.1 < k
          · have hq' : q.1 ≠ k := by
              intro h
              apply hq
              apply Fin.ext
              exact h
            have hq_succ : q.1 < k + 1 := by omega
            simp [butterflyCoordinateStep, hq,  hq_half,
              hq_lt,  hq_succ]
          · have hq' : q.1 ≠ k := by
              intro h
              apply hq
              apply Fin.ext
              exact h
            have hq_gt : k < q.1 :=
              lt_of_le_of_ne (Nat.le_of_not_gt hq_lt) (Ne.symm hq')
            simp [butterflyCoordinateStep, hq,  hq_half,
              hq_lt,  hq_gt]

lemma forwardButterflyWordWalk_foldRight {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega) (foldRightBranch x) x =
      foldRightWord x := by
  have hprefix := forwardButterflyWordWalk_foldRight_prefix hN x n (by omega)
  funext q
  have hq := congrFun hprefix q
  by_cases hq_half : q.1 < foldHalf n
  · have hq_not_ge : ¬ foldHalf n ≤ q.1 := Nat.not_le_of_gt hq_half
    simpa [foldRightWord, hq_half, hq_not_ge] using hq
  · have hq_ge : foldHalf n ≤ q.1 := Nat.le_of_not_gt hq_half
    simpa [foldRightWord, hq_half, hq_ge] using hq

/-- Branch labels of the first bit-reversal pass: the left-half switches of `foldLeftBranch x`
followed by the right-half switches of `foldRightBranch (foldLeftWord x)`. One forward pass with
these labels computes `foldRightWord (foldLeftWord x)`
(`forwardButterflyWordWalk_foldLeftRight`). -/
def foldLeftRightBranch {n : ℕ}
    (x : Fin n → Bool) (q : Fin n) : Bool :=
  if q.1 < n / 2 then foldLeftBranch x q
  else foldRightBranch (foldLeftWord x) q

lemma forwardButterflyWordWalk_foldLeftRight_prefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    forwardButterflyWordWalkFull hN k hk (foldLeftRightBranch x) x =
      (fun q : Fin n => if q.1 < k ∧ q.1 < n / 2 then
          x q ^^ x (bitReverseIndex q)
        else if q.1 < k ∧ foldHalf n ≤ q.1 then
          foldLeftWord x q ^^ foldLeftWord x (bitReverseIndex q)
        else x q) := by
  induction k with
  | zero =>
      funext q
      simp [forwardButterflyWordWalkFull]
  | succ k ih =>
      have hklt : k < n := by omega
      have hprev := ih (by omega)
      simp only [forwardButterflyWordWalkFull]
      have hprev' :
          forwardButterflyWordWalkFull hN k (by omega)
              (foldLeftRightBranch x) x =
            (fun q : Fin n => if q.1 < k ∧ q.1 < n / 2 then
                x q ^^ x (bitReverseIndex q)
              else if q.1 < k ∧ foldHalf n ≤ q.1 then
                foldLeftWord x q ^^ foldLeftWord x
                  (bitReverseIndex q)
              else x q) := by
        simpa using hprev
      rw [hprev']
      funext q
      have hkltN : k < n := hklt
      by_cases hq : q = ⟨k, hkltN⟩
      · subst q
        by_cases hk_left : k < n / 2
        · cases hxk : x ⟨k, hkltN⟩ <;>
            cases hxr : x (bitReverseIndex ⟨k, hkltN⟩) <;>
            simp [butterflyCoordinateStep, foldLeftRightBranch,
              foldLeftBranch, foldLeftWord, hk_left, hxk, hxr,
               Bool.xor_comm]
        · by_cases hk_right : foldHalf n ≤ k
          · cases hxk : x ⟨k, hkltN⟩ <;>
            simp [butterflyCoordinateStep, foldLeftRightBranch,
                foldRightBranch, foldLeftWord, hk_left, hk_right, hxk,
                bitReverseIndex_involutive ⟨k, hkltN⟩,
                 Bool.xor_comm]
          · simp [butterflyCoordinateStep, foldLeftRightBranch,
               foldRightBranch, foldLeftWord, hk_left,
              hk_right]
      · have hqc : (⟨k, hkltN⟩ : Fin n) ≠ q := Ne.symm hq
        by_cases hq_lt : q.1 < k
        · have hq_succ : q.1 < k + 1 := by omega
          simp [butterflyCoordinateStep, hq,  hq_lt, hq_succ]
        · have hq' : q.1 ≠ k := by
            intro h
            apply hq
            apply Fin.ext
            exact h
          have hq_gt : k < q.1 :=
            lt_of_le_of_ne (Nat.le_of_not_gt hq_lt) (Ne.symm hq')
          have hq_not_succ : ¬ q.1 < k + 1 := by omega
          simp [butterflyCoordinateStep, hq,  hq_lt,
            hq_not_succ]

lemma forwardButterflyWordWalk_foldLeftRight {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega)
        (foldLeftRightBranch x) x =
      foldRightWord (foldLeftWord x) := by
  have hprefix := forwardButterflyWordWalk_foldLeftRight_prefix hN x n (by omega)
  funext q
  have hq := congrFun hprefix q
  by_cases hq_left : q.1 < n / 2
  · have hq_not_right : ¬ foldHalf n ≤ q.1 := by
      exact Nat.not_le_of_gt (lt_of_lt_of_le hq_left (foldHalf_ge_floor n))
    have hq_lt_n : q.1 < n := q.isLt
    simp [foldRightWord, foldLeftWord, hq_left, hq_not_right, hq_lt_n] at hq ⊢
    exact hq
  · have hq_ge_floor : n / 2 ≤ q.1 := Nat.le_of_not_gt hq_left
    by_cases hq_right : foldHalf n ≤ q.1
    · have hq_lt_n : q.1 < n := q.isLt
      simp [foldRightWord, foldLeftWord, hq_left, hq_right,
        hq_lt_n] at hq ⊢
      exact hq
    · simp [foldRightWord, foldLeftWord, hq_left, hq_right] at hq ⊢
      exact hq

lemma forwardButterflyWordWalk_foldLeftRight_prefix_injective {n : ℕ}
    (hN : 0 < n) (k : ℕ) (hk : k ≤ n) :
    Function.Injective (fun x : Fin n → Bool =>
      forwardButterflyWordWalkFull hN k hk (foldLeftRightBranch x) x) := by
  revert hk
  induction k with
  | zero =>
      intro hk x y hxy
      simpa [forwardButterflyWordWalkFull] using hxy
  | succ k ih =>
      intro hk x y hxy
      have hklt : k < n := by omega
      have hstep :
          butterflyCoordinateStep ⟨k, by omega⟩
              (foldLeftRightBranch x ⟨k, by omega⟩)
              (forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch x) x) =
            butterflyCoordinateStep ⟨k, by omega⟩
              (foldLeftRightBranch y ⟨k, by omega⟩)
              (forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch y) y) := by
        simpa only [forwardButterflyWordWalkFull] using hxy
      have hsame_step
          (hbranch : foldLeftRightBranch x ⟨k, by omega⟩ =
            foldLeftRightBranch y ⟨k, by omega⟩) :
          forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch x) x =
              forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch y) y := by
        have hstep' :
            butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftRightBranch x ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch x) x) =
              butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftRightBranch x ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch y) y) := by
          calc
            _ = butterflyCoordinateStep ⟨k, by omega⟩
                (foldLeftRightBranch y ⟨k, by omega⟩)
                (forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch y) y) := hstep
            _ = _ := by rw [hbranch]
        exact butterflyCoordinateStep_injective
          (⟨k, by omega⟩ : Fin n)
          (foldLeftRightBranch x ⟨k, by omega⟩) hstep'
      by_cases hk_left : k < n / 2
      · let r : Fin n := bitReverseIndex ⟨k, by omega⟩
        have hr_ge : foldHalf n ≤ r.1 := by
          dsimp [r]
          exact bitReverseIndex_ge_foldHalf_of_lt ⟨k, by omega⟩ hk_left
        have hr_not_half : ¬ r.1 < n / 2 := by
          exact not_lt_of_ge (le_trans (foldHalf_ge_floor n) hr_ge)
        have hr_not_lt_k : ¬ r.1 < k := by
          have hk_lt_foldHalf : k < foldHalf n :=
            lt_of_lt_of_le hk_left (foldHalf_ge_floor n)
          exact Nat.not_lt_of_ge (le_trans (le_of_lt hk_lt_foldHalf) hr_ge)
        have hrc : r ≠ (⟨k, by omega⟩ : Fin n) := by
          intro h
          have hval := congrArg Fin.val h
          dsimp [r, bitReverseIndex] at hval
          omega
        have hxr := congrFun
          (forwardButterflyWordWalk_foldLeftRight_prefix hN x k (by omega)) r
        have hyr := congrFun
          (forwardButterflyWordWalk_foldLeftRight_prefix hN y k (by omega)) r
        have hxr' :
            forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch x) x r = x r := by
          simpa [hr_not_half, hr_not_lt_k] using hxr
        have hyr' :
            forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch y) y r = y r := by
          simpa [hr_not_half, hr_not_lt_k] using hyr
        have h_at_r := congrFun hxy r
        simp only [forwardButterflyWordWalkFull] at h_at_r
        have h_at_r' :
            forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch x) x r =
              forwardButterflyWordWalkFull hN k (by omega)
                (foldLeftRightBranch y) y r := by
          simpa [butterflyCoordinateStep, hrc] using h_at_r
        rw [hxr', hyr'] at h_at_r'
        have hbranch : foldLeftRightBranch x ⟨k, by omega⟩ =
            foldLeftRightBranch y ⟨k, by omega⟩ := by
          simpa [foldLeftRightBranch, foldLeftBranch, hk_left, r] using h_at_r'
        exact ih (by omega) (hsame_step hbranch)
      · have hk_ge_floor : n / 2 ≤ k := Nat.le_of_not_gt hk_left
        by_cases hk_right : foldHalf n ≤ k
        · let r : Fin n := bitReverseIndex ⟨k, by omega⟩
          have hr_lt : r.1 < n / 2 := by
            dsimp [r]
            exact bitReverseIndex_lt_floor_of_ge_foldHalf ⟨k, by omega⟩ hk_right
          have hr_lt_k : r.1 < k := by
            exact lt_of_lt_of_le hr_lt (le_trans (foldHalf_ge_floor n) hk_right)
          have hrc : r ≠ (⟨k, by omega⟩ : Fin n) := by
            intro h
            have hval := congrArg Fin.val h
            have hr_lt' : k < n / 2 := by
              simpa [hval] using hr_lt
            exact (Nat.not_lt_of_ge hk_ge_floor) hr_lt'
          have hxr := congrFun
            (forwardButterflyWordWalk_foldLeftRight_prefix hN x k (by omega)) r
          have hyr := congrFun
            (forwardButterflyWordWalk_foldLeftRight_prefix hN y k (by omega)) r
          have hxr' :
              forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch x) x r = foldLeftWord x r := by
            simpa [hr_lt, hr_lt_k, foldLeftWord] using hxr
          have hyr' :
              forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch y) y r = foldLeftWord y r := by
            simpa [hr_lt, hr_lt_k, foldLeftWord] using hyr
          have h_at_r := congrFun hxy r
          simp only [forwardButterflyWordWalkFull] at h_at_r
          have h_at_r' :
              forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch x) x r =
                forwardButterflyWordWalkFull hN k (by omega)
                  (foldLeftRightBranch y) y r := by
            simpa [butterflyCoordinateStep, hrc] using h_at_r
          rw [hxr', hyr'] at h_at_r'
          have hbranch : foldLeftRightBranch x ⟨k, by omega⟩ =
              foldLeftRightBranch y ⟨k, by omega⟩ := by
            simpa [foldLeftRightBranch, foldRightBranch, hk_left, hk_right, r]
              using h_at_r'
          exact ih (by omega) (hsame_step hbranch)
        · have hbranch : foldLeftRightBranch x ⟨k, by omega⟩ =
              foldLeftRightBranch y ⟨k, by omega⟩ := by
            simp [foldLeftRightBranch,  foldRightBranch,
              hk_left, hk_right]
          exact ih (by omega) (hsame_step hbranch)

/-- Two consecutive full forward butterfly passes, with labels `firstBranch` and then
`secondBranch`. -/
def twoForwardButterflyWordWalk {n : ℕ} (hN : 0 < n)
    (firstBranch secondBranch : Fin n → Bool) (x : Fin n → Bool) : Fin n → Bool :=
  forwardButterflyWordWalkFull hN n (by omega) secondBranch
    (forwardButterflyWordWalkFull hN n (by omega) firstBranch x)

/-- Bit reversal in two forward passes: the folds left, right, left (the XOR swap applied to
each mirrored pair of coordinates) give `bitReverseWord x`. -/
theorem twoForwardButterflyWordWalk_foldLeftRightLeft {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    twoForwardButterflyWordWalk hN
        (foldLeftRightBranch x)
        (foldLeftBranch (foldRightWord (foldLeftWord x))) x =
      bitReverseWord x := by
  calc
    twoForwardButterflyWordWalk hN
        (foldLeftRightBranch x)
        (foldLeftBranch (foldRightWord (foldLeftWord x))) x =
        forwardButterflyWordWalkFull hN n (by omega)
          (foldLeftBranch (foldRightWord (foldLeftWord x)))
          (forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch x) x) := rfl
    _ = foldLeftWord (foldRightWord (foldLeftWord x)) := by
      rw [forwardButterflyWordWalk_foldLeftRight hN x]
      exact forwardButterflyWordWalk_foldLeft hN
        (foldRightWord (foldLeftWord x))
    _ = bitReverseWord x := foldLeft_foldRight_foldLeft_eq_bitReverseWord x

/-- The word reached after the first `s` of the `2n` switches of the two-pass bit-reversal route
from `x`. -/
def foldBitReverseRoutePrefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) : Fin n → Bool :=
  if hs : s.1 < n then
    forwardButterflyWordWalkFull hN s.1 (by omega)
      (foldLeftRightBranch x) x
  else
    forwardButterflyWordWalkFull hN (s.1 - n) (by omega)
      (foldLeftBranch (foldRightWord (foldLeftWord x)))
      (forwardButterflyWordWalkFull hN n (by omega)
        (foldLeftRightBranch x) x)

/-- The branch taken at stage `s` of the two-pass bit-reversal route from `x`. -/
def foldBitReverseRouteBranch {n : ℕ}
    (x : Fin n → Bool) (s : Fin (2 * n)) : Bool :=
  if hs : s.1 < n then
    foldLeftRightBranch x ⟨s.1, hs⟩
  else
    foldLeftBranch (foldRightWord (foldLeftWord x))
      ⟨s.1 - n, by omega⟩

/-- The edge used at stage `s` by the two-pass bit-reversal route from `x`: the stage, the current
word and the branch taken. -/
def foldBitReverseRouteEdge {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (s : Fin (2 * n)) :
    ((Fin (2 * n) × (Fin n → Bool)) × Bool) :=
  ((s, foldBitReverseRoutePrefix hN x s), foldBitReverseRouteBranch x s)

/-- The two-pass bit-reversal routes are edge-disjoint: the map (source, stage) ↦ edge is
injective. -/
theorem foldBitReverseRouteEdge_injective {n : ℕ} (hN : 0 < n) :
    Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n) =>
      foldBitReverseRouteEdge hN z.1 z.2) := by
  rintro ⟨x, s⟩ ⟨y, t⟩ h
  have hstage : s = t := by
    exact congrArg (fun e :
      ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.1) h
  subst t
  by_cases hs : s.1 < n
  · have hv := congrArg (fun e :
      ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2) h
    have hprefix :
        forwardButterflyWordWalkFull hN s.1 (by omega)
            (foldLeftRightBranch x) x =
          forwardButterflyWordWalkFull hN s.1 (by omega)
            (foldLeftRightBranch y) y := by
      simpa [foldBitReverseRouteEdge, foldBitReverseRoutePrefix, hs] using hv
    have hxy := forwardButterflyWordWalk_foldLeftRight_prefix_injective
      hN s.1 (by omega) hprefix
    exact Prod.ext hxy rfl
  · let k : ℕ := s.1 - n
    have hk : k ≤ n := by
      dsimp [k]
      omega
    have hv := congrArg (fun e :
      ((Fin (2 * n) × (Fin n → Bool)) × Bool) => e.1.2) h
    have hsecond :
        forwardButterflyWordWalkFull hN k hk
            (foldLeftBranch (foldRightWord (foldLeftWord x)))
            (forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x) =
          forwardButterflyWordWalkFull hN k hk
            (foldLeftBranch (foldRightWord (foldLeftWord y)))
            (forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch y) y) := by
      simpa [foldBitReverseRouteEdge, foldBitReverseRoutePrefix, hs, k] using hv
    have hz :
        foldRightWord (foldLeftWord x) =
          foldRightWord (foldLeftWord y) := by
      rw [forwardButterflyWordWalk_foldLeftRight hN x,
        forwardButterflyWordWalk_foldLeftRight hN y] at hsecond
      have hsecond' :
          (fun z : Fin n → Bool =>
            forwardButterflyWordWalkFull hN k hk (foldLeftBranch z) z)
              (foldRightWord (foldLeftWord x)) =
            (fun z : Fin n → Bool =>
              forwardButterflyWordWalkFull hN k hk (foldLeftBranch z) z)
                (foldRightWord (foldLeftWord y)) := by
        exact hsecond
      exact forwardButterflyWordWalk_foldLeft_prefix_injective hN k hk hsecond'
    have hfirst :
        forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch x) x =
          forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch y) y := by
      calc
        forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch x) x =
            foldRightWord (foldLeftWord x) :=
              forwardButterflyWordWalk_foldLeftRight hN x
        _ = foldRightWord (foldLeftWord y) := hz
        _ = forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch y) y :=
              (forwardButterflyWordWalk_foldLeftRight hN y).symm
    have hxy := forwardButterflyWordWalk_foldLeftRight_prefix_injective
      hN n (by omega) hfirst
    exact Prod.ext hxy rfl

/-- At each fixed stage, the two-pass bit-reversal routes from distinct sources are at distinct
words. -/
theorem foldBitReverseRoutePrefix_injective {n : ℕ} (hN : 0 < n)
    (s : Fin (2 * n)) :
    Function.Injective (fun x : Fin n → Bool =>
      foldBitReverseRoutePrefix hN x s) := by
  intro x y hxy
  by_cases hs : s.1 < n
  · have hxy' :
        forwardButterflyWordWalkFull hN s.1 (by omega)
            (foldLeftRightBranch x) x =
          forwardButterflyWordWalkFull hN s.1 (by omega)
            (foldLeftRightBranch y) y := by
      simpa [foldBitReverseRoutePrefix, hs] using hxy
    exact forwardButterflyWordWalk_foldLeftRight_prefix_injective
      hN s.1 (by omega) hxy'
  · let k : ℕ := s.1 - n
    have hk : k ≤ n := by
      dsimp [k]
      omega
    have hxy' :
        forwardButterflyWordWalkFull hN k hk
            (foldLeftBranch (foldRightWord (foldLeftWord x)))
            (forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch x) x) =
          forwardButterflyWordWalkFull hN k hk
            (foldLeftBranch (foldRightWord (foldLeftWord y)))
            (forwardButterflyWordWalkFull hN n (by omega)
              (foldLeftRightBranch y) y) := by
      simpa [foldBitReverseRoutePrefix, hs, k] using hxy
    have hz :
        foldRightWord (foldLeftWord x) =
          foldRightWord (foldLeftWord y) := by
      rw [forwardButterflyWordWalk_foldLeftRight hN x,
        forwardButterflyWordWalk_foldLeftRight hN y] at hxy'
      have hsecond' :
          (fun z : Fin n → Bool =>
            forwardButterflyWordWalkFull hN k hk (foldLeftBranch z) z)
              (foldRightWord (foldLeftWord x)) =
            (fun z : Fin n → Bool =>
              forwardButterflyWordWalkFull hN k hk (foldLeftBranch z) z)
                (foldRightWord (foldLeftWord y)) := by
        exact hxy'
      exact forwardButterflyWordWalk_foldLeft_prefix_injective
        hN k hk hsecond'
    have hfirst :
        forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch x) x =
          forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch y) y := by
      calc
        forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch x) x =
            foldRightWord (foldLeftWord x) :=
          forwardButterflyWordWalk_foldLeftRight hN x
        _ = foldRightWord (foldLeftWord y) := hz
        _ = forwardButterflyWordWalkFull hN n (by omega)
            (foldLeftRightBranch y) y :=
          (forwardButterflyWordWalk_foldLeftRight hN y).symm
    exact forwardButterflyWordWalk_foldLeftRight_prefix_injective
      hN n (by omega) hfirst

/-- The two-pass route computes `bitReverseWord x` from every source `x`, and the routes from all
sources are pairwise edge-disjoint. -/
theorem foldBitReverseRoute_correct {n : ℕ} (hN : 0 < n) :
    (∀ x : Fin n → Bool,
      twoForwardButterflyWordWalk hN
          (foldLeftRightBranch x)
          (foldLeftBranch (foldRightWord (foldLeftWord x))) x =
        bitReverseWord x) ∧
      Function.Injective (fun z : (Fin n → Bool) × Fin (2 * n) =>
        foldBitReverseRouteEdge hN z.1 z.2) := by
  constructor
  · intro x
    exact twoForwardButterflyWordWalk_foldLeftRightLeft hN x
  · exact foldBitReverseRouteEdge_injective hN

/-- The endpoint of the two-pass bit-reversal route from `x`; it equals `bitReverseWord x` by
`foldBitReverseRoute_correct`. -/
def foldBitReverseRouteWalk {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) : Fin n → Bool :=
  twoForwardButterflyWordWalk hN
    (foldLeftRightBranch x)
    (foldLeftBranch (foldRightWord (foldLeftWord x))) x

/-- Five forward passes: the two-pass bit reversal, one forward pass with labels
`middleBranch x`, and the two-pass bit reversal again. Its endpoint is that of the reversed
butterfly pass with labels `middleBranch x`
(`fiveForwardButterflyWordWalk_eq_reverseButterflyWordWalk`). -/
def fiveForwardButterflyWordWalk {n : ℕ} (hN : 0 < n)
    (middleBranch : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) : Fin n → Bool :=
  foldBitReverseRouteWalk hN
    (forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
      (foldBitReverseRouteWalk hN x))

/-- Forward-only simulation of a Beneš walk with branch table `branch`: a forward pass with the
first `n` labels, followed by `fiveForwardButterflyWordWalk` with the last `n` labels as the
middle pass. -/
def fiveForwardButterflyFromBenesBranch {n : ℕ} (hN : 0 < n)
    (branch : Fin (2 * n) → Bool) (x : Fin n → Bool) : Fin n → Bool :=
  fiveForwardButterflyWordWalk hN
    (fun _ : Fin n → Bool => fun i : Fin n => branch ⟨n + i.1, by omega⟩)
    (forwardButterflyWordWalkFull hN n (by omega)
      (fun i : Fin n => branch ⟨i.1, by omega⟩) x)

lemma forwardButterflyWordWalk_bitReverse_prefix {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) (k : ℕ) (hk : k ≤ n) :
    forwardButterflyWordWalkFull hN k hk
        (bitReverseButterflyBranch x) x =
      (fun q : Fin n => if q.1 < k then
        bitReverseWord x q else x q) := by
  induction k with
  | zero =>
      funext q
      simp [forwardButterflyWordWalkFull]
  | succ k ih =>
      have hklt : k < n := by omega
      have hprev := ih (by omega)
      simp only [forwardButterflyWordWalkFull]
      have hprev' :
          forwardButterflyWordWalkFull hN k (by omega)
              (bitReverseButterflyBranch x) x =
            (fun q : Fin n => if q.1 < k then
              bitReverseWord x q else x q) := by
        simpa using hprev
      rw [hprev']
      funext q
      by_cases hq : q = ⟨k, by omega⟩
      · subst q
        cases hx : x ⟨k, by omega⟩ <;>
          cases ht : bitReverseWord x ⟨k, by omega⟩ <;>
          simp [butterflyCoordinateStep, bitReverseButterflyBranch,
            benesToggleBranch, hx, ht]
      · by_cases hq_lt : q.1 < k
        · have hqc : (⟨k, by omega⟩ : Fin n) ≠ q := Ne.symm hq
          have hq_succ : q.1 < k + 1 := by omega
          simp [butterflyCoordinateStep, bitReverseButterflyBranch,
            hq,  hq_lt, hq_succ]
        · have hq' : q.1 ≠ k := by
            intro h
            apply hq
            apply Fin.ext
            exact h
          have hq_gt : k < q.1 :=
            lt_of_le_of_ne (Nat.le_of_not_gt hq_lt) (Ne.symm hq')
          have hqc : (⟨k, by omega⟩ : Fin n) ≠ q := Ne.symm hq
          simp [butterflyCoordinateStep, bitReverseButterflyBranch,
            hq,   hq_lt, hq_gt]

/-- One forward pass with the labels `bitReverseButterflyBranch x` carries `x` to
`bitReverseWord x`. -/
theorem forwardButterflyWordWalk_bitReverse {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    forwardButterflyWordWalkFull hN n (by omega)
        (bitReverseButterflyBranch x) x =
      bitReverseWord x := by
  have hprefix := forwardButterflyWordWalk_bitReverse_prefix hN x n (by omega)
  funext q
  have hq := congrFun hprefix q
  simpa [bitReverseButterflyBranch] using hq

/-- Beneš branch labels computing bit reversal: `bitReverseButterflyBranch x` on the forward half
and straight switches on the reversed half. -/
def bitReverseBenesBranch {n : ℕ}
    (x : Fin n → Bool) (s : Fin (2 * n)) : Bool :=
  if hs : s.1 < n then
    bitReverseButterflyBranch x ⟨s.1, hs⟩ else false

lemma reverseButterflyWordWalk_allFalse {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) (x : Fin n → Bool) :
    reverseButterflyWordWalk hN k hk (fun _ => false) x = x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      simp only [reverseButterflyWordWalk]
      rw [ih (by omega)]
      simp [butterflyCoordinateStep]

lemma benesTwoStageWalk_prefix_forward {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) (branch : Fin k → Bool) (x : Fin n → Bool) :
    benesTwoStageWalk hN k (by omega) branch x =
      forwardButterflyWordWalk hN k hk branch x := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hklt : k < n := by omega
      simp only [benesTwoStageWalk, forwardButterflyWordWalk]
      rw [ih (by omega) (fun i => branch i.castSucc)]
      have hcoord : benesTwoStageCoordinate ⟨k, by omega⟩ =
          ⟨k, hklt⟩ := by
        simp [benesTwoStageCoordinate, hklt]
      simp [benesTwoStageStep, butterflyCoordinateStep, hcoord]

lemma benesTwoStageWalk_split {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) (branch : Fin (n + k) → Bool)
    (x : Fin n → Bool) :
    benesTwoStageWalk hN (n + k) (by omega) branch x =
      reverseButterflyWordWalk hN k hk
        (fun i : Fin k => branch ⟨n + i.1, by omega⟩)
        (forwardButterflyWordWalk hN n (by omega)
          (fun i : Fin n => branch ⟨i.1, by omega⟩) x) := by
  induction k with
  | zero =>
      have hprefix := benesTwoStageWalk_prefix_forward hN n (by omega)
        (fun i : Fin n => branch ⟨i.1, by omega⟩) x
      simpa [Nat.add_zero, reverseButterflyWordWalk] using hprefix
  | succ k ih =>
      have hklt : k < n := by omega
      simp only [benesTwoStageWalk, reverseButterflyWordWalk]
      have hprev := ih (by omega) (fun i => branch i.castSucc)
      have hprev' :
          benesTwoStageWalk hN (n + k) (by omega)
              (fun i => branch i.castSucc) x =
            reverseButterflyWordWalk hN k (by omega)
              (fun i : Fin k => branch ⟨n + i.1, by omega⟩)
              (forwardButterflyWordWalk hN n (by omega)
                (fun i : Fin n => branch ⟨i.1, by omega⟩) x) := by
        simpa using hprev
      have hcoord : benesTwoStageCoordinate (n := n)
          ⟨n + k, by omega⟩ = ⟨n - 1 - k, by omega⟩ := by
        simp [benesTwoStageCoordinate]
        omega
      calc
        benesTwoStageStep ⟨n + k, by omega⟩ (branch ⟨n + k, by omega⟩)
            (benesTwoStageWalk hN (n + k) (by omega)
              (fun i => branch i.castSucc) x) =
          benesTwoStageStep ⟨n + k, by omega⟩ (branch ⟨n + k, by omega⟩)
            (reverseButterflyWordWalk hN k (by omega)
              (fun i : Fin k => branch ⟨n + i.1, by omega⟩)
              (forwardButterflyWordWalk hN n (by omega)
                (fun i : Fin n => branch ⟨i.1, by omega⟩) x)) := by
          exact congrArg
            (benesTwoStageStep ⟨n + k, by omega⟩
              (branch ⟨n + k, by omega⟩)) hprev'
        _ = butterflyCoordinateStep ⟨n - 1 - k, by omega⟩
              (branch ⟨n + k, by omega⟩)
              (reverseButterflyWordWalk hN k (by omega)
                (fun i : Fin k => branch ⟨n + i.1, by omega⟩)
                (forwardButterflyWordWalk hN n (by omega)
                  (fun i : Fin n => branch ⟨i.1, by omega⟩) x)) := by
          simp [benesTwoStageStep, butterflyCoordinateStep, hcoord]

/-- The Beneš walk written as a forward pass with the first `n` labels followed by a reversed
pass with the last `n` labels. -/
def benesTwoStageButterflyWalk {n : ℕ} (hN : 0 < n)
    (branch : Fin (2 * n) → Bool) (x : Fin n → Bool) : Fin n → Bool :=
  reverseButterflyWordWalk hN n (by omega)
    (fun i : Fin n => branch ⟨n + i.1, by omega⟩)
    (forwardButterflyWordWalk hN n (by omega)
      (fun i : Fin n => branch ⟨i.1, by omega⟩) x)

/-- The stage-by-stage Beneš walk `benesTwoStageWalk` agrees with its forward/reversed split. -/
theorem benesTwoStageWalk_eq_benesTwoStageButterflyWalk {n : ℕ} (hN : 0 < n)
    (branch : Fin (2 * n) → Bool) (x : Fin n → Bool) :
    benesTwoStageWalk hN (2 * n) (by omega) branch x =
      benesTwoStageButterflyWalk hN branch x := by
  have h2 : n + n = 2 * n := by omega
  let branchNN : Fin (n + n) → Bool := fun i => branch (Fin.cast h2 i)
  have hsplit := benesTwoStageWalk_split hN n (by omega) branchNN x
  have hcast := benesTwoStageWalk_cast hN h2 (by omega) (by omega)
    branchNN x
  have hbranch :
      (fun i : Fin (2 * n) => branchNN (Fin.cast h2.symm i)) = branch := by
    funext i
    simp [branchNN]
  rw [hbranch] at hcast
  calc
    benesTwoStageWalk hN (2 * n) (by omega) branch x =
        benesTwoStageWalk hN (n + n) (by omega) branchNN x := hcast.symm
    _ = benesTwoStageButterflyWalk hN branch x := by
      simpa [benesTwoStageButterflyWalk, branchNN, h2] using hsplit

/-- The Beneš network routes every `x` to `bitReverseWord x` with the labels
`bitReverseBenesBranch x`. -/
theorem benesTwoStageWalk_bitReverse_connector {n : ℕ} (hN : 0 < n)
    (x : Fin n → Bool) :
    benesTwoStageWalk hN (2 * n) (by omega) (bitReverseBenesBranch x) x =
      bitReverseWord x := by
  rw [benesTwoStageWalk_eq_benesTwoStageButterflyWalk hN
    (bitReverseBenesBranch x) x]
  have hfirst :
      (fun i : Fin n => bitReverseBenesBranch x ⟨i.1, by omega⟩) =
        (fun i : Fin n => bitReverseButterflyBranch x i) := by
    funext i
    simp [bitReverseBenesBranch]
  have hsecond :
      (fun i : Fin n => bitReverseBenesBranch x ⟨n + i.1, by omega⟩) =
        (fun _ : Fin n => false) := by
    funext i
    simp [bitReverseBenesBranch]
  simp only [benesTwoStageButterflyWalk]
  rw [hfirst, hsecond, reverseButterflyWordWalk_allFalse]
  have hroute := forwardButterflyWordWalk_bitReverse hN x
  have hcast := forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
    (by omega) (bitReverseButterflyBranch x) x
  rw [hcast] at hroute
  exact hroute

/-- Claim A.9 of [BSCGT13] on words: bit reversal conjugates the first `k` stages of a reversed
butterfly pass to the first `k` stages of a forward pass with the same branch labels. -/
lemma reverseButterflyWordWalk_bitReverse {n : ℕ} (hN : 0 < n)
    (k : ℕ) (hk : k ≤ n) (branch : Fin k → Bool) (x : Fin n → Bool) :
    bitReverseWord
        (reverseButterflyWordWalk hN k hk branch x) =
      forwardButterflyWordWalk hN k hk branch (bitReverseWord x) := by
  induction k with
  | zero => rfl
  | succ k ih =>
      have hklt : k < n := by omega
      simp only [reverseButterflyWordWalk, forwardButterflyWordWalk]
      rw [bitReverseWord_coordinateStep
        ⟨n - 1 - k, by omega⟩ (branch ⟨k, by omega⟩)]
      rw [bitReverseIndex_rev_stage hklt]
      rw [ih (by omega) (fun i => branch i.castSucc)]

/-- The bit reversal of a Beneš endpoint is a forward pass, with the second-half labels, applied
to the bit reversal of the forward first-half endpoint. -/
theorem benesTwoStageWalk_bitReverse {n : ℕ} (hN : 0 < n)
    (branch : Fin (2 * n) → Bool) (x : Fin n → Bool) :
    bitReverseWord (benesTwoStageWalk hN (2 * n) (by omega) branch x) =
      forwardButterflyWordWalk hN n (by omega)
        (fun i : Fin n => branch ⟨n + i.1, by omega⟩)
        (bitReverseWord
          (forwardButterflyWordWalk hN n (by omega)
            (fun i : Fin n => branch ⟨i.1, by omega⟩) x)) := by
  rw [benesTwoStageWalk_eq_benesTwoStageButterflyWalk hN branch x]
  exact reverseButterflyWordWalk_bitReverse hN n (by omega)
    (fun i : Fin n => branch ⟨n + i.1, by omega⟩)
    (forwardButterflyWordWalk hN n (by omega)
      (fun i : Fin n => branch ⟨i.1, by omega⟩) x)

/-- The five forward passes `fiveForwardButterflyWordWalk` compute the reversed butterfly pass
with labels `middleBranch x`. -/
theorem fiveForwardButterflyWordWalk_eq_reverseButterflyWordWalk
    {n : ℕ} (hN : 0 < n)
    (middleBranch : (Fin n → Bool) → (Fin n → Bool))
    (x : Fin n → Bool) :
    fiveForwardButterflyWordWalk hN middleBranch x =
      reverseButterflyWordWalk hN n (by omega) (middleBranch x) x := by
  have hqa : foldBitReverseRouteWalk hN x = bitReverseWord x := by
    simpa [foldBitReverseRouteWalk] using (foldBitReverseRoute_correct hN).1 x
  have hconj := reverseButterflyWordWalk_bitReverse hN n (by omega)
    (middleBranch x) x
  have hmid :
      forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
          (foldBitReverseRouteWalk hN x) =
        bitReverseWord
          (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x) := by
    calc
      forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
          (foldBitReverseRouteWalk hN x) =
          forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
            (bitReverseWord x) := by rw [hqa]
      _ = forwardButterflyWordWalk hN n (by omega) (middleBranch x)
            (bitReverseWord x) :=
          forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
            (by omega) (middleBranch x) (bitReverseWord x)
      _ = bitReverseWord
          (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x) :=
        hconj.symm
  have hqb :
      foldBitReverseRouteWalk hN
          (bitReverseWord
            (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x)) =
        bitReverseWord
          (bitReverseWord
            (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x)) := by
    simpa [foldBitReverseRouteWalk] using
      (foldBitReverseRoute_correct hN).1
        (bitReverseWord
          (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x))
  calc
    fiveForwardButterflyWordWalk hN middleBranch x =
        foldBitReverseRouteWalk hN
          (forwardButterflyWordWalkFull hN n (by omega) (middleBranch x)
            (foldBitReverseRouteWalk hN x)) := rfl
    _ = foldBitReverseRouteWalk hN
          (bitReverseWord
            (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x)) := by
      rw [hmid]
    _ = bitReverseWord
          (bitReverseWord
            (reverseButterflyWordWalk hN n (by omega) (middleBranch x) x)) := hqb
    _ = reverseButterflyWordWalk hN n (by omega) (middleBranch x) x :=
      bitReverseWord_involutive _

/-- A Beneš walk is computed by forward passes only: `fiveForwardButterflyFromBenesBranch` has the
same endpoint as `benesTwoStageWalk` with the same branch table. -/
theorem fiveForwardButterflyFromBenesBranch_eq_benesTwoStageWalk
    {n : ℕ} (hN : 0 < n) (branch : Fin (2 * n) → Bool) (x : Fin n → Bool) :
    fiveForwardButterflyFromBenesBranch hN branch x =
      benesTwoStageWalk hN (2 * n) (by omega) branch x := by
  let firstBranch : Fin n → Bool := fun i => branch ⟨i.1, by omega⟩
  let secondBranch : Fin n → Bool := fun i => branch ⟨n + i.1, by omega⟩
  let midpoint : Fin n → Bool :=
    forwardButterflyWordWalkFull hN n (by omega) firstBranch x
  have hfive := fiveForwardButterflyWordWalk_eq_reverseButterflyWordWalk
    hN (fun _ : Fin n → Bool => secondBranch) midpoint
  have hcast : midpoint = forwardButterflyWordWalk hN n (by omega) firstBranch x := by
    exact forwardButterflyWordWalkFull_eq_forwardButterflyWordWalk hN n
      (by omega) firstBranch x
  calc
    fiveForwardButterflyFromBenesBranch hN branch x =
        fiveForwardButterflyWordWalk hN
          (fun _ : Fin n → Bool => secondBranch) midpoint := by
      rfl
    _ = reverseButterflyWordWalk hN n (by omega) secondBranch midpoint := hfive
    _ = reverseButterflyWordWalk hN n (by omega) secondBranch
          (forwardButterflyWordWalk hN n (by omega) firstBranch x) := by
      rw [hcast]
    _ = benesTwoStageWalk hN (2 * n) (by omega) branch x := by
      symm
      simpa [benesTwoStageButterflyWalk, firstBranch, secondBranch] using
        (benesTwoStageWalk_eq_benesTwoStageButterflyWalk hN branch x)

end
end PCP.BGHSV04
