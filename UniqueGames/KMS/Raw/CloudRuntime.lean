import UniqueGames.KMS.Raw.CloudFold

/-!
# KMS: tape-free control of the cloud scan

This file runs the finite control of the cloud scan of `UniqueGames.KMS.Raw.CloudFold` without a
tape: the state is `RawCloudFoldState n` (a bounded pair cursor, three read/check phases and the
accumulated hit bit), and the cube bits are read directly from `A` and `B`. The main result,
`rawCloudFoldControlRun_initial_eq_rawCloudCompatible?`, says the control halts after
`3 · n² + 1` steps with hit bit `rawCloudCompatible? c A B`. The state space is finite, unlike
that of `rawCloudMicroScanStep`, whose states carry the list of remaining pairs.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

/-- One step of the tape-free cloud-scan control: `read` fetches `A` of the current left
coordinate, `checkRight` fetches `B` of the right coordinate, and `checkAccept` ORs the hit of the
current pair into `found` and advances the cursor; at cursor `n * n` the control halts. -/
def rawCloudFoldControlStep
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    RawCloudFoldState n → RawCloudFoldState n
  | .read index found =>
      if h : index.val < n * n then
        let pair := rawCloudFoldPairAt ⟨index.val, h⟩
        .checkRight index found (A pair.left)
      else
        .halted found
  | .checkRight index found leftBit =>
      if h : index.val < n * n then
        let pair := rawCloudFoldPairAt ⟨index.val, h⟩
        .checkAccept index found leftBit (B pair.right)
      else
        .halted found
  | .checkAccept index found leftBit rightBit =>
      if h : index.val < n * n then
        let pair := rawCloudFoldPairAt ⟨index.val, h⟩
        .read ⟨index.val + 1, by omega⟩
          (found || leftBit && rightBit && rawConstraintMapsAccepts? c pair.left pair.right)
      else
        .halted found
  | .halted found => .halted found

/-- `steps` iterations of `rawCloudFoldControlStep`. -/
def rawCloudFoldControlRun
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    ℕ → RawCloudFoldState n → RawCloudFoldState n
  | 0, state => state
  | steps + 1, state =>
      rawCloudFoldControlRun c A B steps
        (rawCloudFoldControlStep c A B state)

theorem rawCloudFoldControlRun_add
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) (a b : ℕ) (state : RawCloudFoldState n) :
    rawCloudFoldControlRun c A B (a + b) state =
      rawCloudFoldControlRun c A B b
        (rawCloudFoldControlRun c A B a state) := by
  induction a generalizing state with
  | zero => simp [rawCloudFoldControlRun]
  | succ a ih =>
      simpa [Nat.succ_add, rawCloudFoldControlRun] using
        ih (state := rawCloudFoldControlStep c A B state)

theorem rawCloudFoldControlRun_three_read
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n)
    (index : Fin (n * n + 1)) (hindex : index.val < n * n)
    (found : Bool) :
    rawCloudFoldControlRun c A B 3 (.read index found) =
      .read ⟨index.val + 1, by omega⟩
        (found || (A (rawCloudFoldPairAt ⟨index.val, hindex⟩).left &&
          B (rawCloudFoldPairAt ⟨index.val, hindex⟩).right &&
          rawConstraintMapsAccepts? c
            (rawCloudFoldPairAt ⟨index.val, hindex⟩).left
            (rawCloudFoldPairAt ⟨index.val, hindex⟩).right)) := by
  simp [rawCloudFoldControlRun, rawCloudFoldControlStep, hindex]

theorem rawCloudFoldControlRun_pairs
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n)
    (pairs : List (RawCloudScanPair n))
    (index : Fin (n * n + 1))
    (hindex : index.val + pairs.length ≤ n * n)
    (hpairs : ∀ (i : ℕ) (hi : i < pairs.length),
      rawCloudFoldPairAt ⟨index.val + i, by omega⟩ = pairs.get ⟨i, hi⟩)
    (found : Bool) :
    rawCloudFoldControlRun c A B (3 * pairs.length) (.read index found) =
      .read ⟨index.val + pairs.length, by omega⟩
        (found || pairs.any (rawCloudScanHit? c A B)) := by
  induction pairs generalizing index found with
  | nil =>
      have hindex' :
          (⟨index.val + 0, by omega⟩ : Fin (n * n + 1)) = index := by
        apply Fin.ext
        simp
      simp only [List.length_nil, Nat.mul_zero, List.any_nil, Bool.or_false,
        rawCloudFoldControlRun]
      rw [hindex']
  | cons pair pairs ih =>
      have hindex0 : index.val < n * n := by
        have h := hindex
        simp only [List.length_cons] at h
        omega
      have hindex' :
          (⟨index.val + 1, by omega⟩ : Fin (n * n + 1)).val + pairs.length ≤ n * n := by
        simp only
        have h := hindex
        simp only [List.length_cons] at h
        omega
      have hpairs' : ∀ (i : ℕ) (hi : i < pairs.length),
          rawCloudFoldPairAt
              ⟨(⟨index.val + 1, by omega⟩ : Fin (n * n + 1)).val + i, by omega⟩ =
            pairs.get ⟨i, hi⟩ := by
        intro i hi
        have h := hpairs (i + 1) (by simp only [List.length_cons]; omega)
        simpa [Nat.add_assoc, Nat.add_left_comm, Nat.add_comm] using h
      have hpair : rawCloudFoldPairAt ⟨index.val, hindex0⟩ = pair := by
        simpa using hpairs 0 (by simp)
      have hblock := rawCloudFoldControlRun_three_read c A B index hindex0 found
      rw [show 3 * (List.length (pair :: pairs)) = 3 + 3 * pairs.length by
        simp [Nat.mul_add, Nat.add_comm],
        rawCloudFoldControlRun_add, hblock, hpair]
      have hrec := ih (index := ⟨index.val + 1, by omega⟩)
        (found := found || rawCloudScanHit? c A B pair)
        hindex' hpairs'
      simpa [rawCloudScanHit?, Bool.or_assoc, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using hrec

/-- Started at cursor `0` with hit bit `false`, the tape-free control halts after
`3 * (rawCloudScanPairs n).length + 1` steps with hit bit `rawCloudCompatible? c A B`. -/
theorem rawCloudFoldControlRun_initial_eq_rawCloudCompatible?
    {n t : ℕ} (c : RawConstraintMaps n t)
    (A B : Boolean.BooleanCube n) :
    rawCloudFoldControlRun c A B
        (3 * (rawCloudScanPairs n).length + 1)
        (.read ⟨0, by omega⟩ false) =
      .halted (rawCloudCompatible? c A B) := by
  have hindex : (0 : ℕ) + (rawCloudScanPairs n).length ≤ n * n := by
    simp [rawCloudScanPairs_length]
  have hpairs : ∀ (i : ℕ) (hi : i < (rawCloudScanPairs n).length),
      rawCloudFoldPairAt ⟨0 + i, by omega⟩ = (rawCloudScanPairs n).get ⟨i, hi⟩ := by
    intro i hi
    simp [rawCloudFoldPairAt]
  rw [show 3 * (rawCloudScanPairs n).length + 1 =
      3 * (rawCloudScanPairs n).length + 1 by rfl,
    rawCloudFoldControlRun_add]
  have hrun := rawCloudFoldControlRun_pairs c A B
    (rawCloudScanPairs n) ⟨0, by omega⟩ (by simpa using hindex) hpairs false
  rw [hrun]
  simp [rawCloudFoldControlRun, rawCloudFoldControlStep,
    rawCloudScanPairs_length, rawCloudScanPairs_any_hit_eq_rawCloudCompatible?]

end ComputationalEncoding
end UniqueGames.KMS
