import UniqueGames.KMS.Encoding.ReductionOutput

/-!
# Length bounds for the transitive-game target encoding

The encoded output of the KMS reduction is the complete ordered `V × V` table of edge
constraints, preceded by the three sizes in unary (`TransitiveGame.encode`). This file bounds the
length of this encoding in terms of the sizes, and then in terms of the source parameters
(`kmsMapOfCopyCountEncoding_length_le`). The bounds are about the encoded word only; they say
nothing about the machine that computes it.
-/

namespace UniqueGames.KMS
namespace ComputationalEncoding

open DKKMS
open TransitiveGame
open Reduction

noncomputable section

/-! ## Bounds for the nested list encoding -/

theorem encodeBlobs_length_le
    (xs : List (List Bool)) (B : ℕ)
    (hB : ∀ x ∈ xs, x.length ≤ B) :
    (encodeBlobs xs).length ≤ xs.length * (2 * B + 2) := by
  induction xs with
  | nil => simp [encodeBlobs]
  | cons x xs ih =>
      rw [encodeBlobs, wirePair_length]
      have hx : x.length ≤ B := hB x (by simp)
      have htail : ∀ y ∈ xs, y.length ≤ B := by
        intro y hy
        exact hB y (by simp [hy])
      have hi := ih htail
      calc
        2 * x.length + 2 + (encodeBlobs xs).length ≤
            2 * B + 2 + (encodeBlobs xs).length := by omega
        _ ≤ 2 * B + 2 + xs.length * (2 * B + 2) :=
          Nat.add_le_add_left hi _
        _ = (x :: xs).length * (2 * B + 2) := by
          simp [Nat.succ_mul]
          ring

theorem encodeFinFun_length_le
    {m n : ℕ} (f : Fin m → Fin n) :
    (encodeFinFun f).length ≤ m * (2 * n + 2) := by
  unfold encodeFinFun encodeNats
  have h := encodeBlobs_length_le
    (List.map DKKMS.unary (List.ofFn (fun i : Fin m => (f i).val))) n
    (by
      intro x hx
      rcases (List.mem_map.mp hx) with ⟨a, ha, rfl⟩
      rcases (List.mem_ofFn.mp ha) with ⟨i, hi⟩
      subst a
      simp only [length_unary]
      exact Nat.le_of_lt (f i).isLt)
  simpa [List.length_map, List.length_ofFn] using h

/-! ## One edge-table entry -/

/-- A uniform bound on the encoding length of an optional constraint with alphabet size `n` and
quotient size `t` (`encodeOptConstraint_length_le`). -/
def constraintWireBound (n t : ℕ) : ℕ :=
  8 + 3 * (n * (2 * max n t + 2))

theorem encodeOptConstraint_length_le
    {n t : ℕ} (c : Option (Constraint n t)) :
    (encodeOptConstraint c).length ≤ constraintWireBound n t := by
  cases c with
  | none =>
      simp [encodeOptConstraint]
      dsimp [constraintWireBound]
      omega
  | some c =>
      cases c with
      | oneToOne σ =>
          have hσ := encodeFinFun_length_le (f := fun i => σ i)
          have hM : 2 * n + 2 ≤ 2 * max n t + 2 := by omega
          have hσ' : (encodeFinFun (fun i => σ i)).length ≤
              n * (2 * max n t + 2) := by
            exact hσ.trans (Nat.mul_le_mul_left n hM)
          simp only [encodeOptConstraint, wirePair_length, List.length_cons,
            List.length_nil]
          change 4 + (encodeFinFun (fun i => σ i)).length ≤ constraintWireBound n t
          dsimp [constraintWireBound]
          omega
      | twoToTwo π₁ π₂ =>
          have h1 := encodeFinFun_length_le (f := fun i => π₁ i)
          have h2 := encodeFinFun_length_le (f := fun i => π₂ i)
          have hM : 2 * t + 2 ≤ 2 * max n t + 2 := by omega
          have h1' : (encodeFinFun (fun i => π₁ i)).length ≤
              n * (2 * max n t + 2) := by
            exact h1.trans (Nat.mul_le_mul_left n hM)
          have h2' : (encodeFinFun (fun i => π₂ i)).length ≤
              n * (2 * max n t + 2) := by
            exact h2.trans (Nat.mul_le_mul_left n hM)
          simp only [encodeOptConstraint, wirePair_length, List.length_cons,
            List.length_nil]
          change 6 + (2 * (encodeFinFun (fun i => π₁ i)).length + 2 +
            (encodeFinFun (fun i => π₂ i)).length) ≤ constraintWireBound n t
          dsimp [constraintWireBound]
          omega

/-! ## The complete target table and its outer encoding -/

theorem TransitiveGame.edgeTableBits_length_le
    (G : TransitiveGame.BundledGame) :
    (TransitiveGame.edgeTableBits G).length ≤
      (G.vertexCard * G.vertexCard) *
        (2 * constraintWireBound G.alphabetCard G.quotientCard + 2) := by
  unfold TransitiveGame.edgeTableBits
  have h := encodeBlobs_length_le
    (List.ofFn fun i : Fin (G.vertexCard * G.vertexCard) =>
      encodeOptConstraint
        (G.game.edge (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2))
    (constraintWireBound G.alphabetCard G.quotientCard)
    (by
      intro x hx
      rcases List.mem_ofFn.mp hx with ⟨i, rfl⟩
      exact encodeOptConstraint_length_le _)
  simpa [List.length_ofFn] using h

/-- The length of `TransitiveGame.encode G` is at most twice the three sizes, plus `V²` times the
per-entry bound, plus a constant. -/
theorem TransitiveGame.encode_length_le
    (G : TransitiveGame.BundledGame) :
    (TransitiveGame.encode G).length ≤
      2 * G.vertexCard + 2 * G.alphabetCard + 2 * G.quotientCard +
        (G.vertexCard * G.vertexCard) *
          (2 * constraintWireBound G.alphabetCard G.quotientCard + 2) + 6 := by
  rw [TransitiveGame.encode]
  repeat' rw [wirePair_length]
  simp only [DKKMS.length_unary]
  have htable := TransitiveGame.edgeTableBits_length_le G
  omega

/-! ## The copied reduction target -/

theorem constraintWireBound_mono
    {n n' t t' : ℕ} (hn : n ≤ n') (ht : t ≤ t') :
    constraintWireBound n t ≤ constraintWireBound n' t' := by
  dsimp [constraintWireBound]
  have hmax : max n t ≤ max n' t' := by
    exact max_le (le_trans hn (le_max_left _ _)) (le_trans ht (le_max_right _ _))
  have hfactor : 2 * max n t + 2 ≤ 2 * max n' t' + 2 := by omega
  have hmul : n * (2 * max n t + 2) ≤ n' * (2 * max n' t' + 2) := by
    exact Nat.mul_le_mul hn hfactor
  omega

/-- A bound, in terms of the reduction parameters `m₀ ell k` and the source size `n`, on the
length of the encoded output of the KMS map: the bound of `TransitiveGame.encode_length_le` with
`kmsGameSizeBound` vertices, alphabet size `2 ^ ell` and quotient size `2 ^ (ell - 1)`. -/
def kmsTargetEncodingLengthBound (m₀ ell k n : ℕ) : ℕ :=
  2 * kmsGameSizeBound m₀ ell k n +
    2 * (2 ^ ell) + 2 * (2 ^ (ell - 1)) +
      (kmsGameSizeBound m₀ ell k n) ^ 2 *
        (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) + 6

/-- The encoded output of the KMS map on a source `I` has length at most
`kmsTargetEncodingLengthBound m₀ ell k I.m`. -/
theorem kmsMapOfCopyCountEncoding_length_le
    {m₀ ell k : ℕ} (hell : 1 ≤ ell) (I : BundledThreeLin) :
    (kmsMapOfCopyCountEncoding (m₀ := m₀) (ell := ell) (k := k) hell I).length ≤
      kmsTargetEncodingLengthBound m₀ ell k I.m := by
  rw [kmsMapOfCopyCountEncoding_eq_encode]
  by_cases hI : Reduction.RegularNonempty I
  · have hV := kmsMap_vertexCard_le_sizeBound
      (m₀ := m₀) (ell := ell) (k := k) hell I
    have hA :
        (kmsMap_of_copyCount m₀ ell k hell I).alphabetCard = 2 ^ ell := by
      simp [kmsMap_of_copyCount, hI, TransitiveGame.bundleGame]
    have hT :
        (kmsMap_of_copyCount m₀ ell k hell I).quotientCard = 2 ^ (ell - 1) := by
      simp [kmsMap_of_copyCount, hI, TransitiveGame.bundleGame]
    have henc := TransitiveGame.encode_length_le
      (kmsMap_of_copyCount m₀ ell k hell I)
    rw [hA, hT] at henc
    calc
      (TransitiveGame.encode (kmsMap_of_copyCount m₀ ell k hell I)).length ≤
          2 * (kmsMap_of_copyCount m₀ ell k hell I).vertexCard +
            2 * (2 ^ ell) + 2 * (2 ^ (ell - 1)) +
            ((kmsMap_of_copyCount m₀ ell k hell I).vertexCard *
              (kmsMap_of_copyCount m₀ ell k hell I).vertexCard) *
              (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) + 6 := henc
      _ ≤ kmsTargetEncodingLengthBound m₀ ell k I.m := by
        dsimp [kmsTargetEncodingLengthBound]
        have hVprod :
            (kmsMap_of_copyCount m₀ ell k hell I).vertexCard *
                (kmsMap_of_copyCount m₀ ell k hell I).vertexCard ≤
              kmsGameSizeBound m₀ ell k I.m * kmsGameSizeBound m₀ ell k I.m := by
          exact Nat.mul_le_mul hV hV
        have hC :
            ((kmsMap_of_copyCount m₀ ell k hell I).vertexCard *
              (kmsMap_of_copyCount m₀ ell k hell I).vertexCard) *
                (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) ≤
              (kmsGameSizeBound m₀ ell k I.m) ^ 2 *
                (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) := by
          calc
            _ ≤ (kmsGameSizeBound m₀ ell k I.m *
                kmsGameSizeBound m₀ ell k I.m) *
                (2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2) :=
              Nat.mul_le_mul_right _ hVprod
            _ = _ := by simp [Nat.pow_two]
        omega
  · have hmap :
        kmsMap_of_copyCount m₀ ell k hell I = trivialBundledGame := by
      have hI' : ¬ (I.inst.IsRegular ∧ 0 < I.m) := by
        simpa [Reduction.RegularNonempty] using hI
      unfold kmsMap_of_copyCount
      split
      · next h => exact (hI' h).elim
      · next h => rfl
    rw [hmap]
    have henc := TransitiveGame.encode_length_le trivialBundledGame
    calc
      (TransitiveGame.encode trivialBundledGame).length ≤
          2 * trivialBundledGame.vertexCard + 2 * trivialBundledGame.alphabetCard +
            2 * trivialBundledGame.quotientCard +
            (trivialBundledGame.vertexCard * trivialBundledGame.vertexCard) *
              (2 * constraintWireBound trivialBundledGame.alphabetCard
                trivialBundledGame.quotientCard + 2) + 6 := henc
      _ ≤ kmsTargetEncodingLengthBound m₀ ell k I.m := by
        dsimp [trivialBundledGame]
        dsimp [kmsTargetEncodingLengthBound]
        have hS : 1 ≤ kmsGameSizeBound m₀ ell k I.m := by
          dsimp [kmsGameSizeBound]
          omega
        have hEll : 1 ≤ 2 ^ ell := Nat.one_le_pow ell 2 (by norm_num)
        have hQuot : 1 ≤ 2 ^ (ell - 1) :=
          Nat.one_le_pow (ell - 1) 2 (by norm_num)
        have hC :
            constraintWireBound 1 1 ≤
              constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) := by
          dsimp [constraintWireBound]
          have hmax : 1 ≤ max (2 ^ ell) (2 ^ (ell - 1)) :=
            le_trans hEll (le_max_left _ _)
          have hfactor : 2 * max 1 1 + 2 ≤
              2 * max (2 ^ ell) (2 ^ (ell - 1)) + 2 := by omega
          have hmul : 1 * (2 * max 1 1 + 2) ≤
              (2 ^ ell) * (2 * max (2 ^ ell) (2 ^ (ell - 1)) + 2) := by
            exact Nat.mul_le_mul (by omega) hfactor
          omega
        have hfactor :
            2 * constraintWireBound 1 1 + 2 ≤
              2 * constraintWireBound (2 ^ ell) (2 ^ (ell - 1)) + 2 := by
          omega
        have hS2 : 1 ≤ (kmsGameSizeBound m₀ ell k I.m) ^ 2 := by
          have hSpos : 0 < kmsGameSizeBound m₀ ell k I.m :=
            lt_of_lt_of_le Nat.zero_lt_one hS
          exact Nat.one_le_pow 2 _ hSpos
        have hprod := Nat.mul_le_mul hS2 hfactor
        omega

end
end ComputationalEncoding
end UniqueGames.KMS
