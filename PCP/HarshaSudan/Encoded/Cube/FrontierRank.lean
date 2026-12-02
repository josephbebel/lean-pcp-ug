import PCP.HarshaSudan.Encoded.PrimeField.FrontierPolynomial

namespace PCP.HarshaSudan

/-- The rank `∑_{i < mv} dᵢ · k^i` of block `block` of a cube point given by its rank `rank`,
where `dᵢ` is digit `mv · block + i` of `rank` in base `k`, with each power `k^i` capped at `cap`.
Block `0` is the clause address and block `j + 1` the `j`-th variable address. -/
def cubeRankBlockValue (k mv block rank cap : ℕ) : ℕ :=
  ∑ i ∈ Finset.range mv,
    ((rank / k^(mv*block+i))%k)*min (k^i) cap

theorem cubeRankBlockValue_le (k mv block rank cap : ℕ) :
    cubeRankBlockValue k mv block rank cap ≤ mv * (rank * cap) := by
  unfold cubeRankBlockValue
  calc
    _ ≤ ∑ i ∈ Finset.range mv, rank * cap := by
      apply Finset.sum_le_sum
      intro i _
      exact Nat.mul_le_mul ((Nat.mod_le _ _).trans (Nat.div_le_self _ _)) (min_le_right _ _)
    _ = _ := by simp

open Turing.MultiTapeTM Turing.MultiTapeTM.ComputableInPolyTime in
theorem cubeRankBlockValue_computableInPolyTime {α : Type} {enc : α ↪ List Bool}
    {k mv block rank cap : α → ℕ}
    (hk : ComputableInPolyTime k enc encNat)
    (hm : ComputableInPolyTime mv enc Turing.MultiTapeTM.encUnary)
    (hb : ComputableInPolyTime block enc Turing.MultiTapeTM.encUnary)
    (hr : ComputableInPolyTime rank enc encNat)
    (hc : ComputableInPolyTime cap enc encNat) :
    ComputableInPolyTime (fun a => cubeRankBlockValue (k a) (mv a) (block a) (rank a) (cap a))
      enc encNat := by
  have ha := fst enc Turing.MultiTapeTM.encUnary
  have hi := snd enc Turing.MultiTapeTM.encUnary
  have hbase := hk.comp ha
  have he := unary_add' (unary_mul' (hm.comp ha) (hb.comp ha)) hi
  have hdigit := binary_mod' (binary_div' (hr.comp ha) (binary_pow' hbase he)) hbase
  have hpower := binary_min' (binary_pow' hbase hi) (hc.comp ha)
  have ht : ComputableInPolyTime (fun p : α × ℕ =>
      (rank p.1 / k p.1 ^ (mv p.1 * block p.1 + p.2) % k p.1) *
        min (k p.1 ^ p.2) (cap p.1))
      (Turing.MultiTapeTM.encPair enc Turing.MultiTapeTM.encUnary) encNat := by
    simpa only [Function.comp_def] using binary_mul' hdigit hpower
  have hbound := binary_add'
    (binary_mul' (unary_to_binary.comp hm) (binary_mul' hr hc)) (const 1)
  apply (primeSum_computableInPolyTime hbound hm
    (term := fun a i => (rank a / k a ^ (mv a * block a + i) % k a) *
      min (k a ^ i) (cap a)) ht).of_enc_eq
  intro a
  have hsum : cubeRankBlockValue (k a) (mv a) (block a) (rank a) (cap a) ≤
      mv a * (rank a * cap a) := cubeRankBlockValue_le _ _ _ _ _
  have hlt' : cubeRankBlockValue (k a) (mv a) (block a) (rank a) (cap a) <
      max 2 (mv a * (rank a * cap a) + 1) :=
    (Nat.lt_succ_of_le hsum).trans_le (le_max_right _ _)
  change encNat (cubeRankBlockValue (k a) (mv a) (block a) (rank a) (cap a)) =
    encNat (cubeRankBlockValue (k a) (mv a) (block a) (rank a) (cap a) %
      max 2 (mv a * (rank a * cap a) + 1))
  rw [Nat.mod_eq_of_lt hlt']

end PCP.HarshaSudan
