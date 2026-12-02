import PCP.HarshaSudan.AroraSudan.Lemma31
import PCP.HarshaSudan.AroraSafra.Arithmetization

/-!
# Cube parameters for Arora–Sudan Lemma 31

The proof of Lemma 31 of Arora–Sudan, *Improved low-degree testing and its applications*, encodes a
decision circuit on `p` prover answers of `aa` bits each as an arithmetized Tseitin formula on a
cube (`cubeCircuit`, from `PCP.HarshaSudan.AroraSafra.Arithmetization`). This file chooses the cube
parameters: with `M ≈ log₂ aa`, `c = ⌈log₂ M⌉`, alphabet size `2^(c+1)` and tail dimension
`u = (z+6)⌊M/c⌋`, the cube has room for the prover tags, the answer bits and the Tseitin formula of
any circuit of size at most `(aa+2)^z` (`cubeCapacity_schedule`).
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open PCP.HarshaSudan.AroraSafra

/-- Cube capacity. Let `4 ≤ M` with `aa + 2 ≤ 2^M`, let `c = ⌈log₂ M⌉` with `c² ≤ M` and `p ≤ M`,
and put `k = 2^(c+1)` and `u = (z+6)⌊M/c⌋`. Then `p + 1 ≤ k`, `aa ≤ k^u` and
`tseitinBound (p * aa) ((aa+2)^z) ≤ k^u`: an alphabet of size `k` has room for the `p` prover
tags and one spare tag, and the `u`-coordinate tail has room for all `aa` answer-bit positions and
for the variables of the Tseitin formula of any decision circuit of size at most `(aa+2)^z`.

In the cube statements below the cube has dimension `u + 1`: the first coordinate is a prover tag
and the remaining `u` coordinates address the answer bits. -/
theorem cubeCapacity_schedule (p aa z M c : ℕ)
    (hAaM : aa + 2 ≤ 2 ^ M)
    (hcdef : Nat.clog 2 M = c)
    (hM4 : 4 ≤ M) (hsq : c ^ 2 ≤ M) (hpM : p ≤ M) :
    let k := 2 ^ (c + 1)
    let u := (z + 6) * (M / c)
    p + 1 ≤ k ∧ aa ≤ k ^ u ∧
      tseitinBound (p * aa) ((aa + 2) ^ z) ≤ k ^ u := by
  dsimp only
  have hcpos : 0 < c := by
    rw [← hcdef]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hmc : c ≤ M / c := (Nat.le_div_iff_mul_le hcpos).2 (by nlinarith)
  have hmod : M < c * (M / c) + c := by
    have hdiv := Nat.div_add_mod M c
    have hrem : M % c < c := Nat.mod_lt _ hcpos
    omega
  have hMexp : M ≤ (c + 1) * (M / c) := by nlinarith
  have hbase : aa + 2 ≤ (2 ^ (c + 1)) ^ (M / c) := by
    calc
      aa + 2 ≤ 2 ^ M := hAaM
      _ ≤ 2 ^ ((c + 1) * (M / c)) :=
        Nat.pow_le_pow_right (by norm_num) hMexp
      _ = (2 ^ (c + 1)) ^ (M / c) := by rw [pow_mul]
  have hpPow : p ≤ 2 ^ c := by
    calc
      p ≤ M := hpM
      _ ≤ 2 ^ c := by
        rw [← hcdef]
        exact Nat.le_pow_clog (b := 2) (by norm_num) M
  have htag : p + 1 ≤ 2 ^ (c + 1) := by
    rw [pow_succ]
    have hone : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  have hselfpow : ∀ n : ℕ, n ≤ 2 ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [pow_succ]
        have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
        omega
  have hpPowM : p ≤ 2 ^ M := hpM.trans (hselfpow M)
  have haaPowM : aa ≤ 2 ^ M := by omega
  have htwoPowM : 2 ≤ 2 ^ M := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ M := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpa : p * aa ≤ (2 ^ M) ^ 2 := by
    calc
      p * aa ≤ (2 ^ M) * (2 ^ M) := Nat.mul_le_mul hpPowM haaPowM
      _ = (2 ^ M) ^ 2 := by ring
  have hbasePos : 0 < 2 ^ M := by positivity
  have hinput : p * aa ≤ (2 ^ M) ^ (z + 2) :=
    hpa.trans (Nat.pow_le_pow_right hbasePos (by omega))
  have hsize : (aa + 2) ^ z ≤ (2 ^ M) ^ (z + 2) := by
    calc
      (aa + 2) ^ z ≤ (2 ^ M) ^ z := Nat.pow_le_pow_left hAaM z
      _ ≤ (2 ^ M) ^ (z + 2) := Nat.pow_le_pow_right hbasePos (by omega)
  have hfour : 4 ≤ (2 ^ M) ^ (z + 2) := by
    calc
      4 = 2 ^ 2 := by norm_num
      _ ≤ (2 ^ M) ^ 2 := Nat.pow_le_pow_left htwoPowM 2
      _ ≤ (2 ^ M) ^ (z + 2) := Nat.pow_le_pow_right hbasePos (by omega)
  have hnine : 9 ≤ (2 ^ M) ^ 4 := by
    calc
      9 ≤ 2 ^ 4 := by norm_num
      _ ≤ (2 ^ M) ^ 4 := Nat.pow_le_pow_left htwoPowM 4
  have htseitin :
      tseitinBound (p * aa) ((aa + 2) ^ z) ≤ (2 ^ M) ^ (z + 6) := by
    calc
      tseitinBound (p * aa) ((aa + 2) ^ z)
          ≤ 9 * (2 ^ M) ^ (z + 2) := by
            unfold tseitinBound
            nlinarith [hinput, hsize]
      _ ≤ (2 ^ M) ^ 4 * (2 ^ M) ^ (z + 2) :=
        Nat.mul_le_mul_right _ hnine
      _ = (2 ^ M) ^ (z + 6) := by
        rw [← pow_add]
        congr 1
        omega
  have hpowCapacity :
      (2 ^ M) ^ (z + 6) ≤
        (2 ^ (c + 1)) ^ ((z + 6) * (M / c)) := by
    calc
      (2 ^ M) ^ (z + 6)
          ≤ ((2 ^ (c + 1)) ^ (M / c)) ^ (z + 6) :=
        Nat.pow_le_pow_left (by
          exact (show 2 ^ M ≤ (2 ^ (c + 1)) ^ (M / c) from
            (Nat.pow_le_pow_right (by norm_num) hMexp).trans_eq (by rw [pow_mul]))) _
      _ = (2 ^ (c + 1)) ^ ((z + 6) * (M / c)) := by
        rw [← pow_mul]
        congr 1
        ring
  refine ⟨htag, ?_, ?_⟩
  · exact haaPowM.trans ((show 2 ^ M ≤ (2 ^ (c + 1)) ^ (M / c) from
      (Nat.pow_le_pow_right (by norm_num) hMexp).trans_eq (by rw [pow_mul])).trans
      (Nat.pow_le_pow_right (by positivity) (by
        have : M / c ≤ (z + 6) * (M / c) := by nlinarith
        exact this)))
  · exact htseitin.trans hpowCapacity

/-- If `0 < k ≤ |F|`, `p ≤ k` and `aa ≤ k^u`, there is a `k`-element subset `H ⊆ F` with
embeddings `Fin p ↪ H` (prover tags) and `Fin aa ↪ H^u` (answer-bit addresses). -/
theorem exists_cubeCarrier
    {F : Type} [Fintype F] [DecidableEq F]
    (k u p aa : ℕ) (hk : 0 < k) (hkF : k ≤ Fintype.card F)
    (hp : p ≤ k) (haa : aa ≤ k ^ u) :
    ∃ H : Finset F, H.Nonempty ∧ H.card = k ∧
      Nonempty (Fin p ↪ H) ∧ Nonempty (Fin aa ↪ Cube.Addr H u) := by
  obtain ⟨H, -, hHcard⟩ :=
    (Finset.univ : Finset F).exists_subset_card_eq (by simpa using hkF)
  have hH : H.Nonempty := Finset.card_pos.mp (by omega)
  have htag : Nonempty (Fin p ↪ H) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [hHcard] using hp
  have hcode : Nonempty (Fin aa ↪ Cube.Addr H u) := by
    apply Function.Embedding.nonempty_of_card_le
    simpa [card_addr, hHcard] using haa
  exact ⟨H, hH, hHcard, htag, hcode⟩


end AroraSudan
end
end PCP.HarshaSudan
