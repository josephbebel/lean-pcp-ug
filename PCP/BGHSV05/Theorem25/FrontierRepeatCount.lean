import PCP.BGHSV05.Theorem25.SourceTail
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.Binary
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.FunProp
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.BigO.Constructible
import CslibFrontier.Foundations.Data.Nat.Log

/-! # Frontier arithmetic for the repeated source input -/

namespace PCP.BGHSV05

open Turing.MultiTapeTM

theorem computableInPolyTime_hatRepeatCount :
    ComputableInPolyTime (fun p : ℕ × ℕ => hatRepeatCount p.1 p.2)
      (encPair encNat encNat) encNat := by
  have ht : ComputableInPolyTime (Prod.fst : ℕ × ℕ → ℕ) (encPair encNat encNat) encNat := by
    fun_prop
  have hk : ComputableInPolyTime (Prod.snd : ℕ × ℕ → ℕ) (encPair encNat encNat) encNat := by
    fun_prop
  have hone : ComputableInPolyTime (fun _ : ℕ × ℕ => 1) (encPair encNat encNat) encNat := by
    fun_prop
  exact ComputableInPolyTime.binary_div'
    (ComputableInPolyTime.binary_sub' (ComputableInPolyTime.binary_add' ht hk) hone) hk

/-- Any fixed power of the binary size is paid for by a unary representation. -/
theorem source_log2_pow_linear (d : ℕ) : ∃ C : ℕ, ∀ n : ℕ,
    (n.log2 + 1) ^ d ≤ C * (n + 1) := by
  by_cases hd : d = 0
  · subst d
    exact ⟨1, fun n => by simp⟩
  refine ⟨d ^ d * 2 ^ d * 2, fun n => ?_⟩
  let k := n.log2 + 1
  have hlt : k < d * (k / d + 1) := by
    have hmod := Nat.mod_lt k (Nat.pos_of_ne_zero hd)
    have hdiv := Nat.mod_add_div k d
    rw [Nat.mul_add, Nat.mul_one]
    omega
  change k ^ d ≤ d ^ d * 2 ^ d * 2 * (n + 1)
  calc
    _ ≤ (d * (k / d + 1)) ^ d := Nat.pow_le_pow_left hlt.le _
    _ = d ^ d * (k / d + 1) ^ d := mul_pow ..
    _ ≤ d ^ d * (2 ^ (k / d + 1)) ^ d :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le _)
    _ = d ^ d * (2 ^ d * 2 ^ (k / d * d)) := by
      rw [← pow_mul, Nat.add_mul, Nat.one_mul, pow_add, mul_comm (2 ^ (k / d * d))]
    _ ≤ d ^ d * (2 ^ d * 2 ^ k) := Nat.mul_le_mul_left _
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (by decide) (Nat.div_mul_le_self _ _)))
    _ ≤ d ^ d * (2 ^ d * (2 * (n + 1))) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.two_pow_log2_succ_le n))
    _ = _ := by ring

/-- Compact arithmetic on two unary lengths has linear input cost when its
output length also fits that budget. -/
theorem computableInO_sourceBinaryArithmetic {β : Type} {f : ℕ × ℕ → β}
    {e : β ↪ List Bool} (hf : ComputableInPolyTime f (encPair encNat encNat) e)
    (hl : ∀ p, (e (f p)).length ≤ p.1 + p.2 + 1) :
    ComputableInO f (encPair encUnary encUnary) e
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  have hb (p : ℕ × ℕ) : (encPair encNat encNat p).length + 1 ≤
      5 * ((p.1 + p.2).log2 + 1) := by
    have hs (x : ℕ) (hx : x ≤ p.1 + p.2) : x.size ≤ (p.1 + p.2).log2 + 1 := by
      rw [Nat.log2_eq_log_two]
      exact Nat.size_le.mpr (hx.trans_lt
        (Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) (p.1 + p.2)))
    simp only [encPair_apply, List.length_append, length_frame, encNat_apply]
    have h1 := hs p.1 (Nat.le_add_right _ _)
    have h2 := hs p.2 (Nat.le_add_left _ _)
    rw [← Nat.size_eq_bits_len] at h1 h2
    omega
  have hbound (g : ℕ → ℕ) (hg : Cslib.PolynomiallyBounded g) : ∃ c : ℕ, ∀ p : ℕ × ℕ,
      g (encPair encNat encNat p).length ≤ c * (p.1 + p.2 + 1) := by
    obtain ⟨a, d, hp⟩ := Cslib.polynomiallyBounded_iff_le.mp hg
    obtain ⟨c, hc⟩ := source_log2_pow_linear d
    refine ⟨a * 5 ^ d * c, fun p => ?_⟩
    calc
      _ ≤ a * ((encPair encNat encNat p).length + 1) ^ d := hp _
      _ ≤ a * (5 * ((p.1 + p.2).log2 + 1)) ^ d :=
        Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (hb p) _)
      _ = (a * 5 ^ d) * ((p.1 + p.2).log2 + 1) ^ d := by rw [mul_pow, mul_assoc]
      _ ≤ (a * 5 ^ d) * (c * (p.1 + p.2 + 1)) := Nat.mul_le_mul_left _ (hc _)
      _ = _ := by ring
  obtain ⟨t, s, ht, hs, hf⟩ := hf
  obtain ⟨ct, hct⟩ := hbound t ht
  obtain ⟨cs, hcs⟩ := hbound s hs
  have hnative : ComputableInO f (encPair encNat encNat) e
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
    refine ⟨ct + cs + 1, hf.mono (fun p => (hct p).trans ?_) (fun p => (hcs p).trans ?_), ?_⟩
    · exact Nat.mul_le_mul_right _ (by omega)
    · exact Nat.mul_le_mul_right _ (by omega)
    · intro p
      exact (hl p).trans (by
        simpa only [Nat.one_mul] using Nat.mul_le_mul_right (p.1 + p.2 + 1)
          (show 1 ≤ ct + cs + 1 by omega))
  have hinput : ComputableInO (id : ℕ × ℕ → ℕ × ℕ) (encPair encUnary encUnary)
      (encPair encNat encNat) (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
    have hid := ComputableInO.id' (encMid := encPair encUnary encUnary)
    have ha := ComputableInO.unaryToNat.comp (ComputableInO.fst' hid)
    have hb := ComputableInO.unaryToNat.comp (ComputableInO.snd' hid)
    refine ((ha.prod hb).of_enc_eq fun _ => rfl).mono 5 ?_ ?_ <;>
      intro p <;> simp only [encPair_apply, List.length_append, length_frame, encUnary_apply,
        List.length_replicate] <;> omega
  refine (hnative.comp hinput).mono 2 ?_ ?_ <;> intro p <;> simp only [id_eq] <;> omega

theorem computableInO_sourceUnaryArithmetic {f : ℕ × ℕ → ℕ}
    (hf : ComputableInPolyTime f (encPair encNat encNat) encNat)
    (hl : ∀ p, f p ≤ p.1 + p.2) :
    ComputableInO f (encPair encUnary encUnary) encUnary
      (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  have hb := computableInO_sourceBinaryArithmetic hf fun p => by
    rw [encNat_apply, Nat.size_eq_bits_len]
    apply Nat.size_le.mpr
    exact ((hl p).trans (Nat.le_succ _)).trans_lt Nat.lt_two_pow_self
  have h := ComputableInO.natToUnary.comp hb
  exact h.mono 2 (fun p => by have := hl p; omega) (fun p => by have := hl p; omega)

theorem computableInO_hatRepeatCount :
    ComputableInO (fun p : ℕ × ℕ => hatRepeatCount p.1 p.2)
      (encPair encUnary encUnary) encUnary (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  apply computableInO_sourceUnaryArithmetic computableInPolyTime_hatRepeatCount
  intro p
  change (p.1 ⌈/⌉ p.2) ≤ p.1 + p.2
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_le_self _ _).trans (Nat.sub_le _ _)

theorem computableInO_hatRepeatLength :
    ComputableInO (fun p : ℕ × ℕ => hatRepeatCount p.1 p.2 * p.2)
      (encPair encUnary encUnary) encUnary (fun p => p.1 + p.2) (fun p => p.1 + p.2) := by
  have hk : ComputableInPolyTime (Prod.snd : ℕ × ℕ → ℕ) (encPair encNat encNat) encNat := by
    fun_prop
  apply computableInO_sourceUnaryArithmetic
    (ComputableInPolyTime.binary_mul.comp (computableInPolyTime_hatRepeatCount.prod hk))
  intro p
  change (p.1 ⌈/⌉ p.2) * p.2 ≤ p.1 + p.2
  rw [Nat.ceilDiv_eq_add_pred_div]
  exact (Nat.div_mul_le_self _ _).trans (Nat.sub_le _ _)

end PCP.BGHSV05
