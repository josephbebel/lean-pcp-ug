import Hardness.BhangaleKhot.GMR.Dyadic
import Hardness.BhangaleKhot.GMR.GadgetQ

/-!
# GMR08 Lemma 5.2 / Corollary 5.4: the gadget exists

Lemma 5.2 of Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08):
for every `η > 0` and `t > 0` and every large enough `m` there is a weighted DAG on `[m]` with a
distribution over orderings that has uniform marginals and orients every edge forwards with
probability `≥ 1 - η`, while every `t`-ordering has value `≤ ½ + η`. This file assembles the
dyadic multiscale DAG and the shift distribution of `Hardness.BhangaleKhot.GMR.Dyadic` into a
rational gadget `GMRGadgetQ m η t` (`dyadicGadget`), proving `GMRGadgetExistsQ` and hence
`GMRGadgetExists`.
-/

noncomputable section

open scoped BigOperators

namespace Hardness.BhangaleKhot.GMR

open Finset

/-! ## The gadget -/

section Gadget

open BhangaleKhot.MaxAcyclic BhangaleKhot.Poly.Apps.MAS

/-- **The rational GMR gadget** on `Fin m` from the dyadic DAG of depth `K`, given
`2^K ≤ η m` and `t² (λ/K + 1/λ) ≤ η`. -/
def dyadicGadget {m : ℕ} {η : ℝ} {t K : ℕ} (ht : 0 < t) (hK1 : 0 < K) (hKm : 2 ^ K ≤ m)
    (hη : (2 : ℝ) ^ K ≤ η * m) {l : ℝ} (hl : 0 < l)
    (hval : (t : ℝ) ^ 2 * (l / K + 1 / l) ≤ η) : GMRGadgetQ m η t :=
  haveI : NeZero m := ⟨by have := Nat.one_le_two_pow (n := K); omega⟩
  { hw := fun p => rawQ K p.1 p.2 / (K * 2 ^ K / 2)
    hw_nonneg := fun p => div_nonneg (rawQ_nonneg _ _ _) (by positivity)
    hw_total := by
      have h := (dyadicGraph (m := m) K hKm hK1).weight_total
      have h' : ((∑ p : Fin m × Fin m, rawQ K p.1 p.2 / (K * 2 ^ K / 2) : ℚ) : ℝ) = 1 := by
        rw [← h]; push_cast; simp only [rawQ_cast]; rfl
      exact_mod_cast h'
    acyclic := ⟨fun a => a, fun p hp => by
      have : 0 < rawR K p.1 p.2 := by
        rw [← rawQ_cast]
        have : 0 < rawQ K p.1 p.2 := by
          by_contra hn
          have h0 : rawQ K p.1 p.2 = 0 := le_antisymm (not_lt.1 hn) (rawQ_nonneg _ _ _)
          rw [h0, zero_div] at hp
          exact lt_irrefl _ hp
        exact_mod_cast this
      exact (lt_of_rawR_pos this).1⟩
    dw := shiftW
    dw_nonneg := shiftW_nonneg
    dw_total := shiftW_total
    uniform := shiftW_uniform
    forward := fun p hp => by
      have hpos : 0 < rawR K p.1 p.2 := by
        rw [← rawQ_cast]
        have : 0 < rawQ K p.1 p.2 := by
          by_contra hn
          have h0 : rawQ K p.1 p.2 = 0 := le_antisymm (not_lt.1 hn) (rawQ_nonneg _ _ _)
          rw [h0, zero_div] at hp
          exact lt_irrefl _ hp
        exact_mod_cast this
      obtain ⟨hab, hb⟩ := lt_of_rawR_pos hpos
      have hab' : p.1 < p.2 := Fin.lt_def.2 hab
      refine le_trans ?_ (shift_forward hab')
      have hm : (0 : ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
      have hba : ((p.2 : ℕ) : ℝ) - (p.1 : ℕ) ≤ 2 ^ K := by
        have : ((p.2 : ℕ) : ℝ) < 2 ^ K := by exact_mod_cast hb
        have : (0 : ℝ) ≤ (p.1 : ℕ) := Nat.cast_nonneg _
        linarith
      have : ((p.2 : ℕ) - (p.1 : ℕ) : ℝ) / m ≤ η := by
        rw [div_le_iff₀ hm]; linarith
      linarith
    valT_le := valT_dyadic_le K hKm hK1 ht hl hval _
      (funext fun p => by simp only [Rat.cast_div, rawQ_cast]; push_cast; rfl) rfl rfl }

/-- The parameter arithmetic: `t² (λ/K + 1/λ) ≤ η` for `λ = 4t²/η`, `K ≥ 16 t⁴/η²`. -/
theorem param_ok {η : ℝ} (hη : 0 < η) {t : ℕ} (ht : 0 < t) {K : ℕ}
    (hK : 16 * (t : ℝ) ^ 4 / η ^ 2 ≤ K) :
    (t : ℝ) ^ 2 * ((4 * (t : ℝ) ^ 2 / η) / K + 1 / (4 * (t : ℝ) ^ 2 / η)) ≤ η := by
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  have hKp : (0 : ℝ) < K := lt_of_lt_of_le (by positivity) hK
  have h1 : (t : ℝ) ^ 2 * (1 / (4 * (t : ℝ) ^ 2 / η)) = η / 4 := by field_simp
  have h2 : (t : ℝ) ^ 2 * ((4 * (t : ℝ) ^ 2 / η) / K) ≤ η / 4 := by
    rw [div_le_iff₀ (by positivity : (0 : ℝ) < η ^ 2)] at hK
    rw [show (t : ℝ) ^ 2 * ((4 * (t : ℝ) ^ 2 / η) / K) = 4 * t ^ 4 / (η * K) by
      field_simp]
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  rw [mul_add]
  linarith

/-- **GMR08 Lemma 5.2 (Corollary 5.4), rational form**: for every `η > 0` and `t > 0`, every
sufficiently large `m` has a rational gadget `GMRGadgetQ m η t`. -/
theorem gmrGadgetExistsQ : GMRGadgetExistsQ := by
  intro η hη t ht
  set K : ℕ := ⌈16 * (t : ℝ) ^ 4 / η ^ 2⌉₊ + 1 with hKdef
  have hK1 : 0 < K := Nat.succ_pos _
  have hKge : 16 * (t : ℝ) ^ 4 / η ^ 2 ≤ K := by
    rw [hKdef]; push_cast
    linarith [Nat.le_ceil (16 * (t : ℝ) ^ 4 / η ^ 2)]
  refine ⟨⌈(2 : ℝ) ^ K / η⌉₊ + 2 ^ K, fun m hm => ?_⟩
  have hKm : 2 ^ K ≤ m := le_trans (Nat.le_add_left _ _) hm
  have hηm : (2 : ℝ) ^ K ≤ η * m := by
    have h1 : (2 : ℝ) ^ K / η ≤ m := by
      have := Nat.le_ceil ((2 : ℝ) ^ K / η)
      have h2 : ((⌈(2 : ℝ) ^ K / η⌉₊ : ℕ) : ℝ) ≤ m := by
        exact_mod_cast le_trans (Nat.le_add_right _ _) hm
      linarith
    rw [div_le_iff₀ hη] at h1
    linarith
  have htp : (0 : ℝ) < t := by exact_mod_cast ht
  exact ⟨dyadicGadget ht hK1 hKm hηm (by positivity) (param_ok hη ht hKge)⟩

/-- **GMR08 Lemma 5.2** (real form): for every `η > 0` and `t > 0`, every sufficiently large `m`
has a gadget `GMRGadget m η t`. -/
theorem gmrGadgetExists : BhangaleKhot.MaxAcyclic.GMRGadgetExists :=
  gmrGadgetExistsQ.toReal

end Gadget

end Hardness.BhangaleKhot.GMR
