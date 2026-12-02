import Hardness.BhangaleKhot.Sparsify.Prob

namespace Hardness.BhangaleKhot.Sparsify

open scoped BigOperators

/-! ## Probability over uniform bit strings -/

/-- `Pr_{ρ ∈ {0,1}^n} [P ρ]`, by counting (`probU` on `Fin n → Bool`). -/
noncomputable def probBits (n : ℕ) (P : List Bool → Prop) : ℝ :=
  probU (fun r : Fin n → Bool => P (List.ofFn r))

theorem probBits_nonneg (n : ℕ) (P : List Bool → Prop) : 0 ≤ probBits n P := probU_nonneg _

theorem probBits_le_one (n : ℕ) (P : List Bool → Prop) : probBits n P ≤ 1 := probU_le_one _

theorem probBits_mono (n : ℕ) {P Q : List Bool → Prop} (h : ∀ ρ, P ρ → Q ρ) :
    probBits n P ≤ probBits n Q := probU_mono fun _ => h _

/-- `Pr[P] + Pr[¬P] = 1`. -/
theorem probBits_add_not (n : ℕ) (P : List Bool → Prop) :
    probBits n P + probBits n (fun ρ => ¬ P ρ) = 1 :=
  probU_add_not (fun r : Fin n → Bool => P (List.ofFn r))

/-- `Pr[P ∨ Q] ≤ Pr[P] + Pr[Q]` (union bound). -/
theorem probBits_or_le (n : ℕ) (P Q : List Bool → Prop) :
    probBits n (fun ρ => P ρ ∨ Q ρ) ≤ probBits n P + probBits n Q :=
  probU_or_le _ _

/-- With zero coins the probability is `1` or `0`. -/
theorem probBits_zero (P : List Bool → Prop) [Decidable (P [])] :
    probBits 0 P = if P [] then 1 else 0 := by
  classical
  unfold probBits
  rw [probU_eq]
  have hu : (Finset.univ : Finset (Fin 0 → Bool)) = {Fin.elim0} := by
    ext r; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i; exact i.elim0
  have hl : ∀ r : Fin 0 → Bool, List.ofFn r = [] := fun _ => List.ofFn_zero
  rw [hu, Finset.filter_singleton]
  simp only [hl]
  split_ifs <;> simp

/-- A positive-probability event has a witness. -/
theorem exists_of_probBits_pos {n : ℕ} {P : List Bool → Prop} (h : 0 < probBits n P) :
    ∃ ρ, ρ.length = n ∧ P ρ := by
  by_contra hne
  have : probBits n P ≤ 0 := by
    unfold probBits
    calc probU (fun r : Fin n → Bool => P (List.ofFn r)) ≤ probU (fun _ : Fin n → Bool => False) :=
          probU_mono fun r hr => hne ⟨_, List.length_ofFn, hr⟩
      _ = 0 := by unfold probU; simp
  linarith

end Hardness.BhangaleKhot.Sparsify
