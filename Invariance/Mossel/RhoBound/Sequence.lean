import Invariance.Mossel.GaussianThreshold.Bounds

/-!
# The recursive `B_k(ρ, μ)` sequence from Lemma 5.4

In the proof of Lemma 5.4, Mossel defines
`B_k(ρ, μ)` by iterating the two-function Gaussian threshold
`B_{i+1} = StabThrmax_ρ(μ, B_i)`.  This file names that sequence and proves the
basic facts used before the asymptotic Gaussian-tail estimates enter: it agrees
with the repeated-parameter list form, stays in `[0,1]`, and is nonincreasing.
-/

namespace Invariance.Mossel
open Gaussian

noncomputable section

/-- The sequence `B_0 = μ`, `B_{n+1} = StabThrmax_ρ(μ, B_n)` from the proof of Mossel's
Lemma 5.4. -/
def rhoBoundSequence (ρ μ : ℝ) : ℕ → ℝ
  | 0 => μ
  | n + 1 => stabThrMax₂ ρ μ (rhoBoundSequence ρ μ n)

@[simp] theorem rhoBoundSequence_zero (ρ μ : ℝ) :
    rhoBoundSequence ρ μ 0 = μ := by
  rfl

@[simp] theorem rhoBoundSequence_succ (ρ μ : ℝ) (n : ℕ) :
    rhoBoundSequence ρ μ (n + 1) =
      stabThrMax₂ ρ μ (rhoBoundSequence ρ μ n) := by
  rfl

/--
The named sequence is exactly the recursive list threshold with `n` copies of
`ρ` and `n+1` copies of `μ`.
-/
theorem rhoBoundSequence_eq_stabThrMaxList_replicate
    (ρ μ : ℝ) :
    ∀ n : ℕ,
      rhoBoundSequence ρ μ n =
        stabThrMaxList (List.replicate n ρ) (List.replicate (n + 1) μ)
  | 0 => by
      rfl
  | n + 1 => by
      rw [rhoBoundSequence_succ]
      rw [rhoBoundSequence_eq_stabThrMaxList_replicate ρ μ n]
      change
        stabThrMax₂ ρ μ
            (stabThrMaxList (List.replicate n ρ) (List.replicate (n + 1) μ))
          =
        stabThrMaxList (ρ :: List.replicate n ρ)
          (μ :: List.replicate (n + 1) μ)
      rfl

/-- `B_k(ρ, μ)` remains a probability when the parameters are in range. -/
theorem rhoBoundSequence_mem_Icc
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hμ : 0 ≤ μ ∧ μ ≤ 1) :
    ∀ n : ℕ, 0 ≤ rhoBoundSequence ρ μ n ∧ rhoBoundSequence ρ μ n ≤ 1
  | 0 => by
      simpa using hμ
  | n + 1 => by
      have hn := rhoBoundSequence_mem_Icc hρ hμ n
      exact stabThrMax₂_mem_Icc hρ hμ hn

/-- The recursive sequence is nonincreasing: `B_{n+1} ≤ B_n`. -/
theorem rhoBoundSequence_succ_le_self
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (n : ℕ) :
    rhoBoundSequence ρ μ (n + 1) ≤ rhoBoundSequence ρ μ n := by
  have hn := rhoBoundSequence_mem_Icc hρ hμ n
  have hJ := borellJ_range μ (rhoBoundSequence ρ μ n) ρ hμ hn hρ
  calc
    rhoBoundSequence ρ μ (n + 1)
        = borellJ μ (rhoBoundSequence ρ μ n) ρ := by
        rfl
    _ ≤ min μ (rhoBoundSequence ρ μ n) := hJ.2
    _ ≤ rhoBoundSequence ρ μ n := min_le_right μ (rhoBoundSequence ρ μ n)

/-- Every term is bounded by the initial mass `μ`. -/
theorem rhoBoundSequence_le_mu
    {ρ μ : ℝ} (hρ : 0 < ρ ∧ ρ < 1) (hμ : 0 ≤ μ ∧ μ ≤ 1) :
    ∀ n : ℕ, rhoBoundSequence ρ μ n ≤ μ
  | 0 => by
      simp
  | n + 1 => by
      exact (rhoBoundSequence_succ_le_self hρ hμ n).trans
        (rhoBoundSequence_le_mu hρ hμ n)

end

end Invariance.Mossel
