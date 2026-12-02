import Games.BVY.Expander

/-!
# Comparing the two formulations of `λ`-expansion

`Games.BVY.HasVarianceContraction` and `Games.Fortification.HasSpectralContraction` both define
`λ`-expansion of a bipartite graph by a contraction inequality for mean-zero functions, rather than
by the second singular value of the normalized adjacency matrix.  They are not the same statement;
this file shows how they differ and how each implies the other.

## The two differences

1. **Normalization.**  `HasSpectralContraction` measures both sides with counting measure:
   `∑_x (push g x)² ≤ λ² ∑_w (g w)²`.  `HasVarianceContraction` normalizes each side by its own
   cardinality: `E_x (pull h x)² ≤ λ² E_w (h w)²`.  The two agree exactly when `|X| = |W|`,
   which is why `Games.Fortification.isFortifier_of_expander` assumes it.  Under it the
   translation is `flipK`: the same kernel read in the other direction, with `push` becoming
   `pull` (`push_flipK`, `pull_flipK`), and the transfer is `hasVarianceContraction_of_spectral`
   and its converse `hasSpectralContraction_of_variance`.

2. **Direction.**  A kernel and its transpose are different operators, but they have the same
   second singular value.  `transposeK` is the transpose (a walk kernel, by bi-regularity),
   `pull` along it is the adjoint of `pull` along the original (`mean_pull_mul`), and
   `hasVarianceContraction_transposeK_iff` shows that one contracts by `λ` iff the other does.
   This is the statement `σ₂(M) = σ₂(Mᵀ)`, proved here from the adjoint identity and
   Cauchy–Schwarz rather than from spectral theory:
   `‖Ph‖² = ⟨Ph, Ph⟩ = ⟨h, P*(Ph)⟩ ≤ ‖h‖ · λ‖Ph‖`.
-/

namespace Games.BVY

open Games Games.Fortification
open scoped BigOperators

noncomputable section

section Bridge

variable {A B : Type*} [Fintype A] [Fintype B] [Nonempty A] [Nonempty B]

/-! ## Reading a walk kernel in the other direction -/

/-- **The same bipartite graph, read from the other side.**  This is a walk kernel only when the
two sides have the same cardinality: a `WalkKernel A B` has row sums `1` and column sums
`|A|/|B|`, so transposing it gives row sums `|A|/|B|` where `1` is required. -/
def flipK (H : WalkKernel A B) (hcard : Fintype.card A = Fintype.card B) : WalkKernel B A where
  step := fun b a => H.step a b
  nonneg := fun b a => H.nonneg a b
  row_sum := fun b => by
    rw [H.col_sum b, hcard]
    exact div_self (by exact_mod_cast Fintype.card_ne_zero (α := B))
  col_sum := fun a => by
    rw [H.row_sum a, hcard]
    exact (div_self (by exact_mod_cast Fintype.card_ne_zero (α := B))).symm

omit [Nonempty A] in
@[simp] theorem flipK_step (H : WalkKernel A B) (hcard : Fintype.card A = Fintype.card B)
    (b : B) (a : A) : (flipK H hcard).step b a = H.step a b := rfl

omit [Nonempty A] in
/-- Pushing along the flipped kernel is pulling along the original. -/
theorem push_flipK (H : WalkKernel A B) (hcard : Fintype.card A = Fintype.card B) (h : B → ℝ) :
    (flipK H hcard).push h = pull H h := by
  funext a
  unfold WalkKernel.push pull
  exact Finset.sum_congr rfl fun b _ => by rw [flipK_step]; ring

omit [Nonempty A] in
/-- Pulling along the flipped kernel is pushing along the original. -/
theorem pull_flipK (H : WalkKernel A B) (hcard : Fintype.card A = Fintype.card B) (g : A → ℝ) :
    pull (flipK H hcard) g = H.push g := by
  funext b
  unfold WalkKernel.push pull
  exact Finset.sum_congr rfl fun a _ => by rw [flipK_step]; ring

/-! ## Counting measure versus normalized measure -/

/-- Mean-zero is the same as sum-zero. -/
theorem mean_eq_zero_iff (f : A → ℝ) : mean f = 0 ↔ (∑ a, f a) = 0 := by
  have hcard : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  rw [mean_eq_sum_div, div_eq_zero_iff]
  constructor
  · rintro (h | h)
    · exact h
    · exact absurd h (ne_of_gt hcard)
  · exact fun h => Or.inl h

/-- **`HasSpectralContraction` implies `HasVarianceContraction`** for the same graph read in the
other direction.  The `|A| = |B|` hypothesis is exactly the normalization mismatch: with it, the
counting-measure inequality and the normalized one are the same inequality divided by `|A|`. -/
theorem hasVarianceContraction_of_spectral (H : WalkKernel A B)
    (hcard : Fintype.card A = Fintype.card B) {lam : ℝ}
    (hsp : HasSpectralContraction H lam) :
    HasVarianceContraction (flipK H hcard) lam := by
  intro g hg
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hkey := hsp g ((mean_eq_zero_iff g).mp hg)
  rw [pull_flipK H hcard g, mean_eq_sum_div, mean_eq_sum_div, ← hcard, div_le_iff₀ hA]
  rw [show lam ^ 2 * ((∑ a, g a ^ 2) / (Fintype.card A : ℝ)) * (Fintype.card A : ℝ)
      = lam ^ 2 * ∑ a, g a ^ 2 from by field_simp]
  exact hkey

/-- The converse: the normalized inequality gives back the counting-measure one. -/
theorem hasSpectralContraction_of_variance (H : WalkKernel A B)
    (hcard : Fintype.card A = Fintype.card B) {lam : ℝ}
    (hc : HasVarianceContraction (flipK H hcard) lam) :
    HasSpectralContraction H lam := by
  intro g hg
  have hA : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  have hkey := hc g ((mean_eq_zero_iff g).mpr hg)
  rw [pull_flipK H hcard g, mean_eq_sum_div, mean_eq_sum_div, ← hcard, div_le_iff₀ hA] at hkey
  rw [show lam ^ 2 * ((∑ a, g a ^ 2) / (Fintype.card A : ℝ)) * (Fintype.card A : ℝ)
      = lam ^ 2 * ∑ a, g a ^ 2 from by field_simp] at hkey
  exact hkey

end Bridge

/-! ## The transpose, and `σ₂(M) = σ₂(Mᵀ)` -/

section Transpose

variable {X W : Type*} [Fintype X] [Fintype W] [Nonempty X] [Nonempty W]

/-- **The transposed walk kernel.**  Bi-regularity (`col_sum`) is exactly what makes the transpose
a walk kernel again, after rescaling by `|W|/|X|`. -/
def transposeK (H : WalkKernel X W) : WalkKernel W X where
  step := fun w x => H.step x w * ((Fintype.card W : ℝ) / (Fintype.card X : ℝ))
  nonneg := fun w x => mul_nonneg (H.nonneg x w) (by positivity)
  row_sum := fun w => by
    have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
    have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
    rw [← Finset.sum_mul, H.col_sum w]
    field_simp
  col_sum := fun x => by
    rw [← Finset.sum_mul, H.row_sum x, one_mul]

@[simp] theorem transposeK_step (H : WalkKernel X W) (w : W) (x : X) :
    (transposeK H).step w x = H.step x w * ((Fintype.card W : ℝ) / (Fintype.card X : ℝ)) := rfl

/-- Pulling along the transpose is the adjoint of pulling along the kernel. -/
theorem pull_transposeK (H : WalkKernel X W) (g : X → ℝ) (w : W) :
    pull (transposeK H) g w =
      ((Fintype.card W : ℝ) / (Fintype.card X : ℝ)) * ∑ x, H.step x w * g x := by
  unfold pull
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => by rw [transposeK_step]; ring

/-- **The adjoint identity**: with each side normalized by its own cardinality, `pull` along the
transpose is the adjoint of `pull`. -/
theorem mean_pull_mul (H : WalkKernel X W) (h : W → ℝ) (g : X → ℝ) :
    mean (fun x => pull H h x * g x) = mean (fun w => h w * pull (transposeK H) g w) := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  have hL : (∑ x, pull H h x * g x) = ∑ w, ∑ x, H.step x w * h w * g x := by
    unfold pull
    rw [show (∑ x, (∑ w, H.step x w * h w) * g x) = ∑ x, ∑ w, H.step x w * h w * g x from
      Finset.sum_congr rfl fun x _ => Finset.sum_mul _ _ _]
    exact Finset.sum_comm
  have hR : (∑ w, h w * pull (transposeK H) g w) =
      ((Fintype.card W : ℝ) / (Fintype.card X : ℝ)) * ∑ w, ∑ x, H.step x w * h w * g x := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun w _ => ?_
    have hin : (∑ x, H.step x w * h w * g x) = h w * ∑ x, H.step x w * g x := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun x _ => by ring
    rw [pull_transposeK, hin]
    ring
  rw [mean_eq_sum_div, mean_eq_sum_div, hL, hR]
  field_simp

/-- Cauchy–Schwarz for the uniform average. -/
theorem mean_mul_le {T : Type*} [Fintype T] [Nonempty T] (u v : T → ℝ) :
    mean (fun t => u t * v t) ≤
      Real.sqrt (mean (fun t => u t ^ 2)) * Real.sqrt (mean (fun t => v t ^ 2)) :=
  expect_mul_le _ u v

/-- The arithmetic step of `σ₂(M) = σ₂(Mᵀ)`: from `S ≤ √T·√U` and `U ≤ λ²S` conclude
`S ≤ λ²T`. -/
theorem le_sq_mul_of_sqrt_bound {S T U lam : ℝ} (hS : 0 ≤ S) (hT : 0 ≤ T)
    (hlam : 0 ≤ lam) (h1 : S ≤ Real.sqrt T * Real.sqrt U) (h2 : U ≤ lam ^ 2 * S) :
    S ≤ lam ^ 2 * T := by
  rcases eq_or_lt_of_le hS with h | hSpos
  · rw [← h]
    exact mul_nonneg (sq_nonneg lam) hT
  · have hsU : Real.sqrt U ≤ lam * Real.sqrt S := by
      calc Real.sqrt U ≤ Real.sqrt (lam ^ 2 * S) := Real.sqrt_le_sqrt h2
        _ = lam * Real.sqrt S := by
            rw [Real.sqrt_mul (sq_nonneg lam), Real.sqrt_sq hlam]
    have hsS : Real.sqrt S * Real.sqrt S = S := Real.mul_self_sqrt hS
    have hsT : Real.sqrt T * Real.sqrt T = T := Real.mul_self_sqrt hT
    have hsSpos : 0 < Real.sqrt S := Real.sqrt_pos.mpr hSpos
    have hstep : Real.sqrt T * Real.sqrt U ≤ Real.sqrt T * (lam * Real.sqrt S) :=
      mul_le_mul_of_nonneg_left hsU (Real.sqrt_nonneg T)
    have h3 : Real.sqrt S * Real.sqrt S ≤ (lam * Real.sqrt T) * Real.sqrt S := by
      rw [hsS]
      nlinarith [h1, hstep]
    have h4 : Real.sqrt S ≤ lam * Real.sqrt T :=
      le_of_mul_le_mul_right h3 hsSpos
    nlinarith [h4, hsS, hsT, Real.sqrt_nonneg S, Real.sqrt_nonneg T]

/-- **`σ₂(M) = σ₂(Mᵀ)`**: a kernel contracts mean-zero functions by `λ` as soon as its transpose
does.  Proved from the adjoint identity and Cauchy–Schwarz:
`‖Ph‖² = ⟨Ph, Ph⟩ = ⟨h, P*(Ph)⟩ ≤ ‖h‖·λ‖Ph‖`. -/
theorem hasVarianceContraction_transposeK (H : WalkKernel X W) {lam : ℝ} (hlam : 0 ≤ lam)
    (hc : HasVarianceContraction (transposeK H) lam) : HasVarianceContraction H lam := by
  intro h hh
  have hgmean : mean (pull H h) = 0 := by rw [mean_pull]; exact hh
  have hUS : mean (fun w => (pull (transposeK H) (pull H h) w) ^ 2) ≤
      lam ^ 2 * mean (fun x => (pull H h x) ^ 2) := hc (pull H h) hgmean
  have hSeq : mean (fun x => (pull H h x) ^ 2) =
      mean (fun w => h w * pull (transposeK H) (pull H h) w) := by
    rw [← mean_pull_mul H h (pull H h)]
    exact congrArg mean (funext fun x => by ring)
  have hCS : mean (fun w => h w * pull (transposeK H) (pull H h) w) ≤
      Real.sqrt (mean (fun w => h w ^ 2)) *
        Real.sqrt (mean (fun w => (pull (transposeK H) (pull H h) w) ^ 2)) :=
    mean_mul_le h _
  refine le_sq_mul_of_sqrt_bound (mean_nonneg fun _ => sq_nonneg _)
    (mean_nonneg fun _ => sq_nonneg _) hlam ?_ hUS
  rw [hSeq]
  exact hCS

omit [Nonempty X] [Nonempty W] in
/-- A walk kernel is determined by its step weights (the other fields are proofs). -/
theorem walkKernel_ext {K L : WalkKernel X W} (h : ∀ x w, K.step x w = L.step x w) : K = L := by
  cases K with
  | mk s hn hr hc =>
    cases L with
    | mk s' hn' hr' hc' =>
      have hs : s = s' := funext fun x => funext fun w => h x w
      subst hs
      rfl

/-- The transpose of the transpose is the original kernel. -/
theorem transposeK_transposeK (H : WalkKernel X W) : transposeK (transposeK H) = H := by
  have hX : (0 : ℝ) < (Fintype.card X : ℝ) := by exact_mod_cast Fintype.card_pos
  have hW : (0 : ℝ) < (Fintype.card W : ℝ) := by exact_mod_cast Fintype.card_pos
  refine walkKernel_ext fun x w => ?_
  show H.step x w * ((Fintype.card W : ℝ) / (Fintype.card X : ℝ)) *
    ((Fintype.card X : ℝ) / (Fintype.card W : ℝ)) = H.step x w
  field_simp

/-- Both directions: a kernel contracts by `λ` **iff** its transpose does. -/
theorem hasVarianceContraction_transposeK_iff (H : WalkKernel X W) {lam : ℝ} (hlam : 0 ≤ lam) :
    HasVarianceContraction (transposeK H) lam ↔ HasVarianceContraction H lam := by
  refine ⟨hasVarianceContraction_transposeK H hlam, fun hc => ?_⟩
  have := hasVarianceContraction_transposeK (transposeK H) hlam
  rw [transposeK_transposeK H] at this
  exact this hc

end Transpose

end

end Games.BVY
