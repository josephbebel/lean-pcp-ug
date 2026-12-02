import UniqueGames.KhotODonnell.Analytic.Level1
import UniqueGames.KhotODonnell.Analytic.Coefficients

/-!
# The quadratic form of the negative probability operator `A_ε`

This file develops the operator `A_ε` of Khot–O'Donnell, *SDP gaps and UGC-hardness for
Max-Cut-Gain*, §5.4 (the theorem relating the Davie–Reeds operator `R_{1-ε}` to Max-Cut-Gain),
on the Boolean cube.  Since `A_ε = -(p · T_1 + (1-p) · T_{-1/2})` is diagonal in the Fourier basis
with eigenvalues `koCoeff eps d` (see `UniqueGames.KhotODonnell.Analytic.Coefficients`), its
quadratic form is

  `⟨f, A_ε g⟩ = ∑_S c_{|S|} · f̂(S) · ĝ(S)`.

We take that expansion as the definition of `koForm` and derive everything from it.  The
identification with the kernel `-(p·T_1 + (1-p)·T_{-1/2})`, which is what makes the reduction
produce a Max-Cut instance, is `sum_sum_koKernel_mul` in `UniqueGames.KhotODonnell.Analytic.Kernel`.

## Main results

* `koForm_chi_chi`   — `⟨χ_S, A_ε χ_T⟩ = if S = T then c_{|S|} else 0`.  The vanishing
  off-diagonal is what lets completeness survive an outer unique game of value only `1/2`
  (`UniqueGames.DKKMS.UGHalfStatement`), and it is why the reduction needs no folding.
* `koGain_dictator` — `⟨χ_i, A_ε χ_i⟩ = ε`: dictators achieve gain exactly `ε`.
* `koGain_le_eps`   — `⟨f, A_ε f⟩ ≤ ε` for every `f` with `|f| ≤ 1` (for `0 ≤ ε < 1/3`):
  dictators are optimal.  This is the `A_ε` counterpart of the completeness bound of the cube
  Long Code theorem of §5.3.
* `koGain_le` / `le_koGain` — the two-sided bound in the proof of the theorem of §5.4, in
  pointwise rather than supremum form:
  `ε·L₁(f) - R(f) ≤ ⟨f, A_ε f⟩ ≤ ε·L₁(f) - (1/4 - 3ε/4)·R(f)`,
  where `L₁` is the level-1 Fourier weight and `R` everything else.  Compare the identity
  `⟨f, R_{1-ε} f⟩ = ε·L₁(f) - (1-ε)·R(f)` of §5.1: the two operators differ only in the constant
  penalizing the non-linear part.
-/

namespace UniqueGames.KhotODonnell

open Boolean.Cube

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Fourier coefficients of characters -/

/-- Characters have a single Fourier coefficient. -/
lemma fhat_chi (S T : Finset ι) : fhat (χ S) T = if S = T then (1 : ℝ) else 0 := by
  simp [fhat, ip, χ_orthonormal]

/-! ## The quadratic form -/

/-- The bilinear form `⟨f, A_ε g⟩ = ∑_S c_{|S|} f̂(S) ĝ(S)` of the negative probability operator
`A_ε = -(p·T_1 + (1-p)·T_{-1/2})`. -/
def koForm (eps : ℝ) (f g : Ω ι → ℝ) : ℝ :=
  ∑ S : Finset ι, koCoeff eps S.card * fhat f S * fhat g S

/-- The gain `⟨f, A_ε f⟩`.  For the Max-Cut instance built from `A_ε` this is exactly the
advantage of the cut `f` over `1/2`; see `UniqueGames.KhotODonnell.CutInstance`. -/
def koGain (eps : ℝ) (f : Ω ι → ℝ) : ℝ := koForm eps f f

lemma koForm_comm (eps : ℝ) (f g : Ω ι → ℝ) : koForm eps f g = koForm eps g f :=
  Finset.sum_congr rfl fun S _ => by ring

/-- The off-diagonal vanishes: `⟨χ_S, A_ε χ_T⟩ = 0` for `S ≠ T`.

This is the structural fact the completeness half of the reduction rests on.  When the outer
unique game is only half-satisfied, the "cloud" function at a vertex is an average of *different*
dictators; because distinct dictators are `A_ε`-orthogonal, the cross terms contribute nothing
instead of contributing negatively, and the gain stays positive. -/
lemma koForm_chi_chi (eps : ℝ) (S T : Finset ι) :
    koForm eps (χ S) (χ T) = if S = T then koCoeff eps S.card else 0 := by
  classical
  simp only [koForm, fhat_chi]
  rw [Finset.sum_eq_single S]
  · by_cases h : S = T
    · simp [h]
    · simp [h, Ne.symm h]
  · intro U _ hU
    simp [Ne.symm hU]
  · intro hS
    exact absurd (Finset.mem_univ S) hS

/-- Dictators achieve gain exactly `ε`. -/
@[simp] lemma koGain_dictator (eps : ℝ) (i : ι) :
    koGain eps (χ ({i} : Finset ι)) = eps := by
  simp [koGain, koForm_chi_chi, Finset.card_singleton]

/-! ## Level-1 weight and the two-sided bound -/

/-- The level-1 Fourier weight `L₁(f) = ∑ᵢ f̂(i)²`, the paper's `‖P₁f‖₂²`. -/
def lvl1 (f : Ω ι → ℝ) : ℝ := ∑ i : ι, fhat f ({i} : Finset ι) ^ 2

/-- Everything above level 1: `R(f) = ‖f - P₁f‖₂²`, the paper's `‖P₁f - f‖₂²`. -/
def rest (f : Ω ι → ℝ) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≠ 1), fhat f S ^ 2

lemma lvl1_nonneg (f : Ω ι → ℝ) : 0 ≤ lvl1 f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

lemma rest_nonneg (f : Ω ι → ℝ) : 0 ≤ rest f :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- The frequencies of size `1` are exactly the singletons. -/
lemma filter_card_one_eq_image :
    Finset.univ.filter (fun S : Finset ι => S.card = 1)
      = Finset.univ.image (fun i : ι => ({i} : Finset ι)) := by
  classical
  ext S
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
  constructor
  · intro h
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp h
    exact ⟨i, hi.symm⟩
  · rintro ⟨i, rfl⟩
    exact Finset.card_singleton i

/-- The level-1 part of Parseval, re-indexed from singletons to coordinates. -/
lemma sum_filter_card_one (f : Ω ι → ℝ) :
    ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1), fhat f S ^ 2 = lvl1 f := by
  classical
  rw [filter_card_one_eq_image,
    Finset.sum_image (fun a _ b _ h => Finset.singleton_injective h)]
  rfl

/-- Parseval, split at level 1: `‖f‖₂² = L₁(f) + R(f)`. -/
lemma lvl1_add_rest (f : Ω ι → ℝ) : lvl1 f + rest f = ip f f := by
  classical
  rw [← sum_filter_card_one, rest, ← parseval_coeffs f]
  exact (Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun S : Finset ι => S.card = 1) (fun S => fhat f S ^ 2))

/-- The gain, split into its level-1 part and the rest. -/
lemma koGain_eq (eps : ℝ) (f : Ω ι → ℝ) :
    koGain eps f = eps * lvl1 f
      + ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≠ 1),
          koCoeff eps S.card * fhat f S ^ 2 := by
  classical
  have hsplit : koGain eps f
      = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card = 1),
          koCoeff eps S.card * fhat f S ^ 2
        + ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≠ 1),
          koCoeff eps S.card * fhat f S ^ 2 := by
    rw [koGain, koForm]
    rw [show (fun S : Finset ι => koCoeff eps S.card * fhat f S * fhat f S)
        = (fun S : Finset ι => koCoeff eps S.card * fhat f S ^ 2) from
      funext fun S => by ring]
    exact (Finset.sum_filter_add_sum_filter_not Finset.univ
      (fun S : Finset ι => S.card = 1) _).symm
  rw [hsplit]
  congr 1
  rw [← sum_filter_card_one, Finset.mul_sum]
  refine Finset.sum_congr rfl fun S hS => ?_
  rw [(Finset.mem_filter.mp hS).2, koCoeff_one]

/-- Upper half of the two-sided bound in the proof of Khot–O'Donnell §5.4: for `ε ≥ 0`,
`⟨f, A_ε f⟩ ≤ ε·L₁(f) - (1/4 - 3ε/4)·R(f)`.  Compare `⟨f, R_{1-ε} f⟩ = ε·L₁(f) - (1-ε)·R(f)`:
passing from the Davie–Reeds operator to a negative probability operator changes only the
constant in front of the non-linear part. -/
lemma koGain_le (eps : ℝ) (heps : 0 ≤ eps) (f : Ω ι → ℝ) :
    koGain eps f ≤ eps * lvl1 f - (1 / 4 - 3 * eps / 4) * rest f := by
  classical
  rw [koGain_eq]
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≠ 1),
      koCoeff eps S.card * fhat f S ^ 2 ≤ -(1 / 4 - 3 * eps / 4) * fhat f S ^ 2 := by
    intro S hS
    exact mul_le_mul_of_nonneg_right (koCoeff_le heps (Finset.mem_filter.mp hS).2) (sq_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  simp only [rest]
  linarith

/-- Lower half of the two-sided bound in the proof of Khot–O'Donnell §5.4: for `ε ≥ 0`,
`ε·L₁(f) - R(f) ≤ ⟨f, A_ε f⟩`. -/
lemma le_koGain {eps : ℝ} (heps : 0 ≤ eps) (f : Ω ι → ℝ) :
    eps * lvl1 f - rest f ≤ koGain eps f := by
  classical
  rw [koGain_eq]
  have hterm : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≠ 1),
      (-1 : ℝ) * fhat f S ^ 2 ≤ koCoeff eps S.card * fhat f S ^ 2 := by
    intro S _
    exact mul_le_mul_of_nonneg_right (neg_one_le_koCoeff heps S.card) (sq_nonneg _)
  have hsum := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum
  simp only [rest]
  linarith

/-! ## Dictators are optimal -/

lemma avg_one : avg (fun _ : Ω ι => (1 : ℝ)) = 1 := by
  have hcard : (Fintype.card (Ω ι) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Ω ι) ≠ 0)
  rw [avg, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  field_simp

/-- A `[-1,1]`-valued function has `‖f‖₂² ≤ 1`. -/
lemma ip_self_le_one {f : Ω ι → ℝ} (hf : ∀ x, |f x| ≤ 1) : ip f f ≤ 1 := by
  have h : ∀ x : Ω ι, f x * f x ≤ 1 := by
    intro x
    calc f x * f x = |f x| * |f x| := (abs_mul_abs_self (f x)).symm
      _ ≤ 1 * 1 := mul_le_mul (hf x) (hf x) (abs_nonneg _) zero_le_one
      _ = 1 := by norm_num
  calc ip f f = avg (fun x => f x * f x) := rfl
    _ ≤ avg (fun _ : Ω ι => (1 : ℝ)) := avg_le_avg h
    _ = 1 := avg_one

/-- Dictators are optimal for `A_ε`: for `0 ≤ ε < 1/3`, every `f : {±1}^n → [-1,1]` has gain at
most `ε`, and by `koGain_dictator` the dictators `χ_i` attain it.

The proof uses `|f| ≤ 1` only through `‖f‖₂ ≤ 1` (`ip_self_le_one`).  The same argument gives the
bound for the vector-valued `f : {±1}^n → B_d` of the SDP relaxation, which is not formalized
here; in the paper this shows that the relaxation gains nothing on the cube, so the completeness
of the Long Code test is exactly `ε`. -/
theorem koGain_le_eps {eps : ℝ} (heps : 0 ≤ eps) (heps' : eps < 1 / 3) {f : Ω ι → ℝ}
    (hf : ∀ x, |f x| ≤ 1) : koGain eps f ≤ eps := by
  have hle := koGain_le eps heps f
  have hrest := rest_nonneg f
  have hsplit := lvl1_add_rest f
  have hip := ip_self_le_one hf
  have hlvl : lvl1 f ≤ 1 := by linarith [rest_nonneg f]
  have hc : (0 : ℝ) ≤ 1 / 4 - 3 * eps / 4 := by linarith
  have h1 : (0 : ℝ) ≤ (1 / 4 - 3 * eps / 4) * rest f := mul_nonneg hc hrest
  have h2 : eps * lvl1 f ≤ eps := by nlinarith [lvl1_nonneg f]
  linarith

end

end UniqueGames.KhotODonnell
