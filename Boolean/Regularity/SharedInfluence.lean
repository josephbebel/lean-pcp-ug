import Boolean.Regularity.Green
import Boolean.Fourier.LowDegreeConsistency

/-!
# Averaging out a bounded set of coordinates

Khot–O'Donnell (*SDP gaps and UGC-hardness for Max-Cut-Gain*, §6) use Green's regularity lemma
to force *two* functions to share an influential coordinate, but the lemma itself
(`Boolean.Regularity.Green`) is a flatness statement about one function.  This file adds the step
that turns flatness into a statement about a second function `g`, in the form the paper uses:

  `‖g^{≤k} − ḡ^{≤k}‖₂² = ∑_{|S| ≤ k, S ∩ J ≠ ∅} ĝ(S)² ≤ ∑_{i ∈ J} Inf_i^{≤k}(g) ≤ |J|·δ`,

where `ḡ` is `g` averaged over the coordinates of `J`.  Read contrapositively, this says that
either `g` has an influential coordinate inside `J` (the bounded set singled out by the flatness
of `f`), or the low-degree part of `g` barely depends on the coordinates in `J`.

## Scope

This is the part of the paper's cube theorem in §6.2 that does not involve the Grothendieck-type
constant `s(λ)`.  That theorem itself is not formalized: it is stated in terms of `s(λ)`, whose
analysis needs Reeds' infinite linear program, Bikelis' non-uniform Berry–Esseen theorem, and a
numerical evaluation `s(λ) ≈ .5964`.  The results here need none of that.

## Contents

* `lowDegInf` — `Inf_i^{≤k}(g) = ∑_{S ∋ i, |S| ≤ k} ĝ(S)²`.
* `avgOut J g` — `ḡ(y) = 𝔼_{x_J}[g]`, and `fhat_avgOut`: its Fourier support is exactly the
  frequencies disjoint from `J`.
* `meetPart` — the difference `g^{≤k} − ḡ^{≤k}`, and `lowDegreeTrunc_eq_avgOut_add_meetPart`.
* `ip_meetPart_self_le_sum_lowDegInf` — the displayed bound.
* `exists_flat_and_meetPart_small` — combined with `exists_flat_coords`: a single `J` of size at
  most `W ε` that is `ε`-flat for `f` and, if the low-degree influences of `g` on `J` are all at
  most `δ`, carries at most `W ε · max δ 0` of the squared `L²` mass of `g^{≤k}`.
-/

namespace Boolean
open UniqueGames.KhotODonnell

open Cube

open scoped BigOperators

noncomputable section

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-! ## Low-degree influence -/

/-- **Low-degree influence**: `Inf_i^{≤k}(g) = ∑_{S ∋ i, |S| ≤ k} ĝ(S)²`. -/
def lowDegInf (k : ℕ) (g : Ω ι → ℝ) (i : ι) : ℝ :=
  ∑ S ∈ Finset.univ.filter (fun S : Finset ι => i ∈ S ∧ S.card ≤ k), fhat g S ^ 2

lemma lowDegInf_nonneg (k : ℕ) (g : Ω ι → ℝ) (i : ι) : 0 ≤ lowDegInf k g i :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-! ## Averaging out a set of coordinates -/

/-- **`ḡ`**: `g` averaged over the coordinates of `J`.  `mix J x y` takes its `J`-coordinates from
`x`, so averaging over `x` averages exactly those out. -/
def avgOut (J : Finset ι) (g : Ω ι → ℝ) : Ω ι → ℝ :=
  fun y => avg fun x => g (mix J x y)

/-- `ḡ = ∑_{S ∩ J = ∅} ĝ(S) χ_S`: averaging kills exactly the frequencies that meet `J`. -/
theorem avgOut_eq_sum (J : Finset ι) (g : Ω ι → ℝ) (y : Ω ι) :
    avgOut J g y
      = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Disjoint S J), fhat g S * χ S y := by
  classical
  have hexp : ∀ x : Ω ι, g (mix J x y)
      = ∑ S : Finset ι, fhat g S * χ (S ∩ J) x * χ (S \ J) y := by
    intro x
    rw [show g (mix J x y) = ∑ S : Finset ι, fhat g S * χ S (mix J x y) from
      congrFun (fourier_expand g) (mix J x y)]
    exact Finset.sum_congr rfl fun S _ => by rw [chi_mix]; ring
  calc avgOut J g y
      = avg (fun x => ∑ S : Finset ι, fhat g S * χ (S \ J) y * χ (S ∩ J) x) := by
        refine congrArg avg (funext fun x => ?_)
        rw [hexp x]
        exact Finset.sum_congr rfl fun S _ => by ring
    _ = ∑ S : Finset ι, avg (fun x => fhat g S * χ (S \ J) y * χ (S ∩ J) x) :=
        avg_sum Finset.univ _
    _ = ∑ S : Finset ι, fhat g S * χ (S \ J) y * (if S ∩ J = ∅ then (1 : ℝ) else 0) := by
        have havg : ∀ T : Finset ι, avg (χ T) = if T = ∅ then (1 : ℝ) else 0 := by
          intro T
          have h := χ_orthonormal T (∅ : Finset ι)
          simpa using h
        refine Finset.sum_congr rfl fun S _ => ?_
        rw [avg_const_mul, havg]
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => Disjoint S J), fhat g S * χ S y := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun S _ => ?_
        by_cases h : S ∩ J = ∅
        · have hdisj : Disjoint S J := Finset.disjoint_iff_inter_eq_empty.mpr h
          have hsd : S \ J = S := Finset.sdiff_eq_self_of_disjoint hdisj
          simp [h, hdisj, hsd]
        · have hdisj : ¬ Disjoint S J := fun hc =>
            h (Finset.disjoint_iff_inter_eq_empty.mp hc)
          simp [h, hdisj]

/-- The Fourier support of `ḡ` is the frequencies disjoint from `J`. -/
theorem fhat_avgOut (J : Finset ι) (g : Ω ι → ℝ) (S : Finset ι) :
    fhat (avgOut J g) S = if Disjoint S J then fhat g S else 0 := by
  classical
  rw [show avgOut J g
      = fun y => ∑ T ∈ Finset.univ.filter (fun T : Finset ι => Disjoint T J), fhat g T * χ T y from
    funext (avgOut_eq_sum J g)]
  rw [fhat, ip_finsum_left]
  simp_rw [fun T => chi_orthonormal T S]
  split_ifs with hS
  · rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · intro hcon
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩) hcon
  · refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ≠ S := fun h => hS (h ▸ (Finset.mem_filter.mp hT).2)
    simp [hTS]

/-- `ḡ` does not depend on the coordinates of `J`. -/
theorem dependsOn_avgOut (J : Finset ι) (g : Ω ι → ℝ) : DependsOn Jᶜ (avgOut J g) := by
  intro y y' h
  refine congrArg avg (funext fun x => ?_)
  congr 1
  funext i
  by_cases hi : i ∈ J
  · simp [mix, hi]
  · simp [mix, hi, h i (Finset.mem_compl.mpr hi)]

/-! ## The part of `g^{≤k}` that `J` carries -/

/-- `g^{≤k} − ḡ^{≤k}`, written directly as a Fourier sum over the low-degree frequencies that
meet `J`. -/
def meetPart (k : ℕ) (J : Finset ι) (g : Ω ι → ℝ) : Ω ι → ℝ :=
  fun x => ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J),
    fhat g S * χ S x

/-- `g^{≤k} = ḡ^{≤k} + meetPart k J g`. -/
theorem lowDegreeTrunc_eq_avgOut_add_meetPart (k : ℕ) (J : Finset ι) (g : Ω ι → ℝ) :
    lowDegreeTrunc k g
      = fun x => lowDegreeTrunc k (avgOut J g) x + meetPart k J g x := by
  classical
  funext x
  rw [lowDegreeTrunc, lowDegreeTrunc, meetPart]
  have hlow : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ k),
      fhat (avgOut J g) S * χ S x
        = (if Disjoint S J then fhat g S * χ S x else 0) := by
    intro S _
    rw [fhat_avgOut]
    split_ifs <;> ring
  rw [Finset.sum_congr rfl hlow, ← Finset.sum_filter]
  rw [show Finset.univ.filter (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J)
      = (Finset.univ.filter (fun S : Finset ι => S.card ≤ k)).filter
        (fun S => ¬ Disjoint S J) by
    rw [Finset.filter_filter]]
  rw [show (Finset.univ.filter (fun S : Finset ι => S.card ≤ k)).filter
      (fun S => Disjoint S J) = (Finset.univ.filter (fun S : Finset ι => S.card ≤ k)).filter
        (fun S => Disjoint S J) from rfl]
  exact (Finset.sum_filter_add_sum_filter_not _ _ _).symm

/-- The Fourier coefficients of `meetPart k J g`: `ĝ(S)` on the frequencies with `|S| ≤ k` that
meet `J`, and `0` elsewhere. -/
theorem fhat_meetPart (k : ℕ) (J : Finset ι) (g : Ω ι → ℝ) (S : Finset ι) :
    fhat (meetPart k J g) S
      = if S.card ≤ k ∧ ¬ Disjoint S J then fhat g S else 0 := by
  classical
  rw [fhat, show meetPart k J g = fun x =>
      ∑ T ∈ Finset.univ.filter (fun T : Finset ι => T.card ≤ k ∧ ¬ Disjoint T J),
        fhat g T * χ T x from rfl, ip_finsum_left]
  simp_rw [fun T => chi_orthonormal T S]
  split_ifs with hS
  · rw [Finset.sum_eq_single S]
    · simp
    · intro T _ hT
      simp [hT]
    · intro hcon
      exact absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ S, hS⟩) hcon
  · refine Finset.sum_eq_zero fun T hT => ?_
    have hTS : T ≠ S := fun h => hS (h ▸ (Finset.mem_filter.mp hT).2)
    simp [hTS]

/-- `‖g^{≤k} − ḡ^{≤k}‖₂² = ∑_{|S| ≤ k, S ∩ J ≠ ∅} ĝ(S)²`. -/
theorem ip_meetPart_self (k : ℕ) (J : Finset ι) (g : Ω ι → ℝ) :
    ip (meetPart k J g) (meetPart k J g)
      = ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J),
          fhat g S ^ 2 := by
  classical
  have hsq : ∀ S : Finset ι,
      fhat (meetPart k J g) S ^ 2
        = if S.card ≤ k ∧ ¬ Disjoint S J then fhat g S ^ 2 else 0 := by
    intro S
    rw [fhat_meetPart]
    split_ifs <;> ring
  rw [← parseval_coeffs, Finset.sum_congr rfl fun S (_ : S ∈ Finset.univ) => hsq S,
    ← Finset.sum_filter]

/-- `‖g^{≤k} − ḡ^{≤k}‖₂² ≤ ∑_{i ∈ J} Inf_i^{≤k}(g)`.  Every low-degree frequency meeting `J`
contains some coordinate of `J`, so its squared coefficient appears in that coordinate's
low-degree influence. -/
theorem ip_meetPart_self_le_sum_lowDegInf (k : ℕ) (J : Finset ι) (g : Ω ι → ℝ) :
    ip (meetPart k J g) (meetPart k J g) ≤ ∑ i ∈ J, lowDegInf k g i := by
  classical
  rw [ip_meetPart_self]
  rcases isEmpty_or_nonempty ι with hι | hι
  · have hT : Finset.univ.filter (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J) = ∅ := by
      refine Finset.filter_eq_empty_iff.mpr fun S _ => ?_
      rintro ⟨-, hnd⟩
      exact hnd (Finset.disjoint_left.mpr fun a _ => (hι.false a).elim)
    rw [hT, Finset.sum_empty]
    exact Finset.sum_nonneg fun i _ => lowDegInf_nonneg k g i
  · have hwit : ∀ S : Finset ι, ∃ i : ι,
        (S.card ≤ k ∧ ¬ Disjoint S J) → i ∈ S ∧ i ∈ J := by
      intro S
      by_cases h : S.card ≤ k ∧ ¬ Disjoint S J
      · obtain ⟨i, hiS, hiJ⟩ := Finset.not_disjoint_iff.mp h.2
        exact ⟨i, fun _ => ⟨hiS, hiJ⟩⟩
      · exact ⟨Classical.arbitrary ι, fun hc => absurd hc h⟩
    choose F hF using hwit
    have hmaps : ∀ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J),
        F S ∈ J := fun S hS => (hF S (Finset.mem_filter.mp hS).2).2
    calc ∑ S ∈ Finset.univ.filter (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J),
            fhat g S ^ 2
        = ∑ i ∈ J, ∑ S ∈ (Finset.univ.filter
            (fun S : Finset ι => S.card ≤ k ∧ ¬ Disjoint S J)).filter (fun S => F S = i),
              fhat g S ^ 2 :=
          (Finset.sum_fiberwise_of_maps_to hmaps _).symm
      _ ≤ ∑ i ∈ J, lowDegInf k g i := by
          refine Finset.sum_le_sum fun i _ => ?_
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => sq_nonneg _)
          intro S hS
          rw [Finset.mem_filter] at hS
          obtain ⟨hST, hFi⟩ := hS
          have h2 := (Finset.mem_filter.mp hST).2
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ S, ?_, h2.1⟩
          rw [← hFi]
          exact (hF S h2).1

/-- Under a uniform influence bound the mass is at most `|J|·δ`. -/
theorem ip_meetPart_self_le_card_mul {k : ℕ} {J : Finset ι} {g : Ω ι → ℝ} {delta : ℝ}
    (h : ∀ i ∈ J, lowDegInf k g i ≤ delta) :
    ip (meetPart k J g) (meetPart k J g) ≤ (J.card : ℝ) * delta := by
  refine le_trans (ip_meetPart_self_le_sum_lowDegInf k J g) ?_
  calc ∑ i ∈ J, lowDegInf k g i ≤ ∑ _i ∈ J, delta := Finset.sum_le_sum h
    _ = (J.card : ℝ) * delta := by rw [Finset.sum_const, nsmul_eq_mul]

/-! ## The two-function statement -/

/-- **Green's regularity lemma, two-function form.**

There is `W : ℝ → ℕ` such that for every `n`, `k`, every `f` with `|f| ≤ 1`, every `g`, every
`0 < ε < 1/2` and every `δ`, some set `J` of at most `W ε` coordinates satisfies: `f` is
`ε`-flat for `J`, and if `Inf_i^{≤k}(g) ≤ δ` for all `i ∈ J`, then `ḡ` (the average of `g` over
the coordinates of `J`) does not depend on `J`, `g^{≤k} = ḡ^{≤k} + meetPart k J g`, and
`‖meetPart k J g‖₂² ≤ W ε · max δ 0`.

So a bounded `J` is singled out by `f` alone, and `g` either has low-degree influence more than
`δ` at one of its coordinates or has `g^{≤k}` within squared `L²` distance `W ε · δ` (for
`δ ≥ 0`) of a function not depending on `J`.  Taking `δ = ε²/W ε`, as the paper does, makes
this squared distance at most `ε²`.  `W` does not depend on `n`. -/
theorem exists_flat_and_meetPart_small :
    ∃ W : ℝ → ℕ, ∀ (n k : ℕ) (f g : Ω (Fin n) → ℝ), (∀ x, |f x| ≤ 1) →
      ∀ eps : ℝ, 0 < eps → eps < 1 / 2 → ∀ delta : ℝ,
        ∃ J : Finset (Fin n), J.card ≤ W eps ∧ IsFlatFor f eps J ∧
          ((∀ i ∈ J, lowDegInf k g i ≤ delta) →
            (DependsOn Jᶜ (avgOut J g) ∧
              lowDegreeTrunc k g = (fun x => lowDegreeTrunc k (avgOut J g) x + meetPart k J g x) ∧
              ip (meetPart k J g) (meetPart k J g) ≤ (W eps : ℝ) * max delta 0)) := by
  obtain ⟨W, hW⟩ := exists_flat_coords
  refine ⟨W, fun n k f g hf eps heps heps' delta => ?_⟩
  obtain ⟨J, hJcard, hJflat⟩ := hW n f hf eps heps heps'
  refine ⟨J, hJcard, hJflat, fun hinf => ⟨dependsOn_avgOut J g,
    lowDegreeTrunc_eq_avgOut_add_meetPart k J g, ?_⟩⟩
  have hd : ∀ i ∈ J, lowDegInf k g i ≤ max delta 0 :=
    fun i hi => le_trans (hinf i hi) (le_max_left _ _)
  refine le_trans (ip_meetPart_self_le_card_mul hd) ?_
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast hJcard) (le_max_right _ _)

end

end Boolean
