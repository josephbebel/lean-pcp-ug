import Grassmann.Pseudorandom.FourWise.Bounds
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# Single-term estimates for Lemmas 7.2 and 7.3

This file proves the scalar step of Lemmas 7.2 and 7.3 of Khot–Minzer–Safra, *Pseudorandom sets
in Grassmann graph have near-perfect expansion* (ECCC TR18-006). Each term of the Cauchy–Schwarz
expansion is bounded by a product of two factors; when the first is bounded by Lemma 3.20
(`lemma320FinalBound`) and the second by the level-`i` `L²` estimate `2^{i²} η / 2^{iℓ}`, the term
is at most `termBound (7 i³) d i ℓ η ε = 2^{7i³} η ε / 2^{(d+i)ℓ}`. The later results reach the
product form through the shared-variable averaging bound of Lemma A.5
(`Appendix.sharedProduct_avg_le_bound_mul_avg`).
-/

noncomputable section

namespace Grassmann.Pseudorandom
namespace FourWiseScalar

/--
The coarse Lemma 3.20 bound with denominator exponent `d * ell` is
`2^{6i³} ε / 2^{d ℓ}`, the first factor of one Cauchy–Schwarz term in Sections 6 and 7.
-/
theorem lemma320FinalBound_eq_fourWiseBaseBound
    (i d ell : ℕ) (eps : ℝ) :
    lemma320FinalBound i (d * ell) eps =
      (((2 : ℝ) ^ (6 * i ^ 3) * eps) / (2 : ℝ) ^ (d * ell)) := by
  dsimp [lemma320FinalBound]
  congr 2
  ring_nf

/--
With `i = s + t + p + q`, `d = t + 2p + q` and `ell = i + n`, the Lemma 3.20 bound with its
prefix denominator `lemma320PrefixDenom s t p q n` equals the bound with denominator `d * ell`.
-/
theorem lemma320FinalBound_prefix_eq_fourWiseBase
    {s t p q n i d ell : ℕ} (hi : i = s + (t + (p + q)))
    (hd : d = t + 2 * p + q) (hell : ell = i + n) (eps : ℝ) :
    lemma320FinalBound (s + (t + (p + q))) (lemma320PrefixDenom s t p q n) eps =
      lemma320FinalBound i (d * ell) eps := by
  subst i
  subst d
  subst ell
  dsimp [lemma320PrefixDenom]

/--
If `baseMass ≤ lemma320FinalBound i (d * ell) eps` and `0 ≤ l2Mass ≤ 2^{i²} η / 2^{iℓ}`, then
`baseMass * l2Mass ≤ termBound (7 i³) d i ell eta eps`.
-/
theorem mul_le_termBound_of_le_lemma320FinalBound_of_le_l2Bound
    {baseMass l2Mass eta eps : ℝ} {d i ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hl2_nonneg : 0 ≤ l2Mass)
    (hbase : baseMass ≤ lemma320FinalBound i (d * ell) eps)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    baseMass * l2Mass ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  rw [lemma320FinalBound_eq_fourWiseBaseBound i d ell eps] at hbase
  exact mul_le_termBound_of_le_lemma320Bound_of_le_l2Bound heta heps hl2_nonneg
    hbase hl2

/--
If `term ≤ baseMass * l2Mass`, with `baseMass` bounded by Lemma 3.20 at denominator `d * ell`
and `0 ≤ l2Mass ≤ 2^{i²} η / 2^{iℓ}`, then `term ≤ termBound (7 i³) d i ell eta eps`.
-/
theorem term_le_termBound_of_le_mul_lemma320FinalBound_l2Bound
    {term baseMass l2Mass eta eps : ℝ} {d i ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hl2_nonneg : 0 ≤ l2Mass)
    (hterm : term ≤ baseMass * l2Mass)
    (hbase : baseMass ≤ lemma320FinalBound i (d * ell) eps)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  exact hterm.trans
    (mul_le_termBound_of_le_lemma320FinalBound_of_le_l2Bound heta heps hl2_nonneg
      hbase hl2)

/--
The single-term estimate with the Lemma 3.20 bound in its prefix-denominator form
(`lemma320PrefixDenom s t p q n`, with `i = s + t + p + q`, `d = t + 2p + q`, `ell = i + n`).
It applies once the first factor in Lemmas 7.2 and 7.3 is recognized as a restricted Fourier mass.
-/
theorem term_le_termBound_of_le_mul_lemma320PrefixFinalBound_l2Bound
    {term baseMass l2Mass eta eps : ℝ} {s t p q n i d ell : ℕ}
    (hi : i = s + (t + (p + q)))
    (hd : d = t + 2 * p + q) (hell : ell = i + n)
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hl2_nonneg : 0 ≤ l2Mass)
    (hterm : term ≤ baseMass * l2Mass)
    (hbase : baseMass ≤
      lemma320FinalBound (s + (t + (p + q))) (lemma320PrefixDenom s t p q n) eps)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  have hprefix := lemma320FinalBound_prefix_eq_fourWiseBase hi hd hell eps
  rw [hprefix] at hbase
  exact term_le_termBound_of_le_mul_lemma320FinalBound_l2Bound heta heps hl2_nonneg
    hterm hbase hl2

/--
The single-term estimate of Lemmas 7.2 and 7.3 via Lemma A.5. Suppose `term` is at most the
average over `(s, l, r)` of `lam l s * psi s r` with `lam, psi ≥ 0`, every left-fiber average
`E_l lam l s` is at most `beta ≤ lemma320FinalBound i (d * ell) eps`, and the marginal
`E_{(s,r)} psi s r` is at most `l2Mass ≤ 2^{i²} η / 2^{iℓ}`. Then
`term ≤ termBound (7 i³) d i ell eta eps`.
-/
theorem term_le_termBound_of_le_sharedProduct_avg_lemma320_l2
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term beta l2Mass eta eps : ℝ} {d i ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hleft_bound : ∀ s, Probability.avg (fun l : Left => lam l s) ≤ beta)
    (hbase : beta ≤ lemma320FinalBound i (d * ell) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  obtain ⟨s0⟩ := ‹Nonempty Shared›
  have hbeta_nonneg : 0 ≤ beta := by
    have hleft_nonneg : 0 ≤ Probability.avg (fun l : Left => lam l s0) := by
      apply Probability.avg_nonneg
      intro l
      exact hlam_nonneg l s0
    exact hleft_nonneg.trans (hleft_bound s0)
  have hl2_nonneg : 0 ≤ l2Mass := by
    have hpsi_marginal_nonneg :
        0 ≤ Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
      apply Probability.avg_nonneg
      intro x
      exact hpsi_nonneg x.1 x.2
    exact hpsi_marginal_nonneg.trans hpsi_avg
  have ha5 :=
    Appendix.sharedProduct_avg_le_bound_mul_avg
      (Left := Left) (Shared := Shared) (Right := Right)
      (lam := lam) (psi := psi) hleft_bound hpsi_nonneg
  have hterm_mul : term ≤ beta * l2Mass := by
    calc
      term ≤ Probability.avg (fun x : Shared × Left × Right =>
          lam x.2.1 x.1 * psi x.1 x.2.2) := hterm
      _ ≤ beta * Probability.avg (fun x : Shared × Right => psi x.1 x.2) := ha5
      _ ≤ beta * l2Mass := by
            exact mul_le_mul_of_nonneg_left hpsi_avg hbeta_nonneg
  exact term_le_termBound_of_le_mul_lemma320FinalBound_l2Bound
    heta heps hl2_nonneg hterm_mul hbase hl2

/--
The case of `term_le_termBound_of_le_sharedProduct_avg_lemma320_l2` with `beta` the maximum
over the shared variable `s` of the left-fiber average `E_l lam l s`, which is how the paper
applies Lemma A.5.
-/
theorem term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320_l2
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term l2Mass eta eps : ℝ} {d i ell : ℕ}
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩) ≤
        lemma320FinalBound i (d * ell) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  classical
  apply term_le_termBound_of_le_sharedProduct_avg_lemma320_l2
    (lam := lam) (psi := psi)
    (beta := ((Finset.univ : Finset Shared).image
      (fun s => Probability.avg (fun l : Left => lam l s))).max'
        (by
          obtain ⟨s⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s), by simp⟩))
    heta heps hlam_nonneg hpsi_nonneg hterm
  · intro s
    apply Finset.le_max'
    simp
  · exact hbase
  · exact hpsi_avg
  · exact hl2

/--
The form of `term_le_termBound_of_le_sharedProduct_avg_lemma320_l2` in which `beta` is bounded
by Lemma 3.20 with its prefix denominator `lemma320PrefixDenom s t p q n` (with
`i = s + t + p + q`, `d = t + 2p + q`, `ell = i + n`) instead of `d * ell`.
-/
theorem term_le_termBound_of_le_sharedProduct_avg_lemma320Prefix_l2
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term beta l2Mass eta eps : ℝ} {s t p q n i d ell : ℕ}
    (hi : i = s + (t + (p + q)))
    (hd : d = t + 2 * p + q) (hell : ell = i + n)
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hleft_bound : ∀ s0, Probability.avg (fun l : Left => lam l s0) ≤ beta)
    (hbase : beta ≤
      lemma320FinalBound (s + (t + (p + q))) (lemma320PrefixDenom s t p q n) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  obtain ⟨s0⟩ := ‹Nonempty Shared›
  have hbeta_nonneg : 0 ≤ beta := by
    have hleft_nonneg : 0 ≤ Probability.avg (fun l : Left => lam l s0) := by
      apply Probability.avg_nonneg
      intro l
      exact hlam_nonneg l s0
    exact hleft_nonneg.trans (hleft_bound s0)
  have hl2_nonneg : 0 ≤ l2Mass := by
    have hpsi_marginal_nonneg :
        0 ≤ Probability.avg (fun x : Shared × Right => psi x.1 x.2) := by
      apply Probability.avg_nonneg
      intro x
      exact hpsi_nonneg x.1 x.2
    exact hpsi_marginal_nonneg.trans hpsi_avg
  have ha5 :=
    Appendix.sharedProduct_avg_le_bound_mul_avg
      (Left := Left) (Shared := Shared) (Right := Right)
      (lam := lam) (psi := psi) hleft_bound hpsi_nonneg
  have hterm_mul : term ≤ beta * l2Mass := by
    calc
      term ≤ Probability.avg (fun x : Shared × Left × Right =>
          lam x.2.1 x.1 * psi x.1 x.2.2) := hterm
      _ ≤ beta * Probability.avg (fun x : Shared × Right => psi x.1 x.2) := ha5
      _ ≤ beta * l2Mass := by
            exact mul_le_mul_of_nonneg_left hpsi_avg hbeta_nonneg
  exact term_le_termBound_of_le_mul_lemma320PrefixFinalBound_l2Bound
    hi hd hell heta heps hl2_nonneg hterm_mul hbase hl2

/--
The case of `term_le_termBound_of_le_sharedProduct_avg_lemma320Prefix_l2` with `beta` the
maximum over `s` of the left-fiber average `E_l lam l s`.
-/
theorem term_le_termBound_of_le_sharedProduct_avg_maxFiber_lemma320Prefix_l2
    {Left Shared Right : Type*}
    [Fintype Left] [Fintype Shared] [Fintype Right]
    [Nonempty Left] [Nonempty Shared] [Nonempty Right]
    (lam : Left → Shared → ℝ) (psi : Shared → Right → ℝ)
    {term l2Mass eta eps : ℝ} {s t p q n i d ell : ℕ}
    (hi : i = s + (t + (p + q)))
    (hd : d = t + 2 * p + q) (hell : ell = i + n)
    (heta : 0 ≤ eta) (heps : 0 ≤ eps)
    (hlam_nonneg : ∀ l s, 0 ≤ lam l s)
    (hpsi_nonneg : ∀ s r, 0 ≤ psi s r)
    (hterm : term ≤
      Probability.avg (fun x : Shared × Left × Right => lam x.2.1 x.1 * psi x.1 x.2.2))
    (hbase :
      ((Finset.univ : Finset Shared).image
          (fun s0 => Probability.avg (fun l : Left => lam l s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s0), by simp⟩) ≤
        lemma320FinalBound (s + (t + (p + q))) (lemma320PrefixDenom s t p q n) eps)
    (hpsi_avg : Probability.avg (fun x : Shared × Right => psi x.1 x.2) ≤ l2Mass)
    (hl2 : l2Mass ≤ ((2 : ℝ) ^ (i ^ 2) * eta) / (2 : ℝ) ^ (i * ell)) :
    term ≤ termBound (7 * i ^ 3) d i ell eta eps := by
  classical
  apply term_le_termBound_of_le_sharedProduct_avg_lemma320Prefix_l2
    (lam := lam) (psi := psi)
    (beta := ((Finset.univ : Finset Shared).image
      (fun s0 => Probability.avg (fun l : Left => lam l s0))).max'
        (by
          obtain ⟨s0⟩ := ‹Nonempty Shared›
          exact ⟨Probability.avg (fun l : Left => lam l s0), by simp⟩))
    hi hd hell heta heps hlam_nonneg hpsi_nonneg hterm
  · intro s0
    apply Finset.le_max'
    simp
  · exact hbase
  · exact hpsi_avg
  · exact hl2

end FourWiseScalar
end Grassmann.Pseudorandom
