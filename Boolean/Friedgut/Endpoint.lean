import Boolean.Friedgut.Uniqueness
import Mathlib

/-!
# Uniqueness at the endpoint `p = 1/(t+1)`: stars and `(t,1)`-Frankl families

For `t ≥ 2`, `p = 1/(t+1)` and `F ⊆ {0,1}ⁿ` a `t`-intersecting family with `μ_p(F) = p^t`, `F` is
a `t`-umvirate (star) or the Frankl family `{A : |A ∩ S| ≥ t+1}` for some `|S| = t+2`
(`isUmvirate_or_frankl_of_muP_eq_endpoint`). This is part (c) of the `p`-biased `t`-EKR theorem
as stated in Filmus–Kindler–Mossel–Wimmer, *Invariance Principle on the Slice*, where it is cited
to Friedgut's thesis; it is the `r ∈ {0,1}` boundary case of the `p`-biased Ahlswede–Khachatrian
theorem.

## Proof

1. **Interpolation at the endpoint** (`exists_interpolation_poly_endpoint`). The Newton polynomial
   `newtonPoly` of `Boolean.Friedgut.Interpolation` still exists at `p = 1/(t+1)`; with
   `r = p/q = 1/t` its normalised defect is `1 - ∑_{i<n} (-1)^i C(t+i,t-1) r^{i+1}`, whose first
   term is `c₀ = t r = 1`. So `F(s) = M` at `s = t+2` (`n = 1`) and `F(s) > M` for every other
   `s > t` (the remaining alternating sum is at least `c₁ - c₂ > 0` for `t ≥ 2`).
2. **Spectral consequence** (`endpoint_spectral`). Friedgut's identity `eq_poly` gives
   `∑_{U≠∅} (F(|U|) - M) f̂(U)² = -(μ² + M(μ - μ²))`; hence `μ ≤ p^t`, and at equality the
   Fourier weight of `1_F` vanishes on every level `> t` except `t + 2`.
3. **Möbius coefficients** (`level_succ_eq`). Writing `1_F = ∑_T c_T 1_{↑T}` (Möbius inversion)
   and `f̂(1_{↑T})(U) = [U ⊆ T] κ^{|U|} p^{|T∖U|}`, the vanishing of the level `t+1` and of all
   levels `> t+2` gives, for every `|U| = t+1`, the local identity
   `c_U + p ∑_{i ∉ U} c_{U+i} = 0`.
4. **Combinatorics** (`frankl_core`). `F` is an up-set (by the closure argument of
   `Boolean.Friedgut.Uniqueness`). A member of size `t` forces a star. Otherwise every member
   has size `≥ t+1`, and `c` on sizes `t+1`, `t+2` is explicit. The identity at a member `U` of
   size `t+1` says `U` has exactly `t+1` neighbours `U - j + i` in `F`; `t`-intersection makes
   the neighbour pairs `(i, j)` a star, so they share `i` (then all `(t+1)`-subsets of `S = U + i`
   lie in `F`, and `F` is the Frankl family of `S`) or share `j` (a sunflower `K + x`, `|K| = t`,
   with `t+2 ≥ 4` petals, which the identity at the non-member `K - k + x₁ + x₂` refutes: one
   side is `≤ 1`, the other `≥ 2`). A size-`(t+1)` member exists because otherwise the identity
   at `A - a` for a minimal `A` (necessarily of size `t+2`, by the degree bound) is a sum of
   nonnegative terms one of which is `1`.

The proof does not use the Kindler–Safra theorem.
-/

open Finset Polynomial

namespace Boolean.Friedgut

noncomputable section

variable {n : ℕ}

/-! ### 1. The interpolating polynomial at `p = 1/(t+1)` -/

/-- Alternating partial sums (at least one term) of a nonnegative nonincreasing sequence are at
least `c 0 - c 1`. -/
lemma alt_sum_ge_first_sub {c : ℕ → ℝ} (hc0 : ∀ i, 0 ≤ c i) (hc : ∀ i, c (i + 1) ≤ c i)
    (m : ℕ) (hm : 1 ≤ m) : c 0 - c 1 ≤ ∑ i ∈ range m, (-1) ^ i * c i := by
  obtain ⟨m, rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
  rw [sum_range_succ']
  have h := alt_sum_le_first (c := fun i => c (i + 1)) (fun i => hc0 _) (fun i => hc _) m
  beta_reduce at h
  have e : ∑ i ∈ range m, (-1 : ℝ) ^ (i + 1) * c (i + 1)
      = -∑ i ∈ range m, (-1) ^ i * c (i + 1) := by
    rw [← sum_neg_distrib]; exact sum_congr rfl fun i _ => by ring
  rw [e, pow_zero, one_mul]
  linarith

/-- The normalised defect at the endpoint `r (k+1) = 1`: nonnegative, and zero only at `n = 1`. -/
lemma endpoint_defect (k : ℕ) (hk : 1 ≤ k) {r : ℝ} (hr0 : 0 ≤ r) (hr : r * ((k : ℝ) + 1) = 1)
    (n : ℕ) :
    0 ≤ 1 - ∑ i ∈ range n, (-1) ^ i * (((k + 1 + i).choose k : ℝ) * r ^ (i + 1)) ∧
      (n ≠ 1 → 0 < 1 - ∑ i ∈ range n, (-1) ^ i * (((k + 1 + i).choose k : ℝ) * r ^ (i + 1))) := by
  set c : ℕ → ℝ := fun i => ((k + 1 + i).choose k : ℝ) * r ^ (i + 1) with hcdef
  have hc0 : c 0 = 1 := by
    simp only [hcdef, add_zero, Nat.choose_succ_self_right, zero_add, pow_one]
    push_cast; linarith
  rcases n with _ | m
  · simp
  · rw [sum_range_succ', pow_zero, one_mul]
    change 0 ≤ 1 - (∑ i ∈ range m, (-1 : ℝ) ^ (i + 1) * c (i + 1) + c 0) ∧
      (m + 1 ≠ 1 → 0 < 1 - (∑ i ∈ range m, (-1 : ℝ) ^ (i + 1) * c (i + 1) + c 0))
    rw [hc0]
    have e : 1 - (∑ i ∈ range m, (-1 : ℝ) ^ (i + 1) * c (i + 1) + 1)
        = ∑ i ∈ range m, (-1) ^ i * c (i + 1) := by
      rw [sub_add_cancel_right, ← sum_neg_distrib]
      exact sum_congr rfl fun i _ => by ring
    rw [e]
    rcases m with _ | m
    · simp
    · -- at least one term: bounded below by `c 1 - c 2 > 0`
      have hrk : r * (k + 1) ≤ 1 := by rw [hr]
      have hdec : ∀ i, c (i + 1 + 1) ≤ c (i + 1) := fun i =>
        choose_mul_pow_succ_le k (i + 1) hr0 hrk
      have hge := alt_sum_ge_first_sub (c := fun i => c (i + 1)) (fun i => by positivity)
        hdec (m + 1) (by omega)
      beta_reduce at hge
      -- `c 1 - c 2 > 0`
      have h12 : c (0 + 1 + 1) < c (0 + 1) := by
        have hch := Nat.choose_mul_succ_eq (k + 2) k
        rw [show k + 2 + 1 - k = 3 by omega] at hch
        have hch' : ((k + 3).choose k : ℝ) * 3 = ((k + 2).choose k : ℝ) * ((k : ℝ) + 3) := by
          rw [show k + 3 = k + 2 + 1 by omega]; exact_mod_cast hch.symm.trans (by ring)
        have hpos : (0 : ℝ) < ((k + 2).choose k : ℝ) := by exact_mod_cast Nat.choose_pos (by omega)
        have hrpos : 0 < r := by
          rcases hr0.lt_or_eq with h | h
          · exact h
          · rw [← h] at hr; simp at hr
        simp only [hcdef]
        rw [show k + 1 + (0 + 1 + 1) = k + 3 by omega, show k + 1 + (0 + 1) = k + 2 by omega]
        have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
        have hr2 : 0 < r ^ 2 := by positivity
        -- `C3 r^3 * 3 = C2 (k+3) r^3 < 3 C2 r^2` since `(k+3) r < 3`
        have hkr : ((k : ℝ) + 3) * r < 3 := by nlinarith
        have : ((k + 3).choose k : ℝ) * r ^ (0 + 1 + 1 + 1) * 3
            < ((k + 2).choose k : ℝ) * r ^ (0 + 1 + 1) * 3 := by
          calc ((k + 3).choose k : ℝ) * r ^ (0 + 1 + 1 + 1) * 3
              = ((k + 2).choose k : ℝ) * r ^ 2 * (((k : ℝ) + 3) * r) := by
                rw [show ((k + 3).choose k : ℝ) * r ^ (0 + 1 + 1 + 1) * 3
                  = ((k + 3).choose k : ℝ) * 3 * r ^ 3 by ring, hch']; ring
            _ < ((k + 2).choose k : ℝ) * r ^ 2 * 3 := by
                exact mul_lt_mul_of_pos_left hkr (by positivity)
            _ = _ := by ring
        linarith
      exact ⟨by linarith, fun _ => by linarith⟩

/-- **Interpolation at the endpoint `p = 1/(t+1)`** (`t ≥ 2`): `F(0) = 1`, `F = M` on `[1,t]` and at
`t + 2`, and `F > M` at every other `s > t`. -/
theorem exists_interpolation_poly_endpoint (t : ℕ) (ht : 2 ≤ t) (p : ℝ) (hp : p = 1 / (t + 1)) :
    ∃ Q : Polynomial ℝ, Q.natDegree ≤ t - 1 ∧
      let q := 1 - p
      let M := -p ^ t / (1 - p ^ t)
      let F : ℕ → ℝ := fun s => Q.eval (s : ℝ) * (-p / q) ^ s
      F 0 = 1 ∧ (∀ s, 1 ≤ s → s ≤ t → F s = M) ∧ (∀ s : ℕ, t < s → M ≤ F s) ∧
        (∀ s : ℕ, t < s → s ≠ t + 2 → M < F s) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  have hk : 1 ≤ k := by omega
  have hk0 : (0 : ℝ) ≤ k := k.cast_nonneg
  have hp0 : 0 < p := by rw [hp]; positivity
  set q : ℝ := 1 - p with hqdef
  set M : ℝ := -p ^ (k + 1) / (1 - p ^ (k + 1)) with hM
  have hp1 : p < 1 := by
    rw [hp, div_lt_one (by positivity)]; push_cast; linarith
  have hq : 0 < q := by show 0 < 1 - p; linarith
  have hpt : p ^ (k + 1) < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  set e : ℝ := -(1 / p) with he
  set d : ℝ := 1 + e with hd
  have hq0 : (1 : ℝ) - p ≠ 0 := by rw [← hqdef]; exact hq.ne'
  have hdr : d * (-p / q) = 1 := by
    simp only [hd, he, q]; field_simp; ring
  refine ⟨newtonPoly (k + 1) (M * d) e, newtonPoly_natDegree _ _ _, ?_⟩
  intro q' M' F
  have key : ∀ m : ℕ, F (m + 1) = M - M * binomDefect (k + 1) m e * (-p / q) ^ m := by
    intro m
    show (newtonPoly (k + 1) (M * d) e).eval ((m + 1 : ℕ) : ℝ) * (-p / q) ^ (m + 1) = _
    rw [newtonPoly_eval_succ]
    clear_value F M' q' d e M q
    have ht : truncBinom (k + 1) m e = d ^ m - binomDefect (k + 1) m e := by
      unfold binomDefect; rw [hd]; ring
    have h1 : (d * (-p / q)) ^ m = 1 := by rw [hdr, one_pow]
    rw [ht]
    linear_combination (M * (d * (-p / q))) * h1
      + (M - M * binomDefect (k + 1) m e * (-p / q) ^ m) * hdr
  -- above level `t`: `F (t + 1 + n) = M + (-M) (1/q)^t (1 - ∑ ...)`
  have hMneg : M < 0 := by
    rw [hM]; exact div_neg_of_neg_of_pos (by have := pow_pos hp0 (k + 1); linarith) (by linarith)
  set r : ℝ := p / q with hrdef
  have hr : (1 / p - 1) * r = 1 := by
    rw [hrdef]; simp only [q]; field_simp
  have hr0 : 0 ≤ r := by positivity
  have hrk : r * ((k : ℝ) + 1) = 1 := by
    rw [hrdef, hp]; simp only [q, hp]; push_cast; field_simp; ring
  have above : ∀ n : ℕ, F (k + 1 + n + 1) = M + (-M) * ((1 / p * r) ^ (k + 1) *
      (1 - ∑ i ∈ range n, (-1) ^ i * (((k + 1 + i).choose k : ℝ) * r ^ (i + 1)))) := by
    intro n
    rw [key]
    have hD : binomDefect (k + 1) (k + 1 + n) e * (-p / q) ^ (k + 1 + n)
        = signedDefect k (1 / p) n * (p / q) ^ (k + 1 + n) := by
      unfold signedDefect
      rw [← he, show -p / q = (-1) * (p / q) by ring, mul_pow]
      ring
    rw [mul_assoc, hD, ← hrdef, signedDefect_mul_pow k hr n]
    ring
  have hapos : 0 < (1 / p * r) ^ (k + 1) := by positivity
  refine ⟨?_, ?_, ?_, ?_⟩
  · show (newtonPoly (k + 1) (M * d) e).eval ((0 : ℕ) : ℝ) * (-p / q) ^ 0 = 1
    rw [Nat.cast_zero, newtonPoly_eval_zero, pow_zero, mul_one, he, neg_neg,
      geom_sum_eq (by intro h; rw [div_eq_one_iff_eq hp0.ne'] at h; linarith)]
    have hp1' : 1 - p ^ (k + 1) ≠ 0 := by linarith
    have hpk : p ^ (k + 1) ≠ 0 := by positivity
    have hp1'' : 1 / p - 1 ≠ 0 := by
      intro h; rw [sub_eq_zero, div_eq_one_iff_eq hp0.ne'] at h; linarith
    simp only [M, hd, he]
    rw [div_pow, one_pow]
    field_simp
    ring
  · intro s hs1 hst
    obtain ⟨m, rfl⟩ : ∃ m, s = m + 1 := ⟨s - 1, by omega⟩
    rw [key, binomDefect_eq_zero_of_lt k e m (by omega)]
    show M - M * 0 * (-p / q) ^ m = M
    ring
  · intro s hs
    obtain ⟨n, rfl⟩ : ∃ n, s = k + 1 + n + 1 := ⟨s - (k + 2), by omega⟩
    show M ≤ F (k + 1 + n + 1)
    rw [above]
    have := (endpoint_defect k hk hr0 hrk n).1
    have : 0 ≤ (-M) * ((1 / p * r) ^ (k + 1) *
      (1 - ∑ i ∈ range n, (-1) ^ i * (((k + 1 + i).choose k : ℝ) * r ^ (i + 1)))) := by
      have : 0 < -M := by linarith
      positivity
    linarith
  · intro s hs hs2
    obtain ⟨n, rfl⟩ : ∃ n, s = k + 1 + n + 1 := ⟨s - (k + 2), by omega⟩
    show M < F (k + 1 + n + 1)
    rw [above]
    have h := (endpoint_defect k hk hr0 hrk n).2 (by omega)
    have : 0 < (-M) * ((1 / p * r) ^ (k + 1) *
      (1 - ∑ i ∈ range n, (-1) ^ i * (((k + 1 + i).choose k : ℝ) * r ^ (i + 1)))) := by
      have : 0 < -M := by linarith
      positivity
    linarith

/-! ### 2. The spectral consequence -/

lemma endpoint_p_pos {t : ℕ} {p : ℝ} (hp : p = 1 / (t + 1)) : 0 < p := by
  rw [hp]; positivity

lemma endpoint_p_lt_one {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp : p = 1 / (t + 1)) : p < 1 := by
  rw [hp, div_lt_one (by positivity)]
  have : (1 : ℝ) ≤ t := by exact_mod_cast ht
  linarith

/-- **Endpoint spectral bound.** At `p = 1/(t+1)`, `t ≥ 2`, a `t`-intersecting family has
`μ_p(F) ≤ p^t`, and at equality the Fourier weight of `1_F` vanishes on every level `> t` other
than `t + 2`. -/
theorem endpoint_spectral {t : ℕ} (ht : 2 ≤ t) {p : ℝ} (hp : p = 1 / (t + 1))
    {F : Finset (Finset (Fin n))} (hF : IsTIntersecting t F) :
    muP p F ≤ p ^ t ∧ (muP p F = p ^ t → ∀ S : Finset (Fin n), t < S.card → S.card ≠ t + 2 →
      fhat p (indicator' F) S = 0) := by
  have hp0 := endpoint_p_pos hp
  have hp1 := endpoint_p_lt_one (by omega) hp
  obtain ⟨Q, hQ, h0, hM, hge, hgt⟩ := exists_interpolation_poly_endpoint t ht p hp
  simp only at h0 hM hge hgt
  set M : ℝ := -p ^ t / (1 - p ^ t) with hMdef
  set w : Finset (Fin n) → ℝ := fun U => fhat p (indicator' F) U ^ 2 with hw
  set μ := muP p F with hμ
  have hsum : ∑ U, w U = μ := parseval_indicator hp0 hp1 F
  have hw0 : w ∅ = μ ^ 2 := by simp [hw, fhat_indicator_empty, hμ]
  have heq := eq_poly hp0 hp1 (by omega) hF Q hQ
  set Fv : ℕ → ℝ := fun s => Q.eval (s : ℝ) * (-p / (1 - p)) ^ s with hFv
  set g : Finset (Fin n) → ℝ := fun U => if U = ∅ then 0 else (Fv U.card - M) * w U with hg
  have hg0 : ∀ U, 0 ≤ g U := by
    intro U
    simp only [hg]
    split_ifs with hU
    · exact le_refl _
    · have hpos : 0 < U.card := card_pos.2 (nonempty_iff_ne_empty.2 hU)
      have hle : M ≤ Fv U.card := by
        by_cases hUt : U.card ≤ t
        · exact (hM _ hpos hUt).ge
        · exact hge _ (by omega)
      exact mul_nonneg (by linarith) (sq_nonneg _)
  have hpt : ∀ U : Finset (Fin n), (-p / (1 - p)) ^ U.card * Q.eval (U.card : ℝ) * w U
      = g U + (M * w U + if U = ∅ then (1 - M) * w U else 0) := by
    intro U
    simp only [hg]
    split_ifs with hU
    · subst hU
      have : Q.eval (((0 : ℕ)) : ℝ) * (-p / (1 - p)) ^ 0 = 1 := h0
      simp only [card_empty]
      rw [show (-p / (1 - p)) ^ 0 * Q.eval ((0 : ℕ) : ℝ) = 1 by rw [mul_comm]; exact this]
      ring
    · simp only [hFv]; ring
  have hgsum : ∑ U, g U = -(μ ^ 2 + M * (μ - μ ^ 2)) := by
    have := heq
    simp only [hw] at hpt
    rw [sum_congr rfl fun U _ => hpt U, sum_add_distrib, sum_add_distrib, ← mul_sum,
      sum_ite_eq' univ (∅ : Finset (Fin n)) (fun U => (1 - M) * w U)] at this
    simp only [mem_univ, ite_true] at this
    rw [hsum, hw0] at this
    linarith
  have hPpos : 0 < p ^ t := pow_pos hp0 t
  have hP1 : p ^ t < 1 := pow_lt_one₀ hp0.le hp1 (by omega)
  have hquad : μ ^ 2 + M * (μ - μ ^ 2) ≤ 0 := by
    have := sum_nonneg fun U (_ : U ∈ univ) => hg0 U
    linarith
  refine ⟨alpha_le_of_quad hPpos hP1 hquad, fun hmu S hS hS2 => ?_⟩
  have hzero : μ ^ 2 + M * (μ - μ ^ 2) = 0 := by
    rw [hMdef, alpha_quad_aux hP1, hmu]; simp
  have hgz : ∑ U, g U = 0 := by rw [hgsum, hzero, neg_zero]
  have hgS := (sum_eq_zero_iff_of_nonneg fun U (_ : U ∈ univ) => hg0 U).1 hgz S (mem_univ S)
  have hSne : S ≠ ∅ := by
    intro h; rw [h, card_empty] at hS; omega
  have hlt : 0 < Fv S.card - M := by
    have := hgt S.card hS hS2
    simp only [hFv]; linarith
  simp only [hg, hSne, ite_false] at hgS
  have hwS : w S = 0 := by
    rcases mul_eq_zero.1 hgS with h | h
    · linarith
    · exact h
  exact pow_eq_zero_iff two_ne_zero |>.1 hwS

/-! ### 3. Möbius coefficients and the level `t + 1` identity -/

/-- Möbius inversion on the cube: `g(B) = ∑_{T ⊆ B} mobius g T`. -/
theorem sum_powerset_mobius (g : Finset (Fin n) → ℝ) (B : Finset (Fin n)) :
    ∑ T ∈ B.powerset, mobius g T = g B := by
  unfold mobius
  rw [sum_comm' (t' := B.powerset) (s' := fun C => B.powerset.filter (C ⊆ ·))
    (fun T C => by
      simp only [mem_powerset, mem_filter]
      constructor
      · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2⟩, h2.trans h1⟩
      · rintro ⟨⟨h1, h2⟩, -⟩; exact ⟨h1, h2⟩)]
  have inner : ∀ C ∈ B.powerset,
      ∑ T ∈ B.powerset.filter (C ⊆ ·), (-1 : ℝ) ^ (T \ C).card * g C
        = if C = B then g C else 0 := by
    intro C hC
    have hCB : C ⊆ B := mem_powerset.1 hC
    rw [← sum_mul]
    have hbij : ∑ T ∈ B.powerset.filter (C ⊆ ·), (-1 : ℝ) ^ (T \ C).card
        = ∑ D ∈ (B \ C).powerset, (-1 : ℝ) ^ D.card := by
      refine sum_nbij' (fun T => T \ C) (fun D => D ∪ C) ?_ ?_ ?_ ?_ ?_
      · intro T hT
        simp only [mem_filter, mem_powerset] at hT ⊢
        exact sdiff_subset_sdiff hT.1 (le_refl _)
      · intro D hD
        simp only [mem_filter, mem_powerset] at hD ⊢
        exact ⟨union_subset (hD.trans sdiff_subset) hCB, subset_union_right⟩
      · intro T hT
        simp only [mem_filter, mem_powerset] at hT
        exact sdiff_union_of_subset hT.2
      · intro D hD
        simp only [mem_powerset] at hD
        exact union_sdiff_cancel_right (disjoint_of_subset_left hD disjoint_sdiff_self_left)
      · intro T _; rfl
    rw [hbij]
    have hZ : ∑ D ∈ (B \ C).powerset, (-1 : ℝ) ^ D.card = if B \ C = ∅ then 1 else 0 := by
      have := sum_powerset_neg_one_pow_card (x := B \ C)
      split_ifs at this ⊢ <;> exact_mod_cast this
    rw [hZ]
    have : B \ C = ∅ ↔ C = B := by
      rw [sdiff_eq_empty_iff_subset]
      exact ⟨fun h => Subset.antisymm hCB h, fun h => h ▸ le_refl _⟩
    by_cases h : C = B
    · simp [h]
    · simp [h, this.not.2 h]
  rw [sum_congr rfl inner, sum_ite_eq' B.powerset B (fun C => g C)]
  simp

/-- The indicator of the principal up-set `↑T`. -/
abbrev upInd (T : Finset (Fin n)) : Finset (Fin n) → ℝ :=
  indicator' (univ.filter fun x => T ⊆ x)

theorem eq_sum_mobius_upInd (g : Finset (Fin n) → ℝ) (x : Finset (Fin n)) :
    g x = ∑ T, mobius g T * upInd T x := by
  conv_lhs => rw [← sum_powerset_mobius g x]
  have : ∀ T : Finset (Fin n), mobius g T * upInd T x = if T ⊆ x then mobius g T else 0 := by
    intro T; simp [upInd, indicator']
  simp_rw [this]
  rw [← sum_filter]
  congr 1
  ext T; simp

/-- Fourier coefficients of a principal up-set. -/
theorem fhat_upInd (hp0 : 0 < p) (hp1 : p < 1) (T U : Finset (Fin n)) :
    fhat p (upInd T) U =
      if U ⊆ T then (-(p * Real.sqrt ((1 - p) / p))) ^ U.card * p ^ (T \ U).card else 0 := by
  set r := Real.sqrt ((1 - p) / p)
  set s := Real.sqrt (p / (1 - p))
  have hx : ∀ x : Finset (Fin n),
      pointMass p x * (upInd T x * chi p U x) =
        ∏ i, (if i ∈ x then p * (if i ∈ U then -r else 1)
          else (if i ∈ T then 0 else 1 - p) * (if i ∈ U then s else 1)) := by
    intro x
    rw [pointMass_eq_prod, chi_eq_prod]
    by_cases h : T ⊆ x
    · have : upInd T x = 1 := by simp [upInd, indicator', h]
      rw [this, one_mul, ← prod_mul_distrib]
      refine prod_congr rfl fun i _ => ?_
      by_cases hi : i ∈ x
      · by_cases hiS : i ∈ U <;> simp [hi, hiS, r]
      · have : i ∉ T := fun h' => hi (h h')
        by_cases hiS : i ∈ U <;> simp [hi, hiS, this, s]
    · have : upInd T x = 0 := by simp [upInd, indicator', h]
      rw [this, zero_mul, mul_zero]
      obtain ⟨i, hiT, hix⟩ := not_subset.mp h
      symm
      exact prod_eq_zero (mem_univ i) (by simp [hix, hiT])
  rw [fhat_def]
  simp_rw [hx]
  rw [sum_cube_prod]
  have hc := cross_aux hp0 hp1
  have hfac : ∀ i : Fin n,
      ((if i ∈ T then 0 else 1 - p) * (if i ∈ U then s else 1) + p * (if i ∈ U then -r else 1))
        = if i ∈ U then (if i ∈ T then -(p * r) else 0) else (if i ∈ T then p else 1) := by
    intro i
    by_cases hiU : i ∈ U <;> by_cases hiT : i ∈ T <;> simp [hiU, hiT]; linarith
  simp_rw [hfac]
  split_ifs with hUT
  · have hfac2 : ∀ i : Fin n,
        (if i ∈ U then (if i ∈ T then -(p * r) else 0) else (if i ∈ T then p else 1))
          = (if i ∈ U then -(p * r) else 1) * (if i ∈ T \ U then p else 1) := by
      intro i
      by_cases hiU : i ∈ U
      · simp [hiU, hUT hiU]
      · by_cases hiT : i ∈ T <;> simp [hiU, hiT]
    simp_rw [hfac2]
    rw [prod_mul_distrib, prod_ite_mem, prod_ite_mem, univ_inter, univ_inter, prod_const,
      prod_const]
  · obtain ⟨i, hiU, hiT⟩ := not_subset.mp hUT
    exact prod_eq_zero (mem_univ i) (by simp [hiU, hiT])

/-- Fourier coefficients in terms of Möbius coefficients. -/
theorem fhat_eq_sum_mobius (f : Finset (Fin n) → ℝ) (U : Finset (Fin n)) :
    fhat p f U = ∑ T, mobius f T * fhat p (upInd T) U := by
  simp_rw [fhat_def]
  have : ∀ x : Finset (Fin n), pointMass p x * (f x * chi p U x)
      = ∑ T, mobius f T * (pointMass p x * (upInd T x * chi p U x)) := by
    intro x
    rw [eq_sum_mobius_upInd f x, sum_mul, mul_sum]
    exact sum_congr rfl fun T _ => by ring
  simp_rw [this]
  rw [sum_comm]
  simp_rw [← mul_sum]

/-- **The level-`m` identity.** If the Möbius coefficients of `f` vanish above size `m + 1` and
`f̂(U) = 0` for some `|U| = m`, then `c_U + p ∑_{i ∉ U} c_{U+i} = 0`, where `c = mobius f`. -/
theorem level_succ_eq (hp0 : 0 < p) (hp1 : p < 1) (f : Finset (Fin n) → ℝ) {m : ℕ}
    (hdeg : ∀ T : Finset (Fin n), m + 1 < T.card → mobius f T = 0) {U : Finset (Fin n)}
    (hU : U.card = m) (hf : fhat p f U = 0) :
    mobius f U + p * ∑ i ∈ univ \ U, mobius f (insert i U) = 0 := by
  rw [fhat_eq_sum_mobius] at hf
  simp_rw [fhat_upInd hp0 hp1] at hf
  set κ : ℝ := -(p * Real.sqrt ((1 - p) / p))
  have hκ : κ ≠ 0 := by
    have : 0 < Real.sqrt ((1 - p) / p) := Real.sqrt_pos.2 (div_pos (by linarith) hp0)
    have : 0 < p * Real.sqrt ((1 - p) / p) := mul_pos hp0 this
    simp only [κ]; linarith
  set φ : Finset (Fin n) → ℝ :=
    fun T => mobius f T * if U ⊆ T then κ ^ U.card * p ^ (T \ U).card else 0 with hφ
  set s := insert U ((univ \ U).image fun i => insert i U)
  have hsupp : ∑ T, φ T = ∑ T ∈ s, φ T := by
    refine (sum_subset (subset_univ s) fun T _ hT => ?_).symm
    simp only [hφ]
    by_cases hUT : U ⊆ T
    · simp only [hUT, ↓reduceIte]
      by_cases hcard : m + 1 < T.card
      · rw [hdeg T hcard, zero_mul]
      · exfalso
        have hTU : T ≠ U := fun h => hT (h ▸ mem_insert_self _ _)
        have hlt : U.card < T.card := card_lt_card (ssubset_of_subset_of_ne hUT (Ne.symm hTU))
        obtain ⟨a, ha, rfl⟩ := exists_eq_insert_iff.2 ⟨hUT, by omega⟩
        exact hT (mem_insert_of_mem (mem_image.2 ⟨a, by simp [ha], rfl⟩))
    · simp only [hUT, ↓reduceIte, mul_zero]
  have hUs : U ∉ (univ \ U).image fun i => insert i U := by
    simp only [mem_image, mem_sdiff, mem_univ, true_and, not_exists, not_and]
    intro i hi h
    exact hi (h ▸ mem_insert_self i U)
  have hinj : Set.InjOn (fun i => insert i U) ↑(univ \ U) := by
    intro i hi j hj h
    simp only [coe_sdiff, coe_univ, Set.mem_sdiff, Set.mem_univ, true_and, mem_coe] at hi hj
    have h' : insert i U = insert j U := h
    have : i ∈ insert j U := h' ▸ mem_insert_self i U
    rcases mem_insert.1 this with h' | h'
    · exact h'
    · exact absurd h' hi
  rw [hsupp, sum_insert hUs, sum_image hinj] at hf
  simp only [hφ, subset_refl, ite_true, sdiff_self, bot_eq_empty, card_empty, pow_zero,
    mul_one] at hf
  have hins : ∀ i ∈ univ \ U, mobius f (insert i U) *
      (if U ⊆ insert i U then κ ^ U.card * p ^ (insert i U \ U).card else 0)
        = κ ^ U.card * (p * mobius f (insert i U)) := by
    intro i hi
    have hiU : i ∉ U := (mem_sdiff.1 hi).2
    simp only [subset_insert, ↓reduceIte]
    rw [insert_sdiff_of_notMem _ hiU, sdiff_self, bot_eq_empty,
      insert_empty, card_singleton, pow_one]
    ring
  rw [sum_congr rfl hins, ← mul_sum, ← mul_sum] at hf
  have hκU : κ ^ U.card ≠ 0 := pow_ne_zero _ hκ
  have : κ ^ U.card * (mobius f U + p * ∑ i ∈ univ \ U, mobius f (insert i U)) = 0 := by
    rw [← hf]; ring
  exact (mul_eq_zero.1 this).resolve_left hκU


/-! ### 4. Combinatorics -/

section Comb

variable {F : Finset (Finset (Fin n))}

lemma indicator'_mem {A : Finset (Fin n)} (h : A ∈ F) : indicator' F A = 1 := by
  simp [indicator', h]

lemma indicator'_notMem {A : Finset (Fin n)} (h : A ∉ F) : indicator' F A = 0 := by
  simp [indicator', h]

lemma indicator'_nonneg (A : Finset (Fin n)) : 0 ≤ indicator' F A := by
  unfold indicator'; split_ifs <;> norm_num

lemma indicator'_le_one (A : Finset (Fin n)) : indicator' F A ≤ 1 := by
  unfold indicator'; split_ifs <;> norm_num

/-- If no member of `F` is smaller than `T`, the Möbius coefficient at `T` is `1_F(T)`. -/
lemma mobius_indicator_eq_of_le {T : Finset (Fin n)} (h : ∀ B ∈ F, T.card ≤ B.card) :
    mobius (indicator' F) T = indicator' F T := by
  unfold mobius
  rw [sum_eq_single T]
  · simp
  · intro B hB hne
    have hlt : B.card < T.card := card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hB) hne)
    have : B ∉ F := fun hBF => absurd (h B hBF) (not_le.2 hlt)
    rw [indicator'_notMem this, mul_zero]
  · intro h'; exact absurd (mem_powerset_self T) h'

/-- If every member of `F` is larger than `T`, the Möbius coefficient at `T` vanishes. -/
lemma mobius_indicator_eq_zero_of_lt {T : Finset (Fin n)} (h : ∀ B ∈ F, T.card < B.card) :
    mobius (indicator' F) T = 0 := by
  unfold mobius
  refine sum_eq_zero fun B hB => ?_
  have : B ∉ F := fun hBF => absurd (card_le_card (mem_powerset.1 hB)) (not_le.2 (h B hBF))
  rw [indicator'_notMem this, mul_zero]

/-- A sum over `U.powerset` supported on the top two layers. -/
lemma sum_powerset_top_two {ψ : Finset (Fin n) → ℝ} {U : Finset (Fin n)}
    (h : ∀ B ⊆ U, B.card + 2 ≤ U.card → ψ B = 0) :
    ∑ B ∈ U.powerset, ψ B = ψ U + ∑ j ∈ U, ψ (U.erase j) := by
  set s := insert U (U.image fun j => U.erase j) with hsdef
  have hs : s ⊆ U.powerset := by
    intro B hB
    rcases mem_insert.1 hB with rfl | hB
    · exact mem_powerset_self _
    · obtain ⟨j, -, rfl⟩ := mem_image.1 hB
      exact mem_powerset.2 (erase_subset _ _)
  rw [← sum_subset hs ?_]
  · have hUs : U ∉ U.image fun j => U.erase j := by
      simp only [mem_image, not_exists, not_and]
      intro j hj h
      have := notMem_erase j U
      rw [h] at this
      exact this hj
    have hinj : Set.InjOn (fun j => U.erase j) ↑U := by
      intro i _ j hj hij
      have hij' : U.erase i = U.erase j := hij
      by_contra hne
      have : j ∈ U.erase i := mem_erase.2 ⟨Ne.symm hne, hj⟩
      rw [hij'] at this
      exact notMem_erase j U this
    rw [sum_insert hUs, sum_image hinj]
  · intro B hB hBs
    have hBU := mem_powerset.1 hB
    apply h B hBU
    have hne : B ≠ U := by
      intro e; apply hBs; rw [e]; exact mem_insert_self _ _
    have hlt : B.card < U.card := card_lt_card (ssubset_of_subset_of_ne hBU hne)
    by_contra hc
    obtain ⟨j, hj, hjB⟩ : ∃ j ∈ U, j ∉ B :=
      not_subset.1 (fun hUB => hne (Subset.antisymm hBU hUB))
    have hsub : B ⊆ U.erase j := fun x hx =>
      mem_erase.2 ⟨fun e => hjB (by rw [← e]; exact hx), hBU hx⟩
    have heq : B = U.erase j :=
      eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hj]; omega)
    exact hBs (mem_insert_of_mem (mem_image.2 ⟨j, hj, heq.symm⟩))

/-- The Möbius coefficient one layer up, when no member of `F` is smaller than `U`. -/
lemma mobius_insert_formula {U : Finset (Fin n)} {i : Fin n} (hi : i ∉ U)
    (h : ∀ B ∈ F, U.card ≤ B.card) :
    mobius (indicator' F) (insert i U) = indicator' F (insert i U) - indicator' F U
      - ∑ j ∈ U, indicator' F (insert i (U.erase j)) := by
  unfold mobius
  rw [sum_powerset_insert hi]
  have h1 : ∑ B ∈ U.powerset, (-1 : ℝ) ^ (insert i U \ B).card * indicator' F B
      = -indicator' F U := by
    rw [sum_eq_single U]
    · rw [insert_sdiff_of_notMem _ hi, sdiff_self, bot_eq_empty, insert_empty, card_singleton]
      ring
    · intro B hB hne
      have hlt : B.card < U.card :=
        card_lt_card (ssubset_of_subset_of_ne (mem_powerset.1 hB) hne)
      have : B ∉ F := fun hBF => absurd (h B hBF) (not_le.2 hlt)
      rw [indicator'_notMem this, mul_zero]
    · intro h'; exact absurd (mem_powerset_self U) h'
  have h2 : ∑ B ∈ U.powerset,
      (-1 : ℝ) ^ (insert i U \ insert i B).card * indicator' F (insert i B)
      = indicator' F (insert i U) - ∑ j ∈ U, indicator' F (insert i (U.erase j)) := by
    rw [sum_powerset_top_two]
    · rw [sdiff_self, bot_eq_empty, card_empty, pow_zero, one_mul, sub_eq_add_neg,
        ← sum_neg_distrib]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      have : insert i U \ insert i (U.erase j) = {j} := by
        ext x
        simp only [mem_sdiff, mem_insert, mem_erase, mem_singleton]
        constructor
        · rintro ⟨hx1, hx2⟩
          by_contra hxj
          rcases hx1 with hx1 | hx1
          · exact hx2 (Or.inl hx1)
          · exact hx2 (Or.inr ⟨hxj, hx1⟩)
        · intro hx
          rw [hx]
          refine ⟨Or.inr hj, ?_⟩
          rintro (h' | ⟨h', -⟩)
          · exact hi (by rw [← h']; exact hj)
          · exact h' rfl
      rw [this, card_singleton]
      ring
    · intro B _ hcard
      have : insert i B ∉ F := by
        intro hF
        have := h _ hF
        have := card_insert_le i B
        omega
      rw [indicator'_notMem this, mul_zero]
  rw [h1, h2]
  ring

/-- A sunflower `K + x₁, …, K + x₄` of `(t+1)`-sets (`|K| = t`) cannot lie in `F`: in the level
identity at the non-member `K - k + x₁ + x₂`, one side is at most `1` and the other at
least `2`. -/
lemma no_sunflower {t : ℕ} (ht : 1 ≤ t) {p : ℝ} (hp0 : p ≠ 0) (hF : IsTIntersecting t F)
    (hmin : ∀ B ∈ F, t + 1 ≤ B.card)
    (hE : ∀ U : Finset (Fin n), U.card = t + 1 →
      mobius (indicator' F) U + p * ∑ i ∈ univ \ U, mobius (indicator' F) (insert i U) = 0)
    {K : Finset (Fin n)} (hK : K.card = t) {k : Fin n} (hk : k ∈ K)
    {x₁ x₂ x₃ x₄ : Fin n} (h1 : x₁ ∉ K) (h2 : x₂ ∉ K) (h3 : x₃ ∉ K) (h4 : x₄ ∉ K)
    (h12 : x₁ ≠ x₂) (h13 : x₁ ≠ x₃) (h14 : x₁ ≠ x₄) (h23 : x₂ ≠ x₃) (h24 : x₂ ≠ x₄)
    (h34 : x₃ ≠ x₄)
    (hF1 : insert x₁ K ∈ F) (hF2 : insert x₂ K ∈ F) (hF3 : insert x₃ K ∈ F)
    (hF4 : insert x₄ K ∈ F) : False := by
  set U' := insert x₁ (insert x₂ (K.erase k)) with hU'
  have hx2K : x₂ ∉ K.erase k := fun h => h2 (mem_of_mem_erase h)
  have hx1K : x₁ ∉ insert x₂ (K.erase k) := by
    rw [mem_insert, not_or]; exact ⟨h12, fun h => h1 (mem_of_mem_erase h)⟩
  have hkU' : k ∉ U' := by
    rw [hU', mem_insert, mem_insert, not_or, not_or]
    exact ⟨fun e => h1 (e ▸ hk), fun e => h2 (e ▸ hk), notMem_erase k K⟩
  have hcard : U'.card = t + 1 := by
    rw [hU', card_insert_of_notMem hx1K, card_insert_of_notMem hx2K, card_erase_of_mem hk, hK]
    omega
  have hbad : ∀ X Y, X ∈ F → Y ∈ F → X ∩ Y ⊆ K.erase k → False := by
    intro X Y hX hY hsub
    have := hF X hX Y hY
    have := card_le_card hsub
    rw [card_erase_of_mem hk, hK] at this
    omega
  have hU'F : U' ∉ F := fun hU => hbad U' _ hU hF3 (by
    intro x hx
    simp only [hU', mem_inter, mem_insert, mem_erase] at hx ⊢
    aesop)
  have hnot : ∀ i, i ∉ U' → i ≠ k → insert i U' ∉ F := by
    intro i hi hik hiF
    have hsub : ∀ y, y ∉ K → y ≠ x₁ → y ≠ x₂ → i ≠ y →
        insert i U' ∩ insert y K ⊆ K.erase k := by
      intro y hy hy1 hy2 hiy x hx
      simp only [hU', mem_inter, mem_insert, mem_erase, not_or] at hx hi ⊢
      aesop
    by_cases hi3 : i = x₃
    · exact hbad _ _ hiF hF4 (hsub x₄ h4 (Ne.symm h14) (Ne.symm h24) (by rw [hi3]; exact h34))
    · exact hbad _ _ hiF hF3 (hsub x₃ h3 (Ne.symm h13) (Ne.symm h23) hi3)
  have hmin' : ∀ B ∈ F, U'.card ≤ B.card := fun B hB => by rw [hcard]; exact hmin B hB
  have hmU' : mobius (indicator' F) U' = 0 := by
    rw [mobius_indicator_eq_of_le hmin', indicator'_notMem hU'F]
  have hsum := hE U' hcard
  rw [hmU', zero_add] at hsum
  have hsum' : ∑ i ∈ univ \ U', mobius (indicator' F) (insert i U') = 0 :=
    (mul_eq_zero.1 hsum).resolve_left hp0
  rw [sum_congr rfl fun i hi => mobius_insert_formula (mem_sdiff.1 hi).2 hmin',
    indicator'_notMem hU'F] at hsum'
  simp only [sub_zero] at hsum'
  rw [sum_sub_distrib] at hsum'
  have hkmem : k ∈ univ \ U' := mem_sdiff.2 ⟨mem_univ _, hkU'⟩
  have hL : ∑ i ∈ univ \ U', indicator' F (insert i U') ≤ 1 := by
    rw [sum_eq_single_of_mem k hkmem]
    · exact indicator'_le_one _
    · intro i hi hik
      exact indicator'_notMem (hnot i (mem_sdiff.1 hi).2 hik)
  have e1 : insert k (U'.erase x₁) = insert x₂ K := by
    rw [hU', erase_insert hx1K, insert_comm, insert_erase hk]
  have e2 : insert k (U'.erase x₂) = insert x₁ K := by
    rw [hU', erase_insert_of_ne h12, erase_insert hx2K, insert_comm, insert_erase hk]
  have hx12 : ({x₁, x₂} : Finset (Fin n)) ⊆ U' := by
    intro x hx
    rw [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact mem_insert_self _ _
    · exact mem_insert_of_mem (mem_insert_self _ _)
  have hR : 2 ≤ ∑ i ∈ univ \ U', ∑ j ∈ U', indicator' F (insert i (U'.erase j)) := by
    calc (2 : ℝ) = indicator' F (insert k (U'.erase x₁))
          + indicator' F (insert k (U'.erase x₂)) := by
          rw [e1, e2, indicator'_mem hF2, indicator'_mem hF1]; norm_num
      _ = ∑ j ∈ {x₁, x₂}, indicator' F (insert k (U'.erase j)) := (sum_pair (f := fun j => indicator' F (insert k (U'.erase j))) h12).symm
      _ ≤ ∑ j ∈ U', indicator' F (insert k (U'.erase j)) :=
          sum_le_sum_of_subset_of_nonneg hx12 (fun _ _ _ => indicator'_nonneg _)
      _ ≤ _ := single_le_sum (f := fun i => ∑ j ∈ U', indicator' F (insert i (U'.erase j)))
          (fun i _ => sum_nonneg fun j _ => indicator'_nonneg _) hkmem
  linarith

/-- If all `(|S|-1)`-subsets of `S`, `|S| = t + 2`, lie in the `t`-intersecting up-set `F`, then
`F` is the Frankl family of `S`. -/
lemma eq_frankl_of_erase_mem {t : ℕ} (ht : 1 ≤ t) (hup : IsUpset F) (hF : IsTIntersecting t F)
    {S : Finset (Fin n)} (hS : S.card = t + 2) (hmem : ∀ j ∈ S, S.erase j ∈ F) :
    F = univ.filter fun A => t + 1 ≤ (A ∩ S).card := by
  ext A
  simp only [mem_filter, mem_univ, true_and]
  constructor
  · intro hA
    by_contra hlt
    push Not at hlt
    rcases (A ∩ S).eq_empty_or_nonempty with he | ⟨m, hm⟩
    · obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by omega)
      have h1 := hF A hA _ (hmem j hj)
      have hsub : A ∩ S.erase j ⊆ A ∩ S := inter_subset_inter_left (erase_subset j S)
      rw [he] at hsub
      have := card_le_card hsub
      rw [card_empty] at this
      omega
    · have hmS : m ∈ S := (mem_inter.1 hm).2
      have := hF A hA _ (hmem m hmS)
      rw [inter_erase, card_erase_of_mem hm] at this
      omega
  · intro hA
    by_cases hSA : S ⊆ A
    · obtain ⟨j, hj⟩ : S.Nonempty := card_pos.1 (by omega)
      exact hup _ (hmem j hj) A ((erase_subset j S).trans hSA)
    · obtain ⟨m, hmS, hmA⟩ := not_subset.1 hSA
      have hsub : A ∩ S ⊆ S.erase m := fun x hx =>
        mem_erase.2 ⟨fun e => hmA (by rw [← e]; exact (mem_inter.1 hx).1), (mem_inter.1 hx).2⟩
      have heq : A ∩ S = S.erase m :=
        eq_of_subset_of_card_le hsub (by rw [card_erase_of_mem hmS]; omega)
      exact hup _ (hmem m hmS) A (by rw [← heq]; exact inter_subset_left)

/-- Pairs that pairwise agree in a coordinate, at least two of them: they all share the same
first or the same second coordinate. -/
lemma star_of_pairwise {α β : Type*} {N : Finset (α × β)}
    (h : ∀ e ∈ N, ∀ e' ∈ N, e.1 = e'.1 ∨ e.2 = e'.2) (hN : 1 < N.card) :
    (∃ a, ∀ e ∈ N, e.1 = a) ∨ (∃ b, ∀ e ∈ N, e.2 = b) := by
  obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := one_lt_card.1 hN
  rcases h e₁ he₁ e₂ he₂ with h1 | h1
  · left
    refine ⟨e₁.1, fun e he => ?_⟩
    by_contra hc
    have hs1 : e.2 = e₁.2 := (h e he e₁ he₁).resolve_left hc
    have hs2 : e.2 = e₂.2 := (h e he e₂ he₂).resolve_left (by rw [← h1]; exact hc)
    exact hne (Prod.ext h1 (hs1.symm.trans hs2))
  · right
    refine ⟨e₁.2, fun e he => ?_⟩
    by_contra hc
    have hs1 : e.1 = e₁.1 := (h e he e₁ he₁).resolve_right hc
    have hs2 : e.1 = e₂.1 := (h e he e₂ he₂).resolve_right (by rw [← h1]; exact hc)
    exact hne (Prod.ext (hs1.symm.trans hs2) h1)

/-- **The combinatorial core.** A `t`-intersecting up-set with all members of size `≥ t + 1`,
Möbius degree `≤ t + 2` and the level identity at every `(t+1)`-set is a Frankl family. -/
theorem frankl_core {t : ℕ} (ht : 2 ≤ t) {p : ℝ} (hp : p = 1 / (t + 1)) (hup : IsUpset F)
    (hF : IsTIntersecting t F) (hne : F.Nonempty) (hmin : ∀ B ∈ F, t + 1 ≤ B.card)
    (hdeg : ∀ T : Finset (Fin n), t + 2 < T.card → mobius (indicator' F) T = 0)
    (hE : ∀ U : Finset (Fin n), U.card = t + 1 →
      mobius (indicator' F) U + p * ∑ i ∈ univ \ U, mobius (indicator' F) (insert i U) = 0) :
    ∃ S : Finset (Fin n), S.card = t + 2 ∧ F = univ.filter fun A => t + 1 ≤ (A ∩ S).card := by
  have hp0 : p ≠ 0 := (endpoint_p_pos hp).ne'
  -- Step 0: a member of size `t + 1` exists.
  obtain ⟨U, hUF, hUc⟩ : ∃ U ∈ F, U.card = t + 1 := by
    by_contra hno
    push Not at hno
    have hmin2 : ∀ B ∈ F, t + 2 ≤ B.card := fun B hB => by
      have := hmin B hB; have := hno B hB; omega
    obtain ⟨A, hA, hAmin⟩ := exists_min_image F card hne
    have hA1 : mobius (indicator' F) A = 1 := by
      rw [mobius_indicator_eq_of_le hAmin, indicator'_mem hA]
    have hAc : A.card = t + 2 := by
      refine le_antisymm (not_lt.1 fun hlt => ?_) (hmin2 A hA)
      rw [hdeg A hlt] at hA1; norm_num at hA1
    obtain ⟨a, ha⟩ : A.Nonempty := card_pos.1 (by omega)
    have hUc : (A.erase a).card = t + 1 := by rw [card_erase_of_mem ha]; omega
    have hE' := hE _ hUc
    rw [mobius_indicator_eq_zero_of_lt (fun B hB => by have := hmin2 B hB; omega),
      zero_add] at hE'
    have hs : ∑ i ∈ univ \ A.erase a, mobius (indicator' F) (insert i (A.erase a)) = 0 :=
      (mul_eq_zero.1 hE').resolve_left hp0
    have hterm : ∀ i ∈ univ \ A.erase a, mobius (indicator' F) (insert i (A.erase a))
        = indicator' F (insert i (A.erase a)) := by
      intro i hi
      refine mobius_indicator_eq_of_le fun B hB => ?_
      rw [card_insert_of_notMem (mem_sdiff.1 hi).2, hUc]; exact hmin2 B hB
    rw [sum_congr rfl hterm] at hs
    have haU : a ∈ univ \ A.erase a := mem_sdiff.2 ⟨mem_univ _, notMem_erase a A⟩
    have := single_le_sum (f := fun i => indicator' F (insert i (A.erase a)))
      (fun i _ => indicator'_nonneg _) haU
    beta_reduce at this
    rw [insert_erase ha, indicator'_mem hA] at this
    linarith
  -- Step 1: the neighbours of `U`.
  have hminU : ∀ B ∈ F, U.card ≤ B.card := fun B hB => by rw [hUc]; exact hmin B hB
  have hE' := hE U hUc
  rw [mobius_indicator_eq_of_le hminU, indicator'_mem hUF] at hE'
  have hterm : ∀ i ∈ univ \ U, mobius (indicator' F) (insert i U)
      = -∑ j ∈ U, indicator' F (insert i (U.erase j)) := by
    intro i hi
    rw [mobius_insert_formula (mem_sdiff.1 hi).2 hminU,
      indicator'_mem (hup U hUF _ (subset_insert i U)), indicator'_mem hUF]
    ring
  rw [sum_congr rfl hterm, sum_neg_distrib] at hE'
  set N := ((univ \ U) ×ˢ U).filter fun e : Fin n × Fin n => insert e.1 (U.erase e.2) ∈ F
    with hN
  have hNsum : (N.card : ℝ) = ∑ i ∈ univ \ U, ∑ j ∈ U, indicator' F (insert i (U.erase j)) := by
    rw [hN, card_filter, Nat.cast_sum, sum_product]
    simp only [indicator']
    push_cast
    rfl
  have hNc : N.card = t + 1 := by
    have hp' : p * ((t : ℝ) + 1) = 1 := by rw [hp]; field_simp
    have h1 : p * ∑ i ∈ univ \ U, ∑ j ∈ U, indicator' F (insert i (U.erase j)) = 1 := by
      linarith
    have : (N.card : ℝ) = t + 1 := by
      rw [hNsum]
      linear_combination ((t : ℝ) + 1) * h1 -
        (∑ i ∈ univ \ U, ∑ j ∈ U, indicator' F (insert i (U.erase j))) * hp'
    exact_mod_cast this
  have hpair : ∀ e ∈ N, ∀ e' ∈ N, e.1 = e'.1 ∨ e.2 = e'.2 := by
    intro e he e' he'
    by_contra hc
    push Not at hc
    simp only [hN, mem_filter, mem_product, mem_sdiff, mem_univ, true_and] at he he'
    have hsub : insert e.1 (U.erase e.2) ∩ insert e'.1 (U.erase e'.2)
        ⊆ (U.erase e.2).erase e'.2 := by
      intro x hx
      simp only [mem_inter, mem_insert, mem_erase] at hx ⊢
      aesop
    have h1 := hF _ he.2 _ he'.2
    have h2 := card_le_card hsub
    rw [card_erase_of_mem (mem_erase.2 ⟨hc.2.symm, he'.1.2⟩), card_erase_of_mem he.1.2,
      hUc] at h2
    omega
  obtain ⟨e0, he0⟩ : N.Nonempty := card_pos.1 (by omega)
  have he0' := mem_filter.1 he0
  simp only [mem_product, mem_sdiff, mem_univ, true_and] at he0'
  rcases star_of_pairwise hpair (by omega) with ⟨a, ha⟩ | ⟨b, hb⟩
  · -- all neighbours add the same `a`: the Frankl family of `U + a`
    have haU : a ∉ U := by rw [← ha e0 he0]; exact he0'.1.1
    have himg : N.image Prod.snd = U := by
      refine eq_of_subset_of_card_le (fun j hj => ?_) ?_
      · obtain ⟨e, he, rfl⟩ := mem_image.1 hj
        have := (mem_filter.1 he).1
        rw [mem_product] at this
        exact this.2
      · rw [card_image_of_injOn, hNc, hUc]
        intro e he e' he' h
        exact Prod.ext ((ha e he).trans (ha e' he').symm) h
    have hmemU : ∀ j ∈ U, insert a (U.erase j) ∈ F := by
      intro j hj
      rw [← himg] at hj
      obtain ⟨e, he, rfl⟩ := mem_image.1 hj
      have := (mem_filter.1 he).2
      rwa [ha e he] at this
    refine ⟨insert a U, by rw [card_insert_of_notMem haU, hUc], ?_⟩
    refine eq_frankl_of_erase_mem (by omega) hup hF (by rw [card_insert_of_notMem haU, hUc]) ?_
    intro j hj
    rcases mem_insert.1 hj with rfl | hjU
    · rw [erase_insert haU]; exact hUF
    · rw [erase_insert_of_ne (fun e => haU (by rw [e]; exact hjU))]; exact hmemU j hjU
  · -- all neighbours remove the same `b`: a sunflower, impossible
    exfalso
    have hbU : b ∈ U := by rw [← hb e0 he0]; exact he0'.1.2
    have hIc : (N.image Prod.fst).card = t + 1 := by
      rw [card_image_of_injOn, hNc]
      intro e he e' he' h
      exact Prod.ext h ((hb e he).trans (hb e' he').symm)
    have hI : ∀ x ∈ N.image Prod.fst, x ∉ U ∧ insert x (U.erase b) ∈ F := by
      intro x hx
      obtain ⟨e, he, rfl⟩ := mem_image.1 hx
      have h' := mem_filter.1 he
      simp only [mem_product, mem_sdiff, mem_univ, true_and] at h'
      rw [hb e he] at h'
      exact ⟨h'.1.1, h'.2⟩
    obtain ⟨x₂, hx₂, x₃, hx₃, x₄, hx₄, h23, h24, h34⟩ :=
      two_lt_card.1 (show 2 < (N.image Prod.fst).card by omega)
    have hKc : (U.erase b).card = t := by rw [card_erase_of_mem hbU, hUc]; omega
    obtain ⟨k, hk⟩ : (U.erase b).Nonempty := card_pos.1 (by omega)
    have hnK : ∀ x ∈ N.image Prod.fst, x ∉ U.erase b := fun x hx h =>
      (hI x hx).1 (mem_of_mem_erase h)
    have hne' : ∀ x ∈ N.image Prod.fst, b ≠ x := fun x hx e =>
      (hI x hx).1 (by rw [← e]; exact hbU)
    exact no_sunflower (by omega) hp0 hF hmin hE hKc hk (notMem_erase b U) (hnK _ hx₂)
      (hnK _ hx₃) (hnK _ hx₄) (hne' _ hx₂) (hne' _ hx₃) (hne' _ hx₄) h23 h24 h34
      (by rw [insert_erase hbU]; exact hUF) (hI _ hx₂).2 (hI _ hx₃).2 (hI _ hx₄).2

end Comb

/-! ### 5. The theorem -/

/-- **Uniqueness at the endpoint** (part (c) of the `p`-biased `t`-EKR theorem).  For `t ≥ 2` and
`p = 1/(t+1)`, a `t`-intersecting family with `μ_p(F) = p^t` is a `t`-umvirate or a
`(t,1)`-Frankl family `{A : |A ∩ S| ≥ t + 1}`, `|S| = t + 2`. -/
theorem isUmvirate_or_frankl_of_muP_eq_endpoint {t : ℕ} (ht : 2 ≤ t) {p : ℝ}
    (hp : p = 1 / (t + 1)) {F : Finset (Finset (Fin n))} (hF : IsTIntersecting t F)
    (hmu : muP p F = p ^ t) :
    IsUmvirate t F ∨
      ∃ S : Finset (Fin n), S.card = t + 2 ∧ F = univ.filter fun A => t + 1 ≤ (A ∩ S).card := by
  have hp0 := endpoint_p_pos hp
  have hp1 := endpoint_p_lt_one (by omega) hp
  have hup_le := (endpoint_spectral ht hp (isTIntersecting_upsetOf hF)).1
  have hFeq : upsetOf F = F := upsetOf_eq_of_muP_eq hp0 hp1 (by rw [hmu]; exact hup_le)
  have hup : IsUpset F := hFeq ▸ isUpset_upsetOf F
  have hz := (endpoint_spectral ht hp hF).2 hmu
  have hne : F.Nonempty := by
    rcases F.eq_empty_or_nonempty with h | h
    · subst h
      have := pow_pos hp0 t
      simp [muP] at hmu
      linarith
    · exact h
  by_cases hsmall : ∃ T ∈ F, T.card ≤ t
  · left
    obtain ⟨T, hT, hTc⟩ := hsmall
    have hTt : T.card = t := le_antisymm hTc (by simpa using hF T hT T hT)
    refine ⟨T, hTt, ?_⟩
    ext B
    simp only [mem_filter, mem_univ, true_and]
    constructor
    · intro hB
      have h1 := hF B hB T hT
      have : B ∩ T = T := eq_of_subset_of_card_le inter_subset_right (by omega)
      rw [← this]; exact inter_subset_left
    · intro hTB; exact hup T hT B hTB
  · right
    push Not at hsmall
    have hmin : ∀ B ∈ F, t + 1 ≤ B.card := fun B hB => hsmall B hB
    have hdeg : ∀ T : Finset (Fin n), t + 2 < T.card → mobius (indicator' F) T = 0 :=
      fun T hT => mobius_eq_zero_of_fhat hp0 hp1 (t := t + 2) _
        (fun S hS => hz S (by omega) (by omega)) hT
    refine frankl_core ht hp hup hF hne hmin hdeg fun U hU => ?_
    exact level_succ_eq hp0 hp1 _ (m := t + 1) (fun T hT => hdeg T (by omega)) hU
      (hz U (by omega) (by omega))

end

end Boolean.Friedgut
