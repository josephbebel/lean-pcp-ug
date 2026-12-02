import Boolean.KindlerSafra.Degree
import Boolean.KindlerSafra.AValued.Main

/-!
# Kindler–Safra for `A`-valued functions with a low-degree junta

The `A`-valued analogue of `Boolean.KindlerSafra.Degree`: the `A`-valued `K`-junta of
`ks_main_uniform_A` can be taken to have Fourier degree `≤ t`.

The degree step needs a lower bound for the Fourier tail of an `A`-valued junta with a nonzero
coefficient above level `t`, generalising `tailWeight_ge_of_dependsOn`. At an
inclusion-maximal (here: maximal-cardinality) `S` with `ĝ(S) ≠ 0`, `|S| > t`, the Möbius
coefficient is `ĝ(S) κ^{|S|}` with `κ² = 1/(p(1-p))`, and `S ⊆ J`. The Möbius coefficient
`∑_{B ⊆ S} ±g(B)` is an integer combination `∑_{a ∈ A} c_a a` with `|c_a| ≤ 2^{|S|} ≤ 2^K`;
such combinations form a finite set `mobiusVals A (2^K)`, so their nonzero squares are bounded
below by some `δ(A, K) > 0` (`exists_mobiusVals_gap`). Hence `tail ≥ δ (p(1-p))^K`.
For `p ∈ [a,b]` this is at least `δ pqab(a,b)^K`, where `pqab(a,b) = min(a(1-a), b(1-b))`.
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### The finite set of possible Möbius coefficients -/

/-- Integer combinations `∑_{a ∈ A} c_a a` with `|c_a| ≤ N`. -/
def mobiusVals (A : Finset ℝ) (N : ℕ) : Finset ℝ :=
  (Fintype.piFinset fun _ : A => Finset.Icc (-(N : ℤ)) N).image
    fun c => ∑ a : A, (c a : ℝ) * (a : ℝ)

/-- The nonzero elements of `mobiusVals A N` have squares bounded below. -/
theorem exists_mobiusVals_gap (A : Finset ℝ) (N : ℕ) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ v ∈ mobiusVals A N, v ≠ 0 → δ ≤ v ^ 2 := by
  classical
  set T := (mobiusVals A N).filter (· ≠ 0)
  by_cases hT : T.Nonempty
  · obtain ⟨v₀, hv₀, hmin⟩ := T.exists_min_image (fun v => v ^ 2) hT
    have hv₀0 : v₀ ≠ 0 := (mem_filter.mp hv₀).2
    refine ⟨v₀ ^ 2, by positivity, fun v hv hv0 => hmin v (mem_filter.mpr ⟨hv, hv0⟩)⟩
  · refine ⟨1, one_pos, fun v hv hv0 => absurd ⟨v, mem_filter.mpr ⟨hv, hv0⟩⟩ hT⟩

/-- The Möbius coefficient of an `A`-valued function at `S` lies in `mobiusVals A N` once
`2^{|S|} ≤ N`. -/
theorem mobius_mem_mobiusVals {A : Finset ℝ} {h : Finset (Fin n) → ℝ} (hh : ∀ x, h x ∈ A)
    {S : Finset (Fin n)} {N : ℕ} (hN : 2 ^ S.card ≤ N) : mobius h S ∈ mobiusVals A N := by
  classical
  set c : A → ℤ := fun a =>
    ∑ B ∈ S.powerset, if h B = (a : ℝ) then (-1 : ℤ) ^ (S \ B).card else 0 with hc
  refine mem_image.mpr ⟨c, Fintype.mem_piFinset.mpr fun a => ?_, ?_⟩
  · have hbd : |c a| ≤ 2 ^ S.card := by
      calc |c a| ≤ ∑ B ∈ S.powerset,
            |(if h B = (a : ℝ) then (-1 : ℤ) ^ (S \ B).card else 0)| :=
            abs_sum_le_sum_abs _ _
        _ ≤ ∑ _B ∈ S.powerset, (1 : ℤ) := by
            refine sum_le_sum fun B _ => ?_
            split_ifs <;> simp
        _ = 2 ^ S.card := by simp [card_powerset]
    have hN' : (2 : ℤ) ^ S.card ≤ N := by exact_mod_cast hN
    rw [mem_Icc]
    constructor <;> [linarith [neg_abs_le (c a)]; linarith [le_abs_self (c a)]]
  · simp only [hc]
    push_cast
    simp_rw [sum_mul]
    rw [sum_comm]
    unfold mobius
    refine sum_congr rfl fun B _ => ?_
    rw [Fintype.sum_eq_single (⟨h B, hh B⟩ : A)]
    · simp
    · intro a ha
      have : h B ≠ (a : ℝ) := fun e => ha (Subtype.ext e.symm)
      simp [this]

/-! ### The tail gap for `A`-valued juntas -/

/-- **Junta tail gap, `A`-valued.** If nonzero elements `v` of `mobiusVals A N` satisfy
`δ ≤ v²` (`δ ≥ 0`), then an `A`-valued `g` depending on `J` with `2^{|J|} ≤ N` and a nonzero Fourier
coefficient above level `t` has tail weight at least `δ (p(1-p))^{|J|}`. -/
theorem tailWeight_ge_of_dependsOn_A (hp0 : 0 < p) (hp1 : p < 1) {t : ℕ} {A : Finset ℝ}
    {N : ℕ} {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ : ∀ v ∈ mobiusVals A N, v ≠ 0 → δ ≤ v ^ 2)
    {g : Finset (Fin n) → ℝ} (hg : ∀ x, g x ∈ A) {J : Finset (Fin n)} (hJ : Boolean.Friedgut.DependsOn J g)
    (hJN : 2 ^ J.card ≤ N)
    (hne : ∃ S : Finset (Fin n), t < S.card ∧ fhat p g S ≠ 0) :
    δ * (p * (1 - p)) ^ J.card ≤ tailWeight p t g := by
  classical
  have hq : 0 < 1 - p := by linarith
  set 𝒮 := univ.filter (fun S : Finset (Fin n) => t < S.card ∧ fhat p g S ≠ 0)
  have h𝒮 : 𝒮.Nonempty := by
    obtain ⟨S, hS⟩ := hne
    exact ⟨S, by simp [𝒮, hS]⟩
  obtain ⟨A₀, hA, hAmax⟩ := exists_max_image 𝒮 card h𝒮
  simp only [𝒮, mem_filter, mem_univ, true_and] at hA hAmax
  set κ := -Real.sqrt ((1 - p) / p) - Real.sqrt (p / (1 - p))
  have hmob : mobius g A₀ = fhat p g A₀ * κ ^ A₀.card := by
    rw [mobius_eq_sum_fhat hp0 hp1, sum_eq_single A₀]
    · rw [mobius_chi_self]
    · intro S _ hSA
      by_cases hAS : A₀ ⊆ S
      · have hss : A₀ ⊂ S := ssubset_of_subset_of_ne hAS (Ne.symm hSA)
        have hcard : A₀.card < S.card := card_lt_card hss
        have : fhat p g S = 0 := by
          by_contra h0
          have := hAmax S ⟨lt_trans hA.1 hcard, h0⟩
          omega
        rw [this, zero_mul]
      · rw [mobius_chi_eq_zero hAS, mul_zero]
    · intro h; exact absurd (mem_univ A₀) h
  have hκ2 : κ ^ 2 = 1 / (p * (1 - p)) := sq_mobius_chi_self hp0 hp1
  have hmob0 : mobius g A₀ ≠ 0 := by
    rw [hmob]
    refine mul_ne_zero hA.2 (pow_ne_zero _ ?_)
    intro h0
    rw [h0, zero_pow two_ne_zero] at hκ2
    have : (0 : ℝ) < 1 / (p * (1 - p)) := by positivity
    linarith
  have hAJ : A₀ ⊆ J := by
    intro i hiA
    by_contra hiJ
    refine hmob0 (mobius_eq_zero_of_insert_invariant hiA fun B => hJ _ _ fun j hj => ?_)
    have : j ≠ i := fun h => hiJ (h ▸ hj)
    simp [this]
  have hAN : 2 ^ A₀.card ≤ N :=
    (Nat.pow_le_pow_right (by norm_num) (card_le_card hAJ)).trans hJN
  have hδle := hδ _ (mobius_mem_mobiusVals hg hAN) hmob0
  have hpq : 0 < p * (1 - p) := by positivity
  have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
  have hkey : δ ≤ fhat p g A₀ ^ 2 * (1 / (p * (1 - p))) ^ A₀.card := by
    rw [← hκ2, ← pow_mul, mul_comm 2, pow_mul, ← mul_pow, ← hmob]
    exact hδle
  have hA2 : δ * (p * (1 - p)) ^ A₀.card ≤ fhat p g A₀ ^ 2 := by
    rw [one_div, inv_pow, ← div_eq_mul_inv, le_div_iff₀ (pow_pos hpq _)] at hkey
    exact hkey
  have hJA : δ * (p * (1 - p)) ^ J.card ≤ δ * (p * (1 - p)) ^ A₀.card :=
    mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hpq.le hpq1 (card_le_card hAJ)) hδ0
  refine hJA.trans (hA2.trans ?_)
  unfold tailWeight
  exact single_le_sum (f := fun S => fhat p g S ^ 2) (fun _ _ => sq_nonneg _)
    (by simp [hA.1])

/-- An `A`-valued `K`-junta close to a function with small tail has no Fourier weight above
`t`, once `(2 + 2c) ε < δ pqab(a,b)^K`, where `δ` is a gap for `mobiusVals A (2^K)`. -/
theorem fhat_eq_zero_of_close_junta_A {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hap : a ≤ p)
    (hpb : p ≤ b) (hp0 : 0 < p) (hp1 : p < 1) {t K : ℕ} {A : Finset ℝ} {δ : ℝ} (hδ0 : 0 < δ)
    (hδ : ∀ v ∈ mobiusVals A (2 ^ K), v ≠ 0 → δ ≤ v ^ 2)
    {f h : Finset (Fin n) → ℝ} (hh : ∀ x, h x ∈ A)
    (hK : DependsOnAtMost K h) {c ε : ℝ} (htail : tailWeight p t f ≤ ε)
    (hdist : Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε)
    (hsmall : (2 + 2 * c) * ε < δ * pqab a b ^ K) :
    ∀ S : Finset (Fin n), t < S.card → fhat p h S = 0 := by
  intro S hS
  by_contra h0
  obtain ⟨J, hJK, hJ⟩ := hK
  have hge := tailWeight_ge_of_dependsOn_A hp0 hp1 hδ0.le hδ hh hJ
    (Nat.pow_le_pow_right (by norm_num) hJK) ⟨S, hS, h0⟩
  have hle := tailWeight_le_of_close hp0 hp1 t f h
  have hpq0 : 0 ≤ pqab a b := (pqab_pos ha hb (hap.trans hpb)).le
  have hpq1 : p * (1 - p) ≤ 1 := by nlinarith
  have e1 : pqab a b ^ K ≤ (p * (1 - p)) ^ K := pow_le_pow_left₀ hpq0 (pqab_le hap hpb) K
  have e2 : (p * (1 - p)) ^ K ≤ (p * (1 - p)) ^ J.card :=
    pow_le_pow_of_le_one (by nlinarith) hpq1 hJK
  have e3 : δ * pqab a b ^ K ≤ δ * (p * (1 - p)) ^ J.card :=
    mul_le_mul_of_nonneg_left (e1.trans e2) hδ0.le
  linarith

/-- **Theorem 3.6 for `A`-valued functions with a low-degree junta**, p-biased cube, uniform on
compact `p`-ranges. -/
theorem ks_degree_uniform_A (A : Finset ℝ) (hA : A.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), (∀ x, f x ∈ A) →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ, (∀ x, h x ∈ A) ∧ DependsOnAtMost K h ∧
              (∀ S : Finset (Fin n), t < S.card → fhat p h S = 0) ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε := by
  by_cases hab : a ≤ b
  swap
  · exact ⟨1, one_pos, 1, one_pos, 0, fun p hap hpb => absurd (hap.trans hpb) hab⟩
  obtain ⟨ε₁, hε₁, c, hc, K, H⟩ := ks_main_uniform_A A hA ha hb t ht
  obtain ⟨δ, hδ0, hδ⟩ := exists_mobiusVals_gap A (2 ^ K)
  have hP := pqab_pos ha hb hab
  refine ⟨min ε₁ (δ * pqab a b ^ K / (2 + 2 * c)), lt_min hε₁ (by positivity), c, hc, K,
    fun p hap hpb n f hf ε hε hεlt => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  obtain ⟨h, hh, hK, hdist, hne⟩ := H p hap hpb n f hf ε hε (hεlt.trans_le (min_le_left _ _))
  have hsmall : (2 + 2 * c) * ε < δ * pqab a b ^ K := by
    have := hεlt.trans_le (min_le_right _ _)
    rw [lt_div_iff₀ (by positivity)] at this
    linarith
  exact ⟨h, hh, hK,
    fhat_eq_zero_of_close_junta_A ha hb hap hpb hp0 hp1 hδ0 hδ hh hK hε hdist hsmall, hdist, hne⟩

end

end
end Boolean.KindlerSafra

namespace Boolean.KindlerSafra
open Boolean.Friedgut

/-- **Theorem 3.6 (Kindler–Safra) for `A`-valued functions, degree version**, p-biased cube,
uniform on compact `p`-ranges (Filmus' note, end of §3). For a finite nonempty `A ⊂ ℝ`,
`0 < a`, `b < 1`, `t ≥ 1` there are `ε₀ > 0`, `c > 0`, `K` depending only on `A, a, b, t` such
that every `A`-valued `f` with `∑_{|S|>t} f̂(S)² ≤ ε < ε₀` has an `A`-valued `K`-junta `h` of
Fourier degree `≤ t` with `E(f - h)² ≤ c ε` and `Pr[f ≠ h] ≤ c ε`.

`c`, `K` are those of `ks_main_uniform_A`; `ε₀ = min ε₀^{KS} (δ pqab(a,b)^K / (2 + 2c))` with
`δ = δ(A, K) > 0` a lower bound for the nonzero squared Möbius coefficients of `A`-valued
`K`-juntas (`exists_mobiusVals_gap`). -/
theorem kindler_safra_degree_uniform_A (A : Finset ℝ) (hA : A.Nonempty) {a b : ℝ} (ha : 0 < a)
    (hb : b < 1) (t : ℕ) (ht : 1 ≤ t) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧ ∃ K : ℕ,
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), (∀ x, f x ∈ A) →
          ∀ ε : ℝ, tailWeight p t f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ, (∀ x, h x ∈ A) ∧ DependsOnAtMost K h ∧
              (∀ S : Finset (Fin n), t < S.card → fhat p h S = 0) ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε :=
  Boolean.KindlerSafra.ks_degree_uniform_A A hA ha hb t ht

end Boolean.KindlerSafra
