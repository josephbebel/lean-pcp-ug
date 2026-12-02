import Grassmann.EKL.F2.InclusionExclusion
import Grassmann.EKL.F2.SubspaceMobius

/-!
# The weighted F₂ bound

This file proves the first part of Lemma 5.5 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's
lemma for functions on spaces of linear maps* (EKL): for a fixed frequency `X`,
`|∑_{(Y,Z) ∈ 𝓕₂(X)} f̂(Y) f̂(Z)|² ≤ ∑_{(i,j) ≠ (0,0)} ∑_{P, H} q^{7d(i+j)} |((L_P L_H f)²)^(X)|²`
(`f2_fixed_frequency_bound`). The ingredients are the coefficient bound `|α(P, H)| ≤ q^{2i² + 2j²}`
of Lemma 5.4 (`f2_alpha_norm_le`), counts of the subspaces `P` and `H` involved, and the
geometric-series estimate that makes the Cauchy–Schwarz weights sum to at most `1`
(`f2_support_weight_sum_le_one`). -/

noncomputable section

namespace Grassmann.EKL

open scoped Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

/-- The coefficient bound of EKL Lemma 5.4: for `(P, H) ≠ (⊥, ⊤)`,
`|α(P, H)| ≤ q^{2 (dim P)² + 2 (codim H)²}`. -/
theorem f2_alpha_norm_le (P : Submodule K V) (H : Submodule K W)
    (hnot : ¬ (P = ⊥ ∧ H = ⊤)) :
    ‖f2Alpha P H‖ ≤
      (Nat.card K : ℝ) ^
        (2 * (Module.finrank K P)^2 + 2 * (Module.finrank K (W ⧸ H))^2) := by
  have hbot := mu_bot_natAbs_bound (K := K) (E := V) P
  have htop := mu_top_natAbs_bound (K := K) (E := W) H
  unfold f2Alpha
  simp only [hnot, if_false, zero_sub, norm_neg, norm_mul]
  have hbotR : ‖((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ)‖ ≤
      (Nat.card K : ℝ) ^ (2 * (Module.finrank K P)^2) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast hbot
  have htopR : ‖((IncidenceAlgebra.mu ℤ) H (⊤ : Submodule K W) : ℂ)‖ ≤
      (Nat.card K : ℝ) ^ (2 * (Module.finrank K (W ⧸ H))^2) := by
    rw [Complex.norm_intCast, ← Int.cast_abs, Int.abs_eq_natAbs]
    exact_mod_cast htop
  calc
    ‖((IncidenceAlgebra.mu ℤ) (⊥ : Submodule K V) P : ℂ)‖ *
        ‖((IncidenceAlgebra.mu ℤ) H (⊤ : Submodule K W) : ℂ)‖ ≤
      (Nat.card K : ℝ) ^ (2 * (Module.finrank K P)^2) *
        (Nat.card K : ℝ) ^ (2 * (Module.finrank K (W ⧸ H))^2) :=
      mul_le_mul hbotR htopR (norm_nonneg _) (by positivity)
    _ = (Nat.card K : ℝ) ^
        (2 * (Module.finrank K P)^2 + 2 * (Module.finrank K (W ⧸ H))^2) := by
      rw [← pow_add]

theorem f2_alpha_bot_top : f2Alpha (⊥ : Submodule K V) (⊤ : Submodule K W) = 0 := by
  unfold f2Alpha
  simp only [and_self, if_true, IncidenceAlgebra.mu_self, Int.cast_one,
    one_mul, sub_self]

theorem f2_alpha_sq_le (P : Submodule K V) (H : Submodule K W)
    (i j : ℕ) (hP : Module.finrank K P = i)
    (hH : Module.finrank K (W ⧸ H) = j)
    (hnot : ¬ (P = ⊥ ∧ H = ⊤)) :
    ‖f2Alpha P H‖ ^ 2 ≤ (Nat.card K : ℝ) ^ (4 * i^2 + 4 * j^2) := by
  have h := f2_alpha_norm_le (K := K) (V := V) (W := W) P H hnot
  rw [hP, hH] at h
  have hpow : (Nat.card K : ℝ) ^ (4 * i^2 + 4 * j^2) =
      ((Nat.card K : ℝ) ^ (2 * i^2 + 2 * j^2)) ^ 2 := by
    rw [← pow_mul]
    congr 1
    ring
  rw [hpow]
  exact (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 h

theorem f2_weight_exponent_le (d t i j : ℕ)
    (hi : i ≤ d) (hj : j ≤ d)
    (hit : t + i ≤ 2 * d) (hjt : t + j ≤ 2 * d) :
    t * (i + j) + 4 * i^2 + 4 * j^2 + 2 * d * (i + j) ≤
      7 * d * (i + j) := by
  have hI : t + 4 * i ≤ 5 * d := by omega
  have hJ : t + 4 * j ≤ 5 * d := by omega
  nlinarith [Nat.mul_le_mul_right i hI, Nat.mul_le_mul_right j hJ]

theorem f2_weighted_coefficient_majorant (q d t i j : ℕ)
    (hq : 0 < q) (hi : i ≤ d) (hj : j ≤ d)
    (hit : t + i ≤ 2 * d) (hjt : t + j ≤ 2 * d) :
    q ^ (t * (i + j) + 4 * i^2 + 4 * j^2 + 2 * d * (i + j)) ≤
      q ^ (7 * d * (i + j)) := by
  apply Nat.pow_le_pow_right hq
  exact f2_weight_exponent_le d t i j hi hj hit hjt

lemma f2_partial_geometric (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (n : ℕ) :
    (∑ i ∈ Finset.range n, r ^ i) ≤ 4 / 3 := by
  have hr1 : r ≠ 1 := by linarith
  rw [geom_sum_eq hr1]
  have hpos : 0 < 1 - r := by linarith
  rw [show (r ^ n - 1) / (r - 1) = (1 - r ^ n) / (1 - r) by
    field_simp [ne_of_gt hpos]
    ring]
  rw [div_le_iff₀ hpos]
  have hpow : 0 ≤ r ^ n := pow_nonneg hr0 n
  nlinarith

theorem f2_geometric_sum_le_one (r : ℝ) (hr0 : 0 ≤ r)
    (hr : r ≤ 1 / 4) (d : ℕ) :
    (∑ i ∈ Finset.range (d + 1),
      (∑ j ∈ Finset.range (d + 1),
        if i = 0 ∧ j = 0 then 0 else r ^ (i + j))) ≤ 1 := by
  have hb : (∑ i ∈ Finset.range (d + 1), r ^ i) ≤ 4 / 3 :=
    f2_partial_geometric r hr0 hr (d + 1)
  have hterm (i j : ℕ) :
      (if i = 0 ∧ j = 0 then (0 : ℝ) else r ^ (i + j)) =
        r ^ i * r ^ j - (if i = 0 ∧ j = 0 then (1 : ℝ) else 0) := by
    by_cases h : i = 0 ∧ j = 0
    · rcases h with ⟨rfl, rfl⟩
      simp
    · simp [h, pow_add]
  simp_rw [hterm, Finset.sum_sub_distrib]
  have hdelta :
      (∑ i ∈ Finset.range (d + 1),
        (∑ j ∈ Finset.range (d + 1),
          if i = 0 ∧ j = 0 then (1 : ℝ) else 0)) = 1 := by
    simp [ite_and]
  rw [hdelta]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul]
  have hn : 0 ≤ (∑ i ∈ Finset.range (d + 1), r ^ i) := by positivity
  nlinarith

local instance f2BoundFiniteFrequency : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun X : W →ₗ[K] V => (X : W → V)) DFunLike.coe_injective
local instance f2BoundFintypeFrequency : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance f2BoundFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance f2BoundFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _

/-- There are at most `q^{rank X · i}` subspaces `P ≤ range X` of dimension `i`. -/
theorem f2_submodule_interval_card_le (X : W →ₗ[K] V) (i : ℕ) :
    Nat.card {P : Submodule K V //
        P ≤ LinearMap.range X ∧ Module.finrank K P = i} ≤
      Nat.card K ^ (Module.finrank K (LinearMap.range X) * i) := by
  let R := LinearMap.range X
  let φ : {P : Submodule K V //
      P ≤ R ∧ Module.finrank K P = i} →
      {Q : Submodule K R // Module.finrank K Q = i} := fun P =>
    ⟨Submodule.comap R.subtype P.1, by
      have he := Submodule.comapSubtypeEquivOfLe P.2.1
      exact he.finrank_eq.trans P.2.2⟩
  have hφ : Function.Injective φ := by
    intro P Q hPQ
    apply Subtype.ext
    have hP : (Submodule.comap R.subtype P.1).map R.subtype = P.1 := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr P.2.1]
    have hQ : (Submodule.comap R.subtype Q.1).map R.subtype = Q.1 := by
      rw [Submodule.map_comap_subtype, inf_eq_right.mpr Q.2.1]
    rw [← hP, ← hQ]
    exact congrArg (fun S : {Q : Submodule K R // Module.finrank K Q = i} =>
      S.1.map R.subtype) hPQ
  have hcard := Nat.card_le_card_of_injective φ hφ
  calc
    Nat.card {P : Submodule K V //
        P ≤ LinearMap.range X ∧ Module.finrank K P = i} ≤
        Nat.card {Q : Submodule K R // Module.finrank K Q = i} := hcard
    _ ≤ Nat.card K ^ (Module.finrank K R * i) :=
      submodule_finrank_card_le (K := K) (E := R) i
    _ = Nat.card K ^ (Module.finrank K (LinearMap.range X) * i) := by rfl

/-- There are at most `q^{rank X · j}` subspaces `H ≥ ker X` of codimension `j`. -/
theorem f2_quotient_interval_card_le (X : W →ₗ[K] V) (j : ℕ) :
    Nat.card {H : Submodule K W //
        LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j} ≤
      Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X) * j) := by
  let R := LinearMap.ker X
  let Q := W ⧸ R
  letI : Finite Q := Finite.of_surjective R.mkQ R.mkQ_surjective
  let φ : {H : Submodule K W //
      R ≤ H ∧ Module.finrank K (W ⧸ H) = j} →
      {S : Submodule K Q // Module.finrank K (Q ⧸ S) = j} := fun H =>
    ⟨Submodule.map R.mkQ H.1, by
      have he := Submodule.quotientQuotientEquivQuotient R H.1 H.2.1
      exact he.finrank_eq.trans H.2.2⟩
  have hφ : Function.Injective φ := by
    intro H H' hHH'
    apply Subtype.ext
    have hH : Submodule.comap R.mkQ (Submodule.map R.mkQ H.1) = H.1 := by
      rw [Submodule.comap_map_mkQ]
      exact sup_eq_right.mpr H.2.1
    have hH' : Submodule.comap R.mkQ (Submodule.map R.mkQ H'.1) = H'.1 := by
      rw [Submodule.comap_map_mkQ]
      exact sup_eq_right.mpr H'.2.1
    rw [← hH, ← hH']
    exact congrArg (Submodule.comap R.mkQ) (congrArg Subtype.val hHH')
  have hcard := Nat.card_le_card_of_injective φ hφ
  calc
    Nat.card {H : Submodule K W //
        LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j} ≤
        Nat.card {S : Submodule K Q // Module.finrank K (Q ⧸ S) = j} := hcard
    _ ≤ Nat.card K ^ (Module.finrank K Q * j) :=
      quotient_finrank_card_le (K := K) (E := Q) j
    _ = Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X) * j) := by rfl

/-- The Cauchy–Schwarz weights `q^{4i² + 4j²} / q^{7d(i+j)}` sum to at most `1` over the pairs
`(P, H)` with `P ≤ range X`, `H ≥ ker X`, `dim P, codim H ≤ d`, `(dim P, codim H) ≠ (0, 0)` and
`((L_P L_H f)²)^(X) ≠ 0`, when `f` has degree at most `d`. This is the final estimate in the
proof of EKL Lemma 5.5. -/
theorem f2_support_weight_sum_le_one
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0)
    (X : W →ₗ[K] V) :
    ∑ p ∈ ((Finset.univ.filter (fun P : Submodule K V =>
        P ≤ LinearMap.range X ∧ Module.finrank K P ≤ d)).product
        (Finset.univ.filter (fun H : Submodule K W =>
          LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) ≤ d))).filter
      (fun p => ¬ (Module.finrank K p.1 = 0 ∧
          Module.finrank K (W ⧸ p.2) = 0) ∧
        semanticCoeff ψ hψ
          (fun A => laplacianV ψ hψ p.1 (laplacianW ψ hψ p.2 f) A *
            laplacianV ψ hψ p.1 (laplacianW ψ hψ p.2 f) A) X ≠ 0),
      ((Nat.card K : ℝ) ^
          (4 * (Module.finrank K p.1)^2 +
            4 * (Module.finrank K (W ⧸ p.2))^2) /
        (Nat.card K : ℝ) ^
          (7 * d * (Module.finrank K p.1 +
            Module.finrank K (W ⧸ p.2)))) ≤ 1 := by
  classical
  let qR : ℝ := Nat.card K
  let c : Submodule K V → Submodule K W → ℂ := fun P H =>
    semanticCoeff ψ hψ
      (fun A => laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
        laplacianV ψ hψ P (laplacianW ψ hψ H f) A) X
  let s : Finset (Submodule K V × Submodule K W) :=
    (Finset.univ.filter (fun P : Submodule K V =>
      P ≤ LinearMap.range X ∧ Module.finrank K P ≤ d)).product
      (Finset.univ.filter (fun H : Submodule K W =>
        LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) ≤ d)) |>.filter
      (fun p => ¬ (Module.finrank K p.1 = 0 ∧
          Module.finrank K (W ⧸ p.2) = 0) ∧ c p.1 p.2 ≠ 0)
  let fw : (Submodule K V × Submodule K W) → ℝ := fun p =>
    qR ^ (4 * (Module.finrank K p.1)^2 +
      4 * (Module.finrank K (W ⧸ p.2))^2) /
      qR ^ (7 * d * (Module.finrank K p.1 +
        Module.finrank K (W ⧸ p.2)))
  let rankPair : (Submodule K V × Submodule K W) → ℕ × ℕ := fun p =>
    (Module.finrank K p.1, Module.finrank K (W ⧸ p.2))
  let rankTarget : Finset (ℕ × ℕ) :=
    (Finset.range (d + 1)).product (Finset.range (d + 1))
  have hqR : 0 < qR := by
    dsimp [qR]
    exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
  have hsupport : ∀ p ∈ s,
      Module.finrank K p.1 ≤ d ∧ Module.finrank K (W ⧸ p.2) ≤ d ∧
      Module.finrank K (LinearMap.range X) + Module.finrank K p.1 ≤ 2 * d ∧
      Module.finrank K (LinearMap.range X) +
        Module.finrank K (W ⧸ p.2) ≤ 2 * d := by
    intro p hp
    have hc : c p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2.2
    have hsupp := f2_support_of_doubleLaplacian_square_ne_zero
      ψ hψ p.1 p.2 f d hdeg X (by simpa [c] using hc)
    have hp' := (Finset.mem_filter.mp hp).1
    have hprod := Finset.mem_product.mp hp'
    have hP := (Finset.mem_filter.mp hprod.1).2
    have hH := (Finset.mem_filter.mp hprod.2).2
    exact ⟨hP.2, hH.2, hsupp.2.2.1, hsupp.2.2.2⟩
  have hPcard (i : ℕ) :
      (Finset.univ.filter (fun P : Submodule K V =>
        P ≤ LinearMap.range X ∧ Module.finrank K P = i)).card ≤
      Nat.card K ^ (Module.finrank K (LinearMap.range X) * i) := by
    have h := f2_submodule_interval_card_le (K := K) X i
    simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using h
  have hHcard (j : ℕ) :
      (Finset.univ.filter (fun H : Submodule K W =>
        LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j)).card ≤
      Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X) * j) := by
    have h := f2_quotient_interval_card_le (K := K) X j
    simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using h
  have hmap : ∀ p ∈ s, rankPair p ∈ rankTarget := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hprod := Finset.mem_product.mp hp'
    have hP := (Finset.mem_filter.mp hprod.1).2
    have hH := (Finset.mem_filter.mp hprod.2).2
    simp [rankPair, rankTarget, hP.2, hH.2]
  have hfiber := Finset.sum_fiberwise_of_maps_to
    (s := s) (t := rankTarget) (g := rankPair) hmap fw
  have hbound : ∀ i ∈ Finset.range (d + 1), ∀ j ∈ Finset.range (d + 1),
      (∑ p ∈ s with rankPair p = (i, j), fw p) ≤
        (if i = 0 ∧ j = 0 then 0 else
          (qR ^ (-2 * d : ℤ)) ^ (i + j)) := by
    intro i hi j hj
    let Fij := s.filter (fun p => rankPair p = (i, j))
    by_cases h00 : i = 0 ∧ j = 0
    · rw [if_pos h00]
      have hz : Fij = ∅ := by
        apply Finset.not_nonempty_iff_eq_empty.mp
        intro hne
        obtain ⟨p, hp⟩ := hne
        have hpGood := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
        have hr := (Finset.mem_filter.mp hp).2
        have hbad : Module.finrank K p.1 = 0 ∧
            Module.finrank K (W ⧸ p.2) = 0 := by
          constructor
          · simpa [rankPair, h00] using congrArg Prod.fst hr
          · simpa [rankPair, h00] using congrArg Prod.snd hr
        exact (hpGood.1 hbad).elim
      simp [Fij, hz]
    · by_cases hne : Fij.Nonempty
      · obtain ⟨p, hp⟩ := hne
        have hpS : p ∈ s := (Finset.mem_filter.mp hp).1
        have hr := (Finset.mem_filter.mp hp).2
        have hi' : Module.finrank K p.1 = i := congrArg Prod.fst hr
        have hj' : Module.finrank K (W ⧸ p.2) = j := congrArg Prod.snd hr
        have hs := hsupport p hpS
        have hi_le : i ≤ d := by simpa [hi'] using hs.1
        have hj_le : j ≤ d := by simpa [hj'] using hs.2.1
        have hit : Module.finrank K (LinearMap.range X) + i ≤ 2 * d :=
          by simpa [hi'] using hs.2.2.1
        have hjt : Module.finrank K (LinearMap.range X) + j ≤ 2 * d :=
          by simpa [hj'] using hs.2.2.2
        let Pij : Finset (Submodule K V) := Finset.univ.filter (fun P =>
          P ≤ LinearMap.range X ∧ Module.finrank K P = i)
        let Hij : Finset (Submodule K W) := Finset.univ.filter (fun H =>
          LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j)
        have hsub : Fij ⊆ Pij.product Hij := by
          intro p hp
          have hpS := (Finset.mem_filter.mp hp).1
          have hpProd := Finset.mem_product.mp (Finset.mem_filter.mp hpS).1
          have hP0 := (Finset.mem_filter.mp hpProd.1).2
          have hH0 := (Finset.mem_filter.mp hpProd.2).2
          have hr := (Finset.mem_filter.mp hp).2
          apply Finset.mem_product.mpr
          constructor
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, ⟨hP0.1, congrArg Prod.fst hr⟩⟩
          · apply Finset.mem_filter.mpr
            exact ⟨Finset.mem_univ _, ⟨hH0.1, congrArg Prod.snd hr⟩⟩
        let val : ℝ := qR ^ (4 * i^2 + 4 * j^2) /
          qR ^ (7 * d * (i + j))
        have hval : ∀ p ∈ Fij, fw p = val := by
          intro p hp
          have hr := (Finset.mem_filter.mp hp).2
          have hi' : Module.finrank K p.1 = i := congrArg Prod.fst hr
          have hj' : Module.finrank K (W ⧸ p.2) = j := congrArg Prod.snd hr
          simp [fw, val, hi', hj']
        have hcard : (Pij.product Hij).card ≤
            Nat.card K ^ (Module.finrank K (LinearMap.range X) * (i + j)) := by
          rw [show (Pij.product Hij).card = Pij.card * Hij.card by
            exact Finset.card_product Pij Hij]
          calc
            Pij.card * Hij.card ≤
                (Nat.card K ^ (Module.finrank K (LinearMap.range X) * i)) *
                  (Nat.card K ^
                    (Module.finrank K (W ⧸ LinearMap.ker X) * j)) :=
              Nat.mul_le_mul (by simpa [Pij] using hPcard i)
                (by simpa [Hij] using hHcard j)
            _ = Nat.card K ^
                (Module.finrank K (LinearMap.range X) * (i + j)) := by
              rw [← pow_add]
              congr 1
              have hrank : Module.finrank K (LinearMap.range X) =
                  Module.finrank K (W ⧸ LinearMap.ker X) :=
                (LinearMap.quotKerEquivRange X).finrank_eq.symm
              rw [← hrank]
              ring
        have hcardR : ((Pij.product Hij).card : ℝ) ≤
            qR ^ (Module.finrank K (LinearMap.range X) * (i + j)) := by
          dsimp [qR]
          exact_mod_cast hcard
        have hsum : (∑ p ∈ Fij, fw p) = (Fij.card : ℝ) * val := by
          calc
            _ = ∑ p ∈ Fij, val := Finset.sum_congr rfl (fun p hp => hval p hp)
            _ = Fij.card • val := Finset.sum_const val
            _ = (Fij.card : ℝ) * val := by simp [nsmul_eq_mul]
        have hsum_le : (∑ p ∈ Fij, fw p) ≤
            qR ^ (Module.finrank K (LinearMap.range X) * (i + j)) * val := by
          rw [hsum]
          gcongr
          have hcardF : (Fij.card : ℝ) ≤ ((Pij.product Hij).card : ℝ) := by
            exact_mod_cast Finset.card_le_card hsub
          exact hcardF.trans hcardR
        have hexp := f2_weight_exponent_le d
          (Module.finrank K (LinearMap.range X)) i j hi_le hj_le hit hjt
        have hq1 : (1 : ℝ) ≤ qR := by
          dsimp [qR]
          exact_mod_cast (Nat.one_le_iff_ne_zero.mpr
            (Nat.card_ne_zero.mpr ⟨inferInstance, inferInstance⟩))
        rw [if_neg h00]
        calc
          _ ≤ qR ^ (Module.finrank K (LinearMap.range X) * (i + j)) * val := hsum_le
          _ = qR ^ (Module.finrank K (LinearMap.range X) * (i + j) +
              4 * i^2 + 4 * j^2) /
              qR ^ (7 * d * (i + j)) := by
            dsimp [val]
            rw [← mul_div_assoc, ← pow_add]
            congr 1 <;> ring
          _ ≤ (qR ^ (-2 * d : ℤ)) ^ (i + j) := by
            have hq0 : qR ≠ 0 := ne_of_gt hqR
            rw [← zpow_natCast qR
                (Module.finrank K (LinearMap.range X) * (i + j) + 4 * i^2 + 4 * j^2),
              ← zpow_natCast qR (7 * d * (i + j)), ← zpow_sub₀ hq0,
              ← zpow_natCast (qR ^ (-2 * d : ℤ)) (i + j), ← zpow_mul]
            apply zpow_le_zpow_right₀ hq1
            have hz : ((Module.finrank K (LinearMap.range X) * (i + j) +
                4 * i^2 + 4 * j^2 : ℕ) : ℤ) +
                  2 * (d : ℤ) * (i + j) ≤ (7 * d * (i + j) : ℕ) := by
              exact_mod_cast hexp
            push_cast
            nlinarith
      · have hz : Fij = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        simp only [Fij, hz, Finset.sum_empty, if_neg h00]
        positivity
  rw [← hfiber]
  dsimp [rankTarget]
  rw [Finset.sum_product]
  calc
    _ ≤ ∑ i ∈ Finset.range (d + 1),
          ∑ j ∈ Finset.range (d + 1),
            (if i = 0 ∧ j = 0 then 0 else
              (qR ^ (-2 * d : ℤ)) ^ (i + j)) := by
      apply Finset.sum_le_sum
      intro i hi
      apply Finset.sum_le_sum
      intro j hj
      exact hbound i hi j hj
    _ ≤ 1 := by
      by_cases hd0 : d = 0
      · simp [hd0]
      · have hdpos : 0 < d := Nat.pos_of_ne_zero hd0
        have hq2 : (2 : ℝ) ≤ qR := by
          dsimp [qR]
          exact_mod_cast (Finite.one_lt_card : 2 ≤ Nat.card K)
        have hq1 : (1 : ℝ) ≤ qR := le_trans (by norm_num) hq2
        have hle : (-2 * (d : ℤ)) ≤ (-2 : ℤ) := by omega
        have hp := zpow_le_zpow_right₀ hq1 hle
        have hs : (4 : ℝ) ≤ qR ^ 2 := by
          nlinarith [sq_nonneg (qR - 2)]
        have hres : qR ^ (-2 * (d : ℤ)) ≤ 1 / 4 := by
          calc
            qR ^ (-2 * (d : ℤ)) ≤ qR ^ (-2 : ℤ) := hp
            _ = 1 / (qR ^ 2) := by norm_num [zpow_neg, one_div]
            _ ≤ 1 / 4 := one_div_le_one_div_of_le (by norm_num) hs
        simpa [qR] using f2_geometric_sum_le_one
          (qR ^ (-2 * (d : ℤ))) (by positivity) hres d

/-- First part of **EKL Lemma 5.5**: if `f` has degree at most `d`, then for every frequency `X`,
`|∑_{(Y,Z) ∈ 𝓕₂(X)} f̂(Y) f̂(Z)|²` is at most the sum over `(i, j) ≠ (0, 0)`, `i, j ≤ d`, and over
`P ≤ range X` of dimension `i` and `H ≥ ker X` of codimension `j`, of
`q^{7d(i+j)} |((L_P L_H f)²)^(X)|²`. -/
theorem f2_fixed_frequency_bound
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0)
    (X : W →ₗ[K] V) :
    ‖∑ Y : W →ₗ[K] V,
        if f2Predicate X Y (X - Y) then
          semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0‖ ^ 2 ≤
      ∑ i ∈ Finset.range (d + 1),
        ∑ j ∈ Finset.range (d + 1),
          if i = 0 ∧ j = 0 then 0 else
            ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                P ≤ LinearMap.range X ∧ Module.finrank K P = i),
              ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                  LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
    (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
                  ‖semanticCoeff ψ hψ
                    (fun A =>
                      laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
                        laplacianV ψ hψ P (laplacianW ψ hψ H f) A) X‖ ^ 2 := by
  classical
  let c : Submodule K V → Submodule K W → ℂ := fun P H =>
    semanticCoeff ψ hψ
      (fun A =>
        laplacianV ψ hψ P (laplacianW ψ hψ H f) A *
          laplacianV ψ hψ P (laplacianW ψ hψ H f) A) X
  let α : Submodule K V → Submodule K W → ℂ := fun P H => f2Alpha P H
  have hagg :
      (∑ Y : W →ₗ[K] V,
        if f2Predicate X Y (X - Y) then
          semanticCoeff ψ hψ f Y * semanticCoeff ψ hψ f (X - Y) else 0) =
        ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
            P ≤ LinearMap.range X),
          ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
              LinearMap.ker X ≤ H), α P H * c P H := by
    rw [← f2_pair_reindex ψ hψ f X]
    rw [f2_signed_aggregate ψ hψ f X]
  rw [hagg]
  have hnorm :
      ‖∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H), α P H * c P H‖ ≤
      ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H), ‖α P H * c P H‖ := by
    calc
      _ ≤ ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X),
          ‖∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
              LinearMap.ker X ≤ H), α P H * c P H‖ := norm_sum_le _ _
      _ ≤ _ := by
        apply Finset.sum_le_sum
        intro P hP
        exact norm_sum_le _ _
  have hsqnorm :
      ‖∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H), α P H * c P H‖ ^ 2 ≤
      (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H), ‖α P H * c P H‖) ^ 2 :=
    (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
  let sP : Finset (Submodule K V) := Finset.univ.filter (fun P =>
    P ≤ LinearMap.range X ∧ Module.finrank K P ≤ d)
  let sH : Finset (Submodule K W) := Finset.univ.filter (fun H =>
    LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) ≤ d)
  let s : Finset (Submodule K V × Submodule K W) :=
    (sP.product sH).filter (fun p =>
      ¬ (Module.finrank K p.1 = 0 ∧ Module.finrank K (W ⧸ p.2) = 0) ∧
        c p.1 p.2 ≠ 0)
  have hzero (P : Submodule K V) (H : Submodule K W)
      (hP : P ≤ LinearMap.range X) (hH : LinearMap.ker X ≤ H)
      (hnot : ¬ (P ∈ sP ∧ H ∈ sH ∧
        ¬ (Module.finrank K P = 0 ∧ Module.finrank K (W ⧸ H) = 0) ∧
        c P H ≠ 0)) :
      α P H * c P H = 0 := by
    by_cases hc : c P H = 0
    · simp [hc]
    · by_cases hsmall : Module.finrank K P ≤ d ∧
          Module.finrank K (W ⧸ H) ≤ d
      · by_cases hzeroRank : Module.finrank K P = 0 ∧
            Module.finrank K (W ⧸ H) = 0
        · have hPbot : P = (⊥ : Submodule K V) :=
            Submodule.finrank_eq_zero.mp hzeroRank.1
          have hQdim := Submodule.finrank_quotient_add_finrank H
          have hHtop : H = (⊤ : Submodule K W) := by
            apply Submodule.eq_top_of_finrank_eq
            omega
          rw [hPbot, hHtop]
          dsimp [α]
          rw [f2_alpha_bot_top]
          simp
        · exfalso
          apply hnot
          exact ⟨by simp [sP, hP, hsmall.1],
            by simp [sH, hH, hsmall.2], hzeroRank, hc⟩
      · have hc' : c P H = 0 := by
          by_contra hc'
          have hsupp := f2_support_of_doubleLaplacian_square_ne_zero
            ψ hψ P H f d hdeg X (by simpa [c] using hc')
          exact hsmall ⟨hsupp.1, hsupp.2.1⟩
        exact (hc hc').elim
  let base : Finset (Submodule K V × Submodule K W) :=
    (Finset.univ.filter (fun P : Submodule K V =>
      P ≤ LinearMap.range X)).product
      (Finset.univ.filter (fun H : Submodule K W => LinearMap.ker X ≤ H))
  have hsbase : s ⊆ base := by
    intro p hp
    have hp' := (Finset.mem_filter.mp hp).1
    have hprod := Finset.mem_product.mp hp'
    have hP := (Finset.mem_filter.mp hprod.1).2.1
    have hH := (Finset.mem_filter.mp hprod.2).2.1
    have hPmem : p.1 ∈ Finset.univ.filter (fun P : Submodule K V =>
        P ≤ LinearMap.range X) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hP⟩
    have hHmem : p.2 ∈ Finset.univ.filter (fun H : Submodule K W =>
        LinearMap.ker X ≤ H) := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hH⟩
    simpa [base] using (Finset.mem_product.mpr ⟨
      hPmem, hHmem⟩)
  have hsumfilter :
      (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
          P ≤ LinearMap.range X),
        ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H), ‖α P H * c P H‖) =
      ∑ p ∈ s, ‖α p.1 p.2 * c p.1 p.2‖ := by
    rw [← Finset.sum_product']
    symm
    apply Finset.sum_subset hsbase
    intro p hpbase hps
    have hp' := (Finset.mem_product.mp hpbase)
    have hnot : ¬ (p.1 ∈ sP ∧ p.2 ∈ sH ∧
        (¬ (Module.finrank K p.1 = 0 ∧ Module.finrank K (W ⧸ p.2) = 0) ∧
          c p.1 p.2 ≠ 0)) := by
      intro h
      apply hps
      exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨h.1, h.2.1⟩,
        ⟨h.2.2.1, h.2.2.2⟩⟩
    have hpbase' : p.1 ∈ Finset.univ.filter (fun P : Submodule K V =>
        P ≤ LinearMap.range X) ∧
        p.2 ∈ Finset.univ.filter (fun H : Submodule K W =>
          LinearMap.ker X ≤ H) := by
      simpa [base] using hpbase
    have hz := hzero p.1 p.2
      (Finset.mem_filter.mp hpbase'.1).2
      (Finset.mem_filter.mp hpbase'.2).2 hnot
    simpa using congrArg norm hz
  calc
    _ ≤ (∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
        P ≤ LinearMap.range X),
      ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
          LinearMap.ker X ≤ H), ‖α P H * c P H‖) ^ 2 := hsqnorm
    _ = (∑ p ∈ s, ‖α p.1 p.2 * c p.1 p.2‖) ^ 2 := by rw [hsumfilter]
    _ ≤ _ := by
      let qR : ℝ := Nat.card K
      let r : (Submodule K V × Submodule K W) → ℝ := fun p =>
        ‖α p.1 p.2 * c p.1 p.2‖
      let fw : (Submodule K V × Submodule K W) → ℝ := fun p =>
        qR ^ (4 * (Module.finrank K p.1)^2 +
          4 * (Module.finrank K (W ⧸ p.2))^2) /
          qR ^ (7 * d * (Module.finrank K p.1 +
            Module.finrank K (W ⧸ p.2)))
      let gw : (Submodule K V × Submodule K W) → ℝ := fun p =>
        qR ^ (7 * d * (Module.finrank K p.1 +
          Module.finrank K (W ⧸ p.2))) * ‖c p.1 p.2‖ ^ 2
      have hqR : 0 < qR := by
        dsimp [qR]
        exact_mod_cast (Nat.card_pos : 0 < Nat.card K)
      have hf : ∀ p ∈ s, 0 ≤ fw p := by
        intro p hp
        dsimp [fw]
        positivity
      have hg : ∀ p ∈ s, 0 ≤ gw p := by
        intro p hp
        dsimp [gw]
        positivity
      have hterm : ∀ p ∈ s, r p ^ 2 ≤ fw p * gw p := by
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        have hprod := Finset.mem_product.mp hp'
        have hPmem := (Finset.mem_filter.mp hprod.1).2
        have hHmem := (Finset.mem_filter.mp hprod.2).2
        have hi : Module.finrank K p.1 ≤ d := hPmem.2
        have hj : Module.finrank K (W ⧸ p.2) ≤ d := hHmem.2
        have hne : ¬ (p.1 = (⊥ : Submodule K V) ∧
            p.2 = (⊤ : Submodule K W)) := by
          intro hbad
          have hzeroRank : Module.finrank K p.1 = 0 ∧
              Module.finrank K (W ⧸ p.2) = 0 := by
            rw [hbad.1, hbad.2]
            have ht := Submodule.finrank_quotient_add_finrank (⊤ : Submodule K W)
            rw [finrank_top] at ht
            constructor
            · simp
            · omega
          exact (Finset.mem_filter.mp hp).2.1 hzeroRank
        have ha := f2_alpha_sq_le p.1 p.2
          (Module.finrank K p.1) (Module.finrank K (W ⧸ p.2)) rfl rfl hne
        dsimp [r, fw, gw]
        rw [norm_mul]
        have hmul : (‖α p.1 p.2‖ * ‖c p.1 p.2‖) ^ 2 =
            ‖α p.1 p.2‖ ^ 2 * ‖c p.1 p.2‖ ^ 2 := by ring
        rw [hmul]
        have ha' : ‖α p.1 p.2‖ ^ 2 ≤
            qR ^ (4 * (Module.finrank K p.1)^2 +
              4 * (Module.finrank K (W ⧸ p.2))^2) := by
          simpa [α, qR] using ha
        calc
          ‖α p.1 p.2‖ ^ 2 * ‖c p.1 p.2‖ ^ 2 ≤
              qR ^ (4 * (Module.finrank K p.1)^2 +
                4 * (Module.finrank K (W ⧸ p.2))^2) *
                ‖c p.1 p.2‖ ^ 2 :=
            mul_le_mul_of_nonneg_right ha' (sq_nonneg _)
          _ = (qR ^ (4 * (Module.finrank K p.1)^2 +
                4 * (Module.finrank K (W ⧸ p.2))^2) /
              qR ^ (7 * d * (Module.finrank K p.1 +
                Module.finrank K (W ⧸ p.2)))) *
                (qR ^ (7 * d * (Module.finrank K p.1 +
                Module.finrank K (W ⧸ p.2))) *
                ‖c p.1 p.2‖ ^ 2) := by
            field_simp [ne_of_gt hqR]
      have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul s hf hg hterm
      have hsupport : ∀ p ∈ s,
          Module.finrank K p.1 ≤ d ∧
            Module.finrank K (W ⧸ p.2) ≤ d ∧
            Module.finrank K (LinearMap.range X) + Module.finrank K p.1 ≤ 2 * d ∧
            Module.finrank K (LinearMap.range X) +
              Module.finrank K (W ⧸ p.2) ≤ 2 * d := by
        intro p hp
        have hc : c p.1 p.2 ≠ 0 := (Finset.mem_filter.mp hp).2.2
        simpa [c] using f2_support_of_doubleLaplacian_square_ne_zero
          ψ hψ p.1 p.2 f d hdeg X (by simpa [c] using hc)
      have hPcard (i : ℕ) :
          (Finset.univ.filter (fun P : Submodule K V =>
            P ≤ LinearMap.range X ∧ Module.finrank K P = i)).card ≤
            Nat.card K ^ (Module.finrank K (LinearMap.range X) * i) := by
        have h := f2_submodule_interval_card_le (K := K) X i
        simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using h
      have hHcard (j : ℕ) :
          (Finset.univ.filter (fun H : Submodule K W =>
            LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j)).card ≤
            Nat.card K ^ (Module.finrank K (W ⧸ LinearMap.ker X) * j) := by
        have h := f2_quotient_interval_card_le (K := K) X j
        simpa [Fintype.card_subtype, Nat.card_eq_fintype_card] using h
      let rankPair : (Submodule K V × Submodule K W) → ℕ × ℕ := fun p =>
        (Module.finrank K p.1, Module.finrank K (W ⧸ p.2))
      let rankTarget : Finset (ℕ × ℕ) :=
        (Finset.range (d + 1)).product (Finset.range (d + 1))
      have hmap : ∀ p ∈ s, rankPair p ∈ rankTarget := by
        intro p hp
        have hp' := (Finset.mem_filter.mp hp).1
        have hprod := Finset.mem_product.mp hp'
        have hP := (Finset.mem_filter.mp hprod.1).2
        have hH := (Finset.mem_filter.mp hprod.2).2
        simp [rankPair, rankTarget, hP.2, hH.2]
      have hfiber := Finset.sum_fiberwise_of_maps_to
        (s := s) (t := rankTarget) (g := rankPair) hmap gw
      have hgw :
          ∑ p ∈ s, gw p ≤
            ∑ i ∈ Finset.range (d + 1),
              ∑ j ∈ Finset.range (d + 1),
                if i = 0 ∧ j = 0 then 0 else
                  ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                      P ≤ LinearMap.range X ∧ Module.finrank K P = i),
                    ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                        LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                      (Nat.card K : ℝ) ^ (7 * d * (i + j)) *
                        ‖c P H‖ ^ 2 := by
        rw [← hfiber]
        dsimp [rankTarget]
        rw [Finset.sum_product]
        apply Finset.sum_le_sum
        intro i hi
        apply Finset.sum_le_sum
        intro j hj
        by_cases h00 : i = 0 ∧ j = 0
        · rw [if_pos h00]
          have hz : (∑ p ∈ s.filter (fun p => rankPair p = (i, j)), gw p) = 0 := by
            apply Finset.sum_eq_zero
            intro p hp
            have hpGood := (Finset.mem_filter.mp (Finset.mem_filter.mp hp).1).2
            have hr := (Finset.mem_filter.mp hp).2
            have hbad : Module.finrank K p.1 = 0 ∧
                Module.finrank K (W ⧸ p.2) = 0 := by
              constructor
              · simpa [rankPair, h00] using congrArg Prod.fst hr
              · simpa [rankPair, h00] using congrArg Prod.snd hr
            exact (hpGood.1 hbad).elim
          exact hz.le
        · let Pij : Finset (Submodule K V) := Finset.univ.filter (fun P =>
            P ≤ LinearMap.range X ∧ Module.finrank K P = i)
          let Hij : Finset (Submodule K W) := Finset.univ.filter (fun H =>
            LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j)
          let G : (Submodule K V × Submodule K W) → ℝ := fun p =>
            qR ^ (7 * d * (i + j)) * ‖c p.1 p.2‖ ^ 2
          have hsub : s.filter (fun p => rankPair p = (i, j)) ⊆
              Pij.product Hij := by
            intro p hp
            have hpS := (Finset.mem_filter.mp hp).1
            have hpProd := Finset.mem_product.mp (Finset.mem_filter.mp hpS).1
            have hP0 := (Finset.mem_filter.mp hpProd.1).2
            have hH0 := (Finset.mem_filter.mp hpProd.2).2
            have hr := (Finset.mem_filter.mp hp).2
            have hi' : Module.finrank K p.1 = i := by
              exact congrArg Prod.fst hr
            have hj' : Module.finrank K (W ⧸ p.2) = j := by
              exact congrArg Prod.snd hr
            apply Finset.mem_product.mpr
            constructor
            · apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, ⟨hP0.1, hi'⟩⟩
            · apply Finset.mem_filter.mpr
              exact ⟨Finset.mem_univ _, ⟨hH0.1, hj'⟩⟩
          have hsumG :
              (∑ p ∈ s.filter (fun p => rankPair p = (i, j)), gw p) =
                ∑ p ∈ s.filter (fun p => rankPair p = (i, j)), G p := by
            apply Finset.sum_congr rfl
            intro p hp
            have hr := (Finset.mem_filter.mp hp).2
            have hi' : Module.finrank K p.1 = i := congrArg Prod.fst hr
            have hj' : Module.finrank K (W ⧸ p.2) = j := congrArg Prod.snd hr
            dsimp [gw, G]
            rw [hi', hj']
          rw [if_neg h00]
          rw [hsumG]
          calc
            _ ≤ ∑ p ∈ Pij.product Hij, G p :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub (by
                intro p hp hps
                dsimp [G]
                positivity)
            _ = ∑ P ∈ Pij, ∑ H ∈ Hij, G (P, H) := by
              exact Finset.sum_product Pij Hij G
            _ = ∑ P ∈ Finset.univ.filter (fun P : Submodule K V =>
                P ≤ LinearMap.range X ∧ Module.finrank K P = i),
                ∑ H ∈ Finset.univ.filter (fun H : Submodule K W =>
                    LinearMap.ker X ≤ H ∧ Module.finrank K (W ⧸ H) = j),
                  (Nat.card K : ℝ) ^ (7 * d * (i + j)) * ‖c P H‖ ^ 2 := by
              simp [Pij, Hij, G, qR]
      have hfw : ∑ p ∈ s, fw p ≤ 1 := by
        simpa [s, fw, qR, c] using
          f2_support_weight_sum_le_one ψ hψ f d hdeg X
      calc
        (∑ p ∈ s, r p) ^ 2 ≤
            (∑ p ∈ s, fw p) * ∑ p ∈ s, gw p := hcs
        _ ≤ 1 * ∑ p ∈ s, gw p := by
          gcongr
        _ ≤ _ := by
          simpa using hgw


end Grassmann.EKL
