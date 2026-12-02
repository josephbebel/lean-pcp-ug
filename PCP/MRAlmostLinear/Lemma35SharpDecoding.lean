import PCP.MRLowDegree.Theorem21.Parameters

/-!
# The quartic field-size condition at the paper's threshold (Lemma 3.5)

The decoding step behind Lemma 3.5 of Moshkovitz–Raz (MR), *Sub-constant error probabilistically
checkable proof of almost-linear size*, uses the Chebyshev sampler argument of Lemma 10.2 of
Moshkovitz–Raz, *Sub-constant error low degree test of almost-linear size*. Its side condition
is the quartic inequality `64 (1/|K| + 1/|F|) < ε⁴`, where `ε = 2^7 · δ_paper` and
`δ_paper = m ((1/|K|)^(1/8) + (m d₀/|F|)^(1/4))` is the paper's threshold with coefficient `1`
on both root terms (`PCP.MRLowDegree.mrTheorem21DeltaLowerBoundPaper`).

This file proves `formalMR21QuarticFieldBudgetPaper_of_pos`: the inequality holds for every
finite `K, F` with `m ≥ 1` and `d₀ ≥ 1`, with no lower bound on the field sizes, because
`ε⁴ ≥ 128⁴ (1/|K| + 1/|F|)` and `128⁴ = 2^28` exceeds `64`.
-/

namespace PCP.MRAlmostLinear
section
open PCP.MRLowDegree

noncomputable section

/-- Pure real arithmetic: `(a+b)^4 ≥ a^4 + b^4` for nonnegative `a, b`
(`(a+b)^4 - a^4 - b^4 = 4a³b + 6a²b² + 4ab³ ≥ 0`). -/
private theorem add_pow_four_ge_paper {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    a ^ (4 : ℕ) + b ^ (4 : ℕ) ≤ (a + b) ^ (4 : ℕ) := by
  nlinarith [mul_nonneg (mul_nonneg (mul_nonneg ha ha) ha) hb,
    mul_nonneg (mul_nonneg ha hb) (mul_nonneg ha hb),
    mul_nonneg ha (mul_nonneg (mul_nonneg hb hb) hb)]

/--
The quartic field-size condition of the Chebyshev sampler step (Lemma 10.2 of the low degree
test paper) at the paper's coefficient-`1` threshold `mrTheorem21DeltaLowerBoundPaper`:
`64 (1/|K| + 1/|F|) < (2^7 · δ_paper)⁴` for every finite `K, F` with `m ≥ 1`, `d₀ ≥ 1`.

The statement is `PCP.MRLowDegree.formalMR21QuarticFieldBudget K F m d0` unfolded, which
`PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos` also proves. The proof drops the factor
`m ≥ 1`, splits `(a + b)⁴ ≥ a⁴ + b⁴`, and uses `(1/|K|)^(1/2) ≥ 1/|K|` and
`m d₀/|F| ≥ 1/|F|`.
-/
theorem formalMR21QuarticFieldBudgetPaper_of_pos
    {K F : Type*} [Fintype K] [Fintype F] {m d0 : ℕ}
    (hKcard : 0 < Fintype.card K) (hFcard : 0 < Fintype.card F)
    (hm : 1 ≤ m) (hd0 : 1 ≤ d0) :
    64 * (1 / (Fintype.card K : ℝ) + 1 / (Fintype.card F : ℝ)) <
      (mrPlanePointSoundnessConstant * mrTheorem21DeltaLowerBoundPaper K F m d0)
        ^ (4 : ℕ) := by
  unfold mrTheorem21DeltaLowerBoundPaper mrPlanePointSoundnessConstant
  set cK : ℝ := (Fintype.card K : ℝ) with hcK
  set cF : ℝ := (Fintype.card F : ℝ) with hcF
  have hcK_pos : 0 < cK := by rw [hcK]; exact_mod_cast hKcard
  have hcF_pos : 0 < cF := by rw [hcF]; exact_mod_cast hFcard
  have h1leK : (1 : ℝ) ≤ cK := by rw [hcK]; exact_mod_cast hKcard
  have hmR : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hd0R : (1 : ℝ) ≤ (d0 : ℝ) := by exact_mod_cast hd0
  have hinvK_pos : (0 : ℝ) < 1 / cK := by positivity
  have hinvF_pos : (0 : ℝ) < 1 / cF := by positivity
  have hinvK_le_one : 1 / cK ≤ 1 := by rw [div_le_one hcK_pos]; exact h1leK
  set E : ℝ := mrEighthRoot (1 / cK) with hE
  set G : ℝ := mrFourthRoot ((m : ℝ) * ((d0 : ℝ) / cF)) with hG
  have hE_nonneg : 0 ≤ E := mrEighthRoot_nonneg
  have hG_nonneg : 0 ≤ G := mrFourthRoot_nonneg
  -- `E^8 = 1/|K|`, hence `E^4 = √(1/|K|) ≥ 1/|K|` on `[0,1]`.
  have hE8 : E ^ (8 : ℕ) = 1 / cK := by
    rw [hE]; exact mrEighthRoot_pow_eight (le_of_lt hinvK_pos)
  have hE4_sq : (E ^ (4 : ℕ)) ^ (2 : ℕ) = 1 / cK := by
    rw [← hE8]; ring
  have hE4_nonneg : 0 ≤ E ^ (4 : ℕ) := by positivity
  have hE4_le_one : E ^ (4 : ℕ) ≤ 1 := by
    nlinarith [hE4_sq, hE4_nonneg, hinvK_le_one]
  have hE4 : 1 / cK ≤ E ^ (4 : ℕ) := by
    nlinarith [hE4_sq, hE4_nonneg, hE4_le_one]
  -- `G^4 = m·d0/|F| ≥ 1/|F|`.
  have hG4 : G ^ (4 : ℕ) = (m : ℝ) * ((d0 : ℝ) / cF) := by
    rw [hG]; exact mrFourthRoot_pow_four (by positivity)
  have hG4ge : 1 / cF ≤ G ^ (4 : ℕ) := by
    rw [hG4]
    have hmd : (1 : ℝ) ≤ (m : ℝ) * (d0 : ℝ) := by nlinarith [hmR, hd0R]
    have hrw : (m : ℝ) * ((d0 : ℝ) / cF) = ((m : ℝ) * (d0 : ℝ)) * (1 / cF) := by ring
    rw [hrw]
    nlinarith [mul_le_mul_of_nonneg_right hmd (le_of_lt hinvF_pos)]
  -- `ε_paper = 128·m·(E + G) ≥ 128·(E + G)` (dropping the `m ≥ 1` factor).
  have hεge : 128 * E + 128 * G ≤ 128 * ((m : ℝ) * (E + G)) := by
    have hcast : 128 * ((m : ℝ) * (E + G)) = (128 * E + 128 * G) * (m : ℝ) := by ring
    rw [hcast]
    nlinarith [mul_le_mul_of_nonneg_left hmR (by positivity : (0 : ℝ) ≤ 128 * E + 128 * G)]
  -- `ε_paper^4 ≥ (128E)^4 + (128G)^4 = 128^4·E^4 + 128^4·G^4`.
  have hsplit : (128 * E) ^ (4 : ℕ) + (128 * G) ^ (4 : ℕ) ≤ (128 * E + 128 * G) ^ (4 : ℕ) :=
    add_pow_four_ge_paper (by positivity) (by positivity)
  have hε4ge : 128 ^ 4 * E ^ (4 : ℕ) + 128 ^ 4 * G ^ (4 : ℕ) ≤
      (128 * ((m : ℝ) * (E + G))) ^ (4 : ℕ) := by
    have hstep : (128 * E + 128 * G) ^ (4 : ℕ) ≤
        (128 * ((m : ℝ) * (E + G))) ^ (4 : ℕ) :=
      pow_le_pow_left₀ (by positivity) hεge 4
    have hexp : (128 * E) ^ (4 : ℕ) + (128 * G) ^ (4 : ℕ) =
        128 ^ 4 * E ^ (4 : ℕ) + 128 ^ 4 * G ^ (4 : ℕ) := by ring
    linarith [hexp ▸ hsplit, hstep]
  -- Each term exceeds the corresponding term on the left.
  have hKterm : 64 * (1 / cK) < 128 ^ 4 * E ^ (4 : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left hE4 (by norm_num : (0 : ℝ) ≤ 128 ^ 4), hinvK_pos]
  have hFterm : 64 * (1 / cF) < 128 ^ 4 * G ^ (4 : ℕ) := by
    nlinarith [mul_le_mul_of_nonneg_left hG4ge (by norm_num : (0 : ℝ) ≤ 128 ^ 4), hinvF_pos]
  linarith [hKterm, hFterm, hε4ge]

end

end
end PCP.MRAlmostLinear
