import UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileTensorization
import UniqueGames.LongCodeMOO.Smoothed.InfluenceTailProfile
import UniqueGames.LongCodeMOO.Smoothed.InfluenceBudget

/-!
# UniqueGames.ConstantRegime.InfluenceList.Smoothed.TailProfileTensorization

Tail-profile tensorization input for the smoothed long-code route.

This file connects the paper-faithful high-degree tail profile estimates to
the abstract two-endpoint tail-profile tensorization theorem.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Convert a `Fin R` profile into a natural-number profile supported on `range R`. -/
def natPrefixProfile {R : ℕ} (p : Fin R → ℝ) : ℕ → ℝ :=
  fun k => if hk : k < R then p ⟨k, hk⟩ else 0

/-- Summing a converted profile over `range R` recovers the original `Fin R` sum. -/
theorem sum_range_natPrefixProfile_eq
    {R : ℕ} (p : Fin R → ℝ) :
    (Finset.range R).sum (fun k => natPrefixProfile p k) =
      ∑ i : Fin R, p i := by
  rw [← Fin.sum_univ_eq_sum_range (fun k => natPrefixProfile p k) R]
  simp [natPrefixProfile]

/-- Nonnegativity transfers from a `Fin R` profile to its natural-number prefix profile. -/
theorem natPrefixProfile_nonneg
    {R : ℕ} {p : Fin R → ℝ}
    (hp : ∀ i, 0 ≤ p i) :
    ∀ k, k < R → 0 ≤ natPrefixProfile p k := by
  intro k hk
  simp [natPrefixProfile, hk, hp]

/-- The low-degree influence profile of the left smoothed endpoint. -/
def longCodeLowDegreeInfluenceProfile
    {q R : ℕ} [NeZero q] (d : ℕ) (h : LongCodeRealFunc q R) : ℕ → ℝ :=
  natPrefixProfile fun i =>
    longCodeLowDegreeInfluence (q := q) (R := R) d h i

/-- The full smoothed influence profile of an endpoint. -/
def longCodeWeightedInfluenceProfile
    {q R : ℕ} [NeZero q] (ρ : ℝ) (h : LongCodeRealFunc q R) : ℕ → ℝ :=
  natPrefixProfile fun i =>
    longCodeWeightedInfluence (q := q) (R := R) ρ h i

/-- The high-degree tail profile of a smoothed endpoint. -/
def longCodeHighDegreeTailProfileNat
    {q R : ℕ} [NeZero q] (ρ : ℝ) (d : ℕ)
    (h : LongCodeRealFunc q R) : ℕ → ℝ :=
  natPrefixProfile (longCodeHighDegreeTailProfile (q := q) (R := R) ρ d h)

/-- Smoothed influence is bounded by low-degree influence plus the actual tail profile. -/
theorem longCodeWeightedInfluence_le_lowDegree_add_highDegreeTailProfile
    {q R : ℕ} [NeZero q] {ρ : ℝ} (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (h : LongCodeRealFunc q R) (i : Fin R) :
    longCodeWeightedInfluence (q := q) (R := R) ρ h i
      ≤
    longCodeLowDegreeInfluence (q := q) (R := R) d h i +
      longCodeHighDegreeTailProfile (q := q) (R := R) ρ d h i := by
  rw [longCodeWeightedInfluence_eq_lowDegree_add_highDegree
    (q := q) (R := R) ρ d h i]
  have hlow :
      longCodeLowDegreeWeightedInfluence (q := q) (R := R) ρ d h i
        ≤ longCodeLowDegreeInfluence (q := q) (R := R) d h i :=
    longCodeLowDegreeWeightedInfluence_le_lowDegreeInfluence
      (q := q) (R := R) hρ0 hρ1 d i h
  simpa [longCodeHighDegreeTailProfile] using
    add_le_add_right hlow
      (longCodeHighDegreeWeightedInfluence (q := q) (R := R) ρ d h i)

/--
Build the low-degree tail-profile context for smoothed long-code endpoints.

The right endpoint is already transported; callers can use
`longCodeLowDegreeInfluence_permute` and `longCodeWeightedInfluence_permute`
outside this theorem when their no-common hypothesis is stated in untransported
coordinates.
-/
theorem lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon
    {q R : ℕ} [NeZero q] {ρ τ Rtail : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hτ_nonneg : 0 ≤ τ)
    (hα_nonneg : ∀ k, k < R → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < R → 0 ≤ β k)
    (hαsum : (Finset.range R).sum (fun k => α k) ≤ 1)
    (hβsum : (Finset.range R).sum (fun k => β k) ≤ 1)
    (hα_dom :
      ∀ k, ∀ hk : k < R,
        α k ≤ longCodeWeightedInfluence (q := q) (R := R) ρ f ⟨k, hk⟩)
    (hβ_dom :
      ∀ k, ∀ hk : k < R,
        β k ≤ longCodeWeightedInfluence (q := q) (R := R) ρ g ⟨k, hk⟩)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g i)
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget ρ d R ≤ Rtail) :
    LowDegreeTailProfileContext R α β
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d g)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d g)
      τ Rtail := by
  constructor
  · exact hτ_nonneg
  · exact hα_nonneg
  · exact hβ_nonneg
  · exact natPrefixProfile_nonneg fun i =>
      longCodeHighDegreeTailProfile_nonneg (q := q) (R := R) hρ0 d f i
  · exact natPrefixProfile_nonneg fun i =>
      longCodeHighDegreeTailProfile_nonneg (q := q) (R := R) hρ0 d g i
  · intro k hk
    have hweighted :=
      longCodeWeightedInfluence_le_lowDegree_add_highDegreeTailProfile
        (q := q) (R := R) hρ0 hρ1 d f ⟨k, hk⟩
    have hdom := hα_dom k hk
    simp [longCodeLowDegreeInfluenceProfile, longCodeHighDegreeTailProfileNat,
      natPrefixProfile, hk]
    exact hdom.trans hweighted
  · intro k hk
    have hweighted :=
      longCodeWeightedInfluence_le_lowDegree_add_highDegreeTailProfile
        (q := q) (R := R) hρ0 hρ1 d g ⟨k, hk⟩
    have hdom := hβ_dom k hk
    simp [longCodeLowDegreeInfluenceProfile, longCodeHighDegreeTailProfileNat,
      natPrefixProfile, hk]
    exact hdom.trans hweighted
  · intro k hk
    simpa [longCodeLowDegreeInfluenceProfile, natPrefixProfile, hk] using
      hno ⟨k, hk⟩
  · exact hαsum
  · exact hβsum
  · calc
      (Finset.range R).sum
          (fun k =>
            combinedTailProfile
              (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
              (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d g) k)
          =
        ∑ i : Fin R,
          longCodeTwoHighDegreeTailProfile (q := q) (R := R) ρ d f g i := by
          simp only [combinedTailProfile, longCodeHighDegreeTailProfileNat,
            longCodeTwoHighDegreeTailProfile]
          rw [Finset.sum_add_distrib, sum_range_natPrefixProfile_eq,
            sum_range_natPrefixProfile_eq, ← Finset.sum_add_distrib]
      _ ≤ 2 * longCodeDegreeTailBudget ρ d R :=
        sum_two_longCodeHighDegreeWeightedInfluence_le_two_degreeTailBudget_of_unitInterval
          (q := q) (R := R) ρ d f g hf0 hf1 hg0 hg1
      _ ≤ Rtail := htail_budget

/--
Bundled smoothed long-code hypotheses that supply the abstract low-degree
tail-profile tensorization context.
-/
structure SmoothedLongCodeTailProfileContext
    {q R : ℕ} [NeZero q] (ρ τ Rtail : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ) : Prop where
  rho_nonneg : 0 ≤ ρ
  rho_le_one : ρ ≤ 1
  f_nonneg : ∀ x, 0 ≤ f x
  f_le_one : ∀ x, f x ≤ 1
  g_nonneg : ∀ x, 0 ≤ g x
  g_le_one : ∀ x, g x ≤ 1
  tau_nonneg : 0 ≤ τ
  alpha_nonneg : ∀ k, k < R → 0 ≤ α k
  beta_nonneg : ∀ k, k < R → 0 ≤ β k
  alpha_sum : (Finset.range R).sum (fun k => α k) ≤ 1
  beta_sum : (Finset.range R).sum (fun k => β k) ≤ 1
  alpha_dom :
    ∀ k, ∀ hk : k < R,
      α k ≤ longCodeWeightedInfluence (q := q) (R := R) ρ f ⟨k, hk⟩
  beta_dom :
    ∀ k, ∀ hk : k < R,
      β k ≤ longCodeWeightedInfluence (q := q) (R := R) ρ g ⟨k, hk⟩
  no_common :
    ∀ i : Fin R,
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d g i)
          ≤ τ
  tail_budget : 2 * longCodeDegreeTailBudget ρ d R ≤ Rtail

/-- Bundled smoothed long-code hypotheses plus a coordinate-replacement step sequence. -/
structure SmoothedLongCodeTailProfileReplacementContext
    {q R : ℕ} [NeZero q] (E : ℕ → ℝ) (C ρ τ Rtail : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ) : Prop where
  C_nonneg : 0 ≤ C
  profile : SmoothedLongCodeTailProfileContext ρ τ Rtail d f g α β
  step :
    ∀ k, k < R →
      E (k + 1) ≤ E k + C * commonInfluenceStepError α β k

/-- Bundled version of `lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon`. -/
theorem lowDegreeTailProfileContext_of_smoothedLongCodeTailProfileContext
    {q R : ℕ} [NeZero q] {ρ τ Rtail : ℝ} {d : ℕ}
    {f g : LongCodeRealFunc q R} {α β : ℕ → ℝ}
    (h : SmoothedLongCodeTailProfileContext ρ τ Rtail d f g α β) :
    LowDegreeTailProfileContext R α β
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d g)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d g)
      τ Rtail := by
  exact lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon
    (q := q) (R := R) h.rho_nonneg h.rho_le_one d f g α β
    h.f_nonneg h.f_le_one h.g_nonneg h.g_le_one h.tau_nonneg
    h.alpha_nonneg h.beta_nonneg h.alpha_sum h.beta_sum
    h.alpha_dom h.beta_dom h.no_common h.tail_budget

/--
Direct tensorized replacement theorem from the smoothed long-code
tail-profile hypotheses.
-/
theorem tensorizedReplacement_le_initial_add_of_smoothedLongCodeTailProfile
    {q R : ℕ} [NeZero q] {E : ℕ → ℝ} {C ρ τ Rtail : ℝ} {d : ℕ}
    {f g : LongCodeRealFunc q R} {α β : ℕ → ℝ}
    (h :
      SmoothedLongCodeTailProfileReplacementContext
        E C ρ τ Rtail d f g α β) :
    E R ≤ E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  let lowCtx :
      LowDegreeTailProfileReplacementContext E R α β
        (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
        (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d g)
        (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
        (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d g)
        C τ Rtail :=
    { C_nonneg := h.C_nonneg
      profile := lowDegreeTailProfileContext_of_smoothedLongCodeTailProfileContext
        (q := q) (R := R) h.profile
      step := h.step }
  exact tensorizedReplacement_le_initial_add_lowDegreeTailProfileBudget lowCtx

/--
Transported version of the smoothed long-code low-degree tail-profile context.

This is the form used on one verifier edge: the right endpoint is composed
with the edge permutation, while the no-common low-degree hypothesis is stated
in the original right-coordinate labels as `g (π i)`.
-/
theorem lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon_transport
    {q R : ℕ} [NeZero q] {ρ τ Rtail : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ1 : ρ ≤ 1)
    (d : ℕ) (π : Equiv.Perm (Fin R))
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ)
    (hf0 : ∀ x, 0 ≤ f x) (hf1 : ∀ x, f x ≤ 1)
    (hg0 : ∀ x, 0 ≤ g x) (hg1 : ∀ x, g x ≤ 1)
    (hτ_nonneg : 0 ≤ τ)
    (hα_nonneg : ∀ k, k < R → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < R → 0 ≤ β k)
    (hαsum : (Finset.range R).sum (fun k => α k) ≤ 1)
    (hβsum : (Finset.range R).sum (fun k => β k) ≤ 1)
    (hα_dom :
      ∀ k, ∀ hk : k < R,
        α k ≤ longCodeWeightedInfluence (q := q) (R := R) ρ f ⟨k, hk⟩)
    (hβ_dom :
      ∀ k, ∀ hk : k < R,
        β k ≤
          longCodeWeightedInfluence (q := q) (R := R) ρ
            (longCodePermuteRealFunc (q := q) (R := R) π g) ⟨k, hk⟩)
    (hno :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
            ≤ τ)
    (htail_budget :
      2 * longCodeDegreeTailBudget ρ d R ≤ Rtail) :
    LowDegreeTailProfileContext R α β
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      τ Rtail := by
  have hno_perm :
      ∀ i : Fin R,
        min
          (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
          (longCodeLowDegreeInfluence (q := q) (R := R) d
            (longCodePermuteRealFunc (q := q) (R := R) π g) i)
            ≤ τ := by
    intro i
    simpa [longCodeLowDegreeInfluence_permute (q := q) (R := R) π d g i]
      using hno i
  exact lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon
    (q := q) (R := R) hρ0 hρ1 d f
    (longCodePermuteRealFunc (q := q) (R := R) π g) α β
    hf0 hf1
    (longCodePermuteRealFunc_nonneg (q := q) (R := R) π g hg0)
    (longCodePermuteRealFunc_le_one (q := q) (R := R) π g hg1)
    hτ_nonneg hα_nonneg hβ_nonneg hαsum hβsum
    hα_dom hβ_dom hno_perm htail_budget

/--
Bundled transported smoothed long-code hypotheses for one permutation edge.
-/
structure SmoothedLongCodeTransportTailProfileContext
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (ρ τ Rtail : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ) : Prop where
  rho_nonneg : 0 ≤ ρ
  rho_le_one : ρ ≤ 1
  f_nonneg : ∀ x, 0 ≤ f x
  f_le_one : ∀ x, f x ≤ 1
  g_nonneg : ∀ x, 0 ≤ g x
  g_le_one : ∀ x, g x ≤ 1
  tau_nonneg : 0 ≤ τ
  alpha_nonneg : ∀ k, k < R → 0 ≤ α k
  beta_nonneg : ∀ k, k < R → 0 ≤ β k
  alpha_sum : (Finset.range R).sum (fun k => α k) ≤ 1
  beta_sum : (Finset.range R).sum (fun k => β k) ≤ 1
  alpha_dom :
    ∀ k, ∀ hk : k < R,
      α k ≤ longCodeWeightedInfluence (q := q) (R := R) ρ f ⟨k, hk⟩
  beta_dom :
    ∀ k, ∀ hk : k < R,
      β k ≤
        longCodeWeightedInfluence (q := q) (R := R) ρ
          (longCodePermuteRealFunc (q := q) (R := R) π g) ⟨k, hk⟩
  no_common :
    ∀ i : Fin R,
      min
        (longCodeLowDegreeInfluence (q := q) (R := R) d f i)
        (longCodeLowDegreeInfluence (q := q) (R := R) d g (π i))
          ≤ τ
  tail_budget : 2 * longCodeDegreeTailBudget ρ d R ≤ Rtail

/-- Transported smoothed long-code hypotheses plus a coordinate-replacement step sequence. -/
structure SmoothedLongCodeTransportTailProfileReplacementContext
    {q R : ℕ} [NeZero q] (π : Equiv.Perm (Fin R))
    (E : ℕ → ℝ) (C ρ τ Rtail : ℝ) (d : ℕ)
    (f g : LongCodeRealFunc q R) (α β : ℕ → ℝ) : Prop where
  C_nonneg : 0 ≤ C
  profile : SmoothedLongCodeTransportTailProfileContext π ρ τ Rtail d f g α β
  step :
    ∀ k, k < R →
      E (k + 1) ≤ E k + C * commonInfluenceStepError α β k

/-- Convert transported smoothed long-code hypotheses to the abstract low-degree tail context. -/
theorem lowDegreeTailProfileContext_of_smoothedLongCodeTransportTailProfileContext
    {q R : ℕ} [NeZero q] {π : Equiv.Perm (Fin R)}
    {ρ τ Rtail : ℝ} {d : ℕ}
    {f g : LongCodeRealFunc q R} {α β : ℕ → ℝ}
    (h : SmoothedLongCodeTransportTailProfileContext π ρ τ Rtail d f g α β) :
    LowDegreeTailProfileContext R α β
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
      (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
      (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d
        (longCodePermuteRealFunc (q := q) (R := R) π g))
      τ Rtail := by
  exact lowDegreeTailProfileContext_of_smoothedLongCodeNoCommon_transport
    (q := q) (R := R) h.rho_nonneg h.rho_le_one d π f g α β
    h.f_nonneg h.f_le_one h.g_nonneg h.g_le_one h.tau_nonneg
    h.alpha_nonneg h.beta_nonneg h.alpha_sum h.beta_sum
    h.alpha_dom h.beta_dom h.no_common h.tail_budget

/--
Direct tensorized replacement theorem for one transported smoothed long-code
edge.
-/
theorem tensorizedReplacement_le_initial_add_of_smoothedLongCodeTransportTailProfile
    {q R : ℕ} [NeZero q] {π : Equiv.Perm (Fin R)}
    {E : ℕ → ℝ} {C ρ τ Rtail : ℝ} {d : ℕ}
    {f g : LongCodeRealFunc q R} {α β : ℕ → ℝ}
    (h :
      SmoothedLongCodeTransportTailProfileReplacementContext
        π E C ρ τ Rtail d f g α β) :
    E R ≤ E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  let lowCtx :
      LowDegreeTailProfileReplacementContext E R α β
        (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d f)
        (longCodeLowDegreeInfluenceProfile (q := q) (R := R) d
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d f)
        (longCodeHighDegreeTailProfileNat (q := q) (R := R) ρ d
          (longCodePermuteRealFunc (q := q) (R := R) π g))
        C τ Rtail :=
    { C_nonneg := h.C_nonneg
      profile :=
        lowDegreeTailProfileContext_of_smoothedLongCodeTransportTailProfileContext
          (q := q) (R := R) h.profile
      step := h.step }
  exact tensorizedReplacement_le_initial_add_lowDegreeTailProfileBudget lowCtx

end

end UniqueGames.ConstantRegime
