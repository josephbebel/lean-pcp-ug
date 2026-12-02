import UniqueGames.InfluenceList.Replacement.Tensorization

/-!
# UniqueGames.ConstantRegime.InfluenceList.TwoEndpoint.TailProfileTensorization

Dimension-free tail-profile tensorization for the two-endpoint Borell route.

The earlier scalar-tail tensorization bound pays for a coordinatewise tail by
`m * tail`.  Rao's smoothing argument instead uses the summed high-degree tail
profile and Cauchy-Schwarz:

`∑ᵢ sqrt (min αᵢ βᵢ) (αᵢ + βᵢ) ≤ 2 sqrt τ + 2 sqrt Rtail`.

This is the arithmetic part of that corrected route.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- The combined high-degree tail profile from the two endpoints. -/
def combinedTailProfile (tailα tailβ : ℕ → ℝ) : ℕ → ℝ :=
  fun k => tailα k + tailβ k

/--
Bundled hypotheses for the Rao/MOO tail-profile summation estimate.

`α` and `β` are the endpoint martingale variance profiles, while `tail` is the
summed high-degree smoothing tail profile.  The key point is that the theorem
uses `∑ tailᵢ ≤ Rtail`, not a coordinatewise scalar tail paid `m` times.
-/
structure TailProfileVarianceContext
    (m : ℕ) (α β tail : ℕ → ℝ) (τ Rtail : ℝ) : Prop where
  tau_nonneg : 0 ≤ τ
  alpha_nonneg : ∀ k, k < m → 0 ≤ α k
  beta_nonneg : ∀ k, k < m → 0 ≤ β k
  tail_nonneg : ∀ k, k < m → 0 ≤ tail k
  min_tail : ∀ k, k < m → min (α k) (β k) ≤ τ + tail k
  alpha_sum : (Finset.range m).sum (fun k => α k) ≤ 1
  beta_sum : (Finset.range m).sum (fun k => β k) ≤ 1
  tail_sum : (Finset.range m).sum (fun k => tail k) ≤ Rtail

/--
Bundled telescoping-step hypotheses for the tail-profile tensorization route.
-/
structure TailProfileReplacementContext
    (E : ℕ → ℝ) (m : ℕ) (α β tail : ℕ → ℝ)
    (C τ Rtail : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  profile : TailProfileVarianceContext m α β tail τ Rtail
  step :
    ∀ k, k < m →
      E (k + 1) ≤
        E k + C * commonInfluenceStepError α β k

/--
Bundled low-degree no-common-influence plus high-degree tail-profile data.

This is the formal version of the Doob tail-profile smoothing/truncation step:
the endpoint variances are bounded by low-degree influence profiles plus
separate endpoint tails, and no coordinate has large low-degree influence at
both endpoints.
-/
structure LowDegreeTailProfileContext
    (m : ℕ) (α β lowα lowβ tailα tailβ : ℕ → ℝ)
    (τ Rtail : ℝ) : Prop where
  tau_nonneg : 0 ≤ τ
  alpha_nonneg : ∀ k, k < m → 0 ≤ α k
  beta_nonneg : ∀ k, k < m → 0 ≤ β k
  tail_alpha_nonneg : ∀ k, k < m → 0 ≤ tailα k
  tail_beta_nonneg : ∀ k, k < m → 0 ≤ tailβ k
  alpha_bound : ∀ k, k < m → α k ≤ lowα k + tailα k
  beta_bound : ∀ k, k < m → β k ≤ lowβ k + tailβ k
  min_low : ∀ k, k < m → min (lowα k) (lowβ k) ≤ τ
  alpha_sum : (Finset.range m).sum (fun k => α k) ≤ 1
  beta_sum : (Finset.range m).sum (fun k => β k) ≤ 1
  tail_sum :
    (Finset.range m).sum (fun k => combinedTailProfile tailα tailβ k) ≤ Rtail

/--
Bundled telescoping-step hypotheses for tensorization from low-degree profiles
and separate endpoint tails.
-/
structure LowDegreeTailProfileReplacementContext
    (E : ℕ → ℝ) (m : ℕ)
    (α β lowα lowβ tailα tailβ : ℕ → ℝ)
    (C τ Rtail : ℝ) : Prop where
  C_nonneg : 0 ≤ C
  profile : LowDegreeTailProfileContext m α β lowα lowβ tailα tailβ τ Rtail
  step :
    ∀ k, k < m →
      E (k + 1) ≤
        E k + C * commonInfluenceStepError α β k

/--
Coordinatewise low-degree no-common influence plus endpoint tail bounds imply
the full endpoint variance profiles have no common coordinate beyond the
combined tail profile.
-/
theorem min_le_of_endpoint_tailProfile_bounds
    {α β lowα lowβ tailα tailβ τ : ℝ}
    (hα : α ≤ lowα + tailα)
    (hβ : β ≤ lowβ + tailβ)
    (htailα_nonneg : 0 ≤ tailα)
    (htailβ_nonneg : 0 ≤ tailβ)
    (hmin : min lowα lowβ ≤ τ) :
    min α β ≤ τ + (tailα + tailβ) := by
  by_cases hlow : lowα ≤ lowβ
  · have hlowα : lowα ≤ τ := by
      simpa [min_eq_left hlow] using hmin
    have hminα : min α β ≤ α := min_le_left α β
    linarith
  · have hlowβ_le : lowβ ≤ lowα := le_of_lt (lt_of_not_ge hlow)
    have hlowβ : lowβ ≤ τ := by
      simpa [min_eq_right hlowβ_le] using hmin
    have hminβ : min α β ≤ β := min_le_right α β
    linarith

/--
Build the summed tail-profile tensorization context from low-degree
no-common-influence data and separate endpoint high-degree tails.
-/
theorem tailProfileVarianceContext_of_lowDegreeTailProfile
    {m : ℕ} {α β lowα lowβ tailα tailβ : ℕ → ℝ} {τ Rtail : ℝ}
    (h : LowDegreeTailProfileContext m α β lowα lowβ tailα tailβ τ Rtail) :
    TailProfileVarianceContext
      m α β (combinedTailProfile tailα tailβ) τ Rtail := by
  constructor
  · exact h.tau_nonneg
  · exact h.alpha_nonneg
  · exact h.beta_nonneg
  · intro k hk
    exact add_nonneg (h.tail_alpha_nonneg k hk) (h.tail_beta_nonneg k hk)
  · intro k hk
    exact min_le_of_endpoint_tailProfile_bounds
      (h.alpha_bound k hk) (h.beta_bound k hk)
      (h.tail_alpha_nonneg k hk) (h.tail_beta_nonneg k hk)
      (h.min_low k hk)
  · exact h.alpha_sum
  · exact h.beta_sum
  · exact h.tail_sum

/--
Build the replacement/telescoping context from low-degree no-common-influence
data and separate endpoint high-degree tails.
-/
theorem tailProfileReplacementContext_of_lowDegreeTailProfile
    {E : ℕ → ℝ} {m : ℕ}
    {α β lowα lowβ tailα tailβ : ℕ → ℝ} {C τ Rtail : ℝ}
    (h :
      LowDegreeTailProfileReplacementContext
        E m α β lowα lowβ tailα tailβ C τ Rtail) :
    TailProfileReplacementContext
      E m α β (combinedTailProfile tailα tailβ) C τ Rtail := by
  constructor
  · exact h.C_nonneg
  · exact tailProfileVarianceContext_of_lowDegreeTailProfile h.profile
  · exact h.step

/-- Subadditivity of `sqrt` for nonnegative real inputs. -/
lemma sqrt_add_le_of_nonneg
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    Real.sqrt (a + b) ≤ Real.sqrt a + Real.sqrt b := by
  refine (Real.sqrt_le_iff).2 ?_
  refine ⟨by positivity, ?_⟩
  have hcross : 0 ≤ (2 : ℝ) * Real.sqrt a * Real.sqrt b := by positivity
  calc
    a + b = (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 := by
      simp [Real.sq_sqrt ha, Real.sq_sqrt hb]
    _ ≤ (Real.sqrt a) ^ 2 + (Real.sqrt b) ^ 2 +
        (2 : ℝ) * Real.sqrt a * Real.sqrt b := by
      exact le_add_of_nonneg_right hcross
    _ = (Real.sqrt a + Real.sqrt b) ^ 2 := by ring

/--
If the two endpoint martingale variance profiles each have total mass at most
one, then the square of their coordinatewise sum has total mass at most four.
-/
theorem sum_endpointWeight_sq_le_four
    (m : ℕ) (α β : ℕ → ℝ)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ 1)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ 1) :
    (Finset.range m).sum (fun k => (α k + β k) ^ (2 : ℕ)) ≤ 4 := by
  have hpoint :
      ∀ k ∈ Finset.range m,
        (α k + β k) ^ (2 : ℕ) ≤ 2 * (α k + β k) := by
    intro k hk
    have hklt : k < m := by simpa using hk
    have hα_le_sum :
        α k ≤ (Finset.range m).sum (fun j => α j) :=
      Finset.single_le_sum
        (fun j hj => hα_nonneg j (by simpa using hj)) hk
    have hβ_le_sum :
        β k ≤ (Finset.range m).sum (fun j => β j) :=
      Finset.single_le_sum
        (fun j hj => hβ_nonneg j (by simpa using hj)) hk
    have hweight_nonneg : 0 ≤ α k + β k :=
      add_nonneg (hα_nonneg k hklt) (hβ_nonneg k hklt)
    have hweight_le_two : α k + β k ≤ 2 := by linarith
    nlinarith
  have hsum_point :
      (Finset.range m).sum (fun k => (α k + β k) ^ (2 : ℕ))
        ≤ (Finset.range m).sum (fun k => 2 * (α k + β k)) :=
    Finset.sum_le_sum hpoint
  have hsum_weight :
      (Finset.range m).sum (fun k => α k + β k) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    linarith
  calc
    (Finset.range m).sum (fun k => (α k + β k) ^ (2 : ℕ))
        ≤ (Finset.range m).sum (fun k => 2 * (α k + β k)) := hsum_point
    _ = 2 * (Finset.range m).sum (fun k => α k + β k) := by
      rw [Finset.mul_sum]
    _ ≤ 2 * 2 := by
      exact mul_le_mul_of_nonneg_left hsum_weight (by norm_num)
    _ = 4 := by norm_num

/--
Cauchy-Schwarz converts a summed tail profile into a dimension-free error
term when the endpoint martingale variance profiles have total mass at most
one.
-/
theorem sum_sqrt_tailProfile_mul_endpointWeight_le_two_sqrt
    (m : ℕ) (α β tail : ℕ → ℝ) {Rtail : ℝ}
    (htail_nonneg : ∀ k, k < m → 0 ≤ tail k)
    (hα_nonneg : ∀ k, k < m → 0 ≤ α k)
    (hβ_nonneg : ∀ k, k < m → 0 ≤ β k)
    (hαsum : (Finset.range m).sum (fun k => α k) ≤ 1)
    (hβsum : (Finset.range m).sum (fun k => β k) ≤ 1)
    (htailsum : (Finset.range m).sum (fun k => tail k) ≤ Rtail) :
    (Finset.range m).sum
        (fun k => Real.sqrt (tail k) * (α k + β k))
      ≤ 2 * Real.sqrt Rtail := by
  have htail_sq :
      (Finset.range m).sum (fun k => (Real.sqrt (tail k)) ^ (2 : ℕ))
        = (Finset.range m).sum (fun k => tail k) := by
    refine Finset.sum_congr rfl ?_
    intro k hk
    exact Real.sq_sqrt (htail_nonneg k (by simpa using hk))
  have hcs :
      (Finset.range m).sum
          (fun k => Real.sqrt (tail k) * (α k + β k))
        ≤
      Real.sqrt
          ((Finset.range m).sum
            (fun k => (Real.sqrt (tail k)) ^ (2 : ℕ))) *
        Real.sqrt
          ((Finset.range m).sum
            (fun k => (α k + β k) ^ (2 : ℕ))) :=
    Real.sum_mul_le_sqrt_mul_sqrt
      (s := Finset.range m)
      (f := fun k => Real.sqrt (tail k))
      (g := fun k => α k + β k)
  have htail_sqrt :
      Real.sqrt ((Finset.range m).sum (fun k => tail k)) ≤
        Real.sqrt Rtail :=
    Real.sqrt_le_sqrt htailsum
  have hweight_sq :
      (Finset.range m).sum (fun k => (α k + β k) ^ (2 : ℕ)) ≤ 4 :=
    sum_endpointWeight_sq_le_four m α β hα_nonneg hβ_nonneg hαsum hβsum
  have hweight_sqrt :
      Real.sqrt
          ((Finset.range m).sum
            (fun k => (α k + β k) ^ (2 : ℕ))) ≤ 2 := by
    refine (Real.sqrt_le_iff).2 ?_
    refine ⟨by norm_num, ?_⟩
    norm_num at hweight_sq ⊢
    exact hweight_sq
  have hprod :
      Real.sqrt ((Finset.range m).sum (fun k => tail k)) *
          Real.sqrt
            ((Finset.range m).sum
              (fun k => (α k + β k) ^ (2 : ℕ)))
        ≤ Real.sqrt Rtail * 2 :=
    mul_le_mul htail_sqrt hweight_sqrt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  calc
    (Finset.range m).sum
        (fun k => Real.sqrt (tail k) * (α k + β k))
        ≤
      Real.sqrt
          ((Finset.range m).sum
            (fun k => (Real.sqrt (tail k)) ^ (2 : ℕ))) *
        Real.sqrt
          ((Finset.range m).sum
            (fun k => (α k + β k) ^ (2 : ℕ))) := hcs
    _ =
      Real.sqrt ((Finset.range m).sum (fun k => tail k)) *
        Real.sqrt
          ((Finset.range m).sum
            (fun k => (α k + β k) ^ (2 : ℕ))) := by
      rw [htail_sq]
    _ ≤ Real.sqrt Rtail * 2 := hprod
    _ = 2 * Real.sqrt Rtail := by ring

/--
Rao/MOO tail-profile summation estimate.

The pointwise hypothesis `min αᵢ βᵢ ≤ τ + tailᵢ` is the result of combining
no-common low-degree influence with the two high-degree smoothing tails.  The
conclusion depends only on the total tail profile, not on the number of
coordinates.
-/
theorem sum_commonInfluenceStepError_le_two_sqrt_add_two_sqrt_tailProfile
    {m : ℕ} {α β tail : ℕ → ℝ} {τ Rtail : ℝ}
    (h : TailProfileVarianceContext m α β tail τ Rtail) :
    (Finset.range m).sum (fun k => commonInfluenceStepError α β k)
      ≤ 2 * Real.sqrt τ + 2 * Real.sqrt Rtail := by
  have hpoint :
      ∀ k ∈ Finset.range m,
        commonInfluenceStepError α β k
          ≤ (Real.sqrt τ + Real.sqrt (tail k)) * (α k + β k) := by
    intro k hk
    have hklt : k < m := by simpa using hk
    have hmin_sqrt :
        Real.sqrt (min (α k) (β k)) ≤ Real.sqrt (τ + tail k) :=
      Real.sqrt_le_sqrt (h.min_tail k hklt)
    have htail_sqrt :
        Real.sqrt (τ + tail k) ≤ Real.sqrt τ + Real.sqrt (tail k) :=
      sqrt_add_le_of_nonneg h.tau_nonneg (h.tail_nonneg k hklt)
    have hweight_nonneg : 0 ≤ α k + β k :=
      add_nonneg (h.alpha_nonneg k hklt) (h.beta_nonneg k hklt)
    exact mul_le_mul_of_nonneg_right
      (le_trans hmin_sqrt htail_sqrt) hweight_nonneg
  have hsum_point :
      (Finset.range m).sum (fun k => commonInfluenceStepError α β k)
        ≤
      (Finset.range m).sum
        (fun k => (Real.sqrt τ + Real.sqrt (tail k)) * (α k + β k)) :=
    Finset.sum_le_sum hpoint
  have hweight_sum :
      (Finset.range m).sum (fun k => α k + β k) ≤ 2 := by
    rw [Finset.sum_add_distrib]
    linarith [h.alpha_sum, h.beta_sum]
  have hconst :
      (Finset.range m).sum (fun k => Real.sqrt τ * (α k + β k))
        ≤ 2 * Real.sqrt τ := by
    calc
      (Finset.range m).sum (fun k => Real.sqrt τ * (α k + β k))
          = Real.sqrt τ *
              (Finset.range m).sum (fun k => α k + β k) := by
        rw [Finset.mul_sum]
      _ ≤ Real.sqrt τ * 2 :=
        mul_le_mul_of_nonneg_left hweight_sum (Real.sqrt_nonneg τ)
      _ = 2 * Real.sqrt τ := by ring
  have htail :
      (Finset.range m).sum
          (fun k => Real.sqrt (tail k) * (α k + β k))
        ≤ 2 * Real.sqrt Rtail :=
    sum_sqrt_tailProfile_mul_endpointWeight_le_two_sqrt
      m α β tail h.tail_nonneg h.alpha_nonneg h.beta_nonneg
      h.alpha_sum h.beta_sum h.tail_sum
  have hsplit :
      (Finset.range m).sum
          (fun k => (Real.sqrt τ + Real.sqrt (tail k)) * (α k + β k))
        =
      (Finset.range m).sum (fun k => Real.sqrt τ * (α k + β k)) +
      (Finset.range m).sum
        (fun k => Real.sqrt (tail k) * (α k + β k)) := by
    simp [add_mul, Finset.sum_add_distrib]
  calc
    (Finset.range m).sum (fun k => commonInfluenceStepError α β k)
        ≤
      (Finset.range m).sum
        (fun k => (Real.sqrt τ + Real.sqrt (tail k)) * (α k + β k)) :=
      hsum_point
    _ =
      (Finset.range m).sum (fun k => Real.sqrt τ * (α k + β k)) +
      (Finset.range m).sum
        (fun k => Real.sqrt (tail k) * (α k + β k)) := hsplit
    _ ≤ 2 * Real.sqrt τ + 2 * Real.sqrt Rtail :=
      add_le_add hconst htail

/--
Tensorized replacement bound using the dimension-free summed tail profile.
-/
theorem tensorizedReplacement_le_initial_add_tailProfileBudget
    {E : ℕ → ℝ} {m : ℕ} {α β tail : ℕ → ℝ} {C τ Rtail : ℝ}
    (h : TailProfileReplacementContext E m α β tail C τ Rtail) :
    E m ≤ E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  have htel :
      E m ≤
        E 0 + (Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k) :=
    telescoping_le_initial_add_sum_range E
      (fun k => C * commonInfluenceStepError α β k) m h.step
  have hsum :
      (Finset.range m).sum (fun k => commonInfluenceStepError α β k)
        ≤ 2 * Real.sqrt τ + 2 * Real.sqrt Rtail :=
    sum_commonInfluenceStepError_le_two_sqrt_add_two_sqrt_tailProfile
      h.profile
  have hsumC :
      (Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k)
        ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
    calc
      (Finset.range m).sum
          (fun k => C * commonInfluenceStepError α β k)
          =
        C * (Finset.range m).sum
          (fun k => commonInfluenceStepError α β k) := by
        rw [Finset.mul_sum]
      _ ≤ C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) :=
        mul_le_mul_of_nonneg_left hsum h.C_nonneg
  linarith

/--
Tensorized replacement from low-degree no-common influence and separate
endpoint high-degree tails.

This is the finite arithmetic/telescoping theorem for the Doob tail-profile
route.
-/
theorem tensorizedReplacement_le_initial_add_lowDegreeTailProfileBudget
    {E : ℕ → ℝ} {m : ℕ}
    {α β lowα lowβ tailα tailβ : ℕ → ℝ} {C τ Rtail : ℝ}
    (h :
      LowDegreeTailProfileReplacementContext
        E m α β lowα lowβ tailα tailβ C τ Rtail) :
    E m ≤ E 0 + C * (2 * Real.sqrt τ + 2 * Real.sqrt Rtail) := by
  exact tensorizedReplacement_le_initial_add_tailProfileBudget
    (tailProfileReplacementContext_of_lowDegreeTailProfile h)

end

end UniqueGames.ConstantRegime
