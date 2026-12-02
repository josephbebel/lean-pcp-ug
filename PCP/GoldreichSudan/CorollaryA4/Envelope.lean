import PCP.GoldreichSudan.CorollaryA4.Resources

/-!
# Corollary A.4 capped-route scalar envelopes

The bounds in this file concern the scalar parameters of the capped route
in Goldreich–Sudan, Appendix A, Corollary A.4.

The source expressions are

```text
q^(M+3),       (b+2)^6 * clog₂ q,
q = 2^(2e),    b <= A * 2^e.
```

The route operations are: use the quotient identity `M = L/(s*t)`, use `s*t <= M` to control
the division remainder, use the strict padding `M*e < L+M`, and only then fold the finite powers.
The variables `L,s,t,M,e` remain intact throughout; no carrier, query, random tape, or answer
variable is averaged out.  The answer proof similarly keeps `b` and `e` intact until the final
monotone power estimate.

The question exponent bound assumes `L = clog₂(K*n)`,
the capped dimension `k = min (256*u) cap`, and the stated route inequalities.
The answer exponent bound uses the explicit linear field-size bound on `b`.
-/

namespace PCP.GoldreichSudan

noncomputable section

/-! ## The capped quotient controls the selected field exponent -/

/-- The exact ceiling-division route and strict padding force the selected exponent to be at
most one larger than the fixed route scale.  This is the integer remainder calculation behind
the capped route. -/
theorem cappedRoute_fieldExponent_le_scale_add_one
    {L s t M e : ℕ}
    (hs : 0 < s) (ht : 0 < t)
    (hM : M = L / (s * t))
    (hscale : s * t ≤ M)
    (hroute : M * e < L + M) :
    e ≤ s * t + 1 := by
  have hd : 0 < s * t := Nat.mul_pos hs ht
  have hquot : L / (s * t) < M + 1 := by
    rw [hM]
    omega
  have hL : L < (M + 1) * (s * t) := by
    exact (Nat.div_lt_iff_lt_mul hd).mp hquot
  have hupper : L + M ≤ M * (s * t + 2) := by
    have hstrict : L + M < M * (s * t + 2) := by
      calc
        L + M < (M + 1) * (s * t) + M := Nat.add_lt_add_right hL M
        _ ≤ M * (s * t + 2) := by
          nlinarith
    exact hstrict.le
  have hmul : M * e < M * (s * t + 2) := hroute.trans_le hupper
  have helt : e < s * t + 2 := Nat.lt_of_mul_lt_mul_left hmul
  omega

/-! ## Exact finite question-carrier milestone -/

/-- The question carrier `q^(M+3)` is bounded before any asymptotic weakening.  The right side
retains the route exponent `L`, the quotient cap `M`, and the scale remainder `s*t+1`. -/
theorem cappedRoute_question_power_bound
    {L s t M e : ℕ}
    (hs : 0 < s) (ht : 0 < t)
    (hM : M = L / (s * t))
    (hscale : s * t ≤ M)
    (hroute : M * e < L + M) :
    (2 ^ (2 * e)) ^ (M + 3) ≤
      2 ^ (2 * (L + M + 3 * (s * t + 1))) := by
  have he : e ≤ s * t + 1 :=
    cappedRoute_fieldExponent_le_scale_add_one hs ht hM hscale hroute
  have hsum : M * e + 3 * e ≤ L + M + 3 * (s * t + 1) := by
    exact Nat.add_le_add (Nat.le_of_lt hroute) (Nat.mul_le_mul_left 3 he)
  have hexp : 2 * e * (M + 3) ≤ 2 * (L + M + 3 * (s * t + 1)) := by
    calc
      2 * e * (M + 3) = 2 * (M * e + 3 * e) := by ring
      _ ≤ 2 * (L + M + 3 * (s * t + 1)) :=
        Nat.mul_le_mul_left 2 hsum
  rw [← pow_mul]
  exact Nat.pow_le_pow_right (by norm_num) hexp

/-! ## Route-specialized answer form -/

/-- The answer milestone with the route scale exposed.  This is the direct finite consumer of
`cappedRoute_fieldExponent_le_scale_add_one`; the remaining work is only the paper's real
asymptotic absorption of the scale polynomial. -/
theorem cappedRoute_answer_power_bound_at_scale
    {L s t M A b e : ℕ}
    (hs : 0 < s) (ht : 0 < t)
    (hM : M = L / (s * t))
    (hscale : s * t ≤ M)
    (hroute : M * e < L + M)
    (hb : b ≤ A * 2 ^ e) :
    (b + 2) ^ 6 * Nat.clog 2 (2 ^ (2 * e)) ≤
      (A + 2) ^ 6 * 2 ^ (7 * (s * t + 1) + 1) := by
  have hanswer := cappedRoute_answer_power_bound hb
  have he : e ≤ s * t + 1 :=
    cappedRoute_fieldExponent_le_scale_add_one hs ht hM hscale hroute
  have hexp : 7 * e + 1 ≤ 7 * (s * t + 1) + 1 := by
    exact Nat.add_le_add_right (Nat.mul_le_mul_left 7 he) 1
  exact hanswer.trans (Nat.mul_le_mul_left ((A + 2) ^ 6)
    (Nat.pow_le_pow_right (by norm_num) hexp))

/-! ## The corrected `min (256*u) cap` route -/

/-- After selecting `k=min(256*u,cap)`, the exact question exponent has a uniform decomposition
into the quadratic input term, a linear-in-`u` padding term, and `L/(32u)`. -/
theorem selectedRoute_questionExponent_bound_scratch
    {L s cap k e u : ℕ} (hu : 1 ≤ u)
    (hk : k = min (256 * u) cap)
    (hcap : 0 < cap)
    (hcapDef : cap = L / (s * Nat.clog 2 L))
    (hscale : s * Nat.clog 2 L ≤ cap)
    (hroute : k * e < L + k) :
    (2 * e * (k + 3) : ℝ) ≤
      2 * (L : ℝ) + (4000 * (s + 1) : ℕ) * (u : ℝ) +
        (L : ℝ) / (32 * (u : ℝ)) := by
  by_cases hsmall : 256 * u ≤ cap
  · rw [hk, Nat.min_eq_left hsmall] at hroute ⊢
    have hden : (0 : ℝ) < 256 * (u : ℝ) := by positivity
    have hrouteR : (256 * (u : ℝ)) * (e : ℝ) < (L : ℝ) + 256 * u := by
      exact_mod_cast hroute
    have heR : (e : ℝ) < (L : ℝ) / (256 * (u : ℝ)) + 1 := by
      calc
        (e : ℝ) < ((L : ℝ) + 256 * u) / (256 * u) := by
          apply (lt_div_iff₀ hden).2
          nlinarith
        _ = (L : ℝ) / (256 * u) + 1 := by field_simp
    have hs0 : (0 : ℝ) ≤ s := by positivity
    have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
    push_cast
    calc
      2 * (e : ℝ) * (256 * (u : ℝ) + 3) =
          2 * ((256 * (u : ℝ)) * e) + 6 * e := by ring
      _ ≤ 2 * ((L : ℝ) + 256 * u) + 6 * e := by
        gcongr
      _ ≤ 2 * (L : ℝ) + 4000 * (s + 1) * u +
          (L : ℝ) / (32 * u) := by
        have hLu : 0 ≤ (L : ℝ) / (u : ℝ) := by positivity
        have hfrac : (L : ℝ) / (256 * u) = ((L : ℝ) / u) / 256 := by
          field_simp
        have he6 : 6 * (e : ℝ) ≤ (L : ℝ) / (32 * u) + 6 := by
          rw [hfrac] at heR
          field_simp [show (u : ℝ) ≠ 0 by positivity] at ⊢
          nlinarith
        have hsu : 0 ≤ (s : ℝ) * u := mul_nonneg hs0 (by positivity)
        nlinarith
  · have hcapSmall : cap < 256 * u := Nat.lt_of_not_ge hsmall
    rw [hk, Nat.min_eq_right hcapSmall.le] at hroute ⊢
    have he := cappedRoute_exponent_le_clogDimension s L cap e hcap hcapDef hscale hroute
    have hclog : Nat.clog 2 (cap + 1) ≤ cap + 1 := by
      apply Nat.clog_le_of_le_pow
      exact exponent_le_two_pow (cap + 1)
    have hcapU : cap + 1 ≤ 256 * u := by omega
    have heU : e ≤ 512 * s * u + 1 := by
      calc
        e ≤ 2 * s * Nat.clog 2 (cap + 1) + 1 := he
        _ ≤ 2 * s * (cap + 1) + 1 := by gcongr
        _ ≤ 2 * s * (256 * u) + 1 := by gcongr
        _ = 512 * s * u + 1 := by ring
    have hraw :
        2 * e * (cap + 3) ≤ 2 * L + 4000 * (s + 1) * u := by
      calc
        2 * e * (cap + 3) = 2 * (cap * e) + 6 * e := by ring
        _ ≤ 2 * (L + cap) + 6 * e := by
          gcongr
        _ ≤ 2 * L + 4000 * (s + 1) * u := by nlinarith
    have hdiv : 0 ≤ (L : ℝ) / (32 * (u : ℝ)) := by positivity
    have hrawR : (2 * e * (cap + 3) : ℝ) ≤
        2 * (L : ℝ) + (4000 * (s + 1) : ℕ) * (u : ℝ) := by
      exact_mod_cast hraw
    exact hrawR.trans (le_add_of_nonneg_right hdiv)

/-- The binary ceiling is at most twice its argument. -/
theorem two_pow_clog_two_le_twice_scratch {x : ℕ} (hx : 2 ≤ x) :
    2 ^ Nat.clog 2 x ≤ 2 * x := by
  have hclog : 0 < Nat.clog 2 x := Nat.clog_pos (by norm_num) (by omega)
  have hpred : 2 ^ (Nat.clog 2 x - 1) < x :=
    Nat.pow_pred_clog_lt_self 2 (by omega)
  calc
    2 ^ Nat.clog 2 x = 2 ^ ((Nat.clog 2 x - 1) + 1) := by
      rw [Nat.sub_add_cancel (Nat.succ_le_of_lt hclog)]
    _ = 2 ^ (Nat.clog 2 x - 1) * 2 := by rw [pow_succ]
    _ ≤ 2 * x := by nlinarith

/-- The selected route's point-question carrier satisfies the corrected Corollary-A.4 endpoint.
The constant depends only on the fixed input rescaling and route scale. -/
theorem exists_selectedRoute_questionPower_bound_scratch (K s : ℕ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n u L cap k e : ℕ, 2 ≤ n → 1 ≤ u →
      L = Nat.clog 2 (K * n) →
      k = min (256 * u) cap →
      0 < cap →
      cap = L / (s * Nat.clog 2 L) →
      s * Nat.clog 2 L ≤ cap →
      k * e < L + k →
      (((2 ^ (2 * e)) ^ (k + 3) : ℕ) : ℝ) ≤
        C * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
          (n : ℝ) ^ (2 + C / (u : ℝ)) := by
  let D : ℝ := 4000 * ((s : ℝ) + 1)
  let P : ℝ := 2 * K
  let C : ℝ := max (P ^ 3) (D + 1)
  have hP : 2 ≤ P := by
    dsimp [P]
    exact_mod_cast (show 2 ≤ 2 * K by omega)
  have hD : 0 ≤ D := by dsimp [D]; positivity
  have hC : 0 < C := by
    exact lt_of_lt_of_le (by positivity : 0 < D + 1) (le_max_right _ _)
  refine ⟨C, hC, ?_⟩
  intro n u L cap k e hn hu hL hk hcap hcapDef hscale hroute
  have huR : (1 : ℝ) ≤ u := by exact_mod_cast hu
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hDleC : D ≤ C := by
    exact le_trans (le_add_of_nonneg_right (by norm_num)) (le_max_right _ _)
  have hPcube : P ^ 3 ≤ C := le_max_left _ _
  have hExp : (2 * e * (k + 3) : ℝ) ≤
      2 * (L : ℝ) + D * (u : ℝ) + (L : ℝ) / (32 * (u : ℝ)) := by
    simpa only [D, Nat.cast_mul, Nat.cast_ofNat, Nat.cast_add, Nat.cast_one] using
      selectedRoute_questionExponent_bound_scratch hu hk hcap hcapDef hscale hroute
  have hKn : 2 ≤ K * n := by nlinarith
  have hceilNat : 2 ^ L ≤ 2 * (K * n) := by
    rw [hL]
    exact two_pow_clog_two_le_twice_scratch hKn
  have hceil : (2 : ℝ) ^ (L : ℝ) ≤ P * (n : ℝ) := by
    have hcast : ((2 ^ L : ℕ) : ℝ) ≤ (2 * (K * n) : ℕ) := by
      exact_mod_cast hceilNat
    simpa only [Real.rpow_natCast, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_mul,
      P, mul_assoc] using hcast
  have hTwoL : (2 : ℝ) ^ (2 * (L : ℝ)) ≤ P ^ 2 * (n : ℝ) ^ 2 := by
    calc
      (2 : ℝ) ^ (2 * (L : ℝ)) = 2 ^ ((L : ℝ) + L) := by congr 1 <;> ring
      _ = 2 ^ (L : ℝ) * 2 ^ (L : ℝ) := Real.rpow_add (by norm_num) _ _
      _ ≤ (P * (n : ℝ)) * (P * n) := by gcongr
      _ = P ^ 2 * (n : ℝ) ^ 2 := by ring
  have hDu : (2 : ℝ) ^ (D * (u : ℝ)) ≤
      ((u : ℝ) + 2) ^ (C * (u : ℝ)) := by
    calc
      (2 : ℝ) ^ (D * (u : ℝ)) ≤ (u + 2) ^ (D * u) :=
        Real.rpow_le_rpow (by norm_num) (by linarith) (mul_nonneg hD (by positivity))
      _ ≤ (u + 2) ^ (C * u) := by
        apply Real.rpow_le_rpow_of_exponent_le (by linarith)
        exact mul_le_mul_of_nonneg_right hDleC (by positivity)
  let z : ℝ := 1 / (32 * (u : ℝ))
  have hz : 0 ≤ z := by dsimp [z]; positivity
  have hzle : z ≤ 1 := by
    dsimp [z]
    apply (div_le_one₀ (by positivity)).2
    nlinarith
  have hCle : z ≤ C / (u : ℝ) := by
    dsimp [z]
    have hCone : 1 ≤ C := by
      exact le_trans (by linarith [hD]) (le_max_right _ _)
    apply (le_div_iff₀ (by positivity : (0 : ℝ) < u)).2
    have hcancel : (1 : ℝ) / (32 * u) * u = 1 / 32 := by
      field_simp
    rw [hcancel]
    nlinarith
  have hFrac : (2 : ℝ) ^ ((L : ℝ) / (32 * (u : ℝ))) ≤
      P * (n : ℝ) ^ (C / (u : ℝ)) := by
    have hrewrite : (L : ℝ) / (32 * (u : ℝ)) = (L : ℝ) * z := by
      dsimp [z]
      ring
    rw [hrewrite, Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
    calc
      ((2 : ℝ) ^ (L : ℝ)) ^ z ≤ (P * (n : ℝ)) ^ z :=
        Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hz
      _ = P ^ z * (n : ℝ) ^ z := Real.mul_rpow (by positivity) (by positivity)
      _ ≤ P * (n : ℝ) ^ (C / (u : ℝ)) := by
        apply mul_le_mul
        · exact Real.rpow_le_self_of_one_le (by linarith [hP]) hzle
        · exact Real.rpow_le_rpow_of_exponent_le (by linarith) hCle
        · exact Real.rpow_nonneg (by positivity) _
        · positivity
  have hmono : (2 : ℝ) ^ (2 * e * (k + 3) : ℝ) ≤
      2 ^ (2 * (L : ℝ) + D * (u : ℝ) + (L : ℝ) / (32 * (u : ℝ))) :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) hExp
  calc
    (((2 ^ (2 * e)) ^ (k + 3) : ℕ) : ℝ) =
        (2 : ℝ) ^ (2 * e * (k + 3) : ℕ) := by
      rw [← pow_mul]
      norm_cast
    _ = (2 : ℝ) ^ ((2 * e * (k + 3) : ℕ) : ℝ) :=
      (Real.rpow_natCast 2 (2 * e * (k + 3))).symm
    _ = (2 : ℝ) ^ (2 * e * (k + 3) : ℝ) := by
      congr 1
      norm_cast
    _ ≤ 2 ^ (2 * (L : ℝ) + D * (u : ℝ) +
        (L : ℝ) / (32 * (u : ℝ))) := hmono
    _ = 2 ^ (2 * (L : ℝ)) * 2 ^ (D * (u : ℝ)) *
        2 ^ ((L : ℝ) / (32 * (u : ℝ))) := by
      rw [Real.rpow_add (by norm_num), Real.rpow_add (by norm_num)]
    _ ≤ (P ^ 2 * (n : ℝ) ^ 2) *
        ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
          (P * (n : ℝ) ^ (C / (u : ℝ))) := by gcongr
    _ = P ^ 3 * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
        ((n : ℝ) ^ 2 * (n : ℝ) ^ (C / (u : ℝ))) := by ring
    _ ≤ C * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
        ((n : ℝ) ^ 2 * (n : ℝ) ^ (C / (u : ℝ))) := by gcongr
    _ = C * ((u : ℝ) + 2) ^ (C * (u : ℝ)) *
        (n : ℝ) ^ (2 + C / (u : ℝ)) := by
      rw [Real.rpow_add (by linarith)]
      norm_num [Real.rpow_natCast]



end

end PCP.GoldreichSudan
