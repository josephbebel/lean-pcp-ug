import PCP.MRTwoQuery.LDRC

/-!
# Product-bound algebra for Lemma 9.5

This module contains the reusable arithmetic part of the §9.5 analysis:
the block, right-degree, and left-degree product estimates produced by the
§18 composition, plus the logarithmic scalar absorption used in the final
left-degree bound, and the log→rpow lemmas for the almost-linear size factors.
-/

namespace PCP.MRTwoQuery
section

noncomputable section

/--
The §9.5 block-product estimate.

If the outer left degree is `T(Delta)^4`, `T(Delta) = O(Delta)`, and the §9.4
inner block is bounded at the paper arity `T(Delta)^4 * k + 3`, then the §18
product `degleft_out * block_in` has the displayed Lemma 9.5 block bound
`Delta^O(1) * k * log |L|`.
-/
theorem lemma95_block_product_bridge
    (T k Delta block L : ℕ) (Cblock CT : ℝ)
    (hCblock : 0 < Cblock) (hCT : 0 < CT)
    (hk : 1 ≤ k) (hDelta : 0 < Delta)
    (hTle : ((T : ℕ) : ℝ) ≤ CT * (Delta : ℝ))
    (hblock : ((block : ℕ) : ℝ) ≤
      Cblock * (((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ)) *
        PCP.logNatSize L) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((T ^ (4 : ℕ)) * block : ℕ) : ℝ) ≤
        C * Real.rpow (Delta : ℝ) c * (k : ℝ) * PCP.logNatSize L := by
  let logL := PCP.logNatSize L
  have hlog : 0 ≤ logL := le_of_lt (logNatSize_pos L)
  have hTnn : 0 ≤ (T : ℝ) := by positivity
  have hknn : 0 ≤ (k : ℝ) := by positivity
  have hk1 : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hDnn : 0 ≤ (Delta : ℝ) := by positivity
  have hD1 : 1 ≤ (Delta : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt hDelta
  have hCTnn : 0 ≤ CT := le_of_lt hCT
  have hT4le :
      ((T ^ (4 : ℕ) : ℕ) : ℝ) ≤ CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) := by
    have hpow : (T : ℝ) ^ (4 : ℕ) ≤ (CT * (Delta : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hTnn hTle 4
    calc
      ((T ^ (4 : ℕ) : ℕ) : ℝ) = (T : ℝ) ^ (4 : ℕ) := by norm_num [Nat.cast_pow]
      _ ≤ (CT * (Delta : ℝ)) ^ (4 : ℕ) := hpow
      _ = CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) := by rw [mul_pow]
  have hD4ge : 1 ≤ (Delta : ℝ) ^ (4 : ℕ) :=
    one_le_pow₀ hD1
  have hArity :
      (((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ)) ≤
        (CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) + 3) * (k : ℝ) := by
    calc
      (((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ))
          = ((T ^ (4 : ℕ) : ℕ) : ℝ) * (k : ℝ) + 3 := by
            norm_num [Nat.cast_mul, Nat.cast_add]
            ring
      _ ≤ (CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ)) * (k : ℝ) + 3 := by
            nlinarith [mul_le_mul_of_nonneg_right hT4le hknn]
      _ ≤ (CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ)) * (k : ℝ) + 3 * (k : ℝ) := by
            nlinarith
      _ = (CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) + 3) * (k : ℝ) := by
            ring
  have hArityDelta :
      (((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ)) ≤
        (CT ^ (4 : ℕ) + 3) * (Delta : ℝ) ^ (4 : ℕ) * (k : ℝ) := by
    refine hArity.trans ?_
    have hcoeff :
        CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) + 3 ≤
          (CT ^ (4 : ℕ) + 3) * (Delta : ℝ) ^ (4 : ℕ) := by
      nlinarith [hD4ge]
    exact mul_le_mul_of_nonneg_right hcoeff hknn
  refine ⟨Cblock * (CT ^ (4 : ℕ)) * (CT ^ (4 : ℕ) + 3), 8, by positivity, by norm_num, ?_⟩
  have hblock' :
      ((block : ℕ) : ℝ) ≤
        Cblock * ((CT ^ (4 : ℕ) + 3) * (Delta : ℝ) ^ (4 : ℕ) * (k : ℝ)) * logL := by
    calc
      ((block : ℕ) : ℝ)
          ≤ Cblock * (((T ^ (4 : ℕ) * k + 2 + 1 : ℕ) : ℝ)) * logL := hblock
      _ ≤ Cblock * ((CT ^ (4 : ℕ) + 3) * (Delta : ℝ) ^ (4 : ℕ) * (k : ℝ)) * logL := by
            gcongr
  calc
    (((T ^ (4 : ℕ)) * block : ℕ) : ℝ)
        = ((T ^ (4 : ℕ) : ℕ) : ℝ) * ((block : ℕ) : ℝ) := by
          norm_num [Nat.cast_mul]
    _ ≤ (CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ)) *
          (Cblock * ((CT ^ (4 : ℕ) + 3) * (Delta : ℝ) ^ (4 : ℕ) *
            (k : ℝ)) * logL) := by
          exact mul_le_mul hT4le hblock' (by positivity) (by positivity)
    _ = Cblock * (CT ^ (4 : ℕ)) * (CT ^ (4 : ℕ) + 3) *
          ((Delta : ℝ) ^ (8 : ℕ)) * (k : ℝ) * logL := by
          ring
    _ = Cblock * (CT ^ (4 : ℕ)) * (CT ^ (4 : ℕ) + 3) *
          Real.rpow (Delta : ℝ) (8 : ℝ) * (k : ℝ) * logL := by
          have hpow8 : Real.rpow (Delta : ℝ) (8 : ℝ) = (Delta : ℝ) ^ (8 : ℕ) := by
            exact Real.rpow_natCast (Delta : ℝ) 8
          rw [hpow8]

/--
The §9.5 right-degree product arithmetic before the §9.4/§9.5 delta alignment.

This is the multiplication step for the given component degrees:
outer right degree is `T(Delta)^2`, `T(Delta) = O(Delta)`, and the §9.4 inner
right degree is `O(innerDelta)`.
-/
theorem lemma95_degRight_product_bridge
    (T Delta innerDelta innerDeg : ℕ) (CT Cinner : ℝ)
    (hCT : 0 < CT) (hCinner : 0 < Cinner)
    (hTle : ((T : ℕ) : ℝ) ≤ CT * (Delta : ℝ))
    (hinner : ((innerDeg : ℕ) : ℝ) ≤ Cinner * (innerDelta : ℝ)) :
    ∃ C c : ℝ, 0 < C ∧ 0 ≤ c ∧
      (((T ^ (2 : ℕ)) * innerDeg : ℕ) : ℝ) ≤
        C * Real.rpow (Delta : ℝ) c * (innerDelta : ℝ) := by
  have hTnn : 0 ≤ (T : ℝ) := by positivity
  have hT2le :
      ((T ^ (2 : ℕ) : ℕ) : ℝ) ≤ CT ^ (2 : ℕ) * (Delta : ℝ) ^ (2 : ℕ) := by
    have hpow : (T : ℝ) ^ (2 : ℕ) ≤ (CT * (Delta : ℝ)) ^ (2 : ℕ) :=
      pow_le_pow_left₀ hTnn hTle 2
    calc
      ((T ^ (2 : ℕ) : ℕ) : ℝ) = (T : ℝ) ^ (2 : ℕ) := by norm_num [Nat.cast_pow]
      _ ≤ (CT * (Delta : ℝ)) ^ (2 : ℕ) := hpow
      _ = CT ^ (2 : ℕ) * (Delta : ℝ) ^ (2 : ℕ) := by rw [mul_pow]
  refine ⟨CT ^ (2 : ℕ) * Cinner, 2, by positivity, by norm_num, ?_⟩
  calc
    (((T ^ (2 : ℕ)) * innerDeg : ℕ) : ℝ)
        = ((T ^ (2 : ℕ) : ℕ) : ℝ) * ((innerDeg : ℕ) : ℝ) := by
          norm_num [Nat.cast_mul]
    _ ≤ (CT ^ (2 : ℕ) * (Delta : ℝ) ^ (2 : ℕ)) *
          (Cinner * (innerDelta : ℝ)) := by
          exact mul_le_mul hT2le hinner (by positivity) (by positivity)
    _ = CT ^ (2 : ℕ) * Cinner * (Delta : ℝ) ^ (2 : ℕ) *
          (innerDelta : ℝ) := by
          ring
    _ = CT ^ (2 : ℕ) * Cinner * Real.rpow (Delta : ℝ) (2 : ℝ) *
          (innerDelta : ℝ) := by
          have hpow2 : Real.rpow (Delta : ℝ) (2 : ℝ) = (Delta : ℝ) ^ (2 : ℕ) := by
            exact Real.rpow_natCast (Delta : ℝ) 2
          rw [hpow2]

/--
The §9.5 left-degree product arithmetic before absorbing the inner §9.4 parameters into
the final `|L|^(O(k Delta^c))` expression of Lemma 9.5.

The component degrees are `outer degLeft = T(Delta)^4`, `T(Delta) = O(Delta)`, and
`inner degLeft = O(innerDelta · |L|^(O(innerArity)))`.
-/
theorem lemma95_degLeft_product_bridge_with_innerDelta
    (T Delta innerDelta innerDeg L innerArity : ℕ) (CT Cinner cinner : ℝ)
    (hCT : 0 < CT) (hCinner : 0 < Cinner) (hcinner : 0 ≤ cinner)
    (hTle : ((T : ℕ) : ℝ) ≤ CT * (Delta : ℝ))
    (hinner : ((innerDeg : ℕ) : ℝ) ≤
      Cinner * (innerDelta : ℝ) *
        Real.rpow (L : ℝ) (cinner * (innerArity : ℝ))) :
    ∃ C cDelta cArity : ℝ, 0 < C ∧ 0 ≤ cDelta ∧ 0 ≤ cArity ∧
      (((T ^ (4 : ℕ)) * innerDeg : ℕ) : ℝ) ≤
        C * (innerDelta : ℝ) * Real.rpow (Delta : ℝ) cDelta *
          Real.rpow (L : ℝ) (cArity * (innerArity : ℝ)) := by
  have hTnn : 0 ≤ (T : ℝ) := by positivity
  have hT4le :
      ((T ^ (4 : ℕ) : ℕ) : ℝ) ≤ CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) := by
    have hpow : (T : ℝ) ^ (4 : ℕ) ≤ (CT * (Delta : ℝ)) ^ (4 : ℕ) :=
      pow_le_pow_left₀ hTnn hTle 4
    calc
      ((T ^ (4 : ℕ) : ℕ) : ℝ) = (T : ℝ) ^ (4 : ℕ) := by norm_num [Nat.cast_pow]
      _ ≤ (CT * (Delta : ℝ)) ^ (4 : ℕ) := hpow
      _ = CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ) := by rw [mul_pow]
  refine ⟨CT ^ (4 : ℕ) * Cinner, 4, cinner, by positivity, by norm_num, hcinner, ?_⟩
  calc
    (((T ^ (4 : ℕ)) * innerDeg : ℕ) : ℝ)
        = ((T ^ (4 : ℕ) : ℕ) : ℝ) * ((innerDeg : ℕ) : ℝ) := by
          norm_num [Nat.cast_mul]
    _ ≤ (CT ^ (4 : ℕ) * (Delta : ℝ) ^ (4 : ℕ)) *
          (Cinner * (innerDelta : ℝ) *
            Real.rpow (L : ℝ) (cinner * (innerArity : ℝ))) := by
          exact mul_le_mul hT4le hinner (by positivity) (by positivity)
    _ = CT ^ (4 : ℕ) * Cinner * (innerDelta : ℝ) * (Delta : ℝ) ^ (4 : ℕ) *
          Real.rpow (L : ℝ) (cinner * (innerArity : ℝ)) := by
          ring
    _ = CT ^ (4 : ℕ) * Cinner * (innerDelta : ℝ) *
          Real.rpow (Delta : ℝ) (4 : ℝ) *
          Real.rpow (L : ℝ) (cinner * (innerArity : ℝ)) := by
          have hpow4 : Real.rpow (Delta : ℝ) (4 : ℝ) = (Delta : ℝ) ^ (4 : ℕ) := by
            exact Real.rpow_natCast (Delta : ℝ) 4
          rw [hpow4]

/--
Logarithmic absorption for the §9.5 left-degree estimate:
an external scalar multiplying a fixed `L`-power is absorbed by increasing the
`L`-exponent by `log A / log L`.
-/
theorem scalar_mul_rpow_le_rpow_of_log_div_add_le
    {A L e E : ℝ} (hA : 0 < A) (hL : 1 < L)
    (hE : Real.log A / Real.log L + e ≤ E) :
    A * Real.rpow L e ≤ Real.rpow L E := by
  have hLpos : 0 < L := zero_lt_one.trans hL
  have hlogL_pos : 0 < Real.log L := Real.log_pos hL
  apply Real.le_rpow_of_log_le hLpos
  change Real.log (A * (L ^ e)) ≤ E * Real.log L
  rw [Real.log_mul hA.ne' (Real.rpow_pos_of_pos hLpos e).ne',
    Real.log_rpow hLpos]
  have hmul :
      (Real.log A / Real.log L + e) * Real.log L ≤ E * Real.log L :=
    mul_le_mul_of_nonneg_right hE (le_of_lt hlogL_pos)
  have hrewrite :
      (Real.log A / Real.log L + e) * Real.log L =
        Real.log A + e * Real.log L := by
    field_simp [hlogL_pos.ne']
  calc
    Real.log A + e * Real.log L =
        (Real.log A / Real.log L + e) * Real.log L := hrewrite.symm
    _ ≤ E * Real.log L := hmul

/-! ### Almost-linear per-factor log→rpow lemmas (Theorem 14 size bound)

The §9.5 raw size bound is a product of six non-`(N+·)` factors, each of which is a
fixed positive base raised to a (polylog) exponent.  To prove the almost-linear estimate
each factor is dominated by `R^{bᵢ}` (with `R = max n 2 ≥ 1`) for a per-factor budget
`bᵢ`, where `∑bᵢ ≤ overhead n`.  The underlying fact is elementary: for a base `A ≥ 1`
and `R > 1`, `A ≤ R^b` iff `log A ≤ b·log R`.  These lemmas are general (no grid data);
the grid selector supplies the concrete `log A ≤ bᵢ·log R` budgets. -/

/-- **General log→rpow domination.**  For `1 < R`, if `log A ≤ b·log R`
then `A ≤ R^b`.  Every almost-linear size factor is bounded this way. -/
theorem le_rpow_of_log_le_mul
    {A R b : ℝ} (hR : 1 < R) (hlog : Real.log A ≤ b * Real.log R) :
    A ≤ Real.rpow R b := by
  have hRpos : 0 < R := zero_lt_one.trans hR
  exact Real.le_rpow_of_log_le hRpos hlog

/-- **Nat-power log→rpow domination.**  For `1 < R`, if the plain log-budget
`(j : ℝ) · log A ≤ b · log R` holds then `A^j ≤ R^b`. -/
theorem natPow_le_rpow_of_log_le
    {A : ℕ} {R b : ℝ} {j : ℕ} (hR : 1 < R)
    (hlog : (j : ℝ) * Real.log (A : ℝ) ≤ b * Real.log R) :
    ((A : ℝ) ^ j) ≤ Real.rpow R b := by
  refine le_rpow_of_log_le_mul (A := (A : ℝ) ^ j) (R := R) (b := b) hR ?_
  rw [Real.log_pow]
  exact_mod_cast hlog

/-- **rpow log→rpow domination.**  For `1 ≤ A` (real) and `1 < R`, if
`e · log A ≤ b · log R` then `A^e ≤ R^b` (the `rpow`-exponent factor form,
e.g. `|F|^cOuter`). -/
theorem rpow_le_rpow_of_log_le
    {A R e b : ℝ} (hA : 1 ≤ A) (hR : 1 < R)
    (hlog : e * Real.log A ≤ b * Real.log R) :
    Real.rpow A e ≤ Real.rpow R b := by
  have hApos : 0 < A := lt_of_lt_of_le zero_lt_one hA
  refine le_rpow_of_log_le_mul (A := Real.rpow A e) (R := R) (b := b) hR ?_
  have : Real.log (Real.rpow A e) = e * Real.log A := Real.log_rpow hApos e
  rw [this]
  exact hlog

/-- **Sum-splitting the overhead budget.**  If each per-factor budget `bᵢ` is at most
`ov / 6` then their sum is at most `ov`.  (The §9.5 product has six non-`(N+·)` factors.) -/
theorem six_budget_split {b0 b1 b2 b3 b4 b5 ov : ℝ}
    (h0 : b0 ≤ ov / 6) (h1 : b1 ≤ ov / 6) (h2 : b2 ≤ ov / 6)
    (h3 : b3 ≤ ov / 6) (h4 : b4 ≤ ov / 6) (h5 : b5 ≤ ov / 6) :
    b0 + b1 + b2 + b3 + b4 + b5 ≤ ov := by linarith

end

end
end PCP.MRTwoQuery
