import Games.FeigeKilian.McKayWormald.ReverseY3.UniformClean
import Games.FeigeKilian.McKayWormald.Selectors.CarrierScale
import Games.FeigeKilian.McKayWormald.Selectors.Rectangle

/-!
# McKay--Wormald: the regular reverse-`Y₃` endpoint scale

The uniform conditional estimate gives a relative error `B` multiplying the complete
endpoint-source moment.  This file proves the numerical bound needed after that multiplication.
It keeps the three endpoint strata together:

```text
x² (n L²)² + 4 δ x L⁴ + 2 δ L⁴,
```

where `x = Gamma/M` and `L = n*x + 2*g` in the endpoint-source aggregate.  For regular degree
sequences with `1024 d² ≤ n`, the result is bounded by a constant multiple of
`n*d*(d-1)*(d²+d)`, which is the unnormalized scale left after the exact factorial (color)
normalization.  The final theorems apply this to configuration classes in the regime
`d = o(√n)` and normalize by the class size.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open Filter
open Asymptotics
open scoped Topology

/-- The endpoint moment bound, with the relative error `B ≤ 1` retained:
`(x² (n L²)² + 4 δ x L⁴ + 2 δ L⁴) (1 + B) ≤ 10¹² n d (d - 1) (d² + d)`.

The hypotheses are the finite consequences of the regular substitution: `hquad` is the
degree-square scale, `hxn`, `hLb` and `hdelx` bound the carrier variables, and `hdeln` bounds the
double-link edge count by the number of vertices.  It is applied to the class aggregate in
`mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_le_regularEndpointScale`. -/
theorem mckayWormaldDSwitchingReverseY3EndpointMoment_with_relativeError_le_regularScale
    {n d delta x L B : ℝ}
    (hn : 0 < n)
    (hd : 4 ≤ d)
    (hquad : 1024 * d ^ 2 ≤ n)
    (hx : 0 ≤ x)
    (hL0 : 0 ≤ L)
    (hxn : x * n ≤ 40 * d)
    (hLb : L ≤ 42 * d)
    (hdelx : delta * x ≤ 40 * d)
    (hdelta0 : 0 ≤ delta)
    (hdeln : delta ≤ n)
    (hB : B ≤ 1) :
    (x ^ 2 * (n * L ^ 2) ^ 2 +
        (4 * delta * x * L ^ 4 + 2 * delta * L ^ 4)) * (1 + B)
      ≤ 10 ^ 12 * n * d * (d - 1) * (d ^ 2 + d) := by
  have hLpow : L ^ 4 ≤ (42 * d) ^ 4 :=
    pow_le_pow_left₀ hL0 hLb 4
  have hxn0 : 0 ≤ x * n := mul_nonneg hx hn.le
  have hxn_pow : (x * n) ^ 2 ≤ (40 * d) ^ 2 :=
    pow_le_pow_left₀ hxn0 hxn 2
  have hterm0 : x ^ 2 * (n * L ^ 2) ^ 2 ≤ (40 * d) ^ 2 * (42 * d) ^ 4 := by
    calc
      x ^ 2 * (n * L ^ 2) ^ 2 = (x * n) ^ 2 * L ^ 4 := by ring
      _ ≤ (40 * d) ^ 2 * (42 * d) ^ 4 := by
        exact mul_le_mul hxn_pow hLpow (by positivity) (by positivity)
  have hdelx0 : 0 ≤ delta * x := mul_nonneg hdelta0 hx
  have hterm1 : 4 * delta * x * L ^ 4 ≤ 4 * (40 * d) * (42 * d) ^ 4 := by
    calc
      4 * delta * x * L ^ 4 = 4 * (delta * x) * L ^ 4 := by ring
      _ ≤ 4 * (40 * d) * (42 * d) ^ 4 := by
        exact mul_le_mul (mul_le_mul_of_nonneg_left hdelx (by positivity))
          hLpow (by positivity) (by positivity)
  have hterm2 : 2 * delta * L ^ 4 ≤ 2 * n * (42 * d) ^ 4 := by
    exact mul_le_mul (mul_le_mul_of_nonneg_left hdeln (by positivity))
      hLpow (by positivity) (by positivity)
  have hd2_le_n : d ^ 2 ≤ n := by
    nlinarith [hquad]
  have hd_le_d2 : d ≤ d ^ 2 := by
    nlinarith [hd]
  have hd_le_n : d ≤ n := le_trans hd_le_d2 hd2_le_n
  have hd5 : d ^ 5 ≤ n * d ^ 4 := by
    calc
      d ^ 5 = d * d ^ 4 := by ring
      _ ≤ n * d ^ 4 := by
        exact mul_le_mul_of_nonneg_right hd_le_n (by positivity)
  have hquad_mul := mul_le_mul_of_nonneg_right hquad (by positivity : 0 ≤ d ^ 4)
  have hd6 : 1024 * d ^ 6 ≤ n * d ^ 4 := by
    nlinarith [hquad_mul]
  have hterm0target : (40 * d) ^ 2 * (42 * d) ^ 4 ≤ 10 ^ 9 * n * d ^ 4 := by
    have hcoef : (40 : ℝ) ^ 2 * 42 ^ 4 ≤ 10 ^ 9 * 1024 := by norm_num
    calc
      (40 * d) ^ 2 * (42 * d) ^ 4 = ((40 : ℝ) ^ 2 * 42 ^ 4) * d ^ 6 := by
        ring
      _ ≤ (10 ^ 9 * 1024) * d ^ 6 := by
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ = 10 ^ 9 * (1024 * d ^ 6) := by ring
      _ ≤ 10 ^ 9 * (n * d ^ 4) := by
        exact mul_le_mul_of_nonneg_left hd6 (by positivity)
      _ = 10 ^ 9 * n * d ^ 4 := by ring
  have hterm1target : 4 * (40 * d) * (42 * d) ^ 4 ≤ 10 ^ 9 * n * d ^ 4 := by
    have hcoef : (4 : ℝ) * 40 * 42 ^ 4 ≤ 10 ^ 9 := by norm_num
    calc
      4 * (40 * d) * (42 * d) ^ 4 = ((4 : ℝ) * 40 * 42 ^ 4) * d ^ 5 := by
        ring
      _ ≤ 10 ^ 9 * d ^ 5 := by
        exact mul_le_mul_of_nonneg_right hcoef (by positivity)
      _ ≤ 10 ^ 9 * (n * d ^ 4) := by
        exact mul_le_mul_of_nonneg_left hd5 (by positivity)
      _ = 10 ^ 9 * n * d ^ 4 := by ring
  have hterm2target : 2 * n * (42 * d) ^ 4 ≤ 10 ^ 9 * n * d ^ 4 := by
    have hcoef : (2 : ℝ) * 42 ^ 4 ≤ 10 ^ 9 := by norm_num
    calc
      2 * n * (42 * d) ^ 4 = n * ((2 : ℝ) * 42 ^ 4) * d ^ 4 := by ring
      _ ≤ n * (10 ^ 9) * d ^ 4 := by
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hcoef hn.le) (by positivity)
      _ = 10 ^ 9 * n * d ^ 4 := by ring
  have hA0 :
      0 ≤ x ^ 2 * (n * L ^ 2) ^ 2 + (4 * delta * x * L ^ 4 + 2 * delta * L ^ 4) := by
    positivity
  have hsum :
      x ^ 2 * (n * L ^ 2) ^ 2 + (4 * delta * x * L ^ 4 + 2 * delta * L ^ 4)
        ≤ 3 * 10 ^ 9 * n * d ^ 4 := by
    nlinarith [hterm0, hterm1, hterm2, hterm0target, hterm1target, hterm2target]
  have hbase : n * d * (d - 1) * (d ^ 2 + d) ≥ n * d ^ 4 / 2 := by
    have h1 : d / 2 ≤ d - 1 := by nlinarith [hd]
    have h2 : d ^ 2 ≤ d ^ 2 + d := by nlinarith [hd]
    have hd1 : 0 ≤ d - 1 := by nlinarith [hd]
    have hnd : 0 ≤ n * d * (d - 1) := by positivity
    have hleft : n * d * (d / 2) ≤ n * d * (d - 1) := by
      exact mul_le_mul_of_nonneg_left h1 (by positivity)
    have hright :
        (n * d * (d / 2)) * d ^ 2 ≤ (n * d * (d - 1)) * (d ^ 2 + d) := by
      exact mul_le_mul hleft h2 (by positivity) hnd
    nlinarith [hright]
  have hfactor : 1 + B ≤ 2 := by linarith
  calc
    (x ^ 2 * (n * L ^ 2) ^ 2 + (4 * delta * x * L ^ 4 + 2 * delta * L ^ 4)) * (1 + B)
        ≤ 2 * (x ^ 2 * (n * L ^ 2) ^ 2 + (4 * delta * x * L ^ 4 + 2 * delta * L ^ 4)) := by
          simpa [mul_comm] using
            (mul_le_mul_of_nonneg_left hfactor hA0)
    _ ≤ 6 * 10 ^ 9 * n * d ^ 4 := by nlinarith [hsum]
    _ ≤ 10 ^ 12 * n * d * (d - 1) * (d ^ 2 + d) := by nlinarith [hbase]

/-- The regular factorial normalization `(d-2)!² (d!)^(n-2) / (d!)^n` cancels the endpoint
multiplicity `(d (d - 1))²` exactly. -/
theorem mckayWormaldDSwitchingReverseY3_regularColorFactor_mul_endpointMultiplicity_eq_one
    {n d : ℕ} (hn : 2 ≤ n) (hd : 2 ≤ d) :
    ((((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
      ((d.factorial ^ n : ℕ) : ℝ)) *
        (((d * (d - 1) : ℕ) : ℝ) ^ 2) = 1 := by
  have hd_eq : d - 2 + 2 = d := by omega
  have hd1_eq : d - 2 + 1 = d - 1 := by omega
  have hdfact : d.factorial = d * (d - 1) * (d - 2).factorial := by
    calc
      d.factorial = (d - 2 + 2).factorial := by rw [hd_eq]
      _ = (d - 2 + 2) * (d - 2 + 1) * (d - 2).factorial := by
        rw [Nat.factorial_succ, Nat.factorial_succ]
        rw [show d - 2 + 1 + 1 = d - 2 + 2 by omega]
        ring
      _ = d * (d - 1) * (d - 2).factorial := by rw [hd_eq, hd1_eq]
  have hn_eq : n - 2 + 2 = n := by omega
  have hpow : d.factorial ^ n = d.factorial ^ (n - 2) * d.factorial ^ 2 := by
    calc
      d.factorial ^ n = d.factorial ^ (n - 2 + 2) := by rw [hn_eq]
      _ = d.factorial ^ (n - 2) * d.factorial ^ 2 := by rw [pow_add]
  rw [hpow]
  push_cast
  field_simp [Nat.factorial_ne_zero]
  rw [hdfact]
  push_cast
  ring

/-- For a class with no loops and no triple links, under the listed scale conditions, the clean
reverse `Y₃` overlap summed over the class is at most `10¹²` times the class size times
`n d (d - 1) (d² + d)`.  The relative error is multiplied by the complete endpoint moment before
the exact factorial cancellation is used. -/
theorem mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_le_regularEndpointScale
    {n d : ℕ} {i : mckayWormaldClassIndex n d}
    (hiell : (i.1.1 : ℕ) = 0)
    (hit : (i.2.2.1 : ℕ) = 0)
    (hn : 0 < n)
    (hn2 : 2 ≤ n)
    (hd : 4 ≤ d)
    (hparity : 2 ∣ n * d)
    (hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (mckayWormaldDegreeMaximum (fun _ : Fin n => d) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d) + (d + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d) / 2))
    (hquad : 1024 * (d : ℝ) ^ 2 ≤ (n : ℝ))
    (hdelta : (i.2.1.1 : ℝ) ≤ (n : ℝ))
    (hBscale : 7680 * ((d : ℝ) + 1) / (n : ℝ) ≤ 1) :
    ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
      10 ^ 12 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
        ((d : ℝ) ^ 2 + (d : ℝ)) := by
  have hsum : (∑ _v : Fin n, d) = n * d := by simp
  have hMnat : 0 < n * d / 2 := by
    have hprod : 1 * 4 ≤ n * d := Nat.mul_le_mul hn hd
    exact Nat.div_pos (by omega) (by norm_num)
  have hM : 0 < (∑ _v : Fin n, d) / 2 := by
    rw [hsum]
    exact hMnat
  have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
  have hdreal : (0 : ℝ) < (d : ℝ) := by
    exact_mod_cast (show 0 < d by omega)
  have hdreal4 : (4 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hMreal : (0 : ℝ) < (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := by
    exact_mod_cast hM
  have hM_eq :
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) =
        (n : ℝ) * (d : ℝ) / 2 := by
    rw [hsum, Nat.cast_div hparity (by norm_num : (2 : ℝ) ≠ 0)]
    push_cast
    rfl
  have hgEq : mckayWormaldDegreeMaximum (fun _ : Fin n => d) = d := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d) ⟨0, hn⟩
  have hclass :=
    mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_exists_relativeError_of_global_scale
      hiell hit hM hscale
  dsimp only at hclass
  rcases hclass with ⟨R, hclass, hR⟩
  rw [hgEq] at hclass hR
  have hcollapse :=
    mckayWormaldDSwitchingReverseY3EndpointSourceMomentQ_weightedFiber_sum_eq_classCard_mul
      i (Gamma := 8 * (d * (d + (d + 2)))) (g := d)
        (M := (∑ _v : Fin n, d) / 2)
  rw [hcollapse] at hclass
  let x : ℝ :=
    (((8 * (d * (d + (d + 2))) : ℕ) : ℝ) /
      (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ))
  let L : ℝ := (n : ℝ) * x + 2 * (d : ℝ)
  let B : ℝ := 7680 * ((d : ℝ) + 1) / (n : ℝ)
  let A : ℝ := x ^ 2 * ((n : ℝ) * L ^ 2) ^ 2 +
    (4 * (i.2.1.1 : ℝ) * x * L ^ 4 + 2 * (i.2.1.1 : ℝ) * L ^ 4)
  have hxeq : x = 32 * ((d : ℝ) + 1) / (n : ℝ) := by
    dsimp [x]
    rw [hM_eq]
    push_cast
    field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
    ring
  have hxn : x * (n : ℝ) ≤ 40 * (d : ℝ) := by
    rw [hxeq, div_mul_cancel₀ _ hnreal.ne']
    linarith only [hdreal4]
  have hL : L ≤ 42 * (d : ℝ) := by
    change (n : ℝ) * x + 2 * (d : ℝ) ≤ 42 * (d : ℝ)
    rw [mul_comm (n : ℝ) x]
    linarith only [hxn]
  have hx0 : 0 ≤ x := by
    dsimp [x]
    positivity
  have hL0 : 0 ≤ L := by
    dsimp [L]
    exact add_nonneg (mul_nonneg hnreal.le hx0) (by positivity)
  have hdelta0 : 0 ≤ (i.2.1.1 : ℝ) := by positivity
  have hdelx : (i.2.1.1 : ℝ) * x ≤ 40 * (d : ℝ) := by
    calc
      (i.2.1.1 : ℝ) * x = x * (i.2.1.1 : ℝ) := by ring
      _ ≤ x * (n : ℝ) := mul_le_mul_of_nonneg_left hdelta hx0
      _ ≤ 40 * (d : ℝ) := hxn
  have hRscale :
      1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) = B := by
    dsimp [B]
    rw [hM_eq]
    push_cast
    field_simp [ne_of_gt hnreal, ne_of_gt hdreal]
    ring
  have hRupper : R ≤ B := by
    calc
      R ≤ |R| := le_abs_self R
      _ ≤ 1920 * ((d * (d + (d + 2)) : ℕ) : ℝ) /
          (((∑ _v : Fin n, d) / 2 : ℕ) : ℝ) := hR
      _ = B := hRscale
  have hB : B ≤ 1 := by
    dsimp [B]
    exact hBscale
  have hnum : A * (1 + B) ≤
      10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
        ((d : ℝ) ^ 2 + (d : ℝ)) := by
    dsimp [A]
    exact
      mckayWormaldDSwitchingReverseY3EndpointMoment_with_relativeError_le_regularScale
        (n := (n : ℝ)) (d := (d : ℝ)) (delta := (i.2.1.1 : ℝ))
        (x := x) (L := L) (B := B)
        hnreal hdreal4 hquad hx0 hL0 hxn hL hdelx hdelta0 hdelta hB
  have hQformula :
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
          (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
          (g := d) (M := (∑ _v : Fin n, d) / 2) i.2.1.1 =
        (((d * (d - 1) : ℕ) : ℝ) ^ 2) * A := by
    dsimp [mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt, A, x, L]
  have hA0 : 0 ≤ A := by
    have hterm0 : 0 ≤ x ^ 2 * ((n : ℝ) * L ^ 2) ^ 2 := by
      exact mul_nonneg (sq_nonneg x) (sq_nonneg ((n : ℝ) * L ^ 2))
    have hterm1 : 0 ≤ 4 * (i.2.1.1 : ℝ) * x * L ^ 4 := by
      exact mul_nonneg
        (mul_nonneg (mul_nonneg (by norm_num) hdelta0) hx0) (by positivity)
    have hterm2 : 0 ≤ 2 * (i.2.1.1 : ℝ) * L ^ 4 := by
      exact mul_nonneg (mul_nonneg (by norm_num) hdelta0) (by positivity)
    dsimp [A]
    exact add_nonneg hterm0 (add_nonneg hterm1 hterm2)
  have hQ0 :
      0 ≤ mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
          (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
          (g := d) (M := (∑ _v : Fin n, d) / 2) i.2.1.1 := by
    rw [hQformula]
    exact mul_nonneg (by positivity) hA0
  have hK0 :
      0 ≤ (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
        ((d.factorial ^ n : ℕ) : ℝ) := by positivity
  have hC0 : 0 ≤ (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast (Nat.zero_le (Fintype.card (mckayWormaldConfigurationClass i)))
  have hmain0 :
      0 ≤
        (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
          ((d.factorial ^ n : ℕ) : ℝ) *
            ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
              mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
                (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
                (g := d) (M := (∑ _v : Fin n, d) / 2) i.2.1.1) := by
    exact mul_nonneg hK0 (mul_nonneg hC0 hQ0)
  have hfactor : 1 + R ≤ 1 + B := by linarith [hRupper]
  have hclassB :
      ((∑ q : mckayWormaldConfigurationClass i,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
        (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
          ((d.factorial ^ n : ℕ) : ℝ) *
            ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
              mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
                (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
                (g := d) (M := (∑ _v : Fin n, d) / 2) i.2.1.1) * (1 + B) := by
    calc
      ((∑ q : mckayWormaldConfigurationClass i,
          Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
            mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
          (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
            ((d.factorial ^ n : ℕ) : ℝ) *
              ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
                mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
                  (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
                  (g := d) (M := (∑ _v : Fin n, d) / 2) i.2.1.1) * (1 + R) := hclass
      _ ≤ _ := mul_le_mul_of_nonneg_left hfactor hmain0
  have hQbound :
      mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
          (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
          (g := d) (M := (∑ _v : Fin n, d) / 2) (i.2.1.1) * (1 + B) ≤
        (((d * (d - 1) : ℕ) : ℝ) ^ 2) *
          (10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
            ((d : ℝ) ^ 2 + (d : ℝ))) := by
    rw [hQformula]
    calc
      (((d * (d - 1) : ℕ) : ℝ) ^ 2) * A * (1 + B) =
          (((d * (d - 1) : ℕ) : ℝ) ^ 2) * (A * (1 + B)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hnum
        (sq_nonneg (((d * (d - 1) : ℕ) : ℝ)))
  have hKC0 :
      0 ≤
        ((((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
          ((d.factorial ^ n : ℕ) : ℝ)) *
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) :=
    mul_nonneg hK0 hC0
  have hscaled :
      (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
          ((d.factorial ^ n : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
            (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
            (g := d) (M := (∑ _v : Fin n, d) / 2) i.2.1.1 * (1 + B)) ≤
        (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
          ((d.factorial ^ n : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          ((((d * (d - 1) : ℕ) : ℝ) ^ 2) *
            (10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
              ((d : ℝ) ^ 2 + (d : ℝ)))) := by
    exact mul_le_mul_of_nonneg_left hQbound hKC0
  have hd2 : 2 ≤ d := by omega
  have hcancel :=
    mckayWormaldDSwitchingReverseY3_regularColorFactor_mul_endpointMultiplicity_eq_one
      (n := n) (d := d) hn2 hd2
  calc
    ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n d //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤ _ := hclassB
    _ =
        (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
          ((d.factorial ^ n : ℕ) : ℝ) *
          (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (mckayWormaldDSwitchingReverseY3EndpointSourceMomentQAt
            (n := n) (d := d) (Gamma := 8 * (d * (d + (d + 2))))
            (g := d) (M := (∑ _v : Fin n, d) / 2) (i.2.1.1) * (1 + B)) := by ring
    _ ≤ _ := hscaled
    _ = 10 ^ 12 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
        ((d : ℝ) ^ 2 + (d : ℝ)) := by
      calc
        _ =
            (((d - 2).factorial ^ 2 * d.factorial ^ (n - 2) : ℕ) : ℝ) /
              ((d.factorial ^ n : ℕ) : ℝ) *
              (((d * (d - 1) : ℕ) : ℝ) ^ 2) *
              ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
                (10 ^ 12 * (n : ℝ) * (d : ℝ) * ((d : ℝ) - 1) *
                  ((d : ℝ) ^ 2 + (d : ℝ)))) := by ring
        _ = _ := by rw [hcancel]; ring

/-- In the regime `d = o(√n)` with `4 ≤ d` and `n d` even, eventually the finite hypotheses of
`mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_le_regularEndpointScale` hold for
every class index whose double-link count is at most `mckayWormaldN2 n d`.  This is the paper's
scale step: the bound on the double-link count controls the class coordinate, while `d² / n → 0`
controls the six-link carrier term. -/
theorem mckayWormaldSelectors_eventually_reverseY3_regularEndpoint_sideConditions
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      2 ≤ n ∧
      1024 * (d n : ℝ) ^ 2 ≤ (n : ℝ) ∧
      7680 * ((d n : ℝ) + 1) / (n : ℝ) ≤ 1 ∧
      ∀ i : mckayWormaldClassIndex n (d n),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
          (512 * (i.2.1.1 : ℕ) +
              4096 * ((d n) * ((d n) + ((d n) + 2))) + 24 ≤
            2 * ((∑ _v : Fin n, d n) / 2)) ∧
          (i.2.1.1 : ℝ) ≤ (n : ℝ) := by
  have hsq := mckayWormald_degree_sq_div_n_tendsto_zero d hdegree
  have hdegree_n := mckayWormald_degree_div_n_tendsto_zero d hdegree
  have hinv : Tendsto
      (fun n : ℕ => ((n : ℝ))⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hsqSmall : ∀ᶠ n : ℕ in atTop,
      (d n : ℝ) ^ 2 / (n : ℝ) < (1 / 24576 : ℝ) :=
    (tendsto_order.1 hsq).2 _ (by norm_num)
  have hquad : ∀ᶠ n : ℕ in atTop,
      1024 * (d n : ℝ) ^ 2 ≤ (n : ℝ) := by
    filter_upwards [hsqSmall, eventually_gt_atTop (0 : ℕ)] with n hs hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hmul := (div_lt_iff₀ hnreal).mp hs
    nlinarith
  have hratio : Tendsto
      (fun n : ℕ => ((d n : ℝ) + 1) / (n : ℝ)) atTop (𝓝 0) := by
    have hsum : Tendsto
        (fun n : ℕ => (d n : ℝ) / (n : ℝ) + ((n : ℝ))⁻¹)
        atTop (𝓝 0) := by
      simpa using hdegree_n.add hinv
    apply hsum.congr'
    filter_upwards [] with n
    simp [div_eq_mul_inv]
    ring
  have hBscale : ∀ᶠ n : ℕ in atTop,
      7680 * ((d n : ℝ) + 1) / (n : ℝ) ≤ 1 := by
    have hsmall : ∀ᶠ n : ℕ in atTop,
        ((d n : ℝ) + 1) / (n : ℝ) < (1 / 7680 : ℝ) :=
      (tendsto_order.1 hratio).2 _ (by norm_num)
    filter_upwards [hsmall, eventually_gt_atTop (0 : ℕ)] with n hs hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    apply (div_le_iff₀ hnreal).2
    have hmul := (div_lt_iff₀ hnreal).mp hs
    nlinarith
  have hqscale : ∀ᶠ n : ℕ in atTop,
      4096 * (d n * (d n + (d n + 2))) + 24 ≤ n := by
    have hinvSmall : ∀ᶠ n : ℕ in atTop,
        ((n : ℝ))⁻¹ < (1 / 48 : ℝ) :=
      (tendsto_order.1 hinv).2 _ (by norm_num)
    filter_upwards [hsqSmall, hinvSmall, hd,
        eventually_gt_atTop (0 : ℕ)] with n hs hi hdn hn
    have hnreal : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn
    have hsqreal : 24576 * (d n : ℝ) ^ 2 < (n : ℝ) := by
      have hmul := (div_lt_iff₀ hnreal).mp hs
      nlinarith
    have hdiv : (1 : ℝ) / (n : ℝ) < (1 / 48 : ℝ) := by
      simpa [one_div] using hi
    have h24real : (24 : ℝ) < (n : ℝ) / 2 := by
      have hmul := (div_lt_iff₀ hnreal).mp hdiv
      nlinarith
    have hqnat :
        d n * (d n + (d n + 2)) ≤ 3 * (d n) ^ 2 := by
      nlinarith [show 2 ≤ d n by omega]
    have hqnat' :
        4096 * (d n * (d n + (d n + 2))) ≤
          12288 * (d n) ^ 2 := by
      nlinarith [hqnat]
    have hqreal :
        ((4096 * (d n * (d n + (d n + 2))) : ℕ) : ℝ) ≤
          12288 * (d n : ℝ) ^ 2 := by
      exact_mod_cast hqnat'
    have htotalreal :
        ((4096 * (d n * (d n + (d n + 2))) + 24 : ℕ) : ℝ) <
          (n : ℝ) := by
      push_cast at hqreal ⊢
      nlinarith
    have htotal :
        4096 * (d n * (d n + (d n + 2))) + 24 < n := by
      exact_mod_cast htotalreal
    exact htotal.le

  have hcarrier := mckayWormaldSelectors_eventually_carrier_scale d hd hpar hdegree
  filter_upwards [hcarrier, hquad, hBscale, hqscale, hd, hpar,
      eventually_ge_atTop (2 : ℕ)] with
      n hcarrier hnquad hnB hnq hdn hparn hn2
  have hsum : (∑ _v : Fin n, d n) = n * d n := by simp
  have hhalf : 2 * (n * d n / 2) = n * d n := by
    obtain ⟨k, hk⟩ := hparn
    omega
  refine ⟨hn2, hnquad, hnB, ?_⟩
  intro i hi
  have hdouble : 512 * (i.2.1.1 : ℕ) ≤ 3 * n := by
    omega
  have hnd : 4 * n ≤ n * d n := by
    have hmul := Nat.mul_le_mul_left n hdn
    omega
  have hscaleNat :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d n * (d n + (d n + 2))) + 24 ≤ n * d n := by
    omega
  have hscale :
      512 * (i.2.1.1 : ℕ) +
          4096 * (d n * (d n + (d n + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d n) / 2) := by
    simpa [hsum, hhalf] using hscaleNat
  have hdeltaNat : (i.2.1.1 : ℕ) ≤ n := by
    omega
  have hdelta : (i.2.1.1 : ℝ) ≤ (n : ℝ) := by
    exact_mod_cast hdeltaNat
  exact ⟨hscale, hdelta⟩

/-- In the regime `d = o(√n)`, eventually every class with no loops, no triple links and at most
`mckayWormaldN2 n d` double links satisfies the regular endpoint bound of
`mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_le_regularEndpointScale`. -/
theorem mckayWormaldSelectors_eventually_reverseY3CleanOverlap_classAggregate_le_regularEndpointScale
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ i : mckayWormaldClassIndex n (d n),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ((∑ q : mckayWormaldConfigurationClass i,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n (d n) //
              mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
          10 ^ 12 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
            ((d n : ℝ) ^ 2 + (d n : ℝ)) := by
  have hside :=
    mckayWormaldSelectors_eventually_reverseY3_regularEndpoint_sideConditions
      d hd hpar hdegree
  filter_upwards [hside, hd, hpar] with n hside hdn hparn
  rcases hside with ⟨hn2, hnquad, hnB, hscaleAll⟩
  intro i hi hiell hit
  have hscale := (hscaleAll i hi).1
  have hdelta := (hscaleAll i hi).2
  have hgEq : mckayWormaldDegreeMaximum (fun _ : Fin n => d n) = d n := by
    unfold mckayWormaldDegreeMaximum
    apply le_antisymm
    · apply Finset.sup_le
      intro u hu
      rfl
    · exact mckayWormaldDegree_le_maximum (fun _ : Fin n => d n) ⟨0, by omega⟩
  have hscale' :
      512 * (i.2.1.1 : ℕ) +
          4096 * ((mckayWormaldDegreeMaximum (fun _ : Fin n => d n)) *
            (mckayWormaldDegreeMaximum (fun _ : Fin n => d n) + (d n + 2))) + 24 ≤
        2 * ((∑ _v : Fin n, d n) / 2) := by
    simpa [hgEq] using hscale
  exact
    mckayWormaldDSwitchingReverseY3CleanOverlap_classAggregate_le_regularEndpointScale
      hiell hit (by omega) hn2 hdn hparn hscale' hnquad hdelta hnB

/-- The normalized clean-overlap remainder: in the regime `d = o(√n)`, eventually, for every such
class, the clean reverse `Y₃` overlap divided by the class size and by `(n d (d - 1))²` is at most
`10¹² (d² + d) / (n d (d - 1))`. -/
theorem mckayWormaldSelectors_eventually_reverseY3CleanOverlap_classAggregate_normalized_le
    (d : ℕ → ℕ)
    (hd : ∀ᶠ n : ℕ in atTop, 4 ≤ d n)
    (hpar : ∀ᶠ n : ℕ in atTop, 2 ∣ n * d n)
    (hdegree : (fun n : ℕ => (d n : ℝ)) =o[atTop]
      (fun n : ℕ => Real.sqrt (n : ℝ))) :
    ∀ᶠ n : ℕ in atTop,
      ∀ i : mckayWormaldClassIndex n (d n),
        (i.2.1.1 : ℕ) ≤ mckayWormaldN2 n (d n) →
        (i.1.1 : ℕ) = 0 →
        (i.2.2.1 : ℕ) = 0 →
        ((∑ q : mckayWormaldConfigurationClass i,
            Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n (d n) //
              mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) /
            ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
              (((n * d n * (d n - 1) : ℕ) : ℝ) ^ 2)) ≤
          10 ^ 12 * ((d n : ℝ) ^ 2 + (d n : ℝ)) /
            (((n * d n * (d n - 1) : ℕ) : ℝ)) := by
  have haggregate :=
    mckayWormaldSelectors_eventually_reverseY3CleanOverlap_classAggregate_le_regularEndpointScale
      d hd hpar hdegree
  have hrect :=
    mckayWormaldSelectors_eventually_fixedRectangle_class_card_pos_of_simpleRegularGraph
      d hd hpar hdegree
  filter_upwards [haggregate, hrect, hd, eventually_ge_atTop (2 : ℕ)] with
    n haggregate hrect hdn hn2
  rcases hrect with ⟨hL, hD, hT, hclasses⟩
  intro i hi hiell hit
  have hclassFixed :
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0)) := by
    exact hclasses 0 (by omega) i.2.1.1 hi 0 (by omega)
  have hindex :
      mckayWormaldFixedRectangleClassIndex hL hD hT 0 i.2.1.1 0 = i := by
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldFixedRectangleClassIndex, hiell]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, Nat.min_eq_left hi]
      · apply Fin.ext
        simp [mckayWormaldFixedRectangleClassIndex, hit]
  have hclass : 0 < Fintype.card (mckayWormaldConfigurationClass i) := by
    rw [← hindex]
    exact hclassFixed
  have hn : 0 < n := by omega
  have hdnpos : 0 < d n := by omega
  have hdn1 : 0 < d n - 1 := by omega
  have hM2nat : 0 < n * d n * (d n - 1) := by
    exact Nat.mul_pos (Nat.mul_pos hn hdnpos) hdn1
  have hC : 0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) := by
    exact_mod_cast hclass
  have hM2 : 0 < (((n * d n * (d n - 1) : ℕ) : ℝ)) := by
    exact_mod_cast hM2nat
  have hden :
      0 < (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
        (((n * d n * (d n - 1) : ℕ) : ℝ) ^ 2) := by
    exact mul_pos hC (sq_pos_of_pos hM2)
  apply (div_le_iff₀ hden).2
  have hbound := haggregate i hi hiell hit
  calc
    ((∑ q : mckayWormaldConfigurationClass i,
        Fintype.card {z : mckayWormaldDSwitchingReverseInitialChoice n (d n) //
          mckayWormaldDSwitchingReverseY3CleanOverlap q.1.1 z}) : ℝ) ≤
        10 ^ 12 * (Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
          (n : ℝ) * (d n : ℝ) * ((d n : ℝ) - 1) *
          ((d n : ℝ) ^ 2 + (d n : ℝ)) := hbound
    _ =
        (10 ^ 12 * ((d n : ℝ) ^ 2 + (d n : ℝ)) /
            (((n * d n * (d n - 1) : ℕ) : ℝ))) *
          ((Fintype.card (mckayWormaldConfigurationClass i) : ℝ) *
            (((n * d n * (d n - 1) : ℕ) : ℝ) ^ 2)) := by
      have hM2ne : (((n * d n * (d n - 1) : ℕ) : ℝ)) ≠ 0 := ne_of_gt hM2
      have hdncast : ((d n - 1 : ℕ) : ℝ) = (d n : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ d n)]
        norm_num
      push_cast
      rw [hdncast]
      field_simp [hM2ne]

end

end
end Games.FeigeKilian
