import Games.FeigeKilian.McKayWormald.TripleLinks.SwitchingRatio
import Games.FeigeKilian.RandomRegular.PairingCount
import Games.FeigeKilian.McKayWormald.ConfigurationClasses

/-!
# McKay--Wormald: nonempty selector classes

Section 3 of McKay--Wormald starts from a nonempty zero class (configurations with no loops,
double links or triple links) and propagates nonemptiness through the switching rectangle.  This
file proves that finite step: under the carrier scale `200 (L + D + T + d + 1) ≤ n`, every class in
the rectangle `[0, L] × [0, D] × [0, T]` is nonempty once the zero class is.  The three reverse
numerators below are the exact lower endpoints appearing in the labelled `L`, `D` and `T`
switching incidences.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical

/-- The lower endpoint of the reverse count in the loop (`L`) switching incidence at class index
`i`, an explicit expression in `n`, `d` and the loop and double-link counts of `i`. -/
def mckayWormaldLSwitchingReverseLowerNumerator {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  n * Nat.choose d 2 *
      (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) -
    (2 * (i.1.1 - 1) * d ^ 2 *
        (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
      6 * (n * Nat.choose d 2) * d +
      3 * (4 * i.2.1.1) * d *
        (n * d - 2 * (i.1.1 - 1) - 4 * i.2.1.1) +
      2 * (n * Nat.choose d 2) * d ^ 2)

/-- The lower endpoint of the reverse count in the double-link (`D`) switching incidence at class
index `i`: `(n d (d - 1))²` minus the explicit reverse-error terms. -/
def mckayWormaldDSwitchingReverseLowerNumerator {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  (n * d * (d - 1)) ^ 2 -
    (n * d * (d - 1) * (d * (d - 1)) +
      8 * (n * d * (d - 1)) * d ^ 2 +
      3 * (n * d * (d - 1)) * d ^ 3 +
      2 * (2 * i.1.1) * (d * (d - 1)) *
        (n * d * (d - 1)) +
      6 * (2 * i.1.1) * d * (n * d * (d - 1)) +
      8 * (4 * (i.2.1.1 - 1)) * d *
        (n * d * (d - 1)))

/-- The lower endpoint of the reverse count in the triple-link (`T`) switching incidence at class
index `i`: `(n d (d - 1) (d - 2))²` minus the explicit reverse-error terms. -/
def mckayWormaldTSwitchingReverseLowerNumerator {n d : ℕ}
    (i : mckayWormaldClassIndex n d) : ℕ :=
  (n * d * (d - 1) * (d - 2)) ^ 2 -
    (6 * (2 * i.1.1 + 4 * i.2.1.1 +
        6 * (i.2.2.1 - 1)) * d ^ 2 *
        (n * d * (d - 1) * (d - 2)) +
      16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
      4 * (n * d * (d - 1) * (d - 2)) * d ^ 4)

/-! ## Real arithmetic conditions

The following real inequalities are the finite arithmetic conditions for the
selector scale.  They keep the complete reverse-error expressions; the
natural-number lemmas below transport them back through casts and truncated subtraction. -/

lemma mckayWormaldLSwitchingReverseLowerNumerator_real_pos
    {n d S j : ℝ}
    (hd : 4 ≤ d)
    (hscale : 200 * S ≤ n)
    (hS : d + 1 ≤ S)
    (hjS : j ≤ S) :
    0 <
      n * (d * (d - 1) / 2) * (n * d - 2 * j) -
        (2 * j * d ^ 2 * (n * d - 2 * j) +
          6 * (n * (d * (d - 1) / 2)) * d +
          2 * (n * (d * (d - 1) / 2)) * d ^ 2) := by
  let C : ℝ := d * (d - 1) / 2
  let M : ℝ := n * d
  let X : ℝ := M - 2 * j
  have hn : 0 < n := by nlinarith
  have hdpos : 0 < d := by nlinarith
  have hd1 : 0 < d - 1 := by nlinarith
  have hC : 0 < C := by
    dsimp [C]
    positivity
  have hM : 0 < M := by
    dsimp [M]
    exact mul_pos hn hdpos
  have hX : 0 < X := by
    dsimp [X, M]
    have hjM : 4 * j ≤ n * d := by
      nlinarith
    nlinarith
  have hCbound : d ^ 2 ≤ 4 * C := by
    dsimp [C]
    nlinarith
  have hjn : 16 * j ≤ n := by
    nlinarith
  have hjd : 16 * j * d ^ 2 ≤ n * d ^ 2 := by
    have h := mul_le_mul_of_nonneg_right hjn (sq_nonneg d)
    nlinarith
  have hnC : n * d ^ 2 ≤ 4 * n * C := by
    have h := mul_le_mul_of_nonneg_left hCbound (le_of_lt hn)
    nlinarith
  have hcoef : 2 * j * d ^ 2 ≤ n * C / 2 := by
    nlinarith
  have hXhalf : M / 2 ≤ X := by
    dsimp [X]
    have hjM : 4 * j ≤ M := by
      dsimp [M]
      nlinarith
    nlinarith
  have hscale' : 24 * d + 8 * d ^ 2 < M := by
    dsimp [M]
    nlinarith
  have hE1 :
      2 * j * d ^ 2 * X ≤ n * C * X / 2 := by
    have h := mul_le_mul_of_nonneg_right hcoef (le_of_lt hX)
    nlinarith
  have hE23 :
      n * C * (6 * d + 2 * d ^ 2) < n * C * X / 2 := by
    have hfactor : 24 * d + 8 * d ^ 2 < 2 * X := by
      nlinarith [hXhalf, hscale']
    have hpos : 0 < n * C := mul_pos hn hC
    nlinarith
  dsimp [C, M, X] at hE1 hE23 ⊢
  nlinarith

lemma mckayWormaldDSwitchingReverseLowerNumerator_real_pos
    {n d S ell delta : ℝ}
    (hd : 4 ≤ d)
    (hscale : 200 * S ≤ n)
    (hS : d + 1 ≤ S)
    (hell : 0 ≤ ell)
    (hdelta : 0 ≤ delta)
    (hellS : ell ≤ S)
    (hdeltaS : delta ≤ S) :
    0 <
      (n * d * (d - 1)) ^ 2 -
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * ell) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * ell) * d * (n * d * (d - 1)) +
          8 * (4 * delta) * d * (n * d * (d - 1))) := by
  let M : ℝ := n * d * (d - 1)
  let P : ℝ := d * (d - 1)
  have hn : 0 < n := by nlinarith
  have hd1 : 0 < d - 1 := by nlinarith
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hSd : d ≤ S := by nlinarith
  have hSP : d * P ≤ S * P :=
    mul_le_mul_of_nonneg_right hSd (le_of_lt hP)
  have hBP :
      d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * ell * d * (d - 1) + 12 * ell * d + 32 * delta * d
        ≤ 50 * S * P := by
    have h1 : d * (d - 1) ≤ S * P := by
      have hS1 : 1 ≤ S := by nlinarith
      have h := mul_le_mul_of_nonneg_right hS1 (le_of_lt hP)
      dsimp [P] at h ⊢
      nlinarith
    have h2 : 8 * d ^ 2 ≤ 12 * S * P := by
      have hP2 : 3 * d ^ 2 ≤ d * P := by
        dsimp [P]
        nlinarith [mul_nonneg (show 0 ≤ d by linarith)
          (show 0 ≤ d - 4 by linarith)]
      nlinarith [hSP, hP2]
    have h3 : 3 * d ^ 3 ≤ 4 * S * P := by
      have hP3 : 3 * d ^ 2 ≤ 4 * P := by
        dsimp [P]
        nlinarith [mul_nonneg (show 0 ≤ d by linarith)
          (show 0 ≤ d - 4 by linarith)]
      have hSP3 : d * (3 * d ^ 2) ≤ S * (4 * P) := by
        calc
          d * (3 * d ^ 2) ≤ d * (4 * P) :=
            mul_le_mul_of_nonneg_left hP3 (by positivity)
          _ ≤ S * (4 * P) :=
            mul_le_mul_of_nonneg_right hSd (by positivity)
      nlinarith [hSP3]
    have h4 : 4 * ell * d * (d - 1) ≤ 4 * S * P := by
      have h := mul_le_mul_of_nonneg_right
        (show ell ≤ S by linarith)
        (show 0 ≤ 4 * d * (d - 1) by positivity)
      dsimp [P] at h ⊢
      nlinarith
    have h5 : 12 * ell * d ≤ 4 * S * P := by
      have h5a : 12 * ell * d ≤ 4 * ell * d * (d - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ ell * d by positivity)
          (show 0 ≤ d - 4 by linarith)]
      exact h5a.trans h4
    have h6 : 32 * delta * d ≤ 12 * S * P := by
      have h6a : 32 * delta * d ≤ 12 * delta * d * (d - 1) := by
        nlinarith [mul_nonneg (show 0 ≤ delta * d by positivity)
          (show 0 ≤ d - 4 by linarith)]
      have h6b : 12 * delta * d * (d - 1) ≤ 12 * S * P := by
        have h := mul_le_mul_of_nonneg_right
          (show delta ≤ S by linarith)
          (show 0 ≤ 12 * d * (d - 1) by positivity)
        dsimp [P] at h ⊢
        nlinarith
      exact h6a.trans h6b
    nlinarith
  have hB :
      d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * ell * d * (d - 1) + 12 * ell * d + 32 * delta * d
      < n * d * (d - 1) := by
    have hSn : 50 * S < n := by nlinarith
    have hSP' : 50 * S * P < n * P :=
      mul_lt_mul_of_pos_right hSn hP
    dsimp [P] at hSP' ⊢
    nlinarith
  have hfact :
      (n * d * (d - 1)) *
        (d * (d - 1) + 8 * d ^ 2 + 3 * d ^ 3 +
          4 * ell * d * (d - 1) + 12 * ell * d + 32 * delta * d)
      < (n * d * (d - 1)) ^ 2 := by
    have h := mul_lt_mul_of_pos_left hB hM
    nlinarith
  nlinarith [hfact]

lemma mckayWormaldTSwitchingReverseLowerNumerator_real_pos
    {n d S ell delta t : ℝ}
    (hd : 4 ≤ d)
    (hscale : 200 * S ≤ n)
    (hS : d + 1 ≤ S)
    (hq : 2 * ell + 4 * delta + 6 * t ≤ 6 * S) :
    0 <
      (n * d * (d - 1) * (d - 2)) ^ 2 -
        (6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) := by
  let M : ℝ := n * d * (d - 1) * (d - 2)
  let P : ℝ := d * (d - 1) * (d - 2)
  have hn : 0 < n := by nlinarith
  have hd1 : 0 < d - 1 := by nlinarith
  have hd2 : 0 < d - 2 := by nlinarith
  have hP : 0 < P := by
    dsimp [P]
    positivity
  have hM : 0 < M := by
    dsimp [M]
    positivity
  have hSd : d ≤ S := by nlinarith
  have hSP : d * P ≤ S * P :=
    mul_le_mul_of_nonneg_right hSd (le_of_lt hP)
  have hP2 : d ^ 2 ≤ P := by
    dsimp [P]
    nlinarith [mul_nonneg (show 0 ≤ d by linarith)
      (show 0 ≤ d - 4 by linarith)]
  have hP3 : d ^ 3 ≤ S * P := by
    have h := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ d by linarith)
    have h' := mul_le_mul_of_nonneg_right hSd (show 0 ≤ d ^ 2 by positivity)
    dsimp [P] at h h' ⊢
    nlinarith
  have hP4 : 3 * d ^ 4 ≤ 8 * S * P := by
    have hpoly : 3 * d ^ 3 ≤ 8 * P := by
      dsimp [P]
      nlinarith [mul_nonneg (show 0 ≤ d by linarith)
        (show 0 ≤ d - 4 by linarith)]
    have h := mul_le_mul_of_nonneg_right hpoly (show 0 ≤ d by linarith)
    have h' := mul_le_mul_of_nonneg_right hSd (show 0 ≤ 8 * P by positivity)
    dsimp [P] at h h' ⊢
    nlinarith
  have hB :
      6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4
        < n * P := by
    have hqterm :
        6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2
          ≤ 36 * S * d ^ 2 := by
      have h := mul_le_mul_of_nonneg_right hq (sq_nonneg d)
      nlinarith
    have hqterm' : 36 * S * d ^ 2 ≤ 36 * S * P := by
      have h := mul_le_mul_of_nonneg_left hP2 (show 0 ≤ 36 * S by nlinarith)
      nlinarith
    have hbase :
        36 * S * P + 16 * d ^ 3 + 4 * d ^ 4 < 100 * S * P := by
      nlinarith [hP3, hP4, hSP]
    have hSn : 100 * S < n := by nlinarith
    have hSP' : 100 * S * P < n * P :=
      mul_lt_mul_of_pos_right hSn hP
    nlinarith [hqterm, hqterm', hbase, hSP']
  have hfact :
      M * (6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2 +
          16 * d ^ 3 + 4 * d ^ 4) < M ^ 2 := by
    have h := mul_lt_mul_of_pos_left hB hM
    nlinarith
  nlinarith [hfact]

lemma mckayWormald_chooseTwo_cast {d : ℕ} (hd : 1 ≤ d) :
    (Nat.choose d 2 : ℝ) = (d : ℝ) * ((d : ℝ) - 1) / 2 := by
  have hchoose : 2 * Nat.choose d 2 = d * (d - 1) := by
    rw [Nat.choose_two_right]
    exact Nat.mul_div_cancel' (Nat.two_dvd_mul_sub_one d)
  have hchooseCast :
      ((2 * Nat.choose d 2 : ℕ) : ℝ) =
        ((d * (d - 1) : ℕ) : ℝ) := by
    exact_mod_cast hchoose
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd] at hchooseCast
  norm_num at hchooseCast
  nlinarith [hchooseCast]

/-! ## Positivity of the natural-number reverse endpoints

The real scale estimates, transported to the three natural-number reverse endpoints used by the
switching incidence theorems. -/

lemma mckayWormaldLSwitchingReverseLowerNumerator_pos_of_carrier_scale
    {n d S j : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * S ≤ n)
    (hS : d + 1 ≤ S)
    (hj : j ≤ S) :
    0 <
      n * Nat.choose d 2 * (n * d - 2 * j) -
        (2 * j * d ^ 2 * (n * d - 2 * j) +
          6 * (n * Nat.choose d 2) * d +
          2 * (n * Nat.choose d 2) * d ^ 2) := by
  have hsub : 2 * j ≤ n * d := by
    nlinarith
  have hreal := mckayWormaldLSwitchingReverseLowerNumerator_real_pos
    (n := (n : ℝ)) (d := (d : ℝ)) (S := (S : ℝ)) (j := (j : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hscale) (by exact_mod_cast hS)
    (by exact_mod_cast hj)
  have hreal' :
      ((2 * j * d ^ 2 * (n * d - 2 * j) +
          6 * (n * Nat.choose d 2) * d +
          2 * (n * Nat.choose d 2) * d ^ 2 : ℕ) : ℝ) <
        ((n * Nat.choose d 2 * (n * d - 2 * j) : ℕ) : ℝ) := by
    have h := sub_pos.mp hreal
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_sub hsub, Nat.cast_pow,
      Nat.cast_ofNat]
    rw [mckayWormald_chooseTwo_cast (by omega : 1 ≤ d)] at *
    exact h
  have hnat :
      2 * j * d ^ 2 * (n * d - 2 * j) +
          6 * (n * Nat.choose d 2) * d +
          2 * (n * Nat.choose d 2) * d ^ 2 <
        n * Nat.choose d 2 * (n * d - 2 * j) := by
    exact_mod_cast hreal'
  exact Nat.sub_pos_of_lt hnat

lemma mckayWormaldDSwitchingReverseLowerNumerator_pos_of_carrier_scale
    {n d S ell delta : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * S ≤ n)
    (hS : d + 1 ≤ S)
    (hell : ell ≤ S)
    (hdelta : delta ≤ S) :
    0 <
      (n * d * (d - 1)) ^ 2 -
        (n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * ell) * (d * (d - 1)) *
            (n * d * (d - 1)) +
          6 * (2 * ell) * d * (n * d * (d - 1)) +
          8 * (4 * delta) * d * (n * d * (d - 1))) := by
  have hreal := mckayWormaldDSwitchingReverseLowerNumerator_real_pos
    (n := (n : ℝ)) (d := (d : ℝ)) (S := (S : ℝ))
    (ell := (ell : ℝ)) (delta := (delta : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hscale) (by exact_mod_cast hS)
    (by positivity) (by positivity) (by exact_mod_cast hell) (by exact_mod_cast hdelta)
  have hreal' :
      ((n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * ell) * (d * (d - 1)) * (n * d * (d - 1)) +
          6 * (2 * ell) * d * (n * d * (d - 1)) +
          8 * (4 * delta) * d * (n * d * (d - 1)) : ℕ) : ℝ) <
        (((n * d * (d - 1)) ^ 2 : ℕ) : ℝ) := by
    have h := sub_pos.mp hreal
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_ofNat]
    convert h using 1 <;> norm_num
  have hnat :
      n * d * (d - 1) * (d * (d - 1)) +
          8 * (n * d * (d - 1)) * d ^ 2 +
          3 * (n * d * (d - 1)) * d ^ 3 +
          2 * (2 * ell) * (d * (d - 1)) * (n * d * (d - 1)) +
          6 * (2 * ell) * d * (n * d * (d - 1)) +
          8 * (4 * delta) * d * (n * d * (d - 1)) <
        (n * d * (d - 1)) ^ 2 := by
    exact_mod_cast hreal'
  exact Nat.sub_pos_of_lt hnat

lemma mckayWormaldTSwitchingReverseLowerNumerator_pos_of_carrier_scale
    {n d S ell delta t : ℕ}
    (hd : 4 ≤ d)
    (hscale : 200 * S ≤ n)
    (hS : d + 1 ≤ S)
    (hq : 2 * ell + 4 * delta + 6 * t ≤ 6 * S) :
    0 <
      (n * d * (d - 1) * (d - 2)) ^ 2 -
        (6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2 *
            (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4) := by
  have hreal := mckayWormaldTSwitchingReverseLowerNumerator_real_pos
    (n := (n : ℝ)) (d := (d : ℝ)) (S := (S : ℝ))
    (ell := (ell : ℝ)) (delta := (delta : ℝ)) (t := (t : ℝ))
    (by exact_mod_cast hd) (by exact_mod_cast hscale) (by exact_mod_cast hS)
    (by exact_mod_cast hq)
  have hreal' :
      ((6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2 *
          (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4 : ℕ) : ℝ) <
        (((n * d * (d - 1) * (d - 2)) ^ 2 : ℕ) : ℝ) := by
    have h := sub_pos.mp hreal
    simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow,
      Nat.cast_sub (by omega : 1 ≤ d), Nat.cast_sub (by omega : 2 ≤ d),
      Nat.cast_ofNat]
    convert h using 1 <;> norm_num
  have hnat :
      6 * (2 * ell + 4 * delta + 6 * t) * d ^ 2 *
          (n * d * (d - 1) * (d - 2)) +
          16 * (n * d * (d - 1) * (d - 2)) * d ^ 3 +
          4 * (n * d * (d - 1) * (d - 2)) * d ^ 4 <
        (n * d * (d - 1) * (d - 2)) ^ 2 := by
    exact_mod_cast hreal'
  exact Nat.sub_pos_of_lt hnat

/-- Under the carrier scale `200 (L + D + T + d + 1) ≤ n` with `4 ≤ d`, all three reverse
endpoints are positive on the bounded selector rectangle.  This is the arithmetic input of
`mckayWormald_fixedRectangle_class_card_pos_of_zeroClass_pos`. -/
lemma mckayWormald_fixedRectangle_reverse_lower_numerators_pos_of_carrier_scale
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hd : 4 ≤ d)
    (hscale : 200 * (L + D + T + d + 1) ≤ n) :
    (∀ j < L,
      0 < mckayWormaldLSwitchingReverseLowerNumerator (n := n) (d := d)
        (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0)) ∧
    (∀ ell ≤ L, ∀ j < D,
      0 < mckayWormaldDSwitchingReverseLowerNumerator (n := n) (d := d)
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell (j + 1) 0)) ∧
    (∀ ell ≤ L, ∀ delta ≤ D, ∀ j < T,
      0 < mckayWormaldTSwitchingReverseLowerNumerator (n := n) (d := d)
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta (j + 1))) := by
  let S : ℕ := L + D + T + d + 1
  have hscaleS : 200 * S ≤ n := by
    simpa [S] using hscale
  have hS : d + 1 ≤ S := by
    dsimp [S]
    omega
  constructor
  · intro j hj
    have hjS : j ≤ S := by
      dsimp [S]
      omega
    have h := mckayWormaldLSwitchingReverseLowerNumerator_pos_of_carrier_scale
      (n := n) (d := d) (S := S) (j := j) hd hscaleS hS hjS
    simpa [mckayWormaldLSwitchingReverseLowerNumerator,
      mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ L by omega)] using h
  · constructor
    · intro ell hell j hj
      have hellS : ell ≤ S := by
        dsimp [S]
        omega
      have hjS : j ≤ S := by
        dsimp [S]
        omega
      have h := mckayWormaldDSwitchingReverseLowerNumerator_pos_of_carrier_scale
        (n := n) (d := d) (S := S) (ell := ell) (delta := j)
        hd hscaleS hS hellS hjS
      simpa [mckayWormaldDSwitchingReverseLowerNumerator,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show ell ≤ L by omega),
        Nat.min_eq_left (show j + 1 ≤ D by omega)] using h
    · intro ell hell delta hdelta j hj
      have hq : 2 * ell + 4 * delta + 6 * j ≤ 6 * S := by
        dsimp [S]
        omega
      have h := mckayWormaldTSwitchingReverseLowerNumerator_pos_of_carrier_scale
        (n := n) (d := d) (S := S) (ell := ell) (delta := delta) (t := j)
        hd hscaleS hS hq
      simpa [mckayWormaldTSwitchingReverseLowerNumerator,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show ell ≤ L by omega),
        Nat.min_eq_left (show delta ≤ D by omega),
        Nat.min_eq_left (show j + 1 ≤ T by omega)] using h

/-- A `d`-regular simple graph on `Fin n` makes the zero class nonempty. -/
theorem mckayWormaldZeroClass_card_pos_of_simpleRegularGraph
    {n d : ℕ} (G : SimpleGraph (Fin n))
    (hG : G.IsRegularOfDegree d) :
    0 < Fintype.card
      (mckayWormaldConfigurationClass (mckayWormaldZeroClassIndex n d)) := by
  rw [mckayWormaldZeroClass_card_eq_simplePairingCarrier_card,
    simplePairing_card_eq_graph_card_mul]
  apply Nat.mul_pos
  · exact Fintype.card_pos_iff.mpr ⟨⟨G, hG⟩⟩
  · exact pow_pos (Nat.factorial_pos d) _

/-- If `|pred| · reverse ≤ |target| · forward` with `pred` nonempty and `reverse > 0`, then `target`
is nonempty.  This is the counting step used at each selector step. -/
lemma mckayWormald_class_card_pos_of_strict_incidence
    {pred target : Type*} [Fintype pred] [Fintype target]
    {reverse forward : ℕ}
    (hpred : 0 < Fintype.card pred)
    (hreverse : 0 < reverse)
    (hinc : Fintype.card pred * reverse ≤ Fintype.card target * forward) :
    0 < Fintype.card target := by
  have htarget : 0 < Fintype.card target * forward :=
    lt_of_lt_of_le (Nat.mul_pos hpred hreverse) hinc
  exact Nat.pos_of_mul_pos_right htarget

set_option maxHeartbeats 4800000 in
/-- Every class of the selector rectangle `[0, L] × [0, D] × [0, T]` is nonempty, provided the base
class `(0, 0, 0)` is nonempty and the three reverse endpoints are positive along the rectangle.
The proof propagates nonemptiness first along loops, then double links, then triple links. -/
theorem mckayWormald_fixedRectangle_class_card_pos_of_zeroClass_pos
    {n d L D T : ℕ}
    (hL : L < Fintype.card (Fin n × Fin d) + 1)
    (hD : D < Fintype.card (Fin n × Fin n) + 1)
    (hT : T < Fintype.card (Fin n × Fin n) + 1)
    (hbase : 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT 0 0 0)))
    (hloop_reverse : ∀ j < L,
      0 < mckayWormaldLSwitchingReverseLowerNumerator (n := n) (d := d)
        (mckayWormaldFixedRectangleClassIndex hL hD hT (j + 1) 0 0))
    (hdouble_reverse : ∀ ell ≤ L, ∀ j < D,
      0 < mckayWormaldDSwitchingReverseLowerNumerator (n := n) (d := d)
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell (j + 1) 0))
    (htriple_reverse : ∀ ell ≤ L, ∀ delta ≤ D, ∀ j < T,
      0 < mckayWormaldTSwitchingReverseLowerNumerator (n := n) (d := d)
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell delta (j + 1))) :
    ∀ a ≤ L, ∀ b ≤ D, ∀ c ≤ T,
      0 < Fintype.card
        (mckayWormaldConfigurationClass
          (mckayWormaldFixedRectangleClassIndex hL hD hT a b c)) := by
  let loopIdx : ℕ → mckayWormaldClassIndex n d :=
    fun j => mckayWormaldFixedRectangleClassIndex hL hD hT j 0 0
  have hloop_pred : ∀ j < L,
      mckayWormaldClassIndexPred (loopIdx (j + 1)) = loopIdx j := by
    intro j hj
    dsimp [loopIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexPred,
        mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show j + 1 ≤ L by omega),
        Nat.min_eq_left (show j ≤ L by omega)]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        simp [mckayWormaldClassIndexPred,
          mckayWormaldFixedRectangleClassIndex]
  have hloop_pos : ∀ j < L, 0 < (loopIdx (j + 1)).1.1 := by
    intro j hj
    dsimp [loopIdx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show j + 1 ≤ L by omega)]
  have hloop_zero : ∀ j ≤ L, (loopIdx j).2.2.1 = 0 := by
    intro j hj
    simp [loopIdx, mckayWormaldFixedRectangleClassIndex]
  have hloop_path : ∀ j ≤ L, 0 < Fintype.card
      (mckayWormaldConfigurationClass (loopIdx j)) := by
    intro j hj
    refine Nat.le_induction (m := 0)
      (motive := fun k _ => k ≤ L → 0 < Fintype.card
        (mckayWormaldConfigurationClass (loopIdx k))) ?_ ?_ j
      (Nat.zero_le _) hj
    · intro _
      simpa [loopIdx] using hbase
    · intro k hk ih hkL
      have hinc :=
        mckayWormaldLSwitching_adjacentClass_incidence_ge
          (loopIdx (k + 1)) (hloop_pos k (by omega))
          (hloop_zero (k + 1) (by omega))
      have hinc' :
          Fintype.card (mckayWormaldConfigurationClass (loopIdx k)) *
              mckayWormaldLSwitchingReverseLowerNumerator (n := n) (d := d)
                (loopIdx (k + 1)) ≤
            Fintype.card (mckayWormaldConfigurationClass (loopIdx (k + 1))) *
              ((loopIdx (k + 1)).1.1 *
                mckayWormaldLSwitchingResidual (loopIdx (k + 1)) ^ 2) := by
        simpa [hloop_pred k (by omega),
          mckayWormaldLSwitchingReverseLowerNumerator,
          mckayWormaldLSwitchingResidual] using hinc
      apply mckayWormald_class_card_pos_of_strict_incidence (ih (by omega))
        (by simpa [loopIdx] using hloop_reverse k (by omega))
      exact hinc'
  have hdouble_path : ∀ ell ≤ L, ∀ j ≤ D, 0 < Fintype.card
      (mckayWormaldConfigurationClass
        (mckayWormaldFixedRectangleClassIndex hL hD hT ell j 0)) := by
    intro ell hell j hj
    let doubleIdx : ℕ → mckayWormaldClassIndex n d :=
      fun k => mckayWormaldFixedRectangleClassIndex hL hD hT ell k 0
    have hdouble_pred : ∀ k < D,
        mckayWormaldClassIndexDoublePred (doubleIdx (k + 1)) = doubleIdx k := by
      intro k hk
      dsimp [doubleIdx]
      apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexDoublePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Prod.ext
        · apply Fin.ext
          change min (k + 1) D - 1 = min k D
          rw [Nat.min_eq_left (show k + 1 ≤ D by omega),
            Nat.min_eq_left (show k ≤ D by omega)]
          omega
        · apply Fin.ext
          simp [mckayWormaldClassIndexDoublePred,
            mckayWormaldFixedRectangleClassIndex]
    have hdouble_pos : ∀ k < D, 0 < (doubleIdx (k + 1)).2.1.1 := by
      intro k hk
      dsimp [doubleIdx]
      simp [mckayWormaldFixedRectangleClassIndex,
        Nat.min_eq_left (show k + 1 ≤ D by omega)]
    have hdouble_zero : ∀ k ≤ D, (doubleIdx k).2.2.1 = 0 := by
      intro k hk
      simp [doubleIdx, mckayWormaldFixedRectangleClassIndex]
    refine Nat.le_induction (m := 0)
      (motive := fun k _ => k ≤ D → 0 < Fintype.card
        (mckayWormaldConfigurationClass (doubleIdx k))) ?_ ?_ j
      (Nat.zero_le _) hj
    · intro _
      have hzero := hloop_path ell hell
      simpa [doubleIdx, loopIdx] using hzero
    · intro k hk ih hkD
      have hinc :=
        mckayWormaldDSwitching_adjacentClass_incidence_ge
          (doubleIdx (k + 1)) (hdouble_pos k (by omega))
          (hdouble_zero (k + 1) (by omega))
      have hinc' :
          Fintype.card (mckayWormaldConfigurationClass (doubleIdx k)) *
              mckayWormaldDSwitchingReverseLowerNumerator (n := n) (d := d)
                (doubleIdx (k + 1)) ≤
            Fintype.card (mckayWormaldConfigurationClass (doubleIdx (k + 1))) *
              (4 * (doubleIdx (k + 1)).2.1.1 *
                mckayWormaldDSwitchingResidual (doubleIdx (k + 1)) ^ 2) := by
        simpa [hdouble_pred k (by omega),
          mckayWormaldDSwitchingReverseLowerNumerator,
          mckayWormaldDSwitchingResidual] using hinc
      apply mckayWormald_class_card_pos_of_strict_incidence (ih (by omega))
        (by simpa [doubleIdx] using hdouble_reverse ell hell k (by omega))
      exact hinc'
  intro ell hell delta hdelta t ht
  let tripleIdx : ℕ → mckayWormaldClassIndex n d :=
    fun k => mckayWormaldFixedRectangleClassIndex hL hD hT ell delta k
  have htriple_pred : ∀ k < T,
      mckayWormaldClassIndexTriplePred (tripleIdx (k + 1)) = tripleIdx k := by
    intro k hk
    dsimp [tripleIdx]
    apply Prod.ext
    · apply Fin.ext
      simp [mckayWormaldClassIndexTriplePred,
        mckayWormaldFixedRectangleClassIndex]
    · apply Prod.ext
      · apply Fin.ext
        simp [mckayWormaldClassIndexTriplePred,
          mckayWormaldFixedRectangleClassIndex]
      · apply Fin.ext
        change min (k + 1) T - 1 = min k T
        rw [Nat.min_eq_left (show k + 1 ≤ T by omega),
          Nat.min_eq_left (show k ≤ T by omega)]
        omega
  have htriple_pos : ∀ k < T, 0 < (tripleIdx (k + 1)).2.2.1 := by
    intro k hk
    dsimp [tripleIdx]
    simp [mckayWormaldFixedRectangleClassIndex,
      Nat.min_eq_left (show k + 1 ≤ T by omega)]
  have htriple_path : ∀ k ≤ T, 0 < Fintype.card
      (mckayWormaldConfigurationClass (tripleIdx k)) := by
    intro k hk
    refine Nat.le_induction (m := 0)
      (motive := fun j _ => j ≤ T → 0 < Fintype.card
        (mckayWormaldConfigurationClass (tripleIdx j))) ?_ ?_ k
      (Nat.zero_le _) hk
    · intro _
      have hzero := hdouble_path ell hell delta hdelta
      simpa [tripleIdx] using hzero
    · intro j hj ih hjT
      have hinc :=
        mckayWormaldTSwitching_adjacentClass_incidence_ge
          (tripleIdx (j + 1)) (htriple_pos j (by omega))
      have hinc' :
          Fintype.card (mckayWormaldConfigurationClass (tripleIdx j)) *
              mckayWormaldTSwitchingReverseLowerNumerator (n := n) (d := d)
                (tripleIdx (j + 1)) ≤
            Fintype.card (mckayWormaldConfigurationClass (tripleIdx (j + 1))) *
              (12 * (tripleIdx (j + 1)).2.2.1 *
                mckayWormaldTSwitchingResidual (tripleIdx (j + 1)) ^ 3) := by
        simpa [htriple_pred j (by omega),
          mckayWormaldTSwitchingReverseLowerNumerator,
          mckayWormaldTSwitchingResidual] using hinc
      apply mckayWormald_class_card_pos_of_strict_incidence (ih (by omega))
        (by simpa [tripleIdx] using
          htriple_reverse ell hell delta hdelta j (by omega))
      exact hinc'
  exact htriple_path t ht

end
end
end Games.FeigeKilian
