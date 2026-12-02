import PCP.GoldreichSudan.Lemma56.Regular.Verifier
import PCP.GoldreichSudan.StageThree.Resources

/-!
# Lemma 5.6: parameters and the final statement

This file proves the parameter estimates of the proof of Lemma 5.6 of Goldreich–Sudan, *Locally
Testable Codes and PCPs of Almost-Linear Length*, for the construction with the corrected
interpolation-grid size `almssHParam` (`ERRATA.md` E39): bounds on the grid size `h`, the grid
dimension `m`, the field size, the answer length and the number of random strings, all in terms of
`p` and `ℓ`. It then states and proves `lemma56`: there is a linear inner verifier with `p + 3`
queries, polylogarithmic answer length, encoding and proof length polynomial in `pℓ`, and at most
`2^(c₃·p·(⌊log₂ ℓ⌋ + 1))` random strings, whose composition (Lemma 5.4) with any inner verifier
`W₂` is again a linear inner verifier with the composed parameters. The verifier is the regular
Arora–Lund–Motwani–Sudan–Szegedy (ALMSS) style verifier over the field `GF(2^k)`.
-/

namespace PCP.GoldreichSudan
section

noncomputable section

/-- The binary ceiling logarithm is at most one above the binary floor logarithm. -/
theorem clog_two_le_log_add_one (x : ℕ) :
    Nat.clog 2 x ≤ Nat.log 2 x + 1 := by
  apply Nat.clog_le_of_le_pow
  exact (Nat.lt_pow_succ_log_self (by norm_num) x).le

/-- For `p, ℓ ≥ 2`, the grid size satisfies `almssHParam p ell ≤ (p + 12)(⌊log₂(pℓ)⌋ + 1)`. -/
theorem almssHParam_le_log {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    almssHParam p ell ≤ (p + 12) * (Nat.log 2 (p * ell) + 1) := by
  let x := p * ell
  let s := Nat.log 2 x + 1
  have hx : 4 ≤ x := by dsimp [x]; nlinarith
  have hs : 2 ≤ s := by
    dsimp [s]
    have : 1 ≤ Nat.log 2 x := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hclogx : Nat.clog 2 x ≤ s := by
    simpa [s] using clog_two_le_log_add_one x
  have haux : auxWidth p ell = x * x := by simp [auxWidth, x, pow_two]; ring
  have hclogaux : hParam (auxWidth p ell) ≤ 2 * s := by
    rw [hParam, haux]
    exact (clog_two_mul_le x x).trans (by omega)
  unfold almssHParam
  apply max_le
  · calc
      p + 1 ≤ (p + 12) * 1 := by nlinarith
      _ ≤ (p + 12) * s := Nat.mul_le_mul_left _ (by omega)
  · calc
      4 * hParam (auxWidth p ell) + 8 ≤ 8 * s + 8 := by omega
      _ ≤ 12 * s := by omega
      _ ≤ (p + 12) * s := by nlinarith

/-- For `p, ℓ ≥ 2`, the grid dimension satisfies `almssMParam p ell ≤ 2(⌊log₂(pℓ)⌋ + 1)`. -/
theorem almssMParam_le_log {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    almssMParam p ell ≤ 2 * (Nat.log 2 (p * ell) + 1) := by
  let x := p * ell
  let s := Nat.log 2 x + 1
  have hx : 0 < x := by dsimp [x]; positivity
  have hclogx : Nat.clog 2 x ≤ s := by
    simpa [s] using clog_two_le_log_add_one x
  have hm : almssMParam p ell ≤ hParam (auxWidth p ell) := by
    unfold almssMParam hParam
    exact Nat.clog_mono (by omega) (by
      have := one_lt_almssHParam p ell
      omega) (by rfl)
  have haux : auxWidth p ell = x * x := by simp [auxWidth, x, pow_two]; ring
  calc
    almssMParam p ell ≤ hParam (auxWidth p ell) := hm
    _ = Nat.clog 2 (x * x) := by rw [haux]; rfl
    _ ≤ Nat.clog 2 x + Nat.clog 2 x := clog_two_mul_le x x
    _ ≤ 2 * s := by omega

/-- If `1 ≤ h` and `m' ≤ h`, the answer length over `K` satisfies `ℓ'' ≤ 8h⁴`. -/
theorem ellPP_le_eight_mul_h_pow_four {h m : ℕ}
    (hh : 1 ≤ h) (hm : mPrime m ≤ h) :
    ellPP h m ≤ 8 * h ^ 4 := by
  have hd : dParam h m ≤ 2 * h ^ 2 := by
    unfold dParam
    nlinarith
  have hw : wParam h m ≤ 4 * h ^ 2 := by
    unfold wParam
    nlinarith
  unfold ellPP
  calc
    wParam h m * dParam h m ≤ (4 * h ^ 2) * (2 * h ^ 2) :=
      Nat.mul_le_mul hw hd
    _ = 8 * h ^ 4 := by ring

/-- The field-size threshold `10⁵ (d + 1)³`, with `d = dParam h m`, assumed by the soundness
analysis of the regular ALMSS verifier. -/
def almssFieldNeed (h m : ℕ) : ℕ :=
  100000 * (dParam h m + 1) ^ 3

/-- The extension degree `k = ⌈log₂(10⁵ (d + 1)³)⌉`; the verifier works over `GF(2^k)`. -/
def almssFieldDegree (h m : ℕ) : ℕ :=
  Nat.clog 2 (almssFieldNeed h m)

/-- If `3 ≤ h` and `m' ≤ h`, then `10⁵ (d + 1)³ ≤ h^20`. -/
theorem almssFieldNeed_le_h_pow_twenty {h m : ℕ}
    (hh : 3 ≤ h) (hm : mPrime m ≤ h) :
    almssFieldNeed h m ≤ h ^ 20 := by
  have hd : dParam h m ≤ 2 * h ^ 2 := by
    unfold dParam
    nlinarith
  have hdone : dParam h m + 1 ≤ 3 * h ^ 2 := by
    have hhsq : 1 ≤ h ^ 2 := by nlinarith
    nlinarith
  unfold almssFieldNeed
  calc
    100000 * (dParam h m + 1) ^ 3 ≤ 100000 * (3 * h ^ 2) ^ 3 := by gcongr
    _ = 2700000 * h ^ 6 := by ring
    _ ≤ h ^ 14 * h ^ 6 := by
      gcongr
      calc
        2700000 ≤ 3 ^ 14 := by norm_num
        _ ≤ h ^ 14 := Nat.pow_le_pow_left hh 14
    _ = h ^ 20 := by rw [← pow_add]

/-- For `1 ≤ h`, the field-size threshold is at least `h`. -/
theorem h_le_almssFieldNeed {h m : ℕ} (hh : 1 ≤ h) :
    h ≤ almssFieldNeed h m := by
  have hd : h ≤ dParam h m := by
    unfold dParam mPrime
    nlinarith
  unfold almssFieldNeed
  calc
    h ≤ dParam h m := hd
    _ ≤ dParam h m + 1 := by omega
    _ ≤ 100000 * (dParam h m + 1) ^ 3 := by
      have hbase : dParam h m + 1 ≤ (dParam h m + 1) ^ 3 := by
        exact Nat.le_pow (by omega)
      exact hbase.trans (Nat.le_mul_of_pos_left _ (by norm_num))

/-- The selected extension degree is nonzero. -/
theorem almssFieldDegree_ne_zero (h m : ℕ) :
    almssFieldDegree h m ≠ 0 := by
  have hneed : 1 < almssFieldNeed h m := by
    unfold almssFieldNeed
    have hpow : 0 < (dParam h m + 1) ^ 3 := pow_pos (by omega) _
    nlinarith
  unfold almssFieldDegree almssFieldNeed
  exact (Nat.clog_pos (by norm_num) hneed).ne'

/-- The field `GF(2^k)` meets the threshold: `10⁵ (d + 1)³ ≤ 2^k`. -/
theorem almssFieldNeed_le_two_pow_degree (h m : ℕ) :
    almssFieldNeed h m ≤ 2 ^ almssFieldDegree h m := by
  exact Nat.le_pow_clog (by norm_num) _

theorem two_pow_almssFieldDegree_lt (h m : ℕ) :
    2 ^ almssFieldDegree h m < 2 * almssFieldNeed h m := by
  have hneed : 2 ≤ almssFieldNeed h m := by
    unfold almssFieldNeed
    have hpow : 0 < (dParam h m + 1) ^ 3 := pow_pos (by omega) _
    nlinarith
  exact (two_pow_clog_window (almssFieldNeed h m) (by
    exact hneed)).2

/-- If `3 ≤ h` and `m' ≤ h`, the field `GF(2^k)` has at most `h^21` elements. -/
theorem two_pow_almssFieldDegree_le_h_pow_twentyone {h m : ℕ}
    (hh : 3 ≤ h) (hm : mPrime m ≤ h) :
    2 ^ almssFieldDegree h m ≤ h ^ 21 := by
  have hneed := almssFieldNeed_le_h_pow_twenty hh hm
  have hwindow := two_pow_almssFieldDegree_lt h m
  calc
    2 ^ almssFieldDegree h m ≤ 2 * almssFieldNeed h m := hwindow.le
    _ ≤ 2 * h ^ 20 := Nat.mul_le_mul_left _ hneed
    _ ≤ h * h ^ 20 := Nat.mul_le_mul_right _ (by omega)
    _ = h ^ 21 := by rw [pow_succ]; ring

/-- If `3 ≤ h` and `m' ≤ h`, the answer length after expanding each field element in an
`F₂`-basis satisfies `ℓ'' · k ≤ h^28`. -/
theorem ellPP_mul_fieldDegree_le_h_pow_twentyeight {h m : ℕ}
    (hh : 3 ≤ h) (hm : mPrime m ≤ h) :
    ellPP h m * almssFieldDegree h m ≤ h ^ 28 := by
  have hell := ellPP_le_eight_mul_h_pow_four (by omega) hm
  have hklog : almssFieldDegree h m ≤ almssFieldNeed h m + 1 := by
    unfold almssFieldDegree
    calc
      Nat.clog 2 (almssFieldNeed h m) ≤ Nat.log 2 (almssFieldNeed h m) + 1 :=
        clog_two_le_log_add_one _
      _ ≤ almssFieldNeed h m + 1 := by
        gcongr
        exact Nat.log_le_self _ _
  have hk : almssFieldDegree h m ≤ 2 * h ^ 20 := by
    calc
      almssFieldDegree h m ≤ almssFieldNeed h m + 1 := hklog
      _ ≤ h ^ 20 + 1 := Nat.add_le_add_right
        (almssFieldNeed_le_h_pow_twenty hh hm) 1
      _ ≤ 2 * h ^ 20 := by
        have : 1 ≤ h ^ 20 := Nat.one_le_pow _ _ (by omega)
        omega
  calc
    ellPP h m * almssFieldDegree h m ≤ (8 * h ^ 4) * (2 * h ^ 20) :=
      Nat.mul_le_mul hell hk
    _ = 16 * h ^ 24 := by ring
    _ ≤ h ^ 4 * h ^ 24 := by
      gcongr
      calc
        16 ≤ 3 ^ 4 := by norm_num
        _ ≤ h ^ 4 := Nat.pow_le_pow_left hh 4
    _ = h ^ 28 := by rw [← pow_add]

/-- For `b, n > 1`, `b^⌈log_b n⌉ ≤ b · n`. -/
theorem pow_clog_le_mul {b n : ℕ} (hb : 1 < b) (hn : 1 < n) :
    b ^ Nat.clog b n ≤ b * n := by
  have hm : 0 < Nat.clog b n := Nat.clog_pos hb hn
  have hpred := Nat.pow_pred_clog_lt_self b hn
  rw [show Nat.clog b n = (Nat.clog b n - 1) + 1 by omega, pow_succ]
  calc
    b ^ (Nat.clog b n - 1) * b ≤ n * b := Nat.mul_le_mul_right b hpred.le
    _ = b * n := by ring

/-- The map `almssVerifierRandomnessOfRegular`, which forgets the restrictions that define the
regular randomness, is injective. -/
theorem almssVerifierRandomnessOfRegular_injective
    {K : Type} [Field K] [Fintype K] {p h m : ℕ}
    {scalar : AlmssAnchoredBatchNode p h m ↪ K} :
    Function.Injective
      (almssVerifierRandomnessOfRegular :
        AlmssRegularVerifierRandomness K p h m scalar → AlmssVerifierRandomness K m) := by
  intro R S hRS
  cases R
  cases S
  simp only [almssVerifierRandomnessOfRegular, AlmssVerifierRandomness.mk.injEq,
    AlmssRegularVerifierRandomness.mk.injEq] at hRS ⊢
  exact ⟨Subtype.ext hRS.1, hRS.2.1, Subtype.ext hRS.2.2.1,
    hRS.2.2.2.1, hRS.2.2.2.2⟩

/-- The regular randomness `AlmssRegularVerifierRandomness` has at most as many elements as
`AlmssVerifierRandomness K m`. -/
theorem almssRegularVerifierRandomness_card_le_old
    {K : Type} [Field K] [Fintype K] {p h m : ℕ}
    (scalar : AlmssAnchoredBatchNode p h m ↪ K) :
    Fintype.card (AlmssRegularVerifierRandomness K p h m scalar) ≤
      Fintype.card (AlmssVerifierRandomness K m) :=
  Fintype.card_le_of_injective almssVerifierRandomnessOfRegular
    almssVerifierRandomnessOfRegular_injective

/-- Every natural number is bounded by the corresponding power of two. -/
theorem nat_le_two_pow (n : ℕ) : n ≤ 2 ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ]
      have hone : 1 ≤ 2 ^ n := Nat.one_le_two_pow
      omega

/-- For `p, ℓ ≥ 2`, `almssHParam p ell ≤ (pℓ)^(p + 13)`. -/
theorem almssHParam_le_input_pow {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    almssHParam p ell ≤ (p * ell) ^ (p + 13) := by
  let x := p * ell
  let s := Nat.log 2 x + 1
  let C := p + 12
  have hx : 2 ≤ x := by dsimp [x]; nlinarith
  have hsx : s ≤ x := by
    dsimp [s]
    exact Nat.add_one_le_iff.mpr (Nat.log_lt_self 2 (by omega))
  have hC : C ≤ x ^ C := by
    calc
      C ≤ 2 ^ C := nat_le_two_pow C
      _ ≤ x ^ C := Nat.pow_le_pow_left hx C
  calc
    almssHParam p ell ≤ C * s := by
      simpa [C, s, x] using almssHParam_le_log hp hell
    _ ≤ x ^ C * x := Nat.mul_le_mul hC hsx
    _ = x ^ (C + 1) := (pow_succ x C).symm
    _ = (p * ell) ^ (p + 13) := by simp [x, C]

/-- For `p, ℓ ≥ 2`, the grid `H^m` has at most `(pℓ)^(p + 15)` points: `h^m ≤ (pℓ)^(p + 15)`. -/
theorem almssHParam_pow_almssMParam_le_input_pow
    {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    almssHParam p ell ^ almssMParam p ell ≤ (p * ell) ^ (p + 15) := by
  let x := p * ell
  let h := almssHParam p ell
  let m := almssMParam p ell
  have hx4 : 4 ≤ x := by dsimp [x]; nlinarith
  have hx : 1 < x ^ 2 := by
    calc
      1 < 4 ^ 2 := by norm_num
      _ ≤ x ^ 2 := Nat.pow_le_pow_left hx4 2
  have hh : 1 < h := one_lt_almssHParam p ell
  have haux : auxWidth p ell = x ^ 2 := by
    simp [auxWidth, x, pow_two]
    ring
  have hgrid : h ^ m ≤ h * x ^ 2 := by
    dsimp [m]
    rw [almssMParam, haux]
    exact pow_clog_le_mul hh hx
  have hH := almssHParam_le_input_pow hp hell
  calc
    almssHParam p ell ^ almssMParam p ell ≤
        almssHParam p ell * (p * ell) ^ 2 := by simpa [h, m, x] using hgrid
    _ ≤ (p * ell) ^ (p + 13) * (p * ell) ^ 2 :=
      Nat.mul_le_mul_right _ hH
    _ = (p * ell) ^ (p + 15) := by rw [← pow_add]

/-- For `p, ℓ ≥ 2` and `K = GF(2^k)`, `|K|^m ≤ (pℓ)^(21(p + 15))`. -/
theorem almssFieldCard_pow_m_le_input_pow
    {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    (2 ^ almssFieldDegree (almssHParam p ell) (almssMParam p ell)) ^
        almssMParam p ell ≤
      (p * ell) ^ (21 * (p + 15)) := by
  let h := almssHParam p ell
  let m := almssMParam p ell
  have hh : 3 ≤ h := by
    exact (show 3 ≤ p + 1 by omega).trans (p_add_one_le_almssHParam p ell)
  have hm : mPrime m ≤ h := mPrime_almssMParam_le_almssHParam p ell
  have hfield : 2 ^ almssFieldDegree h m ≤ h ^ 21 :=
    two_pow_almssFieldDegree_le_h_pow_twentyone hh hm
  calc
    (2 ^ almssFieldDegree h m) ^ m ≤ (h ^ 21) ^ m :=
      Nat.pow_le_pow_left hfield m
    _ = (h ^ m) ^ 21 := by rw [← pow_mul, ← pow_mul]; congr 1; omega
    _ ≤ ((p * ell) ^ (p + 15)) ^ 21 :=
      Nat.pow_le_pow_left
        (almssHParam_pow_almssMParam_le_input_pow hp hell) 21
    _ = (p * ell) ^ (21 * (p + 15)) := by rw [← pow_mul]; congr 1; omega

/-- The exponent `A = 16 · 21(p + 15) + 42 · 21(p + 13)`, chosen so that
`|K|^(4m' + 10) ≤ (pℓ)^A` (`almssFieldCard_pow_samplerCoordinates_le_input_pow`). -/
def almssSamplerExponent (p : ℕ) : ℕ :=
  16 * (21 * (p + 15)) + 42 * (21 * (p + 13))

/-- For `p, ℓ ≥ 2` and `K = GF(2^k)`, `|K| ≤ (pℓ)^(21(p + 13))`. -/
theorem almssFieldCard_le_input_pow
    {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    2 ^ almssFieldDegree (almssHParam p ell) (almssMParam p ell) ≤
      (p * ell) ^ (21 * (p + 13)) := by
  let h := almssHParam p ell
  let m := almssMParam p ell
  have hh : 3 ≤ h := by
    exact (show 3 ≤ p + 1 by omega).trans (p_add_one_le_almssHParam p ell)
  have hm : mPrime m ≤ h := mPrime_almssMParam_le_almssHParam p ell
  calc
    2 ^ almssFieldDegree h m ≤ h ^ 21 :=
      two_pow_almssFieldDegree_le_h_pow_twentyone hh hm
    _ ≤ ((p * ell) ^ (p + 13)) ^ 21 :=
      Nat.pow_le_pow_left (almssHParam_le_input_pow hp hell) 21
    _ = (p * ell) ^ (21 * (p + 13)) := by rw [← pow_mul]; congr 1; omega

/-- For `p, ℓ ≥ 2` and `K = GF(2^k)`, `|K|^(4m' + 10) ≤ (pℓ)^A` with `A = almssSamplerExponent p`.
Since `AlmssVerifierRandomness K m` has at most `|K|^(4m' + 10)` elements, this bounds the number
of random strings of the verifier. -/
theorem almssFieldCard_pow_samplerCoordinates_le_input_pow
    {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    (2 ^ almssFieldDegree (almssHParam p ell) (almssMParam p ell)) ^
        (4 * mPrime (almssMParam p ell) + 10) ≤
      (p * ell) ^ almssSamplerExponent p := by
  let q := 2 ^ almssFieldDegree (almssHParam p ell) (almssMParam p ell)
  let m := almssMParam p ell
  have hqm : q ^ m ≤ (p * ell) ^ (21 * (p + 15)) := by
    simpa [q, m] using almssFieldCard_pow_m_le_input_pow hp hell
  have hq : q ≤ (p * ell) ^ (21 * (p + 13)) := by
    simpa [q, m] using almssFieldCard_le_input_pow hp hell
  have hexp : 4 * mPrime m + 10 = 16 * m + 42 := by
    simp [mPrime]
    omega
  rw [hexp]
  calc
    q ^ (16 * m + 42) = q ^ (m * 16 + 42) := by congr 1; omega
    _ = q ^ (m * 16) * q ^ 42 := pow_add q (m * 16) 42
    _ = (q ^ m) ^ 16 * q ^ 42 := by rw [pow_mul]
    _ ≤ ((p * ell) ^ (21 * (p + 15))) ^ 16 *
        ((p * ell) ^ (21 * (p + 13))) ^ 42 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hqm 16) (Nat.pow_le_pow_left hq 42)
    _ = (p * ell) ^ (21 * (p + 15) * 16) *
        (p * ell) ^ (21 * (p + 13) * 42) := by rw [← pow_mul, ← pow_mul]
    _ = (p * ell) ^
        (21 * (p + 15) * 16 + 21 * (p + 13) * 42) :=
      (pow_add (p * ell) _ _).symm
    _ = (p * ell) ^ almssSamplerExponent p := by
      have hexp' : 21 * (p + 15) * 16 + 21 * (p + 13) * 42 =
          almssSamplerExponent p := by
        unfold almssSamplerExponent
        omega
      exact congrArg (fun e => (p * ell) ^ e) hexp'

/-- For `p, ℓ ≥ 2` and `K = GF(2^k)`,
`|K|^(m' + 1) + |K|^(2(m' + 1)) + |K|^(4m' + 10) ≤ (pℓ)^(A + 2)`. The three terms bound the numbers
of points, lines and supported curves, so this bounds the proof length. -/
theorem almssSupportedProofAddressTerms_le_input_pow
    {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    let h := almssHParam p ell
    let m := almssMParam p ell
    let q := 2 ^ almssFieldDegree h m
    q ^ (mPrime m + 1) + q ^ (2 * (mPrime m + 1)) +
        q ^ (4 * mPrime m + 10) ≤
      (p * ell) ^ (almssSamplerExponent p + 2) := by
  dsimp only
  let q := 2 ^ almssFieldDegree (almssHParam p ell) (almssMParam p ell)
  let m := almssMParam p ell
  let x := p * ell
  let A := almssSamplerExponent p
  have hqpos : 0 < q := by simp [q]
  have hfirst : q ^ (mPrime m + 1) ≤ q ^ (4 * mPrime m + 10) :=
    Nat.pow_le_pow_right hqpos (by omega)
  have hsecond : q ^ (2 * (mPrime m + 1)) ≤ q ^ (4 * mPrime m + 10) :=
    Nat.pow_le_pow_right hqpos (by omega)
  have hsampler : q ^ (4 * mPrime m + 10) ≤ x ^ A := by
    simpa [q, m, x, A] using
      almssFieldCard_pow_samplerCoordinates_le_input_pow hp hell
  have hx : 4 ≤ x := by dsimp [x]; nlinarith
  calc
    q ^ (mPrime m + 1) + q ^ (2 * (mPrime m + 1)) +
        q ^ (4 * mPrime m + 10) ≤
      x ^ A + x ^ A + x ^ A := by omega
    _ = 3 * x ^ A := by ring
    _ ≤ x ^ 2 * x ^ A := Nat.mul_le_mul_right _ (by nlinarith)
    _ = x ^ (A + 2) := by
      rw [pow_add]
      ring

/-- For `p, ℓ ≥ 2`, the answer length over `F₂` is polylogarithmic:
`ℓ'' · k ≤ (⌊log₂(pℓ)⌋ + 1)^(28(p + 13))`. -/
theorem almssAnswerLength_le_polylog
    {p ell : ℕ} (hp : 2 ≤ p) (hell : 2 ≤ ell) :
    ellPP (almssHParam p ell) (almssMParam p ell) *
        almssFieldDegree (almssHParam p ell) (almssMParam p ell) ≤
      (Nat.log 2 (p * ell) + 1) ^ (28 * (p + 13)) := by
  let h := almssHParam p ell
  let m := almssMParam p ell
  let s := Nat.log 2 (p * ell) + 1
  let C := p + 12
  have hs : 2 ≤ s := by
    dsimp [s]
    have hx : 4 ≤ p * ell := by nlinarith
    have : 1 ≤ Nat.log 2 (p * ell) := Nat.le_log_of_pow_le (by norm_num) (by omega)
    omega
  have hh : 3 ≤ h := by
    exact (show 3 ≤ p + 1 by omega).trans (p_add_one_le_almssHParam p ell)
  have hm : mPrime m ≤ h := mPrime_almssMParam_le_almssHParam p ell
  have hC : C ≤ s ^ C := by
    calc
      C ≤ 2 ^ C := nat_le_two_pow C
      _ ≤ s ^ C := Nat.pow_le_pow_left hs C
  have hhs : h ≤ s ^ (p + 13) := by
    calc
      h ≤ C * s := by
        simpa [h, C, s] using almssHParam_le_log hp hell
      _ ≤ s ^ C * s := Nat.mul_le_mul_right _ hC
      _ = s ^ (p + 13) := by rw [← pow_succ]
  calc
    ellPP h m * almssFieldDegree h m ≤ h ^ 28 :=
      ellPP_mul_fieldDegree_le_h_pow_twentyeight hh hm
    _ ≤ (s ^ (p + 13)) ^ 28 := Nat.pow_le_pow_left hhs 28
    _ = s ^ (28 * (p + 13)) := by rw [← pow_mul]; congr 1; omega

/-- For `p ≥ 2`, the answer length over `F₂` is at least `2`: `2 ≤ ℓ'' · k`. -/
theorem two_le_almssAnswerLength {p ell : ℕ} (hp : 2 ≤ p) :
    2 ≤ ellPP (almssHParam p ell) (almssMParam p ell) *
      almssFieldDegree (almssHParam p ell) (almssMParam p ell) := by
  have hk : 1 ≤ almssFieldDegree (almssHParam p ell) (almssMParam p ell) :=
    Nat.one_le_iff_ne_zero.mpr (almssFieldDegree_ne_zero _ _)
  have hm : 1 ≤ mPrime (almssMParam p ell) := by simp [mPrime]
  have hh : 1 ≤ almssHParam p ell := by
    exact (show 1 ≤ p + 1 by omega).trans (p_add_one_le_almssHParam p ell)
  have hd : 2 ≤ dParam (almssHParam p ell) (almssMParam p ell) := by
    unfold dParam
    nlinarith
  have hw : 1 ≤ wParam (almssHParam p ell) (almssMParam p ell) := by
    unfold wParam
    nlinarith
  unfold ellPP
  calc
    2 ≤ dParam (almssHParam p ell) (almssMParam p ell) := hd
    _ ≤ wParam (almssHParam p ell) (almssMParam p ell) *
        dParam (almssHParam p ell) (almssMParam p ell) := by
      simpa [Nat.mul_comm] using
        Nat.mul_le_mul_right (dParam (almssHParam p ell) (almssMParam p ell)) hw
    _ ≤ wParam (almssHParam p ell) (almssMParam p ell) *
        dParam (almssHParam p ell) (almssMParam p ell) *
          almssFieldDegree (almssHParam p ell) (almssMParam p ell) := by
      simpa using Nat.mul_le_mul_left
        (wParam (almssHParam p ell) (almssMParam p ell) *
          dParam (almssHParam p ell) (almssMParam p ell)) hk

/-- For `p ≥ 2`, `(pℓ)^A ≤ 2^(A(⌊log₂ p⌋ + 2) · p · (⌊log₂ ℓ⌋ + 1))`, so a polynomial bound in
`pℓ` gives a randomness bound of the form `2^(c₃ · p · (⌊log₂ ℓ⌋ + 1))`. -/
theorem input_pow_le_randomnessBudget
    {p ell A : ℕ} (hp : 2 ≤ p) (_hell : 2 ≤ ell) :
    (p * ell) ^ A ≤
      2 ^ ((A * (Nat.log 2 p + 2)) * p * (Nat.log 2 ell + 1)) := by
  have hpPow : p ≤ 2 ^ (Nat.log 2 p + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) p).le
  have hellPow : ell ≤ 2 ^ (Nat.log 2 ell + 1) :=
    (Nat.lt_pow_succ_log_self (by norm_num) ell).le
  have hxPow : p * ell ≤ 2 ^ (Nat.log 2 p + Nat.log 2 ell + 2) := by
    calc
      p * ell ≤ 2 ^ (Nat.log 2 p + 1) * 2 ^ (Nat.log 2 ell + 1) :=
        Nat.mul_le_mul hpPow hellPow
      _ = 2 ^ (Nat.log 2 p + Nat.log 2 ell + 2) := by rw [← pow_add]; congr 1; omega
  have hlog : Nat.log 2 p + Nat.log 2 ell + 2 ≤
      (Nat.log 2 p + 2) * p * (Nat.log 2 ell + 1) := by
    have hpone : 1 ≤ p := by omega
    have hsmall : Nat.log 2 p + Nat.log 2 ell + 2 ≤
        (Nat.log 2 p + 2) * (Nat.log 2 ell + 1) := by nlinarith
    calc
      Nat.log 2 p + Nat.log 2 ell + 2 ≤
          (Nat.log 2 p + 2) * (Nat.log 2 ell + 1) := hsmall
      _ ≤ ((Nat.log 2 p + 2) * (Nat.log 2 ell + 1)) * p := by
        simpa using Nat.mul_le_mul_left
          ((Nat.log 2 p + 2) * (Nat.log 2 ell + 1)) hpone
      _ = (Nat.log 2 p + 2) * p * (Nat.log 2 ell + 1) := by ring
  calc
    (p * ell) ^ A ≤ (2 ^ (Nat.log 2 p + Nat.log 2 ell + 2)) ^ A :=
      Nat.pow_le_pow_left hxPow A
    _ = 2 ^ ((Nat.log 2 p + Nat.log 2 ell + 2) * A) := by rw [pow_mul]
    _ ≤ 2 ^ (((Nat.log 2 p + 2) * p * (Nat.log 2 ell + 1)) * A) :=
      Nat.pow_le_pow_right (by norm_num) (Nat.mul_le_mul_right A hlog)
    _ = 2 ^ ((A * (Nat.log 2 p + 2)) * p * (Nat.log 2 ell + 1)) := by
      congr 1
      ring

set_option maxHeartbeats 4000000 in
/-- Lemma 5.6 of Goldreich–Sudan, for the construction corrected as in `ERRATA.md` E39–E41.
There is `0 < γ ≤ 1` such that for every `p ≥ 2` there are constants `c₁, c₂, c₃` such that for
every `ℓ ≥ 2` there is an `F₂`-linear inner verifier `V` with `p` input blocks of length `ℓ`,
`p + 3` queries, answer length `ℓ'`, distance `1/2` and soundness constant `γ`, where
`2 ≤ ℓ' ≤ (⌊log₂(pℓ)⌋ + 1)^c₁`, the encoding and proof lengths are at most `(pℓ)^c₂`, and there are
at most `2^(c₃ · p · (⌊log₂ ℓ⌋ + 1))` random strings. Moreover, for every linear inner verifier
`W2` with `p + 3` input blocks of length `ℓ'`, there is a composed linear inner verifier `W` with
distance `δ₂/2`, soundness constant `γγ₂δ₂/6`, encoding length `V.n · W2.n`, proof length
`V.N · W2.n + |V.Rand| · W2.N` and `|V.Rand| · |W2.Rand|` random strings. The constants depend on
`p` (`ERRATA.md` E39). -/
theorem lemma56 :
    ∃ gamma : ℝ, 0 < gamma ∧ gamma ≤ 1 ∧ ∀ p : ℕ, 2 ≤ p →
      ∃ c1 c2 c3 : ℕ, ∀ ell : ℕ, 2 ≤ ell →
        ∃ (ell' : ℕ) (V : LinearInnerVerifier (ZMod 2) p ell (p + 3) ell' (1 / 2) gamma),
          2 ≤ ell' ∧ ell' ≤ (Nat.log 2 (p * ell) + 1) ^ c1 ∧
          V.n ≤ (p * ell) ^ c2 ∧ V.N ≤ (p * ell) ^ c2 ∧
          Fintype.card V.Rand ≤ 2 ^ (c3 * p * (Nat.log 2 ell + 1)) ∧
          ∀ {p'' ell'' : ℕ} {delta2 gamma2 : ℝ}
            (W2 : LinearInnerVerifier (ZMod 2) (p + 3) ell' p'' ell'' delta2 gamma2),
            0 < ell' →
            ∃ W : LinearInnerVerifier (ZMod 2) p ell p'' ell''
                ((1 / 2) * delta2) (gamma * gamma2 * delta2 / 6),
              W.n = V.n * W2.n ∧
              W.N = V.N * W2.n + Fintype.card V.Rand * W2.N ∧
              Fintype.card W.Rand = Fintype.card V.Rand * Fintype.card W2.Rand := by
  classical
  refine ⟨1 / 1000000, by norm_num, by norm_num, ?_⟩
  intro p hp
  let A := almssSamplerExponent p
  refine ⟨28 * (p + 13), A + 2, A * (Nat.log 2 p + 2), ?_⟩
  intro ell hell
  let h := almssHParam p ell
  let m := almssMParam p ell
  let k := almssFieldDegree h m
  let K := GaloisField 2 k
  have hk : k ≠ 0 := by
    simpa [k, h, m] using almssFieldDegree_ne_zero h m
  letI : Fintype K := Fintype.ofFinite K
  letI : DecidableEq K := Classical.decEq K
  let b : Module.Basis (Fin k) (ZMod 2) K := gfBasis k hk
  have hKcard : Fintype.card K = 2 ^ k := card_eq_two_pow b
  have hhtwo : 2 ≤ h := by
    have hpositive := one_lt_almssHParam p ell
    dsimp [h]
    omega
  have hh : 0 < h := by omega
  have hm : mPrime m ≤ h := by
    simpa [h, m] using mPrime_almssMParam_le_almssHParam p ell
  have hpGrid : p + 1 ≤ h := by
    simpa [h] using p_add_one_le_almssHParam p ell
  have hfieldNeed : almssFieldNeed h m ≤ Fintype.card K := by
    rw [hKcard]
    exact almssFieldNeed_le_two_pow_degree h m
  have hfieldGrid : h ≤ Fintype.card K :=
    (h_le_almssFieldNeed hh).trans hfieldNeed
  have haux : (p * ell) ^ 2 ≤ h ^ m := by
    calc
      (p * ell) ^ 2 = auxWidth p ell := by simp [auxWidth, pow_two]; ring
      _ ≤ h ^ m := by
        simpa [h, m] using auxWidth_le_almssHParam_pow_almssMParam p ell
  have horig : ell ≤ h ^ m := by
    calc
      ell ≤ p * ell := by nlinarith
      _ ≤ (p * ell) ^ 2 := Nat.le_pow (by positivity)
      _ ≤ h ^ m := haux
  obtain ⟨H, hHcard, hzero, hone, hEmbeddings⟩ :=
    exists_almssWidthThreeGridData hhtwo hfieldGrid hpGrid horig haux
  let enum : Fin h ≃ H := Fintype.equivOfCardEq (by simp [hHcard])
  obtain ⟨blockTag, Eorig, Eaux⟩ := hEmbeddings.some
  have hNeedCapacity : h + 3 ≤ almssFieldNeed h m := by
    have hmone : 1 ≤ mPrime m := by simp [mPrime]
    have hhd : h ≤ dParam h m := by
      unfold dParam
      nlinarith
    have hpow : dParam h m + 1 ≤ (dParam h m + 1) ^ 3 :=
      Nat.le_pow (by omega)
    calc
      h + 3 ≤ 4 * (dParam h m + 1) := by omega
      _ ≤ 100000 * (dParam h m + 1) ^ 3 :=
        Nat.mul_le_mul (by norm_num) hpow
      _ = almssFieldNeed h m := by rfl
  have hlevelCard : Fintype.card (Fin (mPrime m + 2)) ≤ Fintype.card K := by
    simp only [Fintype.card_fin]
    exact (by omega : mPrime m + 2 ≤ h + 3) |>.trans
      (hNeedCapacity.trans hfieldNeed)
  have hfirstCard : Fintype.card (Fin (mPrime m + 3)) ≤ Fintype.card K := by
    simp only [Fintype.card_fin]
    exact (by omega : mPrime m + 3 ≤ h + 3) |>.trans
      (hNeedCapacity.trans hfieldNeed)
  have htwoCard : Fintype.card (Fin 2) ≤ Fintype.card K := by
    simpa using hhtwo.trans hfieldGrid
  let levelTag : Fin (mPrime m + 2) ↪ K :=
    (Function.Embedding.nonempty_of_card_le hlevelCard).some
  let nodesFirstEmb : Fin (mPrime m + 3) ↪ K :=
    (Function.Embedding.nonempty_of_card_le hfirstCard).some
  let nodesFirst : Fin (mPrime m + 3) → K := nodesFirstEmb
  have hnodesFirst : Function.Injective nodesFirst := nodesFirstEmb.injective
  let nodesTwoEmb : Fin 2 ↪ K :=
    (Function.Embedding.nonempty_of_card_le htwoCard).some
  let nodesTwo : Fin 2 → K := nodesTwoEmb
  have hnodesTwo : Function.Injective nodesTwo := nodesTwoEmb.injective
  have hcard : Fintype.card (AlmssBatchNode.{0} p h m) ≤ wParam h m := by
    rw [card_almssBatchNode]
    exact almssBatchNodeCount_le_wParam hm hpGrid
  have hdNeed : dParam h m < almssFieldNeed h m := by
    have hpow : dParam h m + 1 ≤ (dParam h m + 1) ^ 3 :=
      Nat.le_pow (by omega)
    calc
      dParam h m < dParam h m + 1 := by omega
      _ ≤ 100000 * (dParam h m + 1) ^ 3 :=
        hpow.trans (Nat.le_mul_of_pos_left _ (by norm_num))
      _ = almssFieldNeed h m := by rfl
  have hfresh : Fintype.card (AlmssBatchNode.{0} p h m) < Fintype.card K := by
    rw [card_almssBatchNode]
    exact (almssBatchNodeCount_le_dParam hm hpGrid).trans_lt
      (hdNeed.trans_le hfieldNeed)
  have hwNeed : wParam h m + 1 ≤ almssFieldNeed h m := by
    have hmone : 1 ≤ mPrime m := by simp [mPrime]
    have hw : wParam h m + 1 ≤ 3 * (dParam h m + 1) := by
      unfold wParam dParam
      nlinarith
    have hpow : dParam h m + 1 ≤ (dParam h m + 1) ^ 3 :=
      Nat.le_pow (by omega)
    calc
      wParam h m + 1 ≤ 3 * (dParam h m + 1) := hw
      _ ≤ 100000 * (dParam h m + 1) ^ 3 :=
        Nat.mul_le_mul (by norm_num) hpow
      _ = almssFieldNeed h m := by rfl
  have hscalarCard : Fintype.card (AlmssAnchoredBatchNode.{0, 0} p h m) ≤ Fintype.card K :=
    (almssAnchoredBatchNode_card_le hcard).trans (hwNeed.trans hfieldNeed)
  let scalar : AlmssAnchoredBatchNode.{0, 0} p h m ↪ K :=
    (Function.Embedding.nonempty_of_card_le hscalarCard).some
  obtain ⟨alpha, hAlpha⟩ := exists_almssRegularConcreteVerifier enum levelTag blockTag Eorig Eaux
    hzero hone (by positivity : 0 < p * ell) b hh hm hpGrid nodesTwo hnodesTwo nodesFirst
      hnodesFirst hfieldNeed
  dsimp only at hAlpha
  obtain ⟨V, _hdata, hn, hN, hRand, _hclose, hcompose⟩ := hAlpha scalar hcard hfresh
  refine ⟨ellPP h m * k, V, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa [h, m, k] using two_le_almssAnswerLength hp
  · simpa [h, m, k] using almssAnswerLength_le_polylog hp hell
  · rw [hn, Fintype.card_fun, Fintype.card_fin, hKcard]
    have hmcoord : m ≤ 4 * mPrime m + 10 := by simp [mPrime]; omega
    have hqm : (2 ^ k) ^ m ≤ (2 ^ k) ^ (4 * mPrime m + 10) :=
      Nat.pow_le_pow_right (by positivity) hmcoord
    have hsampler : (2 ^ k) ^ (4 * mPrime m + 10) ≤ (p * ell) ^ A := by
      simpa [k, h, m, A] using
        almssFieldCard_pow_samplerCoordinates_le_input_pow hp hell
    have hxpos : 0 < p * ell := by positivity
    exact hqm.trans (hsampler.trans (Nat.pow_le_pow_right hxpos (by omega)))
  · rw [hN]
    let hEq : h - 1 + 2 = h + 1 := by omega
    let nodesRestrict : Fin (h + 1) → K :=
      fun j => alpha (Fin.cast hEq.symm j)
    have hOld : Fintype.card (AlmssVerifierRandomness K m) ≤
        (2 ^ k) ^ (4 * mPrime m + 10) := by
      simpa only [hKcard, pow_mul] using
        almssVerifierRandomness_card_le_pow m k (by rw [hKcard])
    calc
      Fintype.card (AlmssSupportedProofAddress levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar) ≤
        Fintype.card K ^ (mPrime m + 1) +
          Fintype.card K ^ (2 * (mPrime m + 1)) +
            Fintype.card (AlmssVerifierRandomness K m) :=
        almssSupportedProofAddress_card_le_explicit levelTag blockTag enum nodesTwo nodesFirst
          nodesRestrict scalar
      _ ≤ (2 ^ k) ^ (mPrime m + 1) + (2 ^ k) ^ (2 * (mPrime m + 1)) +
          (2 ^ k) ^ (4 * mPrime m + 10) := by rw [hKcard]; omega
      _ ≤ (p * ell) ^ (A + 2) := by
        simpa [k, h, m, A] using
          almssSupportedProofAddressTerms_le_input_pow hp hell
  · rw [hRand]
    have hOld : Fintype.card (AlmssVerifierRandomness K m) ≤
        (2 ^ k) ^ (4 * mPrime m + 10) := by
      simpa only [hKcard, pow_mul] using
        almssVerifierRandomness_card_le_pow m k (by rw [hKcard])
    calc
      Fintype.card (AlmssRegularVerifierRandomness K p h m scalar) ≤
          Fintype.card (AlmssVerifierRandomness K m) :=
        almssRegularVerifierRandomness_card_le_old scalar
      _ ≤ (2 ^ k) ^ (4 * mPrime m + 10) := hOld
      _ ≤ (p * ell) ^ A := by
        simpa [k, h, m, A] using
          almssFieldCard_pow_samplerCoordinates_le_input_pow hp hell
      _ ≤ 2 ^ ((A * (Nat.log 2 p + 2)) * p * (Nat.log 2 ell + 1)) :=
        input_pow_le_randomnessBudget hp hell
  · exact hcompose

end

end
end PCP.GoldreichSudan
