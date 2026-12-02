import PCP.GoldreichSudan.Codes.BinaryCode

/-!
# Density of the binary message lengths in the Part 2 dimension windows

The density argument of Section 3.4 of Goldreich–Sudan (*Locally Testable Codes and PCPs of
Almost-Linear Length*) for Theorem 2.2(2). For each `h` the dimensions `m ∈ [h², 2h²]` give binary
message lengths `choose(m + d, m) * k`, with `d = (h²)^e - 1` and `k` the binary dimension of the
field. Consecutive windows overlap, so every large `N` is exceeded by some message length within
a factor `(log N)^(2e)`. The statements use the exact binomial count, not the surrogate
`Kparam`.
-/

namespace PCP.GoldreichSudan
section

/-- Consecutive windows overlap: eventually in `h`, for every `k ≥ 1` and every `l` with
`2^l < 16384 ((h + 1)²)^e`, the smallest message length of window `h + 1` (at `m = (h + 1)²` with
field dimension `l`) is at most the largest message length of window `h` (at `m = 2h²` with field
dimension `k`). -/
theorem eventually_binary_message_window_overlap (e : ℕ) (he : 1 < e) :
    ∀ᶠ h : ℕ in Filter.atTop, ∀ k l : ℕ, 1 ≤ k →
      2 ^ l < 16384 * ((h + 1) ^ 2) ^ e →
      Nat.choose ((h + 1) ^ 2 + (((h + 1) ^ 2) ^ e - 1)) ((h + 1) ^ 2) * l ≤
        Nat.choose (2 * h ^ 2 + ((h ^ 2) ^ e - 1)) (2 * h ^ 2) * k := by
  let C : ℕ := 2 ^ (2 * e + 1)
  filter_upwards [Filter.eventually_ge_atTop (C ^ 4),
    Filter.eventually_ge_atTop (16384 * 2 ^ (2 * e)),
    Filter.eventually_ge_atTop (32 * e + 4),
    Filter.eventually_ge_atTop (16 : ℕ)] with h hC hfield hlarge h16
  intro k l hk hl
  let a := (h + 1) ^ 2
  let b := 2 * h ^ 2
  let D := (h ^ 2) ^ e
  let D' := ((h + 1) ^ 2) ^ e
  let A := Nat.choose (a + (D' - 1)) a
  let B := Nat.choose (b + (D - 1)) b
  change A * l ≤ B * k
  have hh1 : 1 ≤ h := by omega
  have hhpos : 0 < h := by omega
  have ha : h ≤ a := by dsimp [a]; nlinarith
  have ha1 : 1 ≤ a := by omega
  have hbpos : 0 < b := by dsimp [b]; positivity
  have hD1 : 1 ≤ D := one_le_pow₀ (one_le_pow₀ hh1)
  have hD'1 : 1 ≤ D' := one_le_pow₀ ha1
  have haD' : a ≤ D' := by
    have hp := pow_le_pow_right₀ ha1 (show 1 ≤ e by omega)
    simp only [pow_one] at hp
    exact hp
  have hD' : D' ≤ 2 ^ (2 * e) * h ^ (2 * e) := by
    calc
      D' = (h + 1) ^ (2 * e) := by dsimp [D']; rw [pow_mul]
      _ ≤ (2 * h) ^ (2 * e) := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ (2 * e) * h ^ (2 * e) := mul_pow _ _ _
  have hsum : a + (D' - 1) ≤ C * h ^ (2 * e) := by
    calc
      a + (D' - 1) ≤ 2 * D' := by omega
      _ ≤ 2 * (2 ^ (2 * e) * h ^ (2 * e)) := Nat.mul_le_mul_left _ hD'
      _ = C * h ^ (2 * e) := by dsimp [C]; rw [pow_succ]; ring
  have hAfact : a.factorial * A ≤ (C * h ^ (2 * e)) ^ a := by
    calc
      a.factorial * A = (a + (D' - 1)).descFactorial a := by
        rw [Nat.descFactorial_eq_factorial_mul_choose]
      _ ≤ (a + (D' - 1)) ^ a := Nat.descFactorial_le_pow _ _
      _ ≤ (C * h ^ (2 * e)) ^ a := Nat.pow_le_pow_left hsum _
  have hfact : h ^ (a - h) ≤ a.factorial := by
    calc
      h ^ (a - h) = 1 * h ^ (a - h) := by simp
      _ ≤ h.factorial * h ^ (a - h) :=
        Nat.mul_le_mul_right _ (Nat.factorial_pos h)
      _ ≤ a.factorial := Nat.factorial_mul_pow_sub_le_factorial ha
  have hA : A ≤ C ^ a * h ^ ((2 * e - 1) * a + h) := by
    have hexp : a - h + ((2 * e - 1) * a + h) = 2 * e * a := by
      have hs := Nat.sub_add_cancel ha
      have he' := congrArg (fun x : ℕ => x * a)
        (Nat.sub_add_cancel (show 1 ≤ 2 * e by omega))
      nlinarith only [hs, he']
    have hprod : h ^ (a - h) * A ≤
        h ^ (a - h) * (C ^ a * h ^ ((2 * e - 1) * a + h)) := by
      calc
        h ^ (a - h) * A ≤ a.factorial * A := Nat.mul_le_mul_right _ hfact
        _ ≤ (C * h ^ (2 * e)) ^ a := hAfact
        _ = C ^ a * h ^ (2 * e * a) := by rw [mul_pow, ← pow_mul h (2 * e) a]
        _ = h ^ (a - h) * (C ^ a * h ^ ((2 * e - 1) * a + h)) := by
          rw [mul_left_comm, ← pow_add, hexp]
    exact Nat.le_of_mul_le_mul_left hprod (pow_pos hhpos _)
  have hlpow : l ≤ h ^ (2 * e + 1) := by
    calc
      l ≤ 2 ^ l := (Nat.lt_two_pow_self (n := l)).le
      _ ≤ 16384 * D' := hl.le
      _ ≤ 16384 * (2 ^ (2 * e) * h ^ (2 * e)) := Nat.mul_le_mul_left _ hD'
      _ = (16384 * 2 ^ (2 * e)) * h ^ (2 * e) := by ring
      _ ≤ h * h ^ (2 * e) := Nat.mul_le_mul_right _ hfield
      _ = h ^ (2 * e + 1) := by rw [pow_succ]; ring
  let t := (2 * e - 1) * a + h + (2 * e + 1)
  have hAl : A * l ≤ C ^ a * h ^ t := by
    calc
      A * l ≤ (C ^ a * h ^ ((2 * e - 1) * a + h)) * h ^ (2 * e + 1) :=
        Nat.mul_le_mul hA hlpow
      _ = C ^ a * h ^ t := by dsimp [t]; rw [mul_assoc, ← pow_add]
  have hfour : (A * l) ^ 4 ≤ h ^ (a + 4 * t) := by
    calc
      (A * l) ^ 4 ≤ (C ^ a * h ^ t) ^ 4 := Nat.pow_le_pow_left hAl _
      _ = (C ^ 4) ^ a * h ^ (4 * t) := by
        rw [mul_pow, ← pow_mul C a 4, ← pow_mul C 4 a,
          ← pow_mul h t 4, Nat.mul_comm a 4, Nat.mul_comm t 4]
      _ ≤ h ^ a * h ^ (4 * t) :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hC _)
      _ = h ^ (a + 4 * t) := by rw [pow_add]
  have hbase : b * h ^ (2 * (e - 1)) = 2 * D := by
    dsimp [b, D]
    rw [mul_assoc, ← pow_add, ← pow_mul]
    congr 2
    omega
  have hchoose : h ^ (2 * (e - 1) * b) ≤ 2 ^ b * B := by
    have hdesc := Nat.pow_sub_le_descFactorial (b + (D - 1)) b
    rw [Nat.descFactorial_eq_factorial_mul_choose,
      show b + (D - 1) + 1 - b = D by omega] at hdesc
    have hprod : b ^ b * h ^ (2 * (e - 1) * b) ≤ b ^ b * (2 ^ b * B) := by
      calc
        b ^ b * h ^ (2 * (e - 1) * b) = (b * h ^ (2 * (e - 1))) ^ b := by
          rw [mul_pow b (h ^ (2 * (e - 1))) b, ← pow_mul h (2 * (e - 1)) b]
        _ = (2 * D) ^ b := by rw [hbase]
        _ = 2 ^ b * D ^ b := mul_pow _ _ _
        _ ≤ 2 ^ b * (b.factorial * B) := Nat.mul_le_mul_left _ hdesc
        _ ≤ 2 ^ b * (b ^ b * B) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.factorial_le_pow b))
        _ = b ^ b * (2 ^ b * B) := by ring
    exact Nat.le_of_mul_le_mul_left hprod (pow_pos hbpos _)
  have hBfour : h ^ (8 * (e - 1) * b) ≤ 2 ^ (4 * b) * B ^ 4 := by
    calc
      h ^ (8 * (e - 1) * b) = (h ^ (2 * (e - 1) * b)) ^ 4 := by
        rw [← pow_mul]
        congr 1
        ring
      _ ≤ (2 ^ b * B) ^ 4 := Nat.pow_le_pow_left hchoose _
      _ = 2 ^ (4 * b) * B ^ 4 := by
        rw [mul_pow, ← pow_mul, Nat.mul_comm b 4]
  have htwopow : 2 ^ (4 * b) ≤ h ^ b := by
    calc
      2 ^ (4 * b) = (2 ^ 4) ^ b := pow_mul _ _ _
      _ ≤ h ^ b := Nat.pow_le_pow_left h16 _
  have hexponents : a + 4 * t + b ≤ 8 * (e - 1) * b := by
    have hmul := Nat.mul_le_mul_right h hlarge
    have hsmall := Nat.mul_le_mul_left (16 * e + 1) hh1
    have hcoeff := Nat.mul_le_mul_right (h ^ 2) (show 2 ≤ e by omega)
    have he1 : e - 1 + 1 = e := by omega
    have he2 : 2 * e - 1 + 1 = 2 * e := by omega
    dsimp [a, b, t]
    nlinarith only [hmul, hsmall, hcoeff,
      congrArg (fun x : ℕ => x * h ^ 2) he1,
      congrArg (fun x : ℕ => x * (h + 1) ^ 2) he2]
  have hpaid : (A * l) ^ 4 * 2 ^ (4 * b) ≤ B ^ 4 * 2 ^ (4 * b) := by
    calc
      (A * l) ^ 4 * 2 ^ (4 * b) ≤ h ^ (a + 4 * t) * h ^ b :=
        Nat.mul_le_mul hfour htwopow
      _ = h ^ (a + 4 * t + b) := by rw [pow_add h (a + 4 * t) b]
      _ ≤ h ^ (8 * (e - 1) * b) := pow_le_pow_right₀ hh1 hexponents
      _ ≤ 2 ^ (4 * b) * B ^ 4 := hBfour
      _ = B ^ 4 * 2 ^ (4 * b) := by ring
  have hpow : (A * l) ^ 4 ≤ B ^ 4 :=
    Nat.le_of_mul_le_mul_right hpaid (by positivity)
  have hAB : A * l ≤ B := (Nat.pow_le_pow_iff_left (by norm_num : (4 : ℕ) ≠ 0)).mp hpow
  have hBk := Nat.mul_le_mul_left B hk
  simp only [Nat.mul_one] at hBk
  exact hAB.trans hBk

/-- The binary message lengths of the windows are polylogarithmically dense. Let `k h` be field
dimensions with `0 < k h` and `2^(k h) < 16384 (h²)^e` eventually. Then for every `H`, every large
`N` has `h ≥ H` and `m ∈ [h², 2h²]` with `N < choose(m + d, m) * k h ≤ (log N)^(2e) N`. -/
theorem eventually_binary_message_dimension_window_dense
    (e : ℕ) (he : 1 < e) (k : ℕ → ℕ)
    (hk : ∀ᶠ h : ℕ in Filter.atTop,
      0 < k h ∧ 2 ^ k h < 16384 * (h ^ 2) ^ e) (H : ℕ) :
    ∀ᶠ N : ℕ in Filter.atTop, ∃ h m : ℕ, H ≤ h ∧ h ^ 2 ≤ m ∧ m ≤ 2 * h ^ 2 ∧
      N < Nat.choose (m + ((h ^ 2) ^ e - 1)) m * k h ∧
      (Nat.choose (m + ((h ^ 2) ^ e - 1)) m * k h : ℕ) ≤
        Real.log (N : ℝ) ^ (2 * e) * (N : ℝ) := by
  classical
  let K (h m : ℕ) := Nat.choose (m + ((h ^ 2) ^ e - 1)) m * k h
  obtain ⟨Hk, hk⟩ := Filter.eventually_atTop.mp hk
  obtain ⟨Ho, hover⟩ := Filter.eventually_atTop.mp
    (eventually_binary_message_window_overlap e he)
  let T := max (max Hk Ho) (max H 2)
  have hthreshold {h : ℕ} (hh : T ≤ h) : Hk ≤ h ∧ Ho ≤ h ∧ H ≤ h ∧ 2 ≤ h := by
    dsimp [T] at hh
    omega
  have hlocal (h m : ℕ) (hh : T ≤ h) (hm : h ^ 2 ≤ m) (hm' : m ≤ 2 * h ^ 2) :
      2 ^ m ≤ K h m ∧ (h : ℝ) ≤ Real.log (K h m) ∧
        K h (m + 1) ≤ (h ^ 2) ^ e * K h m := by
    have hh2 := (hthreshold hh).2.2.2
    have hh1 : 1 ≤ h := by omega
    have hmpos : 0 < m := by nlinarith
    have hk1 : 1 ≤ k h := (hk h (hthreshold hh).1).1
    let D := (h ^ 2) ^ e
    let B := Nat.choose (m + (D - 1)) m
    have hD1 : 1 ≤ D := one_le_pow₀ (one_le_pow₀ hh1)
    have hDm : 2 * m ≤ D := by
      have hp : (h ^ 2) ^ 2 ≤ D :=
        pow_le_pow_right₀ (one_le_pow₀ hh1) (show 2 ≤ e by omega)
      have hsq : 4 ≤ h ^ 2 := by nlinarith
      have hmul := Nat.mul_le_mul_right (h ^ 2) hsq
      nlinarith only [hm', hmul, hp]
    have htwoB : 2 ^ m ≤ B := by
      have hdesc := Nat.pow_sub_le_descFactorial (m + (D - 1)) m
      rw [Nat.descFactorial_eq_factorial_mul_choose,
        show m + (D - 1) + 1 - m = D by omega] at hdesc
      have hprod : m ^ m * 2 ^ m ≤ m ^ m * B := by
        calc
          m ^ m * 2 ^ m = (2 * m) ^ m := by rw [mul_pow]; ring
          _ ≤ D ^ m := Nat.pow_le_pow_left hDm _
          _ ≤ m.factorial * B := hdesc
          _ ≤ m ^ m * B := Nat.mul_le_mul_right _ (Nat.factorial_le_pow m)
      exact Nat.le_of_mul_le_mul_left hprod (pow_pos hmpos _)
    have hBK : B ≤ K h m := by
      change B ≤ B * k h
      have hmul := Nat.mul_le_mul_left B hk1
      simp only [mul_one] at hmul
      exact hmul
    have htwoK := htwoB.trans hBK
    refine ⟨htwoK, ?_, ?_⟩
    · have hlog := Real.log_le_log
        (by positivity : (0 : ℝ) < (2 : ℝ) ^ m)
        (show (2 : ℝ) ^ m ≤ (K h m : ℝ) by exact_mod_cast htwoK)
      rw [Real.log_pow] at hlog
      have hhalf : (1 / 2 : ℝ) ≤ Real.log 2 := by
        have h := Real.one_sub_inv_le_log_of_pos (by norm_num : (0 : ℝ) < 2)
        norm_num at h
        exact h
      have hmR : (h : ℝ) ^ 2 ≤ (m : ℝ) := by exact_mod_cast hm
      have hhR : (2 : ℝ) ≤ h := by exact_mod_cast hh2
      nlinarith only [hmR, hhR, hlog,
        mul_le_mul_of_nonneg_left hhalf (show (0 : ℝ) ≤ m by positivity)]
    · have hid := Nat.add_one_mul_choose_eq (m + (D - 1)) m
      have hindex : m + (D - 1) + 1 = m + 1 + (D - 1) := by omega
      rw [hindex] at hid
      have hscale : m + 1 + (D - 1) ≤ D * (m + 1) := by
        nlinarith only [Nat.sub_add_cancel hD1, Nat.mul_le_mul_right m hD1]
      have hmul := Nat.mul_le_mul_right B hscale
      change (m + 1 + (D - 1)) * Nat.choose (m + (D - 1)) m ≤
        D * (m + 1) * B at hmul
      rw [hid] at hmul
      have hchoose : Nat.choose (m + 1 + (D - 1)) (m + 1) ≤ D * B := by
        nlinarith only [hmul, Nat.zero_le (D * B)]
      have hscaled := Nat.mul_le_mul_right (k h) hchoose
      change K h (m + 1) ≤ D * K h m
      exact hscaled.trans_eq (by dsimp [K, B, D]; ring)
  refine Filter.eventually_atTop.2 ⟨K T (T ^ 2), ?_⟩
  intro N hN
  have hexists : ∃ h : ℕ, T ≤ h ∧ N < K h (2 * h ^ 2) := by
    refine ⟨N + T + 1, by omega, ?_⟩
    have hcard := (hlocal (N + T + 1) (2 * (N + T + 1) ^ 2)
      (by omega) (by omega) le_rfl).1
    have hsmall : N < 2 * (N + T + 1) ^ 2 := by
      have hs := le_self_pow (show 1 ≤ N + T + 1 by omega) (by decide : (2 : ℕ) ≠ 0)
      omega
    exact hsmall.trans ((Nat.lt_two_pow_self).trans_le hcard)
  let h := Nat.find hexists
  have hspec : T ≤ h ∧ N < K h (2 * h ^ 2) := Nat.find_spec hexists
  have hlower : K h (h ^ 2) ≤ N := by
    by_cases heq : h = T
    · rw [heq]
      exact hN
    let p := h - 1
    have hp : T ≤ p := by dsimp [p]; omega
    have hsucc : p + 1 = h := by dsimp [p]; omega
    have hprevious : K p (2 * p ^ 2) ≤ N := by
      by_contra hbad
      have hmin := Nat.find_min hexists (show p < Nat.find hexists by
        change p < h
        omega)
      exact hmin ⟨hp, by omega⟩
    have ho := hover p (hthreshold hp).2.1 (k p) (k (p + 1))
      (hk p (hthreshold hp).1).1 (hk (p + 1) (by omega)).2
    change K (p + 1) ((p + 1) ^ 2) ≤ K p (2 * p ^ 2) at ho
    rw [hsucc] at ho
    exact ho.trans hprevious
  have hmexists : ∃ m : ℕ, h ^ 2 ≤ m ∧ N < K h m :=
    ⟨2 * h ^ 2, by omega, hspec.2⟩
  let m := Nat.find hmexists
  have hmspec : h ^ 2 ≤ m ∧ N < K h m := Nat.find_spec hmexists
  have hmupper : m ≤ 2 * h ^ 2 := Nat.find_min' hmexists ⟨by omega, hspec.2⟩
  have hmne : m ≠ h ^ 2 := by
    intro heq
    have hbad := hmspec.2
    rw [heq] at hbad
    omega
  let p := m - 1
  have hplower : h ^ 2 ≤ p := by dsimp [p]; omega
  have hpupper : p ≤ 2 * h ^ 2 := by dsimp [p]; omega
  have hsucc : p + 1 = m := by dsimp [p]; omega
  have hprevious : K h p ≤ N := by
    by_contra hbad
    have hmin := Nat.find_min hmexists (show p < Nat.find hmexists by
      change p < m
      omega)
    exact hmin ⟨hplower, by omega⟩
  obtain ⟨hcard, hlog, hstep⟩ := hlocal h p hspec.1 hplower hpupper
  have hKpos : 0 < K h p := (pow_pos (by decide : 0 < (2 : ℕ)) _).trans_le hcard
  have hlogN : (h : ℝ) ≤ Real.log (N : ℝ) := by
    apply hlog.trans
    exact Real.log_le_log (by exact_mod_cast hKpos) (by exact_mod_cast hprevious)
  rw [hsucc] at hstep
  have hsize : K h m ≤ h ^ (2 * e) * N := by
    calc
      K h m ≤ (h ^ 2) ^ e * K h p := hstep
      _ ≤ (h ^ 2) ^ e * N := Nat.mul_le_mul_left _ hprevious
      _ = h ^ (2 * e) * N := by rw [pow_mul]
  refine ⟨h, m, (hthreshold hspec.1).2.2.1, hmspec.1, hmupper, hmspec.2, ?_⟩
  change (K h m : ℝ) ≤ Real.log (N : ℝ) ^ (2 * e) * (N : ℝ)
  calc
    (K h m : ℝ) ≤ (h : ℝ) ^ (2 * e) * (N : ℝ) := by exact_mod_cast hsize
    _ ≤ Real.log (N : ℝ) ^ (2 * e) * (N : ℝ) :=
      mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hlogN _) (by positivity)

end
end PCP.GoldreichSudan
