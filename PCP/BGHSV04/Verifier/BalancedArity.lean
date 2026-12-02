import PCP.BGHSV04.Verifier.ArityReindex

/-!
# Uniformizing the query arity by balanced padding

A verifier whose number of genuine queries depends on the random string must be presented with a
fixed query count `Q`.  This file pads every local word of arity `0 < N ≤ M` to the fixed count
`Q = M · L` and shows that the distance to the accepting set changes by at most `1/L`
(`balancedQueryCount_distanceToCode_abs_sub_le`), in place of exact repetition, which needs
`Q = M !`.

## Why exact equal repetition costs a factorial

`repeatQueryWord` (module `PCP.BGHSV04.Verifier.ArityReindex`) embeds a line-dependent local query
slot type into the fixed `Fin queryCount` interface of `PCP.QueryPCPVerifier`.  Write `N` for the
exact number of genuine local slots on a given random string and `M` for the upper bound
independent of the random string (`bundledPhysicalShortQueryCountRep`).  Only `0 < N ≤ M` is
known, not `N` itself.

That embedding repeats every genuine slot the same number `t` of times, because equal repetition
preserves the relative Hamming distance exactly (`relativeDistance_repeatQueryWord`), and
robustness is a statement about relative distance.  Exact equal repetition forces `N * t = Q`,
i.e. `N ∣ Q`, for every value of `N` the random string can produce.  Since `N` ranges over
`1, …, M`, `Q` must be a common multiple of `1, …, M`, and `Q = M !` is the convenient choice
(`factorialQueryCount`).

`dvd_of_exact_repeat_spec` and `dvd_of_forall_exact_repeat` state this: a query count legal for
every attainable arity is a common multiple of `1, …, M`, so it is at least `Nat.lcm (1, …, M)`.
(That `Nat.lcm (1, …, M) = e^{M(1+o(1))}` is classical, due to Chebyshev, and is not formalized
here; it is not needed, because the padding below never asks for a common multiple.)  Replacing
`M !` by the lcm would not help: the cost comes from exact equal repetition, not from the
factorial.

## Balanced padding: preservation up to `1/L`

Robustness is used as a threshold ("the local view is `ρ`-far"), so preserving relative distance
up to an additive `ε` is enough, and `ε` may be charged to the `poly(1/δ)` factor that Theorem 3.1
allows.  This file pads almost equally: with

* `Q = balancedQueryCount M L = M * L`,
* `t = balancedQueryRepeat M L N = Q / N ≥ L`,
* `s = balancedQueryRemainder M L N = Q % N < N ≤ M`,

each genuine slot is read `t` times and the `s < N` leftover reads are pointed at slot `0`.  Every
padded read is a genuine read (no dummy coordinates, no padding from another oracle), and

`|relativeDistance (padded words) − relativeDistance (originals)| ≤ s / Q < 1 / L`.

The same bound holds for `distanceToCode` (`balancedQueryCount_distanceToCode_abs_sub_le`).

**Query count `M * L`.**  To preserve relative distance up to an additive `ε` one takes
`L = ⌈1/ε⌉`, so the padding costs `O(M/ε)` queries, polynomial in the slot count and in `1/ε`,
instead of `M !`.  With `bundledPhysicalGeneralFullQueryCountRep_pow_lt_of_blockHeight`
(`M = O_m(n^{1/m})`) this gives the `n^{1/m} · poly(log n, 1/δ)` shape of Theorem 3.1; §3 of
`PCP.BGHSV04.General.Window.QueryCount` carries the bound through the error-correcting code and the
weighting as well.

**The cost in robustness.**  A robustness parameter `ρ` proved on the genuine local view becomes
`ρ - 1/L` on the padded one, so taking `L = ⌈3/ρ⌉` keeps `2ρ/3` at query count `O(M/ρ)`.  Theorem
3.1 allows a factor `poly(1/δ)`, so this is within its bound; the construction at `m = 1` uses
`M !` instead.
-/

namespace PCP.BGHSV04
section

noncomputable section

/-! ### 0. Why exact equal repetition costs a common multiple -/

/-- `repeatQueryWord` reindexes `Fin N` into `Fin (N * t)`, so the query count it can reach from
arity `N` is always a multiple of `N`.  This is the identity
`N * factorialQueryRepeat M N = factorialQueryCount M` of `factorialQueryRepeat_spec`, read as a
constraint. -/
theorem dvd_of_exact_repeat_spec {N t Q : ℕ} (h : N * t = Q) : N ∣ Q := ⟨t, h.symm⟩

/-- A single query count `Q` that admits exact equal repetition from every arity `0 < N ≤ M` is a
common multiple of `1, …, M`.  `factorialQueryCount M = M !` is one such choice; the least is
`Nat.lcm (1, …, M)`, which is still super-polynomial in `M`. -/
theorem dvd_of_forall_exact_repeat {M Q : ℕ}
    (h : ∀ N, 0 < N → N ≤ M → ∃ t, N * t = Q) {N : ℕ} (hN : 0 < N) (hNM : N ≤ M) :
    N ∣ Q := by
  obtain ⟨t, ht⟩ := h N hN hNM
  exact dvd_of_exact_repeat_spec ht

/-! ### 1. The padded query count and its block decomposition -/

/-- The common query count of the balanced padding: `L` reads for each of the `M` slots of the
upper bound. -/
def balancedQueryCount (M L : ℕ) : ℕ := M * L

@[simp]
theorem balancedQueryCount_eq (M L : ℕ) : balancedQueryCount M L = M * L := rfl

/-- Number of full copies each of the `N` genuine local slots receives. -/
def balancedQueryRepeat (M L N : ℕ) : ℕ := balancedQueryCount M L / N

/-- Number of leftover reads; all of them are pointed at the first genuine slot. -/
def balancedQueryRemainder (M L N : ℕ) : ℕ := balancedQueryCount M L % N

/-- The block decomposition of the padded query count `N·t + s = M·L`.  Unlike
`factorialQueryRepeat_spec` it needs no divisibility. -/
theorem balancedQuery_spec (M L N : ℕ) :
    N * balancedQueryRepeat M L N + balancedQueryRemainder M L N = balancedQueryCount M L :=
  Nat.div_add_mod _ _

theorem balancedQueryRemainder_lt {N : ℕ} (M L : ℕ) (hN : 0 < N) :
    balancedQueryRemainder M L N < N :=
  Nat.mod_lt _ hN

/-- Each genuine slot is read at least `L` times. -/
theorem le_balancedQueryRepeat {M L N : ℕ} (hM : 0 < M) (hN : 0 < N) (hNM : N ≤ M) :
    L ≤ balancedQueryRepeat M L N := by
  have hML : balancedQueryCount M L / M = L := by
    simpa [balancedQueryCount] using Nat.mul_div_cancel_left L hM
  have hmono : balancedQueryCount M L / M ≤ balancedQueryCount M L / N :=
    Nat.div_le_div_left hNM hN
  rw [hML] at hmono
  exact hmono

theorem balancedQueryCount_pos {M L : ℕ} (hM : 0 < M) (hL : 0 < L) :
    0 < balancedQueryCount M L :=
  Nat.mul_pos hM hL

/-! ### 2. The balanced padding of a local word -/

/-- The balanced padding of a length-`N` local word to length `N * t + s`: `t` copies of every
genuine coordinate, then `s` extra copies of coordinate `0`.  Contrast `repeatQueryWord`, which
must have `s = 0` and therefore forces `N ∣ Q`. -/
def balancedQueryWord {N t s : ℕ} {Alphabet : Type*} (hN : 0 < N)
    (w : Fin N → Alphabet) : Fin (N * t + s) → Alphabet :=
  Fin.append (repeatQueryWord (t := t) w) (fun _ : Fin s => w ⟨0, hN⟩)

/-- The genuine slot that padded read `q` looks at: the first `N * t` reads run through
`finProdFinEquiv` as in `repeatQueryWord`, and each of the `s` leftover reads looks at slot `0`.
Every padded read is a genuine read; this keeps the relative distance from being diluted, and it
is what the `query` field of a `QueryPCPVerifier` needs. -/
def balancedQuerySlot {N t s : ℕ} (hN : 0 < N) : Fin (N * t + s) → Fin N :=
  Fin.append (fun q : Fin (N * t) => (finProdFinEquiv.symm q).1) (fun _ : Fin s => ⟨0, hN⟩)

@[simp]
theorem balancedQuerySlot_castAdd {N t s : ℕ} (hN : 0 < N) (q : Fin (N * t)) :
    balancedQuerySlot (t := t) (s := s) hN (Fin.castAdd s q) = (finProdFinEquiv.symm q).1 := by
  simp [balancedQuerySlot]

@[simp]
theorem balancedQuerySlot_natAdd {N t s : ℕ} (hN : 0 < N) (q : Fin s) :
    balancedQuerySlot (t := t) (s := s) hN (Fin.natAdd (N * t) q) = ⟨0, hN⟩ := by
  simp [balancedQuerySlot]

/-- The balanced padding is a reindexing: it is the original word precomposed with
`balancedQuerySlot`.  A verifier's `query` and `localView` factor in this form. -/
theorem balancedQueryWord_eq_comp {N t s : ℕ} {Alphabet : Type*} (hN : 0 < N)
    (w : Fin N → Alphabet) :
    balancedQueryWord (t := t) (s := s) hN w =
      fun q => w (balancedQuerySlot (t := t) (s := s) hN q) := by
  funext q
  refine Fin.addCases (fun q => ?_) (fun q => ?_) q
  · simp [balancedQueryWord, repeatQueryWord]
  · simp [balancedQueryWord]

theorem hammingDistance_eq_sum {n : ℕ} {Alphabet : Type*} [DecidableEq Alphabet]
    (u v : Fin n → Alphabet) :
    PCP.RobustLTC.hammingDistance u v = ∑ q : Fin n, if u q ≠ v q then 1 else 0 := by
  classical
  simp [PCP.RobustLTC.hammingDistance, Finset.card_filter]

/-- **Exact Hamming accounting for the balanced padding.**  The repeated block contributes `t`
copies of the original distance; the `s` leftover reads contribute either `0` or `s`. -/
theorem hammingDistance_balancedQueryWord
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (w₁ w₂ : Fin N → Alphabet) :
    PCP.RobustLTC.hammingDistance (balancedQueryWord (t := t) (s := s) hN w₁)
        (balancedQueryWord (t := t) (s := s) hN w₂) =
      t * PCP.RobustLTC.hammingDistance w₁ w₂ +
        (if w₁ ⟨0, hN⟩ ≠ w₂ ⟨0, hN⟩ then s else 0) := by
  classical
  rw [hammingDistance_eq_sum, Fin.sum_univ_add]
  simp only [balancedQueryWord, Fin.append_left, Fin.append_right]
  rw [← hammingDistance_eq_sum, hammingDistance_repeatQueryWord]
  simp [Finset.sum_const]

theorem hammingDistance_balancedQueryWord_le
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (w₁ w₂ : Fin N → Alphabet) :
    PCP.RobustLTC.hammingDistance (balancedQueryWord (t := t) (s := s) hN w₁)
        (balancedQueryWord (t := t) (s := s) hN w₂) ≤
      t * PCP.RobustLTC.hammingDistance w₁ w₂ + s := by
  rw [hammingDistance_balancedQueryWord]
  split <;> omega

theorem le_hammingDistance_balancedQueryWord
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (w₁ w₂ : Fin N → Alphabet) :
    t * PCP.RobustLTC.hammingDistance w₁ w₂ ≤
      PCP.RobustLTC.hammingDistance (balancedQueryWord (t := t) (s := s) hN w₁)
        (balancedQueryWord (t := t) (s := s) hN w₂) := by
  rw [hammingDistance_balancedQueryWord]
  split <;> omega

theorem hammingDistance_le_card {N : ℕ} {Alphabet : Type*} [DecidableEq Alphabet]
    (w₁ w₂ : Fin N → Alphabet) :
    PCP.RobustLTC.hammingDistance w₁ w₂ ≤ N := by
  classical
  have := Finset.card_filter_le (Finset.univ : Finset (Fin N)) (fun i => w₁ i ≠ w₂ i)
  simpa [PCP.RobustLTC.hammingDistance] using this

/-! ### 3. The `s / Q` distortion of the relative distance -/

/-- Upper half of the arithmetic: `D ≤ t·d + s` forces `D/Q − d/N ≤ s/Q`, where `Q = N·t + s`. -/
theorem balanced_div_sub_div_le_of_le {N t s d D : ℝ}
    (hN : 0 < N) (hQ : 0 < N * t + s) (hs : 0 ≤ s) (hd : 0 ≤ d)
    (hhi : D ≤ t * d + s) :
    D / (N * t + s) - d / N ≤ s / (N * t + s) := by
  have hkey : D * ((N * t + s) * N) ≤ (s * N + (N * t + s) * d) * (N * t + s) := by
    have hinner : D * N ≤ s * N + (N * t + s) * d := by nlinarith
    nlinarith
  rw [sub_le_iff_le_add, div_add_div _ _ (ne_of_gt hQ) (ne_of_gt hN),
    div_le_div_iff₀ hQ (by positivity)]
  exact hkey

/-- Lower half of the arithmetic: `t·d ≤ D` and `d ≤ N` force `d/N − D/Q ≤ s/Q`, where
`Q = N·t + s`. -/
theorem balanced_div_sub_div_le_of_ge {N t s d D : ℝ}
    (hN : 0 < N) (hQ : 0 < N * t + s) (hs : 0 ≤ s) (hdN : d ≤ N)
    (hlo : t * d ≤ D) :
    d / N - D / (N * t + s) ≤ s / (N * t + s) := by
  have hkey : d * ((N * t + s) * (N * t + s)) ≤ (s + D) * N * (N * t + s) := by
    have hinner : d * (N * t + s) ≤ (s + D) * N := by nlinarith
    nlinarith
  rw [sub_le_iff_le_add, ← add_div, div_le_div_iff₀ hN hQ]
  nlinarith

/-- **The balanced padding distorts the relative distance by at most `s / Q`.** -/
theorem relativeDistance_balancedQueryWord_abs_sub_le
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (hQ : 0 < N * t + s) (w₁ w₂ : Fin N → Alphabet) :
    |PCP.RobustLTC.relativeDistance (balancedQueryWord (t := t) (s := s) hN w₁)
        (balancedQueryWord (t := t) (s := s) hN w₂) -
      PCP.RobustLTC.relativeDistance w₁ w₂| ≤ (s : ℝ) / ((N : ℝ) * t + s) := by
  classical
  set d : ℕ := PCP.RobustLTC.hammingDistance w₁ w₂ with hd
  set D : ℕ := PCP.RobustLTC.hammingDistance (balancedQueryWord (t := t) (s := s) hN w₁)
    (balancedQueryWord (t := t) (s := s) hN w₂) with hD
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  have hQR : (0 : ℝ) < (N : ℝ) * t + s := by exact_mod_cast hQ
  have hlo : ((t : ℝ)) * d ≤ D := by
    have := le_hammingDistance_balancedQueryWord (t := t) (s := s) hN w₁ w₂
    exact_mod_cast this
  have hhi : (D : ℝ) ≤ (t : ℝ) * d + s := by
    have := hammingDistance_balancedQueryWord_le (t := t) (s := s) hN w₁ w₂
    exact_mod_cast this
  have hdN : (d : ℝ) ≤ (N : ℝ) := by
    have := hammingDistance_le_card w₁ w₂
    exact_mod_cast this
  have hrel₁ : PCP.RobustLTC.relativeDistance (balancedQueryWord (t := t) (s := s) hN w₁)
      (balancedQueryWord (t := t) (s := s) hN w₂) = (D : ℝ) / ((N : ℝ) * t + s) := by
    rw [PCP.RobustLTC.relativeDistance, ← hD]
    norm_num [Fintype.card_fin]
  have hrel₂ : PCP.RobustLTC.relativeDistance w₁ w₂ = (d : ℝ) / (N : ℝ) := by
    rw [PCP.RobustLTC.relativeDistance, ← hd]
    simp
  rw [hrel₁, hrel₂, abs_le]
  refine ⟨?_, ?_⟩
  · have := balanced_div_sub_div_le_of_ge (N := (N : ℝ)) (t := (t : ℝ)) (s := (s : ℝ))
      (d := (d : ℝ)) (D := (D : ℝ)) hNR hQR (by positivity) hdN hlo
    linarith
  · exact balanced_div_sub_div_le_of_le (N := (N : ℝ)) (t := (t : ℝ)) (s := (s : ℝ))
      (d := (d : ℝ)) (D := (D : ℝ)) hNR hQR (by positivity) (by positivity) hhi

/-! ### 4. Transfer to `distanceToCode` -/

/-- The balanced padding of a code: the image of `C` under `balancedQueryWord`. -/
def balancedQueryCode {N t s : ℕ} {Alphabet : Type*} (hN : 0 < N)
    (C : Set (Fin N → Alphabet)) : Set (Fin (N * t + s) → Alphabet) :=
  {v | ∃ c ∈ C, v = balancedQueryWord (t := t) (s := s) hN c}

theorem balancedQueryCode_mem {N t s : ℕ} {Alphabet : Type*} (hN : 0 < N)
    {C : Set (Fin N → Alphabet)} {c : Fin N → Alphabet} (hc : c ∈ C) :
    balancedQueryWord (t := t) (s := s) hN c ∈ balancedQueryCode (t := t) (s := s) hN C :=
  ⟨c, hc, rfl⟩

theorem exists_distanceToCode_eq_relativeDistance
    {N : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    ∃ c ∈ C, PCP.RobustLTC.distanceToCode C w = PCP.RobustLTC.relativeDistance w c := by
  classical
  have hS : (Finset.univ.filter (fun c : Fin N → Alphabet => c ∈ C)).Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨c, by simp [hc]⟩
  unfold PCP.RobustLTC.distanceToCode
  dsimp
  rw [dite_eq_left hS]
  obtain ⟨c, hcS, hmin⟩ :=
    Finset.exists_mem_eq_inf' hS
      (fun c : Fin N → Alphabet => PCP.RobustLTC.relativeDistance w c)
  exact ⟨c, (Finset.mem_filter.mp hcS).2, hmin⟩

/-- Padding cannot move the local view much *closer* to the accepting set. -/
theorem distanceToCode_balancedQueryCode_le
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (hQ : 0 < N * t + s)
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    PCP.RobustLTC.distanceToCode (balancedQueryCode (t := t) (s := s) hN C)
        (balancedQueryWord (t := t) (s := s) hN w) ≤
      PCP.RobustLTC.distanceToCode C w + (s : ℝ) / ((N : ℝ) * t + s) := by
  classical
  obtain ⟨c₀, hc₀, hmin₀⟩ := exists_distanceToCode_eq_relativeDistance hC w
  have hstep := PCP.RobustLTC.distanceToCode_le
    (C := balancedQueryCode (t := t) (s := s) hN C)
    (r := balancedQueryWord (t := t) (s := s) hN w)
    (balancedQueryCode_mem (t := t) (s := s) hN hc₀)
  have habs := relativeDistance_balancedQueryWord_abs_sub_le (t := t) (s := s) hN hQ w c₀
  have hle := (abs_le.mp habs).2
  rw [hmin₀]
  linarith

/-- Padding cannot move the local view much *further* from the accepting set. -/
theorem le_distanceToCode_balancedQueryCode
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (hQ : 0 < N * t + s)
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    PCP.RobustLTC.distanceToCode C w ≤
      PCP.RobustLTC.distanceToCode (balancedQueryCode (t := t) (s := s) hN C)
        (balancedQueryWord (t := t) (s := s) hN w) + (s : ℝ) / ((N : ℝ) * t + s) := by
  classical
  set T : Finset (Fin (N * t + s) → Alphabet) :=
    Finset.univ.filter (fun v => v ∈ balancedQueryCode (t := t) (s := s) hN C) with hT
  have hTne : T.Nonempty := by
    obtain ⟨c, hc⟩ := hC
    exact ⟨balancedQueryWord (t := t) (s := s) hN c, by
      simp [hT, balancedQueryCode_mem (t := t) (s := s) hN hc]⟩
  have hval : PCP.RobustLTC.distanceToCode (balancedQueryCode (t := t) (s := s) hN C)
      (balancedQueryWord (t := t) (s := s) hN w) =
      T.inf' hTne (fun v => PCP.RobustLTC.relativeDistance
        (balancedQueryWord (t := t) (s := s) hN w) v) := by
    unfold PCP.RobustLTC.distanceToCode
    dsimp
    rw [dite_eq_left hTne]
  rw [hval, ← sub_le_iff_le_add]
  apply Finset.le_inf' hTne
  intro v hv
  have hvCode : v ∈ balancedQueryCode (t := t) (s := s) hN C := (Finset.mem_filter.mp hv).2
  obtain ⟨c, hc, rfl⟩ := hvCode
  have habs := relativeDistance_balancedQueryWord_abs_sub_le (t := t) (s := s) hN hQ w c
  have hle := (abs_le.mp habs).1
  have hbase := PCP.RobustLTC.distanceToCode_le (C := C) (r := w) hc
  linarith

/-- **The padded distance-to-accepting-set is within `s / Q` of the genuine one.** -/
theorem distanceToCode_balancedQueryCode_abs_sub_le
    {N t s : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (hQ : 0 < N * t + s)
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    |PCP.RobustLTC.distanceToCode (balancedQueryCode (t := t) (s := s) hN C)
        (balancedQueryWord (t := t) (s := s) hN w) -
      PCP.RobustLTC.distanceToCode C w| ≤ (s : ℝ) / ((N : ℝ) * t + s) := by
  rw [abs_le]
  refine ⟨?_, ?_⟩
  · have := le_distanceToCode_balancedQueryCode (t := t) (s := s) hN hQ hC w
    linarith
  · have := distanceToCode_balancedQueryCode_le (t := t) (s := s) hN hQ hC w
    linarith

/-! ### 5. The padding at the fixed count `M * L` -/

/-- The bound of `distanceToCode_balancedQueryCode_abs_sub_le` for the padded word indexed by
`Fin Q`, where `N * t + s = Q` is given as an equation rather than definitionally.  A
`QueryPCPVerifier` with `queryCount = Q` needs this form. -/
theorem balancedQueryCode_cast_distanceToCode_abs_sub_le
    {N t s Q : ℕ} {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    (hN : 0 < N) (hQpos : 0 < N * t + s) (hQ : N * t + s = Q)
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    |PCP.RobustLTC.distanceToCode
        {v : Fin Q → Alphabet | ∃ c ∈ C, v =
          fun q => balancedQueryWord (t := t) (s := s) hN c (Fin.cast hQ.symm q)}
        (fun q => balancedQueryWord (t := t) (s := s) hN w (Fin.cast hQ.symm q)) -
      PCP.RobustLTC.distanceToCode C w| ≤ (s : ℝ) / ((N : ℝ) * t + s) := by
  subst Q
  simpa [balancedQueryCode] using
    distanceToCode_balancedQueryCode_abs_sub_le (t := t) (s := s) hN hQpos hC w

theorem balancedQueryRemainder_div_le
    {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N) (hNM : N ≤ M) :
    (balancedQueryRemainder M L N : ℝ) /
        ((N : ℝ) * balancedQueryRepeat M L N + balancedQueryRemainder M L N) ≤ 1 / (L : ℝ) := by
  have hQ : (N : ℝ) * balancedQueryRepeat M L N + balancedQueryRemainder M L N =
      ((M * L : ℕ) : ℝ) := by
    have := balancedQuery_spec M L N
    exact_mod_cast congrArg (fun k : ℕ => (k : ℝ)) this
  have hsM : balancedQueryRemainder M L N < M :=
    lt_of_lt_of_le (balancedQueryRemainder_lt M L hN) hNM
  have hsR : (balancedQueryRemainder M L N : ℝ) ≤ (M : ℝ) := by
    exact_mod_cast hsM.le
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
  have hLR : (0 : ℝ) < (L : ℝ) := by exact_mod_cast hL
  rw [hQ]
  push_cast
  rw [div_le_div_iff₀ (by positivity) hLR]
  nlinarith

/-- **Arity uniformization without a factorial.**

Every local word of arity `0 < N ≤ M` is padded to the fixed query count
`balancedQueryCount M L = M * L`, and its distance to the accepting set changes by at most `1 / L`.
This replaces `factorialQueryRepeat_spec` and `repeatedQueryCode_distanceToCode`: the common count
is `M * L` rather than `M !`, at the price of an additive `1/L` in the robustness parameter. -/
theorem balancedQueryCount_distanceToCode_abs_sub_le
    {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N) (hNM : N ≤ M)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    |PCP.RobustLTC.distanceToCode
        {v : Fin (balancedQueryCount M L) → Alphabet | ∃ c ∈ C, v =
          fun q => balancedQueryWord (t := balancedQueryRepeat M L N)
            (s := balancedQueryRemainder M L N) hN c
            (Fin.cast (balancedQuery_spec M L N).symm q)}
        (fun q => balancedQueryWord (t := balancedQueryRepeat M L N)
          (s := balancedQueryRemainder M L N) hN w
          (Fin.cast (balancedQuery_spec M L N).symm q)) -
      PCP.RobustLTC.distanceToCode C w| ≤ 1 / (L : ℝ) := by
  have hQpos : 0 < N * balancedQueryRepeat M L N + balancedQueryRemainder M L N := by
    rw [balancedQuery_spec]
    exact balancedQueryCount_pos hM hL
  refine le_trans
    (balancedQueryCode_cast_distanceToCode_abs_sub_le hN hQpos (balancedQuery_spec M L N) hC w) ?_
  exact balancedQueryRemainder_div_le hM hL hN hNM

/-! ### 5b. The slot map at the fixed count `M * L` -/

/-- The genuine slot read by query `q : Fin (balancedQueryCount M L)`.  It replaces the slot map
`fun q => (finProdFinEquiv.symm (Fin.cast (factorialQueryRepeat_spec …).symm q)).1` of exact
repetition. -/
def balancedQueryCountSlot (M L : ℕ) {N : ℕ} (hN : 0 < N) :
    Fin (balancedQueryCount M L) → Fin N := fun q =>
  balancedQuerySlot (t := balancedQueryRepeat M L N) (s := balancedQueryRemainder M L N) hN
    (Fin.cast (balancedQuery_spec M L N).symm q)

theorem balancedQueryWord_cast_eq_comp {M L N : ℕ} {Alphabet : Type*} (hN : 0 < N)
    (w : Fin N → Alphabet) :
    (fun q : Fin (balancedQueryCount M L) =>
        balancedQueryWord (t := balancedQueryRepeat M L N)
          (s := balancedQueryRemainder M L N) hN w
          (Fin.cast (balancedQuery_spec M L N).symm q)) =
      fun q => w (balancedQueryCountSlot M L hN q) := by
  funext q
  rw [balancedQueryWord_eq_comp]
  rfl

/-- **Arity uniformization without a factorial, slot-map form.**

The word `fun q => w (balancedQueryCountSlot M L hN q)` at the fixed query count `M * L` is within
`1 / L` of the genuine local word `w` in distance to the accepting set, for every arity
`0 < N ≤ M`; the accepting set on the left is the image of `C` under the same slot map.  The
general-window verifier uses this form. -/
theorem balancedQueryCountSlot_distanceToCode_abs_sub_le
    {M L N : ℕ} (hM : 0 < M) (hL : 0 < L) (hN : 0 < N) (hNM : N ≤ M)
    {Alphabet : Type*} [Fintype Alphabet] [DecidableEq Alphabet]
    {C : Set (Fin N → Alphabet)} (hC : C.Nonempty) (w : Fin N → Alphabet) :
    |PCP.RobustLTC.distanceToCode
        {v : Fin (balancedQueryCount M L) → Alphabet |
          ∃ c ∈ C, v = fun q => c (balancedQueryCountSlot M L hN q)}
        (fun q => w (balancedQueryCountSlot M L hN q)) -
      PCP.RobustLTC.distanceToCode C w| ≤ 1 / (L : ℝ) := by
  have h := balancedQueryCount_distanceToCode_abs_sub_le hM hL hN hNM hC w
  rw [balancedQueryWord_cast_eq_comp (M := M) (L := L) hN w] at h
  simpa only [balancedQueryWord_cast_eq_comp (M := M) (L := L) hN] using h

/-! ### 6. The query count is polynomial, not factorial -/

/-- Comparison with `factorialQueryCount`: the padded count `M * L` is below `M !` when
`L < (M-1)!`.  Since `L = ⌈1/ε⌉` does not depend on `M`, this holds for all large `M`, and the
ratio is `M!/(M·L) = (M-1)!/L`. -/
theorem balancedQueryCount_lt_factorialQueryCount
    {M L : ℕ} (hM : 0 < M) (hL : L < Nat.factorial (M - 1)) :
    balancedQueryCount M L < factorialQueryCount M := by
  have hfac : Nat.factorial M = M * Nat.factorial (M - 1) := by
    obtain ⟨k, rfl⟩ : ∃ k, M = k + 1 := ⟨M - 1, by omega⟩
    simp [Nat.factorial_succ]
  rw [balancedQueryCount, factorialQueryCount, hfac]
  exact Nat.mul_lt_mul_of_le_of_lt le_rfl hL hM

end

end
end PCP.BGHSV04
