import Grassmann.NonExpanding.Level2.Main

/-!
# Appendix C of Dinur–Khot–Kindler–Minzer–Safra: proof of Theorem 3.6

Appendix C of Dinur–Khot–Kindler–Minzer–Safra, *On Non-Optimally Expanding Sets in Grassmann
Graphs* (ECCC TR17-094), constructs the matching example promised by Theorem 3.6: a set `S`
of density `Θ(δ)` that carries `Ω(δ²)` weight on level one and is still
`(1, c₃2^{-ℓ/2})`-pseudorandom.

**The construction.**  Let `{X_u}_{u ∈ V \ {0}}` be independent uniform `±1`
variables and put

`g[L] = (2^ℓ - 1)^{-1/2} · ∑_{u ∈ L \ {0}} X_u`,   `S = {L : g[L] ≥ τ}`,

with the threshold `τ` chosen so that `δ ≤ Pr_L[g[L] ≥ τ] ≤ 2δ`.  Three propositions then
estimate the resulting densities:

* **Proposition C.1**: a fourth-moment bound giving `μ(S) = μ + O(2^{-ℓ})` with
  probability `1 - O(2^{10ℓ-2k})`, plus the same for every zoom-out, by a union
  bound over hyperplanes.
* **Proposition C.2**: `E[μ(S_v) | X_v = 1] - μ ≤ O(2^{-ℓ/2})`, the upper bound
  that gives pseudorandomness.
* **Proposition C.3**: `E[μ(S_v) | X_v = 1] - μ ≥ Ω(2^{-ℓ/2}δ)`, the matching
  lower bound that gives the level-one weight.

All three are proved here, together with the whole construction.  The proofs differ from the
paper's in four places.

* *No Gaussian approximation.*  The paper justifies the threshold by saying `g[L]` "is close
  to a standard Gaussian random variable" and leaves it at that; nothing that
  strong is needed.  For a fixed `L`, `g[L]` is a normalized sum of `n = 2^ℓ - 1`
  independent signs, so `Pr[g[L] ≥ τ]` runs over the upper tails of `Binomial(n, 1/2)`,
  which decrease from `1` to `0` in steps `C(n,j)/2^n ≤ C(n, ⌊n/2⌋)/2^n ≤ (n+1)^{-1/2}`
  (`choose_middle_div_le`, from the elementary `sq_choose_middle_mul_le`).  Once
  `2^ℓ ≳ δ^{-2}` the tail cannot step over the window `[δ, 2δ]`, so some threshold lands in
  it (`exists_binTail_mem`).
* *No measure theory.*  The sign space is the finite type `V → Bool` with `Probability.avg`.
* *The fourth-moment method is abstracted once* (`card_relNoIsolated_le`,
  `avg_sum_pow_four_le`, `card_filter_dev_le`) and instantiated three times: globally
  (`prop_C1`), on the star of `v` (`card_filter_star_dev_le`) and on a hyperplane slice
  (`card_filter_out_dev_le`).  The paper redoes the argument each time.
* *Propositions C.2 and C.3 are exact*: the zoom-in shift is *exactly* half an atom of the
  binomial (`binTail_sub_succ_left`), which gives both the `O(2^{-ℓ/2})` upper bound and the
  `Ω(2^{-ℓ/2}δ)` lower bound with no estimate in between.  And the level-one weight is
  bounded below *pointwise* (`levelOne_avg_ge_of_good`), so no second-moment argument is
  needed.

`appendixC_engine` is the assembled statement; `theorem36` in
`Grassmann.NonExpanding.MainStatements` is proved from it.  See errata **E78** for the density
clause, which as printed is unsatisfiable.
-/

noncomputable section

namespace Grassmann.NonExpanding

open scoped BigOperators

open Boolean Boolean

universe u


/-- `C(2m,m)²·(2m+1) ≤ 16^m`, i.e. `C(2m,m) ≤ 4^m/√(2m+1)`. -/
theorem sq_centralBinom_mul_le : ∀ m : ℕ,
    (Nat.centralBinom m) ^ 2 * (2 * m + 1) ≤ 16 ^ m
  | 0 => by norm_num
  | (m + 1) => by
    have ih := sq_centralBinom_mul_le m
    have key : (m + 1) * Nat.centralBinom (m + 1) = 2 * (2 * m + 1) * Nat.centralBinom m :=
      Nat.succ_mul_centralBinom_succ m
    have hpos : 0 < (m + 1) ^ 2 := by positivity
    refine Nat.le_of_mul_le_mul_left ?_ hpos
    have hexp : (m + 1) ^ 2 * ((Nat.centralBinom (m + 1)) ^ 2 * (2 * (m + 1) + 1))
        = ((m + 1) * Nat.centralBinom (m + 1)) ^ 2 * (2 * m + 3) := by ring
    rw [hexp, key]
    have hexp2 : (2 * (2 * m + 1) * Nat.centralBinom m) ^ 2 * (2 * m + 3)
        = (4 * (2 * m + 1) * (2 * m + 3)) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1)) := by
      ring
    rw [hexp2]
    have h1 : (4 * (2 * m + 1) * (2 * m + 3)) * ((Nat.centralBinom m) ^ 2 * (2 * m + 1))
        ≤ (4 * (2 * m + 1) * (2 * m + 3)) * 16 ^ m :=
      Nat.mul_le_mul_left _ ih
    refine le_trans h1 ?_
    have h2 : 4 * (2 * m + 1) * (2 * m + 3) ≤ 16 * (m + 1) ^ 2 := by nlinarith
    calc (4 * (2 * m + 1) * (2 * m + 3)) * 16 ^ m
        ≤ (16 * (m + 1) ^ 2) * 16 ^ m := Nat.mul_le_mul_right _ h2
      _ = (m + 1) ^ 2 * 16 ^ (m + 1) := by ring

/-- `C(n, ⌊n/2⌋)²·(n+1) ≤ 4^n`: every atom of `Binomial(n, 1/2)` is at most
`(n+1)^{-1/2}`.  This is all Appendix C needs of the paper's assertion that `g[L]` is
"close to a standard Gaussian". -/
theorem sq_choose_middle_mul_le (n : ℕ) : (n.choose (n / 2)) ^ 2 * (n + 1) ≤ 4 ^ n := by
  rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
  · subst hm
    have hm2 : (m + m) / 2 = m := by omega
    have hc : (m + m).choose ((m + m) / 2) = Nat.centralBinom m := by
      rw [hm2, Nat.centralBinom_eq_two_mul_choose]
      congr 1
      omega
    rw [hc]
    have h := sq_centralBinom_mul_le m
    calc Nat.centralBinom m ^ 2 * (m + m + 1)
        = Nat.centralBinom m ^ 2 * (2 * m + 1) := by ring_nf
      _ ≤ 16 ^ m := h
      _ = 4 ^ (m + m) := by rw [show (16 : ℕ) = 4 ^ 2 from by norm_num, ← pow_mul]; ring_nf
  · subst hm
    have hm2 : (2 * m + 1) / 2 = m := by omega
    -- `2·C(2m+1, m) = C(2m+2, m+1) = centralBinom (m+1)`
    have hstep : Nat.centralBinom (m + 1) = 2 * ((2 * m + 1).choose m) := by
      have h1 : Nat.centralBinom (m + 1) = (2 * m + 2).choose (m + 1) := by
        rw [Nat.centralBinom_eq_two_mul_choose]
        congr 1
      have h2 : (2 * m + 2).choose (m + 1) = (2 * m + 1).choose m + (2 * m + 1).choose (m + 1) :=
        Nat.choose_succ_succ (2 * m + 1) m
      have h3 : (2 * m + 1).choose (m + 1) = (2 * m + 1).choose m := by
        have := Nat.choose_symm (n := 2 * m + 1) (k := m + 1) (by omega)
        rw [show 2 * m + 1 - (m + 1) = m from by omega] at this
        exact this.symm
      rw [h1, h2, h3]
      ring
    have hmain := sq_centralBinom_mul_le (m + 1)
    rw [hstep] at hmain
    -- `4·C(2m+1,m)²·(2m+3) ≤ 16^{m+1}`, so `C(2m+1,m)²·(2m+2) ≤ 4^{2m+1}`
    rw [hm2]
    have h4 : 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 3)) ≤ 16 ^ (m + 1) := by
      calc 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 3))
          = (2 * (2 * m + 1).choose m) ^ 2 * (2 * (m + 1) + 1) := by ring
        _ ≤ 16 ^ (m + 1) := hmain
    have h5 : 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1))
        ≤ 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 3)) := by
      refine Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ ?_)
      omega
    have h6 : 4 * ((2 * m + 1).choose m ^ 2 * (2 * m + 1 + 1)) ≤ 16 ^ (m + 1) :=
      le_trans h5 h4
    have h7 : (16 : ℕ) ^ (m + 1) = 4 * 4 ^ (2 * m + 1) := by
      rw [show (16 : ℕ) = 4 ^ 2 from by norm_num, ← pow_mul]
      ring_nf
    rw [h7] at h6
    exact Nat.le_of_mul_le_mul_left h6 (by norm_num)

/-- Every atom of `Binomial(n, 1/2)` is at most `(n+1)^{-1/2}`. -/
theorem choose_middle_div_le (n : ℕ) :
    (n.choose (n / 2) : ℝ) / 2 ^ n ≤ 1 / Real.sqrt (n + 1) := by
  have hnat := sq_choose_middle_mul_le n
  have hcast : ((n.choose (n / 2) : ℝ)) ^ 2 * ((n : ℝ) + 1) ≤ (2 ^ n : ℝ) ^ 2 := by
    have h : (((n.choose (n / 2)) ^ 2 * (n + 1) : ℕ) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by
      exact_mod_cast hnat
    push_cast at h
    calc ((n.choose (n / 2) : ℝ)) ^ 2 * ((n : ℝ) + 1) ≤ (4 : ℝ) ^ n := h
      _ = (2 ^ n : ℝ) ^ 2 := by rw [← pow_mul, show (4:ℝ) = 2 ^ 2 from by norm_num, ← pow_mul]; ring_nf
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hsq : ((n.choose (n / 2) : ℝ) / 2 ^ n) ^ 2 ≤ 1 / ((n : ℝ) + 1) := by
    rw [div_pow, div_le_div_iff₀ (by positivity) hn1]
    nlinarith [hcast]
  have hsr : Real.sqrt ((n : ℝ) + 1) > 0 := Real.sqrt_pos.mpr hn1
  rw [div_le_div_iff₀ (by positivity) hsr] at *
  · nlinarith [hsq, hsr, Real.sq_sqrt hn1.le, Real.sqrt_nonneg ((n : ℝ) + 1),
      div_nonneg (Nat.cast_nonneg (n.choose (n / 2)) : (0:ℝ) ≤ _) h2n.le]

/-- The upper tail of `Binomial(n, 1/2)`: `binTail n j = 2^{-n}·∑_{i ≥ j} C(n,i)`. -/
noncomputable def binTail (n j : ℕ) : ℝ :=
  (∑ i ∈ Finset.Ico j (n + 1), (n.choose i : ℝ)) / 2 ^ n

/-- The full tail is all of the mass: `binTail n 0 = 1`. -/
theorem binTail_zero (n : ℕ) : binTail n 0 = 1 := by
  unfold binTail
  rw [show Finset.Ico 0 (n + 1) = Finset.range (n + 1) from by rw [Finset.range_eq_Ico]]
  have h : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = ((2 : ℕ) ^ n : ℕ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  rw [h]
  push_cast
  field_simp

/-- Past `n` the tail is empty. -/
theorem binTail_eq_zero (n j : ℕ) (h : n < j) : binTail n j = 0 := by
  unfold binTail
  rw [Finset.Ico_eq_empty (by omega), Finset.sum_empty, zero_div]

/-- Peeling one atom off the tail.  This is the recurrence the threshold search steps
along, and `le_two_mul_binTail_succ_left` is what keeps the step small. -/
theorem binTail_succ (n j : ℕ) (hj : j ≤ n) :
    binTail n j = (n.choose j : ℝ) / 2 ^ n + binTail n (j + 1) := by
  unfold binTail
  rw [Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun i => (n.choose i : ℝ)), add_div]

/-- Binomial tails are non-negative. -/
theorem binTail_nonneg (n j : ℕ) : 0 ≤ binTail n j := by
  unfold binTail
  positivity

/-- **The threshold of Appendix C exists**, and elementarily: since every atom of
`Binomial(n, 1/2)` is at most `δ`, the upper tail — which starts at `1` and ends at `0` —
cannot step over the window `[δ, 2δ]`.  This is what the paper gets from `g[L]` being
"close to a standard Gaussian". -/
theorem exists_binTail_mem {n : ℕ} {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1)
    (hatom : (n.choose (n / 2) : ℝ) / 2 ^ n ≤ δ) :
    ∃ j : ℕ, δ ≤ binTail n j ∧ binTail n j ≤ 2 * δ := by
  classical
  set T : Finset ℕ := (Finset.range (n + 2)).filter (fun j => δ ≤ binTail n j) with hT
  have h0 : 0 ∈ T := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), ?_⟩
    rw [binTail_zero]
    exact hδ1
  have hTne : T.Nonempty := ⟨0, h0⟩
  set j : ℕ := T.max' hTne with hjdef
  have hjT : j ∈ T := T.max'_mem hTne
  have hjδ : δ ≤ binTail n j := (Finset.mem_filter.mp hjT).2
  have hjn : j ≤ n := by
    by_contra hcon
    rw [binTail_eq_zero n j (by omega)] at hjδ
    linarith
  have hnext : binTail n (j + 1) < δ := by
    by_contra hcon
    push Not at hcon
    have hmem : j + 1 ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), hcon⟩
    have := T.le_max' _ hmem
    omega
  refine ⟨j, hjδ, ?_⟩
  rw [binTail_succ n j hjn]
  have hatomj : (n.choose j : ℝ) / 2 ^ n ≤ δ := by
    refine le_trans ?_ hatom
    have h := Nat.choose_le_middle j n
    have hc : ((n.choose j : ℕ) : ℝ) ≤ ((n.choose (n / 2) : ℕ) : ℝ) := by exact_mod_cast h
    exact div_le_div_of_nonneg_right hc (by positivity)
  linarith


/-! ### The sign space

Appendix C's randomness is a uniform assignment of `±1` to the points of `V`.  Since `V` is
finite, that is just the finite space `V → Bool` with `Probability.avg` as expectation — no measure
theory is needed.  The one structural fact the fourth-moment argument uses is independence:
functions of disjoint coordinate sets have uncorrelated averages. -/

/-- `±1` from a Boolean. -/
def sgn (b : Bool) : ℝ := if b then 1 else -1

/-- `±1` is never `0`. -/
theorem sgn_ne_zero (b : Bool) : sgn b ≠ 0 := by
  cases b <;> simp [sgn]

/-- `±1` has absolute value `1`. -/
theorem abs_sgn (b : Bool) : |sgn b| = 1 := by
  cases b <;> simp [sgn]

/-- **Independence on disjoint coordinates.**  If `f` depends only on the coordinates in `A`
and `g` only on those outside `A`, then their averages multiply. -/
theorem avg_mul_of_indep {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (f g : (ι → Bool) → ℝ)
    (hf : ∀ X Y : ι → Bool, (∀ u ∈ A, X u = Y u) → f X = f Y)
    (hg : ∀ X Y : ι → Bool, (∀ u, u ∉ A → X u = Y u) → g X = g Y) :
    Probability.avg (fun X : ι → Bool => f X * g X) = Probability.avg f * Probability.avg g := by
  classical
  set e := Equiv.piEquivPiSubtypeProd (fun u : ι => u ∈ A) (fun _ => Bool) with he
  set F : ({u : ι // u ∈ A} → Bool) → ℝ := fun a => f (e.symm (a, fun _ => false)) with hF
  set G : ({u : ι // u ∉ A} → Bool) → ℝ := fun c => g (e.symm (fun _ => false, c)) with hG
  have hsymm : ∀ (a : {u : ι // u ∈ A} → Bool) (c : {u : ι // u ∉ A} → Bool) (u : ι),
      e.symm (a, c) u = if h : u ∈ A then a ⟨u, h⟩ else c ⟨u, h⟩ := by
    intro a c u
    rfl
  have hfe : ∀ X : ι → Bool, f X = F (e X).1 := by
    intro X
    refine hf X _ ?_
    intro u hu
    rw [hsymm, dite_eq_left hu]
    rfl
  have hge : ∀ X : ι → Bool, g X = G (e X).2 := by
    intro X
    refine hg X _ ?_
    intro u hu
    rw [hsymm, dite_eq_right hu]
    rfl
  have hprod : Probability.avg (fun X : ι → Bool => f X * g X)
      = Probability.avg (fun p : (({u : ι // u ∈ A} → Bool) × ({u : ι // u ∉ A} → Bool)) =>
          F p.1 * G p.2) := by
    rw [← avg_equiv e (fun p => F p.1 * G p.2)]
    exact congrArg _ (funext fun X => by rw [hfe X, hge X])
  have hf' : Probability.avg f
      = Probability.avg (fun p : (({u : ι // u ∈ A} → Bool) × ({u : ι // u ∉ A} → Bool)) =>
          F p.1 * (fun _ => (1 : ℝ)) p.2) := by
    rw [← avg_equiv e (fun p => F p.1 * (fun _ => (1 : ℝ)) p.2)]
    exact congrArg _ (funext fun X => by rw [hfe X, mul_one])
  have hg' : Probability.avg g
      = Probability.avg (fun p : (({u : ι // u ∈ A} → Bool) × ({u : ι // u ∉ A} → Bool)) =>
          (fun _ => (1 : ℝ)) p.1 * G p.2) := by
    rw [← avg_equiv e (fun p => (fun _ => (1 : ℝ)) p.1 * G p.2)]
    exact congrArg _ (funext fun X => by rw [hge X, one_mul])
  rw [hprod, hf', hg', avg_prod_sep F G, avg_prod_sep F (fun _ : {u : ι // u ∉ A} → Bool => (1 : ℝ)),
    avg_prod_sep (fun _ : {u : ι // u ∈ A} → Bool => (1 : ℝ)) G, avg_const, avg_const]
  ring

/-! ### The binomial law of `g[L]` -/


/-- A function of the coordinates in `A` averages the same over `ι → Bool` as over
`↥A → Bool`. -/
theorem avg_restrict {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (F : (↥A → Bool) → ℝ) :
    Probability.avg (fun X : ι → Bool => F (fun i : ↥A => X i)) = Probability.avg F := by
  classical
  set e := Equiv.piEquivPiSubtypeProd (fun u : ι => u ∈ A) (fun _ => Bool) with he
  have hfe : ∀ X : ι → Bool, F (fun i : ↥A => X i) = F (e X).1 := fun _ => rfl
  have hrw : Probability.avg (fun X : ι → Bool => F (fun i : ↥A => X i))
      = Probability.avg (fun p : ((↥A → Bool) × ({u : ι // u ∉ A} → Bool)) =>
          F p.1 * (fun _ => (1 : ℝ)) p.2) := by
    rw [← avg_equiv e (fun p => F p.1 * (fun _ => (1 : ℝ)) p.2)]
    exact congrArg _ (funext fun X => by rw [hfe X, mul_one])
  rw [hrw, avg_prod_sep F (fun _ : {u : ι // u ∉ A} → Bool => (1 : ℝ)), avg_const, mul_one]

/-- Boolean functions on `α` correspond to subsets of `α` (the set of `true` values). -/
def boolFinsetEquiv {α : Type*} [Fintype α] [DecidableEq α] : (α → Bool) ≃ Finset α where
  toFun s := Finset.univ.filter (fun a => s a)
  invFun T := fun a => decide (a ∈ T)
  left_inv s := by funext a; simp
  right_inv T := by ext a; simp

/-- The number of Boolean functions with exactly `i` true values. -/
theorem card_filter_card_eq {α : Type*} [Fintype α] [DecidableEq α] (i : ℕ) :
    (Finset.univ.filter
        (fun s : α → Bool => (Finset.univ.filter (fun a => s a)).card = i)).card
      = (Fintype.card α).choose i := by
  classical
  have hbij : (Finset.univ.filter
      (fun s : α → Bool => (Finset.univ.filter (fun a => s a)).card = i)).card
      = (Finset.univ.filter (fun T : Finset α => T.card = i)).card := by
    refine Finset.card_bij (fun s _ => boolFinsetEquiv s) ?_ ?_ ?_
    · intro s hs
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs
    · intro s hs t ht hst
      exact boolFinsetEquiv.injective hst
    · intro T hT
      refine ⟨boolFinsetEquiv.symm T, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hT ⊢
        rw [show Finset.univ.filter (fun a => boolFinsetEquiv.symm T a)
            = boolFinsetEquiv (boolFinsetEquiv.symm T) from rfl,
          Equiv.apply_symm_apply]
        exact hT
      · rw [Equiv.apply_symm_apply]
  rw [hbij]
  have hpow : Finset.univ.filter (fun T : Finset α => T.card = i)
      = Finset.powersetCard i (Finset.univ : Finset α) := by
    ext T
    simp [Finset.mem_powersetCard, Finset.subset_univ]
  rw [hpow, Finset.card_powersetCard, Finset.card_univ]

/-- The average of a function of the number of `true` coordinates is the binomial average. -/
theorem avg_of_card_true {α : Type*} [Fintype α] [DecidableEq α] (φ : ℕ → ℝ) :
    Probability.avg (fun s : α → Bool => φ ((Finset.univ.filter (fun a => s a)).card))
      = (∑ i ∈ Finset.range (Fintype.card α + 1),
          ((Fintype.card α).choose i : ℝ) * φ i) / 2 ^ (Fintype.card α) := by
  classical
  set n : ℕ := Fintype.card α with hn
  have hmaps : ∀ s ∈ (Finset.univ : Finset (α → Bool)),
      (Finset.univ.filter (fun a => s a)).card ∈ Finset.range (n + 1) := by
    intro s _
    refine Finset.mem_range.mpr ?_
    have := Finset.card_filter_le (Finset.univ : Finset α) (fun a => s a)
    rw [Finset.card_univ, ← hn] at this
    omega
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps
    (fun s : α → Bool => φ ((Finset.univ.filter (fun a => s a)).card))
  have hinner : ∀ i ∈ Finset.range (n + 1),
      (∑ s ∈ (Finset.univ : Finset (α → Bool)).filter
          (fun s => (Finset.univ.filter (fun a => s a)).card = i),
          φ ((Finset.univ.filter (fun a => s a)).card))
        = ((n.choose i : ℕ) : ℝ) * φ i := by
    intro i _
    have hconst : ∀ s ∈ (Finset.univ : Finset (α → Bool)).filter
        (fun s => (Finset.univ.filter (fun a => s a)).card = i),
        φ ((Finset.univ.filter (fun a => s a)).card) = φ i := by
      intro s hs
      rw [(Finset.mem_filter.mp hs).2]
    rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]
    congr 1
    have := card_filter_card_eq (α := α) i
    rw [← hn] at this
    exact_mod_cast this
  rw [Finset.sum_congr rfl hinner] at hfib
  unfold Probability.avg
  rw [hfib]
  congr 1
  rw [Fintype.card_fun, Fintype.card_bool, ← hn]
  push_cast
  ring

/-- The upper-tail probability of the number of `true` coordinates. -/
theorem avg_indicator_card_true_ge {α : Type*} [Fintype α] [DecidableEq α] (j : ℕ) :
    Probability.avg (fun s : α → Bool =>
        if j ≤ (Finset.univ.filter (fun a => s a)).card then (1 : ℝ) else 0)
      = binTail (Fintype.card α) j := by
  classical
  set n : ℕ := Fintype.card α with hn
  rw [avg_of_card_true (α := α) (fun i => if j ≤ i then (1 : ℝ) else 0), ← hn]
  unfold binTail
  congr 1
  have hrw : ∀ i : ℕ, ((n.choose i : ℕ) : ℝ) * (if j ≤ i then (1 : ℝ) else 0)
      = if j ≤ i then ((n.choose i : ℕ) : ℝ) else 0 := by
    intro i
    split <;> ring
  rw [Finset.sum_congr rfl (fun i _ => hrw i), ← Finset.sum_filter]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
  omega

/-- Counting inside a `Finset` coerced to a subtype is the same as counting inside the
`Finset` itself. -/
theorem card_filter_coe {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (X : ι → Bool) :
    (Finset.univ.filter (fun a : ↥A => X (a : ι))).card
      = (A.filter (fun u => X u)).card := by
  classical
  refine Finset.card_bij (fun a _ => (a : ι)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨a.2, ha⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro u hu
    simp only [Finset.mem_filter] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu.2

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

open Boolean
open Classical in
/-- The nonzero points of a subspace. -/
noncomputable def nzPts (L : Submodule F2 V) : Finset V :=
  Finset.univ.filter (fun u => u ∈ L ∧ u ≠ 0)

/-- An `ℓ`-space has `2^ℓ - 1` nonzero points — the sample size the binomial tail is taken
at. -/
theorem card_nzPts {ell : ℕ} (L : GrVertex ell V) :
    (nzPts (L : Submodule F2 V)).card = 2 ^ ell - 1 := by
  classical
  have hsub : nzPts (L : Submodule F2 V)
      = (Finset.univ.filter (fun y : V => y ∈ (L : Submodule F2 V))).erase 0 := by
    unfold nzPts
    ext u
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    tauto
  have hmem : (0 : V) ∈ Finset.univ.filter (fun y : V => y ∈ (L : Submodule F2 V)) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact Submodule.zero_mem _
  rw [hsub, Finset.card_erase_of_mem hmem, card_filter_mem_space L]

/-- The probability that `L` lands in Appendix C's set is a binomial tail — the same for
every `L`, since every `ℓ`-space has `2^ℓ - 1` nonzero points. -/
theorem avg_indicator_nzPts {ell : ℕ} (L : GrVertex ell V) (j : ℕ) :
    Probability.avg (fun X : V → Bool =>
        if j ≤ ((nzPts (L : Submodule F2 V)).filter (fun u => X u)).card then (1 : ℝ) else 0)
      = binTail (2 ^ ell - 1) j := by
  classical
  set A : Finset V := nzPts (L : Submodule F2 V) with hA
  set F : (↥A → Bool) → ℝ := fun s =>
    if j ≤ (Finset.univ.filter (fun a : ↥A => s a)).card then (1 : ℝ) else 0 with hF
  have hpt : ∀ X : V → Bool,
      (if j ≤ (A.filter (fun u => X u)).card then (1 : ℝ) else 0)
        = F (fun a : ↥A => X (a : V)) := by
    intro X
    rw [hF]
    simp only
    rw [card_filter_coe A X]
  rw [congrArg Probability.avg (funext hpt), avg_restrict A F, hF]
  rw [avg_indicator_card_true_ge (α := ↥A) j, Fintype.card_coe, hA, card_nzPts L]


/-! ### Proposition C.1: the fourth-moment method -/

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

open Boolean
open Classical in
/-- Appendix C's set: the `ℓ`-spaces on which at least `j` of the `2^ℓ-1` signs are `+1`.
The paper's threshold `g[L] ≥ τ` is this with `j = ⌈(τ√(2^ℓ-1) + 2^ℓ-1)/2⌉`. -/
noncomputable def randSet (ell j : ℕ) (X : V → Bool) : Finset (GrVertex ell V) :=
  Finset.univ.filter
    (fun L => j ≤ ((nzPts (L : Submodule F2 V)).filter (fun u => X u)).card)

open Boolean
open Classical in
/-- The centred indicator of `L ∈ randSet`. -/
noncomputable def devQ (ell j : ℕ) (L : GrVertex ell V) (X : V → Bool) : ℝ :=
  (if L ∈ randSet ell j X then (1 : ℝ) else 0) - binTail (2 ^ ell - 1) j

/-- `L` lies in the random set exactly when at least `j` of its nonzero points are
selected. -/
theorem mem_randSet_iff (ell j : ℕ) (X : V → Bool) (L : GrVertex ell V) :
    L ∈ randSet ell j X
      ↔ j ≤ ((nzPts (L : Submodule F2 V)).filter (fun u => X u)).card := by
  classical
  simp [randSet]

/-- A binomial tail is a probability, hence at most `1`. -/
theorem binTail_le_one (n j : ℕ) : binTail n j ≤ 1 := by
  classical
  rcases Nat.eq_zero_or_pos j with rfl | hj
  · rw [binTail_zero]
  · have h : binTail n j ≤ binTail n 0 := by
      unfold binTail
      refine div_le_div_of_nonneg_right ?_ (by positivity) |>.trans_eq rfl
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
      intro i hi
      simp only [Finset.mem_Ico] at hi ⊢
      omega
    rwa [binTail_zero] at h

/-- The deviation is a `[0,1]`-valued indicator minus its mean, so it lies in `[-1, 1]`. -/
theorem abs_devQ_le (ell j : ℕ) (L : GrVertex ell V) (X : V → Bool) :
    |devQ ell j L X| ≤ 1 := by
  classical
  have h0 : (0 : ℝ) ≤ binTail (2 ^ ell - 1) j := binTail_nonneg _ _
  have h1 : binTail (2 ^ ell - 1) j ≤ 1 := binTail_le_one _ _
  unfold devQ
  split_ifs with h
  · rw [abs_le]; constructor <;> linarith
  · rw [abs_le]; constructor <;> linarith

/-- **The deviation is centred.**  Averaged over the random `X`, `devQ` vanishes, so the fourth
moment of Proposition C.1 is a central moment. -/
theorem avg_devQ (ell j : ℕ) (L : GrVertex ell V) : Probability.avg (devQ ell j L) = 0 := by
  classical
  have hpt : ∀ X : V → Bool, devQ ell j L X
      = (if j ≤ ((nzPts (L : Submodule F2 V)).filter (fun u => X u)).card then (1 : ℝ) else 0)
        - binTail (2 ^ ell - 1) j := by
    intro X
    unfold devQ
    rw [if_congr (mem_randSet_iff ell j X L) rfl rfl]
  rw [congrArg Probability.avg (funext hpt)]
  have hsub : Probability.avg (fun X : V → Bool =>
      (if j ≤ ((nzPts (L : Submodule F2 V)).filter (fun u => X u)).card then (1 : ℝ) else 0)
        - binTail (2 ^ ell - 1) j)
      = Probability.avg (fun X : V → Bool =>
          (if j ≤ ((nzPts (L : Submodule F2 V)).filter (fun u => X u)).card then (1 : ℝ)
            else 0))
        - Probability.avg (fun _ : V → Bool => binTail (2 ^ ell - 1) j) := by
    unfold Probability.avg
    rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [hsub, avg_indicator_nzPts L j, avg_const]
  ring

/-- `devQ ell j L` depends only on the signs at the nonzero points of `L`. -/
theorem devQ_congr (ell j : ℕ) (L : GrVertex ell V) {X Y : V → Bool}
    (h : ∀ u ∈ nzPts (L : Submodule F2 V), X u = Y u) : devQ ell j L X = devQ ell j L Y := by
  classical
  have hcard : (nzPts (L : Submodule F2 V)).filter (fun u => X u)
      = (nzPts (L : Submodule F2 V)).filter (fun u => Y u) := by
    refine Finset.filter_congr ?_
    intro u hu
    rw [h u hu]
  have hiff : L ∈ randSet ell j X ↔ L ∈ randSet ell j Y := by
    rw [mem_randSet_iff, mem_randSet_iff, hcard]
  unfold devQ
  rw [if_congr hiff rfl rfl]

/-- Transversal spaces share no nonzero point, so their point selections are independent. -/
theorem notMem_nzPts_of_inf_bot {L M : Submodule F2 V} (h : L ⊓ M = ⊥)
    {u : V} (hu : u ∈ nzPts M) : u ∉ nzPts L := by
  classical
  intro huL
  have h1 : u ∈ L := by
    have := Finset.mem_filter.mp huL
    exact this.2.1
  have h2 : u ∈ M := (Finset.mem_filter.mp hu).2.1
  have h0 : u ≠ 0 := (Finset.mem_filter.mp hu).2.2
  have : u ∈ (⊥ : Submodule F2 V) := by
    rw [← h]
    exact Submodule.mem_inf.mpr ⟨h1, h2⟩
  exact h0 ((Submodule.mem_bot F2).mp this)

/-- **Proposition C.1's vanishing terms**.  If `L` meets each of `M`, `P`, `N`
only in `0`, its centred indicator is independent of theirs and has mean zero. -/
theorem avg_devQ_quad_eq_zero (ell j : ℕ) (L M P N : GrVertex ell V)
    (hM : (L : Submodule F2 V) ⊓ (M : Submodule F2 V) = ⊥)
    (hP : (L : Submodule F2 V) ⊓ (P : Submodule F2 V) = ⊥)
    (hN : (L : Submodule F2 V) ⊓ (N : Submodule F2 V) = ⊥) :
    Probability.avg (fun X : V → Bool =>
      devQ ell j L X * devQ ell j M X * devQ ell j P X * devQ ell j N X) = 0 := by
  classical
  have hrw : ∀ X : V → Bool,
      devQ ell j L X * devQ ell j M X * devQ ell j P X * devQ ell j N X
        = devQ ell j L X * (devQ ell j M X * devQ ell j P X * devQ ell j N X) := by
    intro X; ring
  rw [congrArg Probability.avg (funext hrw)]
  have hg : ∀ X Y : V → Bool,
      (∀ u, u ∉ nzPts (L : Submodule F2 V) → X u = Y u) →
      devQ ell j M X * devQ ell j P X * devQ ell j N X
        = devQ ell j M Y * devQ ell j P Y * devQ ell j N Y := by
    intro X Y h
    rw [devQ_congr ell j M (fun u hu => h u (notMem_nzPts_of_inf_bot hM hu)),
      devQ_congr ell j P (fun u hu => h u (notMem_nzPts_of_inf_bot hP hu)),
      devQ_congr ell j N (fun u hu => h u (notMem_nzPts_of_inf_bot hN hu))]
  rw [avg_mul_of_indep (nzPts (L : Submodule F2 V)) (devQ ell j L)
    (fun X => devQ ell j M X * devQ ell j P X * devQ ell j N X)
    (fun X Y h => devQ_congr ell j L h) hg, avg_devQ, zero_mul]

/-- Averaging commutes with a finite sum. -/
theorem avg_sum {A B : Type*} [Fintype A] [Fintype B] (f : B → A → ℝ) :
    Probability.avg (fun a => ∑ b : B, f b a) = ∑ b : B, Probability.avg (f b) := by
  unfold Probability.avg
  rw [← Finset.sum_div, Finset.sum_comm]

/-- An average of `[-1, 1]`-valued quantities stays in `[-1, 1]`. -/
theorem abs_avg_le_one {A : Type*} [Fintype A] [Nonempty A] {f : A → ℝ}
    (h : ∀ a, |f a| ≤ 1) : |Probability.avg f| ≤ 1 := by
  refine le_trans (abs_avg_le_avg_abs f) ?_
  refine le_trans (avg_le_avg h) ?_
  rw [avg_const]

/-- A product of two sums is the sum over the product type. -/
theorem sum_mul_sum_prod {A B : Type*} [Fintype A] [Fintype B] (f : A → ℝ) (g : B → ℝ) :
    (∑ a : A, f a) * (∑ b : B, g b) = ∑ p : A × B, f p.1 * g p.2 := by
  rw [Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- `L` is transversal to each of `M`, `P`, `N`. -/
def Isolated (ell : ℕ) (L M P N : GrVertex ell V) : Prop :=
  (L : Submodule F2 V) ⊓ (M : Submodule F2 V) = ⊥
    ∧ (L : Submodule F2 V) ⊓ (P : Submodule F2 V) = ⊥
    ∧ (L : Submodule F2 V) ⊓ (N : Submodule F2 V) = ⊥

open Boolean
open Classical in
/-- The quadruples of `ℓ`-spaces in which no space is transversal to all the others — the
only ones Proposition C.1's fourth moment sees. -/
noncomputable def linkedQuads (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V]
    [Fintype V] [DecidableEq V] :
    Finset ((GrVertex ell V × GrVertex ell V) × (GrVertex ell V × GrVertex ell V)) :=
  Finset.univ.filter (fun q =>
    ¬ (Isolated ell q.1.1 q.1.2 q.2.1 q.2.2 ∨ Isolated ell q.1.2 q.1.1 q.2.1 q.2.2
      ∨ Isolated ell q.2.1 q.1.1 q.1.2 q.2.2 ∨ Isolated ell q.2.2 q.1.1 q.1.2 q.2.1))

open Boolean
open Classical in
/-- **Proposition C.1's fourth moment**.  Only the quadruples in which every space
meets one of the others survive, and each contributes at most `1`. -/
theorem avg_sum_devQ_pow_four_le (ell j : ℕ) :
    Probability.avg (fun X : V → Bool => (∑ L : GrVertex ell V, devQ ell j L X) ^ 4)
      ≤ ((linkedQuads ell V).card : ℝ) := by
  classical
  set G := GrVertex ell V
  set D : G → (V → Bool) → ℝ := fun L X => devQ ell j L X with hD
  have hexp : ∀ X : V → Bool, (∑ L : G, D L X) ^ 4
      = ∑ q : (G × G) × (G × G), D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X := by
    intro X
    calc (∑ L : G, D L X) ^ 4
        = ((∑ L : G, D L X) * (∑ L : G, D L X))
          * ((∑ L : G, D L X) * (∑ L : G, D L X)) := by ring
      _ = (∑ p : G × G, D p.1 X * D p.2 X) * (∑ p : G × G, D p.1 X * D p.2 X) := by
          rw [sum_mul_sum_prod (fun L : G => D L X) (fun L : G => D L X)]
      _ = ∑ q : (G × G) × (G × G),
            (D q.1.1 X * D q.1.2 X) * (D q.2.1 X * D q.2.2 X) :=
          sum_mul_sum_prod _ _
      _ = ∑ q : (G × G) × (G × G), D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X :=
          Finset.sum_congr rfl (fun q _ => by ring)
  rw [congrArg Probability.avg (funext hexp),
    avg_sum (fun (q : (G × G) × (G × G)) (X : V → Bool) =>
      D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)]
  have hzero : ∀ q ∈ (Finset.univ : Finset ((G × G) × (G × G))), q ∉ linkedQuads ell V →
      Probability.avg (fun X : V → Bool => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X) = 0 := by
    intro q _ hq
    rw [linkedQuads, Finset.mem_filter] at hq
    push Not at hq
    have hor := hq (Finset.mem_univ q)
    rcases hor with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
    · exact avg_devQ_quad_eq_zero ell j _ _ _ _ h1 h2 h3
    · rw [show (fun X : V → Bool => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)
          = (fun X : V → Bool => D q.1.2 X * D q.1.1 X * D q.2.1 X * D q.2.2 X) from
        funext fun X => by ring]
      exact avg_devQ_quad_eq_zero ell j _ _ _ _ h1 h2 h3
    · rw [show (fun X : V → Bool => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)
          = (fun X : V → Bool => D q.2.1 X * D q.1.1 X * D q.1.2 X * D q.2.2 X) from
        funext fun X => by ring]
      exact avg_devQ_quad_eq_zero ell j _ _ _ _ h1 h2 h3
    · rw [show (fun X : V → Bool => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)
          = (fun X : V → Bool => D q.2.2 X * D q.1.1 X * D q.1.2 X * D q.2.1 X) from
        funext fun X => by ring]
      exact avg_devQ_quad_eq_zero ell j _ _ _ _ h1 h2 h3
  rw [← Finset.sum_subset (Finset.subset_univ (linkedQuads ell V)) hzero]
  have hone : ∀ q ∈ linkedQuads ell V,
      Probability.avg (fun X : V → Bool => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X) ≤ 1 := by
    intro q _
    refine le_trans (le_abs_self _) (abs_avg_le_one ?_)
    intro X
    rw [abs_mul, abs_mul, abs_mul]
    have h1 : |D q.1.1 X| ≤ 1 := abs_devQ_le ell j q.1.1 X
    have h2 : |D q.1.2 X| ≤ 1 := abs_devQ_le ell j q.1.2 X
    have h3 : |D q.2.1 X| ≤ 1 := abs_devQ_le ell j q.2.1 X
    have h4 : |D q.2.2 X| ≤ 1 := abs_devQ_le ell j q.2.2 X
    have s1 : |D q.1.1 X| * |D q.1.2 X| ≤ 1 := by
      calc |D q.1.1 X| * |D q.1.2 X| ≤ 1 * 1 :=
            mul_le_mul h1 h2 (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    have s2 : |D q.1.1 X| * |D q.1.2 X| * |D q.2.1 X| ≤ 1 := by
      calc |D q.1.1 X| * |D q.1.2 X| * |D q.2.1 X| ≤ 1 * 1 :=
            mul_le_mul s1 h3 (abs_nonneg _) zero_le_one
        _ = 1 := by norm_num
    calc |D q.1.1 X| * |D q.1.2 X| * |D q.2.1 X| * |D q.2.2 X| ≤ 1 * 1 :=
          mul_le_mul s2 h4 (abs_nonneg _) zero_le_one
      _ = 1 := by norm_num
  refine le_trans (Finset.sum_le_sum hone) ?_
  rw [Finset.sum_const, nsmul_eq_mul, mul_one]


/-! ### Counting the linked quadruples -/


omit [DecidableEq V] in
/-- The number of `ℓ`-spaces through a fixed nonzero point is `[k-1, ℓ-1]`. -/
theorem card_grSlice_line {ell : ℕ} (hell : 1 ≤ ell) {v : V} (hv : v ≠ 0) :
    (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card
      = gauss2 (Module.finrank F2 V - 1) (ell - 1) := by
  classical
  have hq : Module.finrank F2 (Submodule.span F2 ({v} : Set V)) = 1 :=
    finrank_span_singleton (K := F2) hv
  have hell' : ell = 1 + (ell - 1) := by omega
  rw [card_grSlice_eq_card_grVertex (le_top) hq hell',
    ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  congr 1
  have h := finrank_intervalAmbient_top (Submodule.span F2 ({v} : Set V))
  rw [hq] at h
  omega

open Boolean
open Classical in
/-- **The number of `ℓ`-spaces meeting a fixed one** is at most `[ℓ 1]·[k-1, ℓ-1]`: each
contains one of the `2^ℓ - 1` nonzero points of `L`. -/
theorem card_meets_le {ell : ℕ} (hell : 1 ≤ ell) (L : GrVertex ell V) :
    (Finset.univ.filter (fun M : GrVertex ell V =>
        (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥)).card
      ≤ (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1) := by
  classical
  have hsub : (Finset.univ.filter (fun M : GrVertex ell V =>
      (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥))
      ⊆ (nzPts (L : Submodule F2 V)).biUnion
          (fun v => grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤) := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hM.2
    have huL : u ∈ (L : Submodule F2 V) := (Submodule.mem_inf.mp hu).1
    have huM : u ∈ (M : Submodule F2 V) := (Submodule.mem_inf.mp hu).2
    refine Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩
    · unfold nzPts
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huL, hu0⟩
    · rw [mem_grSlice]
      refine ⟨?_, le_top⟩
      rw [Submodule.span_le]
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact huM
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans (Finset.card_biUnion_le) ?_
  have hconst : ∀ v ∈ nzPts (L : Submodule F2 V),
      (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card
        = gauss2 (Module.finrank F2 V - 1) (ell - 1) := by
    intro v hv
    refine card_grSlice_line hell ?_
    unfold nzPts at hv
    exact (Finset.mem_filter.mp hv).2.2
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_nzPts L]

/-- **A graph on four vertices with no isolated vertex** has two disjoint edges or a vertex
joined to all the others.  This is what turns "every space of the quadruple meets another"
into the seven countable shapes of Proposition C.1's estimate. -/
theorem no_isolated_cases {e12 e13 e14 e23 e24 e34 : Prop}
    (h1 : e12 ∨ e13 ∨ e14) (h2 : e12 ∨ e23 ∨ e24)
    (h3 : e13 ∨ e23 ∨ e34) (h4 : e14 ∨ e24 ∨ e34) :
    (e12 ∧ e34) ∨ (e13 ∧ e24) ∨ (e14 ∧ e23)
      ∨ (e12 ∧ e13 ∧ e14) ∨ (e12 ∧ e23 ∧ e24)
      ∨ (e13 ∧ e23 ∧ e34) ∨ (e14 ∧ e24 ∧ e34) := by
  classical
  by_cases a12 : e12
  · by_cases a34 : e34
    · exact Or.inl ⟨a12, a34⟩
    · rcases h3 with a13 | a23 | a34'
      · rcases h4 with a14 | a24 | a34''
        · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨a12, a13, a14⟩)))
        · exact Or.inr (Or.inl ⟨a13, a24⟩)
        · exact absurd a34'' a34
      · rcases h4 with a14 | a24 | a34''
        · exact Or.inr (Or.inr (Or.inl ⟨a14, a23⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a12, a23, a24⟩))))
        · exact absurd a34'' a34
      · exact absurd a34' a34
  · rcases h1 with a12' | a13 | a14
    · exact absurd a12' a12
    · rcases h2 with a12' | a23 | a24
      · exact absurd a12' a12
      · rcases h4 with a14 | a24 | a34
        · exact Or.inr (Or.inr (Or.inl ⟨a14, a23⟩))
        · exact Or.inr (Or.inl ⟨a13, a24⟩)
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨a13, a23, a34⟩)))))
      · exact Or.inr (Or.inl ⟨a13, a24⟩)
    · rcases h2 with a12' | a23 | a24
      · exact absurd a12' a12
      · exact Or.inr (Or.inr (Or.inl ⟨a14, a23⟩))
      · rcases h3 with a13 | a23 | a34
        · exact Or.inr (Or.inl ⟨a13, a24⟩)
        · exact Or.inr (Or.inr (Or.inl ⟨a14, a23⟩))
        · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨a14, a24, a34⟩)))))



/-- A doubly-indexed indicator of a conjunction factors, which is how the independence of
two transversal spaces becomes a product of counts. -/
theorem sum_ite_and {A B : Type*} [Fintype A] [Fintype B] (p : A → Prop) (q : B → Prop)
    [DecidablePred p] [DecidablePred q] :
    (∑ a : A, ∑ b : B, if p a ∧ q b then 1 else 0)
      = (∑ a : A, if p a then 1 else 0) * (∑ b : B, if q b then 1 else 0) := by
  classical
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  by_cases ha : p a
  · by_cases hb : q b
    · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb, one_mul]
    · rw [ite_eq_right (fun h => hb h.2), ite_eq_left ha, ite_eq_right hb, mul_zero]
  · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, zero_mul]

open Boolean
open Classical in
/-- The pairs of `ℓ`-spaces that meet. -/
theorem card_meetPairs_le {ell : ℕ} (hell : 1 ≤ ell) :
    (Finset.univ.filter (fun r : GrVertex ell V × GrVertex ell V =>
        (r.1 : Submodule F2 V) ⊓ (r.2 : Submodule F2 V) ≠ ⊥)).card
      ≤ Fintype.card (GrVertex ell V)
          * ((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1)) := by
  classical
  have hsplit : (Finset.univ.filter (fun r : GrVertex ell V × GrVertex ell V =>
      (r.1 : Submodule F2 V) ⊓ (r.2 : Submodule F2 V) ≠ ⊥)).card
      = ∑ L : GrVertex ell V, (Finset.univ.filter (fun M : GrVertex ell V =>
          (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun L _ => (Finset.card_filter _ _).symm)
  rw [hsplit]
  calc ∑ L : GrVertex ell V, (Finset.univ.filter (fun M : GrVertex ell V =>
          (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥)).card
      ≤ ∑ _L : GrVertex ell V, (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1) :=
        Finset.sum_le_sum (fun L _ => card_meets_le hell L)
    _ = Fintype.card (GrVertex ell V)
          * ((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

open Boolean
open Classical in
/-- The "two disjoint meeting pairs" count. -/
theorem card_disjointPattern_le {ell : ℕ} (hell : 1 ≤ ell) :
    (Finset.univ.filter (fun q : (GrVertex ell V × GrVertex ell V)
        × (GrVertex ell V × GrVertex ell V) =>
        (q.1.1 : Submodule F2 V) ⊓ (q.1.2 : Submodule F2 V) ≠ ⊥
          ∧ (q.2.1 : Submodule F2 V) ⊓ (q.2.2 : Submodule F2 V) ≠ ⊥)).card
      ≤ (Fintype.card (GrVertex ell V)
          * ((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1))) ^ 2 := by
  classical
  set p : GrVertex ell V × GrVertex ell V → Prop := fun r =>
    (r.1 : Submodule F2 V) ⊓ (r.2 : Submodule F2 V) ≠ ⊥ with hp
  have hcard : (Finset.univ.filter (fun q : (GrVertex ell V × GrVertex ell V)
      × (GrVertex ell V × GrVertex ell V) => p q.1 ∧ p q.2)).card
      = (Finset.univ.filter p).card * (Finset.univ.filter p).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hinner : ∀ a : GrVertex ell V × GrVertex ell V,
        (∑ b : GrVertex ell V × GrVertex ell V, if p a ∧ p b then 1 else 0)
          = (if p a then 1 else 0) * (Finset.univ.filter p).card := by
      intro a
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : p a
      · by_cases hb : p b
        · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb, one_mul]
        · rw [ite_eq_right (fun h => hb h.2), ite_eq_left ha, ite_eq_right hb, mul_zero]
      · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, zero_mul]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.sum_mul, ← Finset.card_filter]
  rw [hcard, sq]
  exact Nat.mul_le_mul (card_meetPairs_le hell) (card_meetPairs_le hell)

open Boolean
open Classical in
/-- The "two meeting pairs sharing a space" count: a hub, two spaces constrained to meet it,
and one free. -/
theorem card_sharedPattern_le {ell : ℕ} (hell : 1 ≤ ell) :
    (Finset.univ.filter (fun q : (GrVertex ell V × GrVertex ell V)
        × (GrVertex ell V × GrVertex ell V) =>
        (q.1.1 : Submodule F2 V) ⊓ (q.1.2 : Submodule F2 V) ≠ ⊥
          ∧ (q.1.1 : Submodule F2 V) ⊓ (q.2.1 : Submodule F2 V) ≠ ⊥)).card
      ≤ (Fintype.card (GrVertex ell V)
          * ((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1))) ^ 2 := by
  classical
  set G := GrVertex ell V
  set R : ℕ := (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1) with hR
  set Nv : ℕ := Fintype.card G with hNv
  have hstep : ∀ L : G,
      (∑ M : G, ∑ b : G × G,
        if ((L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥
          ∧ (L : Submodule F2 V) ⊓ (b.1 : Submodule F2 V) ≠ ⊥) then 1 else 0)
        ≤ R * (R * Nv) := by
    intro L
    rw [sum_ite_and (fun M : G => (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥)
      (fun b : G × G => (L : Submodule F2 V) ⊓ (b.1 : Submodule F2 V) ≠ ⊥)]
    have h1 : (∑ M : G, if (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥ then 1 else 0)
        ≤ R := by
      rw [← Finset.card_filter]
      exact card_meets_le hell L
    have h2 : (∑ b : G × G, if (L : Submodule F2 V) ⊓ (b.1 : Submodule F2 V) ≠ ⊥ then 1 else 0)
        ≤ R * Nv := by
      rw [Fintype.sum_prod_type]
      have hin : ∀ P : G,
          (∑ _N : G, if (L : Submodule F2 V) ⊓ (P : Submodule F2 V) ≠ ⊥ then 1 else 0)
            = (if (L : Submodule F2 V) ⊓ (P : Submodule F2 V) ≠ ⊥ then 1 else 0) * Nv := by
        intro P
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hNv]
      rw [Finset.sum_congr rfl (fun P _ => hin P), ← Finset.sum_mul, ← Finset.card_filter]
      exact Nat.mul_le_mul_right _ (card_meets_le hell L)
    exact Nat.mul_le_mul h1 h2
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc (∑ L : G, ∑ M : G, ∑ b : G × G,
        if ((L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥
          ∧ (L : Submodule F2 V) ⊓ (b.1 : Submodule F2 V) ≠ ⊥) then 1 else 0)
      ≤ ∑ _L : G, R * (R * Nv) := Finset.sum_le_sum (fun L _ => hstep L)
    _ = Nv * (R * (R * Nv)) := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hNv]
    _ = (Nv * R) ^ 2 := by ring


/-- Two `ℓ`-spaces meet nontrivially. -/
def Meets {ell : ℕ} (L M : GrVertex ell V) : Prop :=
  (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥

omit [Fintype V] [DecidableEq V] in
/-- Meeting is symmetric. -/
theorem meets_comm {ell : ℕ} (L M : GrVertex ell V) : Meets L M ↔ Meets M L := by
  unfold Meets
  rw [inf_comm]

omit [Fintype V] [DecidableEq V] in
/-- `L` fails to be isolated from `M, P, N` exactly when it meets one of them.  The
four-space inclusion–exclusion below splits on this. -/
theorem not_isolated_iff {ell : ℕ} (L M P N : GrVertex ell V) :
    ¬ Isolated ell L M P N ↔ (Meets L M ∨ Meets L P ∨ Meets L N) := by
  classical
  unfold Isolated Meets
  constructor
  · intro h
    by_cases h1 : (L : Submodule F2 V) ⊓ (M : Submodule F2 V) = ⊥
    · by_cases h2 : (L : Submodule F2 V) ⊓ (P : Submodule F2 V) = ⊥
      · by_cases h3 : (L : Submodule F2 V) ⊓ (N : Submodule F2 V) = ⊥
        · exact absurd ⟨h1, h2, h3⟩ h
        · exact Or.inr (Or.inr h3)
      · exact Or.inr (Or.inl h2)
    · exact Or.inl h1
  · rintro (h | h | h) ⟨h1, h2, h3⟩
    · exact h h1
    · exact h h2
    · exact h h3

/-- Precomposing a predicate with a permutation does not change how many points satisfy
it. -/
theorem card_filter_comp_equiv {A : Type*} [Fintype A] [DecidableEq A] (e : A ≃ A)
    (P : A → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a => P (e a))).card = (Finset.univ.filter P).card := by
  classical
  refine Finset.card_bij (fun a _ => e a) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ha
  · intro a _ b _ hab
    exact e.injective hab
  · intro b hb
    refine ⟨e.symm b, ?_, ?_⟩
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
      rwa [Equiv.apply_symm_apply]
    · rw [Equiv.apply_symm_apply]

/-- Quadruples of `ℓ`-spaces, in the shape the fourth moment produces them. -/
abbrev Quad4 (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V]
    [DecidableEq V] : Type u :=
  (GrVertex ell V × GrVertex ell V) × (GrVertex ell V × GrVertex ell V)

namespace Quad4

/-- Relabel `(L,M,P,N) ↦ (L,P,M,N)`. -/
def swapMid {ell : ℕ} : Quad4 ell V ≃ Quad4 ell V where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (L,N,M,P)`. -/
def toLN {ell : ℕ} : Quad4 ell V ≃ Quad4 ell V where
  toFun q := ((q.1.1, q.2.2), (q.1.2, q.2.1))
  invFun r := ((r.1.1, r.2.1), (r.2.2, r.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (M,L,P,N)`. -/
def hubM {ell : ℕ} : Quad4 ell V ≃ Quad4 ell V where
  toFun q := ((q.1.2, q.1.1), (q.2.1, q.2.2))
  invFun q := ((q.1.2, q.1.1), (q.2.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (P,L,N,M)`. -/
def hubP {ell : ℕ} : Quad4 ell V ≃ Quad4 ell V where
  toFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  invFun r := ((r.1.2, r.2.2), (r.1.1, r.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (N,L,M,P)`. -/
def hubN {ell : ℕ} : Quad4 ell V ≃ Quad4 ell V where
  toFun q := ((q.2.2, q.1.1), (q.1.2, q.2.1))
  invFun r := ((r.1.2, r.2.1), (r.2.2, r.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

end Quad4

/-- The bound Proposition C.1 attaches to each of the seven shapes: a hub, a space meeting
it, and one free pair. -/
def linkBound (ell : ℕ) (V : Type u) [AddCommGroup V] [Module F2 V] [Fintype V]
    [DecidableEq V] : ℕ :=
  Fintype.card (GrVertex ell V) * ((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1) (ell - 1))

/-- A shape that becomes "two disjoint meeting pairs" after relabelling the four components. -/
theorem card_shape_disj_le {ell : ℕ} (hell : 1 ≤ ell) (e : Quad4 ell V ≃ Quad4 ell V)
    (P : Quad4 ell V → Prop) [DecidablePred P]
    (hP : ∀ q, P q ↔ (Meets (e q).1.1 (e q).1.2 ∧ Meets (e q).2.1 (e q).2.2)) :
    (Finset.univ.filter P).card ≤ (linkBound ell V) ^ 2 := by
  classical
  have h1 : Finset.univ.filter P
      = Finset.univ.filter (fun q : Quad4 ell V =>
          Meets (e q).1.1 (e q).1.2 ∧ Meets (e q).2.1 (e q).2.2) :=
    Finset.filter_congr (fun q _ => hP q)
  have h2 := card_filter_comp_equiv (A := Quad4 ell V) e
    (fun q => Meets q.1.1 q.1.2 ∧ Meets q.2.1 q.2.2)
  rw [h1, h2]
  unfold linkBound Meets
  convert card_disjointPattern_le (V := V) hell using 3

/-- A shape that becomes "two meeting pairs sharing a hub" after relabelling. -/
theorem card_shape_shared_le {ell : ℕ} (hell : 1 ≤ ell) (e : Quad4 ell V ≃ Quad4 ell V)
    (P : Quad4 ell V → Prop) [DecidablePred P]
    (hP : ∀ q, P q ↔ (Meets (e q).1.1 (e q).1.2 ∧ Meets (e q).1.1 (e q).2.1)) :
    (Finset.univ.filter P).card ≤ (linkBound ell V) ^ 2 := by
  classical
  have h1 : Finset.univ.filter P
      = Finset.univ.filter (fun q : Quad4 ell V =>
          Meets (e q).1.1 (e q).1.2 ∧ Meets (e q).1.1 (e q).2.1) :=
    Finset.filter_congr (fun q _ => hP q)
  have h2 := card_filter_comp_equiv (A := Quad4 ell V) e
    (fun q => Meets q.1.1 q.1.2 ∧ Meets q.1.1 q.2.1)
  rw [h1, h2]
  unfold linkBound Meets
  convert card_sharedPattern_le (V := V) hell using 3

/-- A union of seven sets, each of size at most `b`, has size at most `7b`.  The seven are
the bad patterns ruled out one at a time. -/
theorem card_union_seven_le {A : Type*} [DecidableEq A] (S1 S2 S3 S4 S5 S6 S7 : Finset A)
    (b : ℕ) (h1 : S1.card ≤ b) (h2 : S2.card ≤ b) (h3 : S3.card ≤ b) (h4 : S4.card ≤ b)
    (h5 : S5.card ≤ b) (h6 : S6.card ≤ b) (h7 : S7.card ≤ b) :
    ((((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) ∪ S7).card ≤ 7 * b := by
  have key : ((((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) ∪ S7).card
      ≤ S1.card + S2.card + S3.card + S4.card + S5.card + S6.card + S7.card := by
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right ?_ _)
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right ?_ _)
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right ?_ _)
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right ?_ _)
    refine le_trans (Finset.card_union_le _ _) (Nat.add_le_add_right ?_ _)
    exact Finset.card_union_le _ _
  omega

open Classical in
/-- **Proposition C.1's count of the linked quadruples**.  Every quadruple in
which no space is transversal to the other three falls into one of seven shapes, each of
which is one of the two counted patterns after relabelling the four components. -/
theorem card_linkedQuads_le {ell : ℕ} (hell : 1 ≤ ell) :
    (linkedQuads ell V).card ≤ 7 * (linkBound ell V) ^ 2 := by
  classical
  have hb1 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.2.1 q.2.2)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_disj_le hell (Equiv.refl _)
      (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.2.1 q.2.2) (fun q => Iff.rfl)
  have hb2 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.1 ∧ Meets q.1.2 q.2.2)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_disj_le hell Quad4.swapMid
      (fun q : Quad4 ell V => Meets q.1.1 q.2.1 ∧ Meets q.1.2 q.2.2) (fun q => Iff.rfl)
  have hb3 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.2 ∧ Meets q.1.2 q.2.1)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_disj_le hell Quad4.toLN
      (fun q : Quad4 ell V => Meets q.1.1 q.2.2 ∧ Meets q.1.2 q.2.1) (fun q => Iff.rfl)
  have hb4 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.1.1 q.2.1)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_shared_le hell (Equiv.refl _)
      (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.1.1 q.2.1) (fun q => Iff.rfl)
  have hb5 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.1.2 q.2.1)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_shared_le hell Quad4.hubM
      (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.1.2 q.2.1) (fun q => and_congr (meets_comm _ _) Iff.rfl)
  have hb6 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.1 ∧ Meets q.2.1 q.2.2)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_shared_le hell Quad4.hubP
      (fun q : Quad4 ell V => Meets q.1.1 q.2.1 ∧ Meets q.2.1 q.2.2) (fun q => and_congr (meets_comm _ _) Iff.rfl)
  have hb7 : (Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.2 ∧ Meets q.1.2 q.2.2)).card
      ≤ (linkBound ell V) ^ 2 :=
    card_shape_shared_le hell Quad4.hubN
      (fun q : Quad4 ell V => Meets q.1.1 q.2.2 ∧ Meets q.1.2 q.2.2) (fun q => and_congr (meets_comm _ _) (meets_comm _ _))
  set S1 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.2.1 q.2.2) with hS1
  set S2 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.1 ∧ Meets q.1.2 q.2.2) with hS2
  set S3 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.2 ∧ Meets q.1.2 q.2.1) with hS3
  set S4 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.1.1 q.2.1) with hS4
  set S5 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.1.2 ∧ Meets q.1.2 q.2.1) with hS5
  set S6 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.1 ∧ Meets q.2.1 q.2.2) with hS6
  set S7 := Finset.univ.filter (fun q : Quad4 ell V => Meets q.1.1 q.2.2 ∧ Meets q.1.2 q.2.2) with hS7
  have hsub : linkedQuads ell V ⊆ ((((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) ∪ S7) := by
    intro q hq
    rw [linkedQuads, Finset.mem_filter] at hq
    have hnot := hq.2
    push Not at hnot
    obtain ⟨n1, n2, n3, n4⟩ := hnot
    have h1 : Meets q.1.1 q.1.2 ∨ Meets q.1.1 q.2.1 ∨ Meets q.1.1 q.2.2 :=
      (not_isolated_iff _ _ _ _).mp n1
    have h2 : Meets q.1.1 q.1.2 ∨ Meets q.1.2 q.2.1 ∨ Meets q.1.2 q.2.2 := by
      rcases (not_isolated_iff _ _ _ _).mp n2 with h | h | h
      · exact Or.inl ((meets_comm _ _).mp h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h3 : Meets q.1.1 q.2.1 ∨ Meets q.1.2 q.2.1 ∨ Meets q.2.1 q.2.2 := by
      rcases (not_isolated_iff _ _ _ _).mp n3 with h | h | h
      · exact Or.inl ((meets_comm _ _).mp h)
      · exact Or.inr (Or.inl ((meets_comm _ _).mp h))
      · exact Or.inr (Or.inr h)
    have h4 : Meets q.1.1 q.2.2 ∨ Meets q.1.2 q.2.2 ∨ Meets q.2.1 q.2.2 := by
      rcases (not_isolated_iff _ _ _ _).mp n4 with h | h | h
      · exact Or.inl ((meets_comm _ _).mp h)
      · exact Or.inr (Or.inl ((meets_comm _ _).mp h))
      · exact Or.inr (Or.inr ((meets_comm _ _).mp h))
    simp only [hS1, hS2, hS3, hS4, hS5, hS6, hS7, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases no_isolated_cases h1 h2 h3 h4 with
      ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, b⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨a, b⟩))
    · exact Or.inl (Or.inr ⟨a, c⟩)
    · exact Or.inr ⟨a, b⟩
  exact le_trans (Finset.card_le_card hsub)
    (card_union_seven_le S1 S2 S3 S4 S5 S6 S7 _ hb1 hb2 hb3 hb4 hb5 hb6 hb7)

/-- **Markov's inequality**, in the form Proposition C.1 uses it. -/
theorem card_filter_mul_le_sum {A : Type*} [Fintype A] [DecidableEq A] (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) (t : ℝ) :
    ((Finset.univ.filter (fun a => t ≤ f a)).card : ℝ) * t ≤ ∑ a : A, f a := by
  classical
  calc ((Finset.univ.filter (fun a => t ≤ f a)).card : ℝ) * t
      = ∑ _a ∈ Finset.univ.filter (fun a => t ≤ f a), t := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ ∑ a ∈ Finset.univ.filter (fun a => t ≤ f a), f a :=
        Finset.sum_le_sum (fun a ha => (Finset.mem_filter.mp ha).2)
    _ ≤ ∑ a : A, f a :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun a _ _ => hf a)

/-- Markov's inequality as a statement about the *fraction* of the space. -/
theorem card_filter_div_le {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A] (f : A → ℝ)
    (hf : ∀ a, 0 ≤ f a) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun a => t ≤ f a)).card : ℝ) / (Fintype.card A : ℝ)
      ≤ Probability.avg f / t := by
  classical
  have hN : (0 : ℝ) < (Fintype.card A : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have h := card_filter_mul_le_sum f hf t
  rw [Probability.avg, div_div, div_le_div_iff₀ hN (by positivity)]
  calc ((Finset.univ.filter (fun a => t ≤ f a)).card : ℝ) * ((Fintype.card A : ℝ) * t)
      = (((Finset.univ.filter (fun a => t ≤ f a)).card : ℝ) * t) * (Fintype.card A : ℝ) := by
        ring
    _ ≤ (∑ a : A, f a) * (Fintype.card A : ℝ) := by
        exact mul_le_mul_of_nonneg_right h hN.le

/-- `t ≤ |s| ↔ t⁴ ≤ s⁴` for `t ≥ 0`: the fourth moment controls the deviation without a
square root. -/
theorem le_abs_iff_pow_four_le {t s : ℝ} (ht : 0 ≤ t) : t ≤ |s| ↔ t ^ 4 ≤ s ^ 4 := by
  have hs : s ^ 4 = |s| ^ 4 := by rw [← abs_pow, abs_of_nonneg (by positivity)]
  rw [hs]
  exact (pow_le_pow_iff_left₀ ht (abs_nonneg s) (by norm_num)).symm

open Classical in
/-- The centred count is the density deviation, scaled by the number of vertices. -/
theorem sum_devQ_eq (ell j : ℕ) (X : V → Bool) :
    (∑ L : GrVertex ell V, devQ ell j L X)
      = ((randSet ell j X).card : ℝ)
        - (Fintype.card (GrVertex ell V) : ℝ) * binTail (2 ^ ell - 1) j := by
  classical
  unfold devQ
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  congr 1
  rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul, mul_one]

open Boolean
open Classical in
/-- **Proposition C.1**.  The fourth-moment method: the fraction of sign patterns
for which the count of `randSet` deviates by `t` from its mean is at most
`7·linkBound² / t⁴`. -/
theorem prop_C1 (ell j : ℕ) (hell : 1 ≤ ell) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun X : V → Bool =>
        t ≤ |∑ L : GrVertex ell V, devQ ell j L X|)).card : ℝ)
      / (Fintype.card (V → Bool) : ℝ)
      ≤ (7 * ((linkBound ell V : ℝ)) ^ 2) / t ^ 4 := by
  classical
  set f : (V → Bool) → ℝ := fun X => (∑ L : GrVertex ell V, devQ ell j L X) ^ 4 with hf
  have hnn : ∀ X, 0 ≤ f X := fun X => by positivity
  have hfilter : (Finset.univ.filter (fun X : V → Bool =>
      t ≤ |∑ L : GrVertex ell V, devQ ell j L X|))
      = Finset.univ.filter (fun X => t ^ 4 ≤ f X) :=
    Finset.filter_congr (fun X _ => le_abs_iff_pow_four_le ht.le)
  have hmark := card_filter_div_le f hnn (t := t ^ 4) (by positivity)
  rw [hfilter]
  refine le_trans hmark ?_
  have havg : Probability.avg f ≤ 7 * ((linkBound ell V : ℝ)) ^ 2 := by
    refine le_trans (avg_sum_devQ_pow_four_le ell j) ?_
    have h := card_linkedQuads_le (V := V) (ell := ell) hell
    have : ((linkedQuads ell V).card : ℝ) ≤ ((7 * (linkBound ell V) ^ 2 : ℕ) : ℝ) := by
      exact_mod_cast h
    push_cast at this
    exact this
  exact div_le_div_of_nonneg_right havg (by positivity) |>.trans_eq rfl

omit [DecidableEq V] in
/-- `G(V, ℓ)` is nonempty once `ℓ ≤ k`, so averages over it are well defined. -/
theorem card_grVertex_pos {ell : ℕ} (hle : ell ≤ Module.finrank F2 V) :
    (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := by
  have h : 0 < Fintype.card (GrVertex ell V) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
    exact gauss2_pos hle
  exact_mod_cast h

open Boolean
open Classical in
/-- The density of `randSet` deviates from the binomial tail by exactly the centred count,
divided by the number of vertices. -/
theorem grDensity_randSet_sub (ell j : ℕ) (hle : ell ≤ Module.finrank F2 V) (X : V → Bool) :
    grDensity (randSet ell j X) - binTail (2 ^ ell - 1) j
      = (∑ L : GrVertex ell V, devQ ell j L X) / (Fintype.card (GrVertex ell V) : ℝ) := by
  have hN := card_grVertex_pos (V := V) (ell := ell) hle
  rw [sum_devQ_eq, grDensity, sub_div, mul_comm, mul_div_assoc, div_self hN.ne', mul_one]

/-- **The paper's crude estimate**: `[k ℓ]·[ℓ 1]·[k-1 ℓ-1] ≤ [k ℓ]²·2^{2ℓ+1-k}`. -/
theorem linkBound_le {ell : ℕ} (hell : 1 ≤ ell) (hle : ell ≤ Module.finrank F2 V) :
    (linkBound ell V : ℝ)
      ≤ (Fintype.card (GrVertex ell V) : ℝ) ^ 2
        * ((2 : ℝ) ^ (2 * ell + 1) / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  set k := Module.finrank F2 V with hk
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := card_grVertex_pos hle
  have hcard : (Fintype.card (GrVertex ell V) : ℝ) = (gauss2 k ell : ℝ) := by
    rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  have hratio : (gauss2 (k - 1) (ell - 1) : ℝ) / (gauss2 k ell : ℝ)
      ≤ (2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k := gauss2_ratio_pred_le hell hle
  have hg : (0 : ℝ) < (gauss2 k ell : ℝ) := by rw [← hcard]; exact hN
  have hstep : (gauss2 (k - 1) (ell - 1) : ℝ)
      ≤ (gauss2 k ell : ℝ) * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k) :=
    (div_le_iff₀' hg).mp hratio
  have h2n : (0 : ℝ) ≤ (2 : ℝ) ^ ell - 1 := by
    have : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
    linarith
  have hlb : (linkBound ell V : ℝ)
      = (gauss2 k ell : ℝ) * (((2 : ℝ) ^ ell - 1) * (gauss2 (k - 1) (ell - 1) : ℝ)) := by
    unfold linkBound
    rw [hk] at hcard
    push_cast [Nat.cast_sub (Nat.one_le_two_pow (n := ell))]
    rw [hcard]
  rw [hlb, hcard]
  have hpow : (2 : ℝ) ^ (2 * ell + 1) / (2 : ℝ) ^ k
      = (2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k) := by
    rw [← mul_div_assoc, ← pow_add]
    ring_nf
  rw [hpow]
  have hfinal : ((2 : ℝ) ^ ell - 1) * (gauss2 k ell : ℝ)
      ≤ (2 : ℝ) ^ ell * (gauss2 k ell : ℝ) := by nlinarith
  calc (gauss2 k ell : ℝ) * (((2 : ℝ) ^ ell - 1) * (gauss2 (k - 1) (ell - 1) : ℝ))
      ≤ (gauss2 k ell : ℝ)
          * (((2 : ℝ) ^ ell - 1)
            * ((gauss2 k ell : ℝ) * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hstep h2n) hg.le
    _ ≤ (gauss2 k ell : ℝ) ^ 2 * ((2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k)) := by
        have hq : (0 : ℝ) ≤ (2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ k := by positivity
        nlinarith [hg.le, hq, hfinal]

open Boolean
open Classical in
/-- **Proposition C.1, in density form**.  The fraction of sign patterns for which
`randSet`'s density misses the binomial tail by `2^{-ℓ}` or more is `O(2^{8ℓ-2k})` — the
paper states `O(2^{10ℓ-2k})`, which the sharper containment ratio `gauss2_ratio_pred_le`
improves. -/
theorem prop_C1_density (ell j : ℕ) (hell : 1 ≤ ell) (hle : ell ≤ Module.finrank F2 V) :
    ((Finset.univ.filter (fun X : V → Bool =>
        (1 : ℝ) / 2 ^ ell
          ≤ |grDensity (randSet ell j X) - binTail (2 ^ ell - 1) j|)).card : ℝ)
      / (Fintype.card (V → Bool) : ℝ)
      ≤ 28 * (2 : ℝ) ^ (8 * ell) / (2 : ℝ) ^ (2 * Module.finrank F2 V) := by
  classical
  set k := Module.finrank F2 V with hk
  have hN : (0 : ℝ) < (Fintype.card (GrVertex ell V) : ℝ) := card_grVertex_pos hle
  set N : ℝ := (Fintype.card (GrVertex ell V) : ℝ) with hNdef
  have ht : (0 : ℝ) < N / 2 ^ ell := by positivity
  have hev : (Finset.univ.filter (fun X : V → Bool =>
      (1 : ℝ) / 2 ^ ell ≤ |grDensity (randSet ell j X) - binTail (2 ^ ell - 1) j|))
      = Finset.univ.filter (fun X : V → Bool =>
        N / 2 ^ ell ≤ |∑ L : GrVertex ell V, devQ ell j L X|) := by
    refine Finset.filter_congr (fun X _ => ?_)
    rw [grDensity_randSet_sub ell j hle X, abs_div, abs_of_pos hN,
      div_le_div_iff₀ (by positivity) hN, div_le_iff₀ (by positivity), one_mul]
  rw [hev]
  refine le_trans (prop_C1 ell j hell ht) ?_
  have hlb := linkBound_le (V := V) hell hle
  have hlb0 : (0 : ℝ) ≤ (linkBound ell V : ℝ) := by positivity
  have hNne : N ≠ 0 := hN.ne'
  calc 7 * ((linkBound ell V : ℝ)) ^ 2 / (N / 2 ^ ell) ^ 4
      = 7 * ((linkBound ell V : ℝ)) ^ 2 * ((2 : ℝ) ^ ell) ^ 4 / N ^ 4 := by
        rw [div_pow]
        field_simp
    _ ≤ 7 * (N ^ 2 * ((2 : ℝ) ^ (2 * ell + 1) / (2 : ℝ) ^ k)) ^ 2
          * ((2 : ℝ) ^ ell) ^ 4 / N ^ 4 := by
        gcongr
    _ = 28 * (2 : ℝ) ^ (8 * ell) / (2 : ℝ) ^ (2 * k) := by
        field_simp
        ring

/-- The upper tail is nonincreasing in the threshold. -/
theorem binTail_antitone (n : ℕ) {j j' : ℕ} (h : j ≤ j') : binTail n j' ≤ binTail n j := by
  unfold binTail
  refine div_le_div_of_nonneg_right ?_ (by positivity) |>.trans_eq rfl
  refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun i _ _ => by positivity)
  intro i hi
  simp only [Finset.mem_Ico] at hi ⊢
  omega

/-- **Reflection.**  `∑_{i ≥ j} C(n,i) = ∑_{i < n+1-j} C(n,i)`. -/
theorem sum_choose_Ico_eq_range (n j : ℕ) (hj : j ≤ n + 1) :
    ∑ i ∈ Finset.Ico j (n + 1), (n.choose i : ℝ)
      = ∑ i ∈ Finset.range (n + 1 - j), (n.choose i : ℝ) := by
  refine Finset.sum_nbij' (i := fun i => n - i) (j := fun t => n - t) ?_ ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    simp only [Finset.mem_range]
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    simp only [Finset.mem_Ico]
    omega
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    omega
  · intro b hb
    simp only [Finset.mem_range] at hb
    omega
  · intro a ha
    simp only [Finset.mem_Ico] at ha
    congr 1
    exact (Nat.choose_symm (by omega)).symm

/-- The upper tails at `j` and at `n+1-j` are complementary. -/
theorem binTail_add_reflect (n j : ℕ) (hj0 : 1 ≤ j) (hj : j ≤ n + 1) :
    binTail n j + binTail n (n + 1 - j) = 1 := by
  unfold binTail
  rw [← add_div, sum_choose_Ico_eq_range n j hj]
  have hsplit : (∑ i ∈ Finset.range (n + 1 - j), (n.choose i : ℝ))
      + ∑ i ∈ Finset.Ico (n + 1 - j) (n + 1), (n.choose i : ℝ)
      = ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) := by
    rw [Finset.range_eq_Ico, Finset.range_eq_Ico]
    exact Finset.sum_Ico_consecutive _ (Nat.zero_le _) (by omega)
  rw [hsplit]
  have h : ∑ i ∈ Finset.range (n + 1), (n.choose i : ℝ) = ((2 : ℕ) ^ n : ℕ) := by
    exact_mod_cast congrArg (Nat.cast : ℕ → ℝ) (Nat.sum_range_choose n)
  rw [h]
  push_cast
  field_simp

/-- **The median.**  At least half the mass of `Binomial(n,1/2)` sits at or above `⌈n/2⌉`. -/
theorem binTail_half_le (n : ℕ) : (1 : ℝ) / 2 ≤ binTail n ((n + 1) / 2) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp only [Nat.reduceAdd, Nat.reduceDiv, binTail_zero]
    norm_num
  set j := (n + 1) / 2 with hjdef
  have hj0 : 1 ≤ j := by omega
  have hj : j ≤ n + 1 := by omega
  have hsum := binTail_add_reflect n j hj0 hj
  have hle : binTail n (n + 1 - j) ≤ binTail n j :=
    binTail_antitone n (by omega)
  linarith

/-- The algebraic core of the geometric tail bound: with `u = 2j+1-n`, the step of the
induction is `(u - (j+1))·(u - 2(j+1)) ≥ 0`. -/
theorem tail_step_ineq {J N u T Cj Cj1 : ℝ} (hCj : 0 < Cj) (hT : 0 ≤ T) (hJ : 0 ≤ J)
    (hu : u = 2 * J + 1 - N) (hupos : 0 < u) (hNJ : J + 1 ≤ N)
    (h1 : Cj1 * (J + 1) = Cj * (N - J))
    (h2 : T * (2 * J + 3 - N) ≤ Cj1 * (J + 2)) :
    (Cj + T) * (2 * J + 1 - N) ≤ Cj * (J + 1) := by
  have huJ : u ≤ J := by rw [hu]; linarith
  have hu2 : (0 : ℝ) < 2 * J + 3 - N := by rw [hu] at hupos; linarith
  have hkey : ((J + 1) - u) * (2 * (J + 1) - u) ≥ 0 := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_left h2 hCj.le, mul_pos hCj hu2,
    mul_nonneg hT hu2.le, hkey, mul_nonneg (mul_nonneg hCj.le hT) hu2.le]

/-- **The geometric tail bound.**  For `j` past the median,
`∑_{i ≥ j} C(n,i) ≤ C(n,j)·(j+1)/(2j+1-n)`: past the middle the binomial coefficients decay
at rate `(n-j)/(j+1) < 1`, so the tail is dominated by a geometric series.  This is the
"standard fact" of Propositions C.2–C.3, in the exact form the induction proves. -/
theorem sum_choose_tail_mul_le (n : ℕ) :
    ∀ d : ℕ, ∀ j : ℕ, j + d = n → n < 2 * j + 1 →
      (∑ i ∈ Finset.Ico j (n + 1), (n.choose i : ℝ)) * (2 * (j : ℝ) + 1 - n)
        ≤ (n.choose j : ℝ) * ((j : ℝ) + 1) := by
  intro d
  induction d with
  | zero =>
      intro j hj _
      have hjn : j = n := by omega
      subst hjn
      rw [show Finset.Ico j (j + 1) = {j} from by
          ext x; simp,
        Finset.sum_singleton, Nat.choose_self]
      push_cast
      ring_nf
      rfl
  | succ d ih =>
      intro j hj hlt
      have hjn : j < n := by omega
      have hih := ih (j + 1) (by omega) (by omega)
      have hpeel : (∑ i ∈ Finset.Ico j (n + 1), (n.choose i : ℝ))
          = (n.choose j : ℝ) + ∑ i ∈ Finset.Ico (j + 1) (n + 1), (n.choose i : ℝ) :=
        Finset.sum_eq_sum_Ico_succ_bot (by omega) (fun i => (n.choose i : ℝ))
      have hrec : (n.choose (j + 1) : ℝ) * ((j : ℝ) + 1)
          = (n.choose j : ℝ) * ((n : ℝ) - (j : ℝ)) := by
        have h := Nat.choose_succ_right_eq n j
        have hc : ((n.choose (j + 1) * (j + 1) : ℕ) : ℝ) = ((n.choose j * (n - j) : ℕ) : ℝ) := by
          exact_mod_cast h
        rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub (by omega)] at hc
        push_cast at hc ⊢
        linarith
      have hCj : (0 : ℝ) < (n.choose j : ℝ) := by
        have : 0 < n.choose j := Nat.choose_pos (by omega)
        exact_mod_cast this
      have hT : (0 : ℝ) ≤ ∑ i ∈ Finset.Ico (j + 1) (n + 1), (n.choose i : ℝ) := by positivity
      rw [hpeel]
      have h2 : (∑ i ∈ Finset.Ico (j + 1) (n + 1), (n.choose i : ℝ)) * (2 * (j : ℝ) + 3 - n)
          ≤ (n.choose (j + 1) : ℝ) * ((j : ℝ) + 2) := by
        have := hih
        push_cast at this
        linarith [this]
      exact tail_step_ineq hCj hT (Nat.cast_nonneg j) rfl (by
        have : ((n : ℝ)) < 2 * (j : ℝ) + 1 := by exact_mod_cast hlt
        linarith) (by exact_mod_cast (by omega : j + 1 ≤ n)) hrec h2

/-- Pascal's rule for the upper tail: `Pr[Bin(n+1) ≥ j+1] = ½(Pr[Bin(n) ≥ j] + Pr[Bin(n) ≥ j+1])`,
i.e. conditioning on the last sign.  This is the identity behind the paper's
"the expected density of `μ(S)`" display. -/
theorem binTail_succ_left (n j : ℕ) :
    binTail (n + 1) (j + 1) = (binTail n j + binTail n (j + 1)) / 2 := by
  rcases lt_or_ge n j with hlt | hle
  · rw [binTail_eq_zero (n + 1) (j + 1) (by omega), binTail_eq_zero n j (by omega),
      binTail_eq_zero n (j + 1) (by omega)]
    norm_num
  have hS : (∑ i ∈ Finset.Ico (j + 1) (n + 1 + 1), ((n + 1).choose i : ℝ))
      = (∑ i ∈ Finset.Ico j (n + 1), (n.choose i : ℝ))
        + ∑ i ∈ Finset.Ico (j + 1) (n + 1), (n.choose i : ℝ) := by
    rw [Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range, Finset.sum_Ico_eq_sum_range]
    have hcard : n + 1 + 1 - (j + 1) = n + 1 - j := by omega
    rw [hcard]
    have hpascal : ∀ t : ℕ, (((n + 1).choose (j + 1 + t) : ℕ) : ℝ)
        = ((n.choose (j + t) : ℕ) : ℝ) + ((n.choose (j + 1 + t) : ℕ) : ℝ) := by
      intro t
      have h : (n + 1).choose (j + t + 1) = n.choose (j + t) + n.choose (j + t + 1) :=
        Nat.choose_succ_succ n (j + t)
      have he : j + 1 + t = j + t + 1 := by omega
      rw [he, h]
      push_cast
      ring
    rw [Finset.sum_congr rfl (fun t _ => hpascal t), Finset.sum_add_distrib]
    congr 1
    have hsplit : n + 1 - j = (n - j) + 1 := by omega
    rw [hsplit, Finset.sum_range_succ]
    have hzero : ((n.choose (j + 1 + (n - j)) : ℕ) : ℝ) = 0 := by
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      norm_num
    rw [hzero, add_zero, show n + 1 - (j + 1) = n - j from by omega]
  unfold binTail
  rw [hS]
  field_simp
  ring

/-- The tail drops by at most `(j - m)/√(n+1)` between two thresholds, since every atom of
`Binomial(n,1/2)` is at most `(n+1)^{-1/2}`. -/
theorem binTail_sub_le (n : ℕ) {m j : ℕ} (hmj : m ≤ j) (hj : j ≤ n + 1) :
    binTail n m - binTail n j ≤ ((j : ℝ) - m) / Real.sqrt ((n : ℝ) + 1) := by
  have hconsec : (∑ i ∈ Finset.Ico m j, (n.choose i : ℝ))
      + ∑ i ∈ Finset.Ico j (n + 1), (n.choose i : ℝ)
      = ∑ i ∈ Finset.Ico m (n + 1), (n.choose i : ℝ) :=
    Finset.sum_Ico_consecutive _ hmj hj
  have hdiff : binTail n m - binTail n j
      = (∑ i ∈ Finset.Ico m j, (n.choose i : ℝ)) / 2 ^ n := by
    unfold binTail
    rw [← hconsec]
    ring
  rw [hdiff]
  have hbound : (∑ i ∈ Finset.Ico m j, (n.choose i : ℝ))
      ≤ ((j - m : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) := by
    have hcard : (Finset.Ico m j).card = j - m := Nat.card_Ico m j
    calc (∑ i ∈ Finset.Ico m j, (n.choose i : ℝ))
        ≤ ∑ _i ∈ Finset.Ico m j, (n.choose (n / 2) : ℝ) := by
          refine Finset.sum_le_sum (fun i _ => ?_)
          exact_mod_cast Nat.choose_le_middle i n
      _ = ((j - m : ℕ) : ℝ) * (n.choose (n / 2) : ℝ) := by
          rw [Finset.sum_const, hcard, nsmul_eq_mul]
  have hatom := choose_middle_div_le n
  have hcast : ((j - m : ℕ) : ℝ) = (j : ℝ) - m := by
    have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
    push_cast [Nat.cast_sub hmj]
    ring
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  calc (∑ i ∈ Finset.Ico m j, (n.choose i : ℝ)) / 2 ^ n
      ≤ (((j - m : ℕ) : ℝ) * (n.choose (n / 2) : ℝ)) / 2 ^ n :=
        div_le_div_of_nonneg_right hbound (by positivity) |>.trans_eq rfl
    _ = ((j : ℝ) - m) * ((n.choose (n / 2) : ℝ) / 2 ^ n) := by rw [hcast]; ring
    _ ≤ ((j : ℝ) - m) * (1 / Real.sqrt ((n : ℝ) + 1)) := by
        refine mul_le_mul_of_nonneg_left hatom ?_
        have : (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast hmj
        linarith
    _ = ((j : ℝ) - m) / Real.sqrt ((n : ℝ) + 1) := by ring

/-- **A small tail forces the threshold `Ω(√n)` past the median.**  Since every atom is at
most `(n+1)^{-1/2}` and half the mass sits above `⌈n/2⌉`, a tail of `1/4` cannot be reached
before `⌈n/2⌉ + √(n+1)/4`. -/
theorem sqrt_le_two_mul_sub {n j : ℕ} (hj : j ≤ n + 1) (h : binTail n j ≤ 1 / 4) :
    Real.sqrt ((n : ℝ) + 1) / 2 ≤ 2 * (j : ℝ) + 1 - n := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  set m := (n + 1) / 2 with hm
  have hhalf := binTail_half_le n
  have hmj : m ≤ j := by
    by_contra hc
    push Not at hc
    have hmono := binTail_antitone n (le_of_lt hc)
    linarith
  have h1 := binTail_sub_le n hmj hj
  have hge : (1 : ℝ) / 4 ≤ ((j : ℝ) - m) / Real.sqrt ((n : ℝ) + 1) := by linarith
  rw [le_div_iff₀ hs] at hge
  have h2m : (n : ℝ) ≤ 2 * (m : ℝ) := by exact_mod_cast (by omega : n ≤ 2 * m)
  linarith

/-- **Propositions C.2–C.3's "standard fact", combined.**  Once the tail at `j` has dropped to
`1/4`, that tail is at most `4√(n+1)` times the single atom at `j`. -/
theorem binTail_le_atom_mul {n j : ℕ} (h : binTail n j ≤ 1 / 4) :
    binTail n j ≤ 4 * Real.sqrt ((n : ℝ) + 1) * ((n.choose j : ℝ) / 2 ^ n) := by
  rcases lt_or_ge n j with hlt | hle
  · rw [binTail_eq_zero n j hlt]
    positivity
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hfar := sqrt_le_two_mul_sub (n := n) (j := j) (by omega) h
  have hpos : (0 : ℝ) < 2 * (j : ℝ) + 1 - (n : ℝ) := by linarith
  have hnlt : n < 2 * j + 1 := by
    have : (n : ℝ) < 2 * (j : ℝ) + 1 := by linarith
    exact_mod_cast this
  have htail := sum_choose_tail_mul_le n (n - j) j (by omega) hnlt
  have h2n : (0 : ℝ) < 2 ^ n := by positivity
  have hdiv : binTail n j * (2 * (j : ℝ) + 1 - (n : ℝ))
      ≤ (n.choose j : ℝ) / 2 ^ n * ((j : ℝ) + 1) := by
    unfold binTail
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_le_div_iff₀ h2n h2n]
    nlinarith [htail, h2n]
  have hjn : (j : ℝ) + 1 ≤ 2 * ((n : ℝ) + 1) := by
    have : (j : ℝ) ≤ (n : ℝ) := by exact_mod_cast hle
    linarith
  have hatom : (0 : ℝ) ≤ (n.choose j : ℝ) / 2 ^ n := by positivity
  have hsq : Real.sqrt ((n : ℝ) + 1) * Real.sqrt ((n : ℝ) + 1) = (n : ℝ) + 1 :=
    Real.mul_self_sqrt (by positivity)
  -- `binTail ≤ atom·(j+1)/(2j+1-n) ≤ atom·2(n+1)/(√(n+1)/2) = 4√(n+1)·atom`.
  have hstep : binTail n j * (Real.sqrt ((n : ℝ) + 1) / 2)
      ≤ (n.choose j : ℝ) / 2 ^ n * (2 * ((n : ℝ) + 1)) := by
    calc binTail n j * (Real.sqrt ((n : ℝ) + 1) / 2)
        ≤ binTail n j * (2 * (j : ℝ) + 1 - (n : ℝ)) :=
          mul_le_mul_of_nonneg_left hfar (binTail_nonneg n j)
      _ ≤ (n.choose j : ℝ) / 2 ^ n * ((j : ℝ) + 1) := hdiv
      _ ≤ (n.choose j : ℝ) / 2 ^ n * (2 * ((n : ℝ) + 1)) :=
          mul_le_mul_of_nonneg_left hjn hatom
  nlinarith [hstep, hs, hsq, hatom, binTail_nonneg n j]

/-- **The zoom-in shift is exactly half an atom**.  Conditioning on one extra `+1`
raises the acceptance probability from `Pr[Bin(n+1) ≥ j+1]` to `Pr[Bin(n) ≥ j]`, a difference
of `½·Pr[Bin(n) = j]`. -/
theorem binTail_sub_succ_left (n j : ℕ) (hj : j ≤ n) :
    binTail n j - binTail (n + 1) (j + 1) = (n.choose j : ℝ) / 2 ^ n / 2 := by
  rw [binTail_succ_left n j]
  have h := binTail_succ n j hj
  linarith

/-- **Proposition C.2**.  The zoom-in shift is `O(2^{-ℓ/2})`: half an atom of
`Binomial(n,1/2)`, and every atom is at most `(n+1)^{-1/2}`. -/
theorem binTail_sub_succ_le (n j : ℕ) (hj : j ≤ n) :
    binTail n j - binTail (n + 1) (j + 1) ≤ 1 / (2 * Real.sqrt ((n : ℝ) + 1)) := by
  rw [binTail_sub_succ_left n j hj]
  have hmid : (n.choose j : ℝ) / 2 ^ n ≤ 1 / Real.sqrt ((n : ℝ) + 1) := by
    refine le_trans ?_ (choose_middle_div_le n)
    have h : ((n.choose j : ℕ) : ℝ) ≤ ((n.choose (n / 2) : ℕ) : ℝ) := by
      exact_mod_cast Nat.choose_le_middle j n
    exact div_le_div_of_nonneg_right h (by positivity)
  have hfin : (1 / Real.sqrt ((n : ℝ) + 1)) / 2 = 1 / (2 * Real.sqrt ((n : ℝ) + 1)) := by
    rw [div_div, mul_comm]
  rw [← hfin]
  gcongr

/-- The mean is squeezed between the two tails it averages. -/
theorem binTail_succ_left_le (n j : ℕ) :
    binTail (n + 1) (j + 1) ≤ binTail n j := by
  rw [binTail_succ_left n j]
  have h : binTail n (j + 1) ≤ binTail n j := binTail_antitone n (by omega)
  linarith

/-- **The tail moves by at most a factor of two** when the sample grows by one point and
the threshold by one.  This is what lets the search step from `ℓ` to `ℓ+1` without
overstepping the window `[δ, 2δ]`. -/
theorem le_two_mul_binTail_succ_left (n j : ℕ) :
    binTail n j ≤ 2 * binTail (n + 1) (j + 1) := by
  rw [binTail_succ_left n j]
  have h : (0 : ℝ) ≤ binTail n (j + 1) := binTail_nonneg n (j + 1)
  linarith

/-- **Proposition C.3**.  The zoom-in shift is `Ω(2^{-ℓ/2}δ)`: half an atom, and
once the tail has fallen to `1/4` the atom carries a `1/(4√(n+1))` share of the tail. -/
theorem le_binTail_sub_succ {n j : ℕ} (hj : j ≤ n)
    (hmu : binTail (n + 1) (j + 1) ≤ 1 / 8) :
    binTail (n + 1) (j + 1) / (8 * Real.sqrt ((n : ℝ) + 1))
      ≤ binTail n j - binTail (n + 1) (j + 1) := by
  have hs : 0 < Real.sqrt ((n : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have hA : binTail n j ≤ 1 / 4 := by
    have := le_two_mul_binTail_succ_left n j
    linarith
  have hatom := binTail_le_atom_mul (n := n) (j := j) hA
  have hmuA : binTail (n + 1) (j + 1) ≤ binTail n j := binTail_succ_left_le n j
  rw [binTail_sub_succ_left n j hj]
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  have hpos : (0 : ℝ) ≤ (n.choose j : ℝ) / 2 ^ n := by positivity
  nlinarith [hatom, hmuA, hs, hpos]

/-- The upper-tail probability for the signs on an arbitrary finite set of coordinates. -/
theorem avg_indicator_finset {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι) (j : ℕ) :
    Probability.avg (fun X : ι → Bool =>
        if j ≤ (A.filter (fun u => X u)).card then (1 : ℝ) else 0)
      = binTail A.card j := by
  classical
  set F : (↥A → Bool) → ℝ := fun s =>
    if j ≤ (Finset.univ.filter (fun a : ↥A => s a)).card then (1 : ℝ) else 0 with hF
  have hpt : ∀ X : ι → Bool,
      (if j ≤ (A.filter (fun u => X u)).card then (1 : ℝ) else 0)
        = F (fun a : ↥A => X (a : ι)) := by
    intro X
    rw [hF]
    simp only
    rw [card_filter_coe A X]
  rw [congrArg Probability.avg (funext hpt), avg_restrict A F, hF]
  rw [avg_indicator_card_true_ge (α := ↥A) j, Fintype.card_coe]

/-- Forcing the sign at one point of `A` to `+1` adds exactly one to the count. -/
theorem card_filter_update_true {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    {v : ι} (hv : v ∈ A) (X : ι → Bool) :
    (A.filter (fun u => Function.update X v true u)).card
      = 1 + ((A.erase v).filter (fun u => X u)).card := by
  classical
  have hset : A.filter (fun u => Function.update X v true u)
      = insert v ((A.erase v).filter (fun u => X u)) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_erase]
    by_cases huv : u = v
    · subst huv
      simp [Function.update_self, hv]
    · rw [Function.update_of_ne huv]
      constructor
      · rintro ⟨hu, hX⟩
        exact Or.inr ⟨⟨huv, hu⟩, hX⟩
      · rintro (rfl | ⟨⟨_, hu⟩, hX⟩)
        · exact absurd rfl huv
        · exact ⟨hu, hX⟩
  rw [hset, Finset.card_insert_of_notMem (by simp)]
  omega

/-- **The conditional acceptance probability**.  Conditioned on the sign at one
point of `L` being `+1`, `L` is accepted at threshold `j+1` with probability
`Pr[Bin(|A|-1) ≥ j]`. -/
theorem avg_indicator_update {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    {v : ι} (hv : v ∈ A) (j : ℕ) :
    Probability.avg (fun X : ι → Bool =>
        if j + 1 ≤ (A.filter (fun u => Function.update X v true u)).card then (1 : ℝ) else 0)
      = binTail (A.card - 1) j := by
  classical
  have hpt : ∀ X : ι → Bool,
      (if j + 1 ≤ (A.filter (fun u => Function.update X v true u)).card then (1 : ℝ) else 0)
        = (if j ≤ ((A.erase v).filter (fun u => X u)).card then (1 : ℝ) else 0) := by
    intro X
    rw [card_filter_update_true A hv X]
    have hiff : (j + 1 ≤ 1 + ((A.erase v).filter (fun u => X u)).card)
        ↔ (j ≤ ((A.erase v).filter (fun u => X u)).card) := by omega
    exact if_congr hiff rfl rfl
  rw [congrArg Probability.avg (funext hpt), avg_indicator_finset (A.erase v) j,
    Finset.card_erase_of_mem hv]

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

/-- Forcing one point out of the selection deletes exactly that point from the count. -/
theorem card_filter_update_false {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (v : ι) (X : ι → Bool) :
    (A.filter (fun u => Function.update X v false u)).card
      = ((A.erase v).filter (fun u => X u)).card := by
  classical
  have hset : A.filter (fun u => Function.update X v false u)
      = (A.erase v).filter (fun u => X u) := by
    ext u
    simp only [Finset.mem_filter, Finset.mem_erase]
    by_cases huv : u = v
    · subst huv
      simp [Function.update_self]
    · rw [Function.update_of_ne huv]
      constructor
      · rintro ⟨hu, hX⟩
        exact ⟨⟨huv, hu⟩, hX⟩
      · rintro ⟨⟨_, hu⟩, hX⟩
        exact ⟨hu, hX⟩
  rw [hset]

/-- **The conditional acceptance probability, conditioned the other way.**  Forcing the sign
at one point of `A` to `-1` deletes that coordinate. -/
theorem avg_indicator_update_false {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    {v : ι} (hv : v ∈ A) (j : ℕ) :
    Probability.avg (fun X : ι → Bool =>
        if j ≤ (A.filter (fun u => Function.update X v false u)).card then (1 : ℝ) else 0)
      = binTail (A.card - 1) j := by
  classical
  have hpt : ∀ X : ι → Bool,
      (if j ≤ (A.filter (fun u => Function.update X v false u)).card then (1 : ℝ) else 0)
        = (if j ≤ ((A.erase v).filter (fun u => X u)).card then (1 : ℝ) else 0) := by
    intro X
    rw [card_filter_update_false A v X]
  rw [congrArg Probability.avg (funext hpt), avg_indicator_finset (A.erase v) j,
    Finset.card_erase_of_mem hv]

open Boolean
open Classical in
/-- **The conditional acceptance probability of an `ℓ`-space**.  If `v` is a nonzero
point of `L`, then conditioned on `X_v = +1` the space `L` joins `randSet ell (j+1)` with
probability `Pr[Bin(2^ℓ-2) ≥ j]`. -/
theorem avg_indicator_randSet_update {ell : ℕ} (L : GrVertex ell V) (j : ℕ)
    {v : V} (hv : v ∈ nzPts (L : Submodule F2 V)) (b : Bool) :
    Probability.avg (fun X : V → Bool =>
        if L ∈ randSet ell (j + 1) (Function.update X v b) then (1 : ℝ) else 0)
      = binTail (2 ^ ell - 2) (if b then j else j + 1) := by
  classical
  have hpt : ∀ X : V → Bool,
      (if L ∈ randSet ell (j + 1) (Function.update X v b) then (1 : ℝ) else 0)
        = (if j + 1 ≤ ((nzPts (L : Submodule F2 V)).filter
            (fun u => Function.update X v b u)).card then (1 : ℝ) else 0) := fun X =>
    if_congr (mem_randSet_iff ell (j + 1) _ L) rfl rfl
  rw [congrArg Probability.avg (funext hpt)]
  cases b
  · simp only [Bool.false_eq_true, ite_false]
    rw [avg_indicator_update_false _ hv (j + 1), card_nzPts L,
      show 2 ^ ell - 1 - 1 = 2 ^ ell - 2 from by omega]
  · simp only [ite_true]
    rw [avg_indicator_update _ hv j, card_nzPts L,
      show 2 ^ ell - 1 - 1 = 2 ^ ell - 2 from by omega]

/-- A nonzero vector of `L` is one of `L`'s nonzero points. -/
theorem mem_nzPts {ell : ℕ} (L : GrVertex ell V) {v : V} (hvL : v ∈ (L : Submodule F2 V))
    (hv0 : v ≠ 0) : v ∈ nzPts (L : Submodule F2 V) := by
  classical
  unfold nzPts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hvL, hv0⟩


open Boolean
open Classical in
/-- The centred indicator of `L ∈ randSet` *conditioned on the sign at `v` being `+1`*.
Appendix C's zoom-in analysis is the fourth-moment argument run on these. -/
noncomputable def devQv (ell j : ℕ) (v : V) (b : Bool) (L : GrVertex ell V)
    (X : V → Bool) : ℝ :=
  (if L ∈ randSet ell (j + 1) (Function.update X v b) then (1 : ℝ) else 0)
    - binTail (2 ^ ell - 2) (if b then j else j + 1)

/-- The one-point-conditioned deviation also lies in `[-1, 1]`. -/
theorem abs_devQv_le (ell j : ℕ) (v : V) (b : Bool) (L : GrVertex ell V) (X : V → Bool) :
    |devQv ell j v b L X| ≤ 1 := by
  classical
  have h0 : (0 : ℝ) ≤ binTail (2 ^ ell - 2) (if b then j else j + 1) := binTail_nonneg _ _
  have h1 : binTail (2 ^ ell - 2) (if b then j else j + 1) ≤ 1 := binTail_le_one _ _
  unfold devQv
  by_cases h : L ∈ randSet ell (j + 1) (Function.update X v b)
  · rw [ite_eq_left h, abs_le]; constructor <;> linarith
  · rw [ite_eq_right h, abs_le]; constructor <;> linarith

/-- `devQv ell j v L` depends only on the signs at the nonzero points of `L` other than `v`. -/
theorem devQv_congr (ell j : ℕ) (v : V) (b : Bool) (L : GrVertex ell V) {X Y : V → Bool}
    (h : ∀ u ∈ (nzPts (L : Submodule F2 V)).erase v, X u = Y u) :
    devQv ell j v b L X = devQv ell j v b L Y := by
  classical
  have hupd : ∀ u ∈ nzPts (L : Submodule F2 V),
      Function.update X v b u = Function.update Y v b u := by
    intro u hu
    by_cases huv : u = v
    · rw [huv, Function.update_self, Function.update_self]
    · rw [Function.update_of_ne huv, Function.update_of_ne huv]
      exact h u (Finset.mem_erase.mpr ⟨huv, hu⟩)
  have hcard : (nzPts (L : Submodule F2 V)).filter (fun u => Function.update X v b u)
      = (nzPts (L : Submodule F2 V)).filter (fun u => Function.update Y v b u) := by
    refine Finset.filter_congr ?_
    intro u hu
    rw [hupd u hu]
  have hiff : L ∈ randSet ell (j + 1) (Function.update X v b)
      ↔ L ∈ randSet ell (j + 1) (Function.update Y v b) := by
    rw [mem_randSet_iff, mem_randSet_iff, hcard]
  unfold devQv
  rw [if_congr hiff rfl rfl]

/-- **The conditioned deviation is centred too.**  Fixing the selection at one point `v` of
`L` and averaging over the rest leaves mean zero, with the threshold shifted by one when
`v` is selected. -/
theorem avg_devQv (ell j : ℕ) {v : V} (b : Bool) {L : GrVertex ell V}
    (hv : v ∈ nzPts (L : Submodule F2 V)) : Probability.avg (devQv ell j v b L) = 0 := by
  classical
  have hpt : ∀ X : V → Bool, devQv ell j v b L X
      = (if L ∈ randSet ell (j + 1) (Function.update X v b) then (1 : ℝ) else 0)
        - binTail (2 ^ ell - 2) (if b then j else j + 1) := fun _ => rfl
  rw [congrArg Probability.avg (funext hpt)]
  have hsub : Probability.avg (fun X : V → Bool =>
      (if L ∈ randSet ell (j + 1) (Function.update X v b) then (1 : ℝ) else 0)
        - binTail (2 ^ ell - 2) (if b then j else j + 1))
      = Probability.avg (fun X : V → Bool =>
          (if L ∈ randSet ell (j + 1) (Function.update X v b) then (1 : ℝ) else 0))
        - Probability.avg (fun _ : V → Bool => binTail (2 ^ ell - 2) (if b then j else j + 1)) := by
    unfold Probability.avg
    rw [← sub_div, ← Finset.sum_sub_distrib]
  rw [hsub, avg_indicator_randSet_update L j hv b, avg_const]
  ring

/-- Over `F₂` the span of `v` is `{0, v}`, so a point of `L ⊓ M` other than `0` and `v`
witnesses that the two spaces meet above `v`. -/
theorem notMem_erase_nzPts_of_inf_le {L M : Submodule F2 V} {v : V}
    (h : L ⊓ M ≤ Submodule.span F2 ({v} : Set V))
    {u : V} (hu : u ∈ (nzPts M).erase v) : u ∉ (nzPts L).erase v := by
  classical
  intro huL
  have huv : u ≠ v := (Finset.mem_erase.mp hu).1
  have huM : u ∈ M := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2.1
  have hu0 : u ≠ 0 := (Finset.mem_filter.mp (Finset.mem_erase.mp hu).2).2.2
  have huLmem : u ∈ L := (Finset.mem_filter.mp (Finset.mem_erase.mp huL).2).2.1
  have hspan : u ∈ Submodule.span F2 ({v} : Set V) :=
    h (Submodule.mem_inf.mpr ⟨huLmem, huM⟩)
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  rcases Grassmann.f2_eq_zero_or_one c with h0 | h0 <;> rw [h0] at hc
  · exact hu0 (by rw [← hc, zero_smul])
  · exact huv (by rw [← hc, one_smul])

/-- **The vanishing terms of the zoom-in fourth moment.**  If `L` meets each of `M`, `P`, `N`
only inside `Span{v}`, then conditioned on `X_v = +1` its centred indicator is independent of
theirs and has mean zero. -/
theorem avg_devQv_quad_eq_zero (ell j : ℕ) (v : V) (b : Bool) (L M P N : GrVertex ell V)
    (hvL : v ∈ nzPts (L : Submodule F2 V))
    (hM : (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≤ Submodule.span F2 ({v} : Set V))
    (hP : (L : Submodule F2 V) ⊓ (P : Submodule F2 V) ≤ Submodule.span F2 ({v} : Set V))
    (hN : (L : Submodule F2 V) ⊓ (N : Submodule F2 V) ≤ Submodule.span F2 ({v} : Set V)) :
    Probability.avg (fun X : V → Bool =>
      devQv ell j v b L X * devQv ell j v b M X * devQv ell j v b P X * devQv ell j v b N X) = 0 := by
  classical
  have hrw : ∀ X : V → Bool,
      devQv ell j v b L X * devQv ell j v b M X * devQv ell j v b P X * devQv ell j v b N X
        = devQv ell j v b L X
          * (devQv ell j v b M X * devQv ell j v b P X * devQv ell j v b N X) := by
    intro X; ring
  rw [congrArg Probability.avg (funext hrw)]
  have hg : ∀ X Y : V → Bool,
      (∀ u, u ∉ (nzPts (L : Submodule F2 V)).erase v → X u = Y u) →
      devQv ell j v b M X * devQv ell j v b P X * devQv ell j v b N X
        = devQv ell j v b M Y * devQv ell j v b P Y * devQv ell j v b N Y := by
    intro X Y h
    rw [devQv_congr ell j v b M (fun u hu => h u (notMem_erase_nzPts_of_inf_le hM hu)),
      devQv_congr ell j v b P (fun u hu => h u (notMem_erase_nzPts_of_inf_le hP hu)),
      devQv_congr ell j v b N (fun u hu => h u (notMem_erase_nzPts_of_inf_le hN hu))]
  rw [avg_mul_of_indep ((nzPts (L : Submodule F2 V)).erase v) (devQv ell j v b L)
    (fun X => devQv ell j v b M X * devQv ell j v b P X * devQv ell j v b N X)
    (fun X Y h => devQv_congr ell j v b L h) hg, avg_devQv ell j b hvL, zero_mul]

/-! ### The four-vertex count, abstractly

Proposition C.1's estimate is a statement about an arbitrary symmetric relation on a finite
set: if every point is related to at most `B` others, the quadruples in which no point is
unrelated to all three others number at most `7·(|G|·B)²`.  The zoom-in and zoom-out
analogues of Proposition C.1 are the same count for the relation
"meet above `v`" on a star and "meet" on a hyperplane's slice, so it pays to prove it once.
-/

section GenericCount

variable {G : Type*} [Fintype G] [DecidableEq G]

/-- Quadruples of points, in the shape the fourth moment produces them. -/
abbrev QuadG (G : Type*) : Type _ := (G × G) × (G × G)

/-- `card_filter_coe` for a `Prop`-valued predicate. -/
theorem card_filter_coe_prop {ι : Type*} [Fintype ι] [DecidableEq ι] (A : Finset ι)
    (P : ι → Prop) [DecidablePred P] :
    (Finset.univ.filter (fun a : ↥A => P (a : ι))).card = (A.filter P).card := by
  classical
  refine Finset.card_bij (fun a _ => (a : ι)) ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha ⊢
    exact ⟨a.2, ha⟩
  · intro a _ b _ hab
    exact Subtype.ext hab
  · intro u hu
    simp only [Finset.mem_filter] at hu
    refine ⟨⟨u, hu.1⟩, ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact hu.2

omit [DecidableEq G] in
/-- The related pairs. -/
theorem card_relPairs_le (R : G → G → Prop) [DecidableRel R] {B : ℕ}
    (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B) :
    (Finset.univ.filter (fun r : G × G => R r.1 r.2)).card ≤ Fintype.card G * B := by
  classical
  have hsplit : (Finset.univ.filter (fun r : G × G => R r.1 r.2)).card
      = ∑ a : G, (Finset.univ.filter (fun b : G => R a b)).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    exact Finset.sum_congr rfl (fun a _ => (Finset.card_filter _ _).symm)
  rw [hsplit]
  calc ∑ a : G, (Finset.univ.filter (fun b : G => R a b)).card
      ≤ ∑ _a : G, B := Finset.sum_le_sum (fun a _ => hB a)
    _ = Fintype.card G * B := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul]

omit [DecidableEq G] in
/-- Two disjoint related pairs. -/
theorem card_relDisj_le (R : G → G → Prop) [DecidableRel R] {B : ℕ}
    (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B) :
    (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.2.1 q.2.2)).card
      ≤ (Fintype.card G * B) ^ 2 := by
  classical
  set p : G × G → Prop := fun r => R r.1 r.2 with hp
  have hcard : (Finset.univ.filter (fun q : QuadG G => p q.1 ∧ p q.2)).card
      = (Finset.univ.filter p).card * (Finset.univ.filter p).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    have hinner : ∀ a : G × G,
        (∑ b : G × G, if p a ∧ p b then 1 else 0)
          = (if p a then 1 else 0) * (Finset.univ.filter p).card := by
      intro a
      rw [Finset.card_filter, Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => ?_
      by_cases ha : p a
      · by_cases hb : p b
        · rw [ite_eq_left ⟨ha, hb⟩, ite_eq_left ha, ite_eq_left hb, one_mul]
        · rw [ite_eq_right (fun h => hb h.2), ite_eq_left ha, ite_eq_right hb, mul_zero]
      · rw [ite_eq_right (fun h => ha h.1), ite_eq_right ha, zero_mul]
    rw [Finset.sum_congr rfl (fun a _ => hinner a), ← Finset.sum_mul, ← Finset.card_filter]
  rw [hcard, sq]
  exact Nat.mul_le_mul (card_relPairs_le R hB) (card_relPairs_le R hB)

omit [DecidableEq G] in
/-- Two related pairs sharing a hub. -/
theorem card_relShared_le (R : G → G → Prop) [DecidableRel R] {B : ℕ}
    (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B) :
    (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.1 q.2.1)).card
      ≤ (Fintype.card G * B) ^ 2 := by
  classical
  set Nv : ℕ := Fintype.card G with hNv
  have hstep : ∀ a : G,
      (∑ b : G, ∑ c : G × G, if (R a b ∧ R a c.1) then 1 else 0) ≤ B * (B * Nv) := by
    intro a
    rw [sum_ite_and (fun b : G => R a b) (fun c : G × G => R a c.1)]
    have h1 : (∑ b : G, if R a b then 1 else 0) ≤ B := by
      rw [← Finset.card_filter]
      exact hB a
    have h2 : (∑ c : G × G, if R a c.1 then 1 else 0) ≤ B * Nv := by
      rw [Fintype.sum_prod_type]
      have hin : ∀ x : G, (∑ _y : G, if R a x then 1 else 0)
          = (if R a x then 1 else 0) * Nv := by
        intro x
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hNv]
      rw [Finset.sum_congr rfl (fun x _ => hin x), ← Finset.sum_mul, ← Finset.card_filter]
      exact Nat.mul_le_mul_right _ (hB a)
    exact Nat.mul_le_mul h1 h2
  rw [Finset.card_filter, Fintype.sum_prod_type, Fintype.sum_prod_type]
  calc (∑ a : G, ∑ b : G, ∑ c : G × G, if (R a b ∧ R a c.1) then 1 else 0)
      ≤ ∑ _a : G, B * (B * Nv) := Finset.sum_le_sum (fun a _ => hstep a)
    _ = Nv * (B * (B * Nv)) := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, hNv]
    _ = (Nv * B) ^ 2 := by ring

namespace QuadG

variable {G : Type*}

/-- Relabel `(L,M,P,N) ↦ (L,P,M,N)`. -/
def swapMid : QuadG G ≃ QuadG G where
  toFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  invFun q := ((q.1.1, q.2.1), (q.1.2, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (L,N,M,P)`. -/
def toLN : QuadG G ≃ QuadG G where
  toFun q := ((q.1.1, q.2.2), (q.1.2, q.2.1))
  invFun r := ((r.1.1, r.2.1), (r.2.2, r.1.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (M,L,P,N)`. -/
def hubM : QuadG G ≃ QuadG G where
  toFun q := ((q.1.2, q.1.1), (q.2.1, q.2.2))
  invFun q := ((q.1.2, q.1.1), (q.2.1, q.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (P,L,N,M)`. -/
def hubP : QuadG G ≃ QuadG G where
  toFun q := ((q.2.1, q.1.1), (q.2.2, q.1.2))
  invFun r := ((r.1.2, r.2.2), (r.1.1, r.2.1))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Relabel `(L,M,P,N) ↦ (N,L,M,P)`. -/
def hubN : QuadG G ≃ QuadG G where
  toFun q := ((q.2.2, q.1.1), (q.1.2, q.2.1))
  invFun r := ((r.1.2, r.2.1), (r.2.2, r.1.1))
  left_inv _ := rfl
  right_inv _ := rfl

end QuadG

/-- A shape that becomes "two disjoint related pairs" after relabelling. -/
theorem card_relShape_disj_le (R : G → G → Prop) [DecidableRel R] {B : ℕ}
    (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B)
    (e : QuadG G ≃ QuadG G) (P : QuadG G → Prop) [DecidablePred P]
    (hP : ∀ q, P q ↔ (R (e q).1.1 (e q).1.2 ∧ R (e q).2.1 (e q).2.2)) :
    (Finset.univ.filter P).card ≤ (Fintype.card G * B) ^ 2 := by
  classical
  have h1 : Finset.univ.filter P
      = Finset.univ.filter (fun q : QuadG G =>
          R (e q).1.1 (e q).1.2 ∧ R (e q).2.1 (e q).2.2) :=
    Finset.filter_congr (fun q _ => hP q)
  have h2 := card_filter_comp_equiv (A := QuadG G) e
    (fun q => R q.1.1 q.1.2 ∧ R q.2.1 q.2.2)
  rw [h1, h2]
  convert card_relDisj_le R hB using 3

/-- A shape that becomes "two related pairs sharing a hub" after relabelling. -/
theorem card_relShape_shared_le (R : G → G → Prop) [DecidableRel R] {B : ℕ}
    (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B)
    (e : QuadG G ≃ QuadG G) (P : QuadG G → Prop) [DecidablePred P]
    (hP : ∀ q, P q ↔ (R (e q).1.1 (e q).1.2 ∧ R (e q).1.1 (e q).2.1)) :
    (Finset.univ.filter P).card ≤ (Fintype.card G * B) ^ 2 := by
  classical
  have h1 : Finset.univ.filter P
      = Finset.univ.filter (fun q : QuadG G =>
          R (e q).1.1 (e q).1.2 ∧ R (e q).1.1 (e q).2.1) :=
    Finset.filter_congr (fun q _ => hP q)
  have h2 := card_filter_comp_equiv (A := QuadG G) e
    (fun q => R q.1.1 q.1.2 ∧ R q.1.1 q.2.1)
  rw [h1, h2]
  convert card_relShared_le R hB using 3

/-- **The four-vertex count.**  In a graph on `G` where every point has degree at most
`B`, the quadruples with no isolated member number at most `7·(|G|·B)²`.  This is the
estimate of Proposition C.1, abstracted so that the zoom-in and zoom-out
analogues can reuse it. -/
theorem card_relNoIsolated_le (R : G → G → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) {B : ℕ}
    (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B) :
    (Finset.univ.filter (fun q : QuadG G =>
        (R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2)
        ∧ (R q.1.2 q.1.1 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2)
        ∧ (R q.2.1 q.1.1 ∨ R q.2.1 q.1.2 ∨ R q.2.1 q.2.2)
        ∧ (R q.2.2 q.1.1 ∨ R q.2.2 q.1.2 ∨ R q.2.2 q.2.1))).card
      ≤ 7 * (Fintype.card G * B) ^ 2 := by
  classical
  have hcomm : ∀ a b : G, R a b ↔ R b a := fun a b => ⟨hsymm a b, hsymm b a⟩
  have hb1 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.2.1 q.2.2)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_disj_le R hB (Equiv.refl _)
      (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.2.1 q.2.2) (fun q => Iff.rfl)
  have hb2 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.1 ∧ R q.1.2 q.2.2)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_disj_le R hB QuadG.swapMid
      (fun q : QuadG G => R q.1.1 q.2.1 ∧ R q.1.2 q.2.2) (fun q => Iff.rfl)
  have hb3 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.2 ∧ R q.1.2 q.2.1)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_disj_le R hB QuadG.toLN
      (fun q : QuadG G => R q.1.1 q.2.2 ∧ R q.1.2 q.2.1) (fun q => Iff.rfl)
  have hb4 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.1 q.2.1)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_shared_le R hB (Equiv.refl _)
      (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.1 q.2.1) (fun q => Iff.rfl)
  have hb5 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.2 q.2.1)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_shared_le R hB QuadG.hubM
      (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.2 q.2.1) (fun q => and_congr (hcomm _ _) Iff.rfl)
  have hb6 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.1 ∧ R q.2.1 q.2.2)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_shared_le R hB QuadG.hubP
      (fun q : QuadG G => R q.1.1 q.2.1 ∧ R q.2.1 q.2.2) (fun q => and_congr (hcomm _ _) Iff.rfl)
  have hb7 : (Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.2 ∧ R q.1.2 q.2.2)).card
      ≤ (Fintype.card G * B) ^ 2 :=
    card_relShape_shared_le R hB QuadG.hubN
      (fun q : QuadG G => R q.1.1 q.2.2 ∧ R q.1.2 q.2.2) (fun q => and_congr (hcomm _ _) (hcomm _ _))
  set S1 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.2.1 q.2.2) with hS1
  set S2 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.1 ∧ R q.1.2 q.2.2) with hS2
  set S3 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.2 ∧ R q.1.2 q.2.1) with hS3
  set S4 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.1 q.2.1) with hS4
  set S5 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.1.2 ∧ R q.1.2 q.2.1) with hS5
  set S6 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.1 ∧ R q.2.1 q.2.2) with hS6
  set S7 := Finset.univ.filter (fun q : QuadG G => R q.1.1 q.2.2 ∧ R q.1.2 q.2.2) with hS7
  have hsub : (Finset.univ.filter (fun q : QuadG G =>
      (R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2)
      ∧ (R q.1.2 q.1.1 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2)
      ∧ (R q.2.1 q.1.1 ∨ R q.2.1 q.1.2 ∨ R q.2.1 q.2.2)
      ∧ (R q.2.2 q.1.1 ∨ R q.2.2 q.1.2 ∨ R q.2.2 q.2.1)))
      ⊆ ((((((S1 ∪ S2) ∪ S3) ∪ S4) ∪ S5) ∪ S6) ∪ S7) := by
    intro q hq
    obtain ⟨n1, n2, n3, n4⟩ := (Finset.mem_filter.mp hq).2
    have h1 : R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2 := n1
    have h2 : R q.1.1 q.1.2 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2 := by
      rcases n2 with h | h | h
      · exact Or.inl ((hcomm _ _).mp h)
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    have h3 : R q.1.1 q.2.1 ∨ R q.1.2 q.2.1 ∨ R q.2.1 q.2.2 := by
      rcases n3 with h | h | h
      · exact Or.inl ((hcomm _ _).mp h)
      · exact Or.inr (Or.inl ((hcomm _ _).mp h))
      · exact Or.inr (Or.inr h)
    have h4 : R q.1.1 q.2.2 ∨ R q.1.2 q.2.2 ∨ R q.2.1 q.2.2 := by
      rcases n4 with h | h | h
      · exact Or.inl ((hcomm _ _).mp h)
      · exact Or.inr (Or.inl ((hcomm _ _).mp h))
      · exact Or.inr (Or.inr ((hcomm _ _).mp h))
    simp only [hS1, hS2, hS3, hS4, hS5, hS6, hS7, Finset.mem_union, Finset.mem_filter,
      Finset.mem_univ, true_and]
    rcases no_isolated_cases h1 h2 h3 h4 with
      ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩ | ⟨a, b, c⟩
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl ⟨a, b⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b⟩)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b⟩))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨a, b⟩)))
    · exact Or.inl (Or.inl (Or.inr ⟨a, b⟩))
    · exact Or.inl (Or.inr ⟨a, c⟩)
    · exact Or.inr ⟨a, b⟩
  exact le_trans (Finset.card_le_card hsub)
    (card_union_seven_le S1 S2 S3 S4 S5 S6 S7 _ hb1 hb2 hb3 hb4 hb5 hb6 hb7)

end GenericCount

section GenericMoment

variable {G : Type*} [Fintype G] [DecidableEq G] {A : Type*} [Fintype A] [Nonempty A]

omit [DecidableEq G] in
/-- **The fourth-moment method, abstractly.**  If each `D L` is bounded by `1` and a product
of four vanishes as soon as one of the four is unrelated to the other three, then the fourth
moment of `∑_L D L` is at most the number of quadruples with no isolated member. -/
theorem avg_sum_pow_four_le (D : G → A → ℝ) (R : G → G → Prop) [DecidableRel R]
    (hbnd : ∀ L X, |D L X| ≤ 1)
    (hvanish : ∀ L M P N : G, ¬ R L M → ¬ R L P → ¬ R L N →
      Probability.avg (fun X => D L X * D M X * D P X * D N X) = 0) :
    Probability.avg (fun X : A => (∑ L : G, D L X) ^ 4)
      ≤ ((Finset.univ.filter (fun q : QuadG G =>
          (R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2)
          ∧ (R q.1.2 q.1.1 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2)
          ∧ (R q.2.1 q.1.1 ∨ R q.2.1 q.1.2 ∨ R q.2.1 q.2.2)
          ∧ (R q.2.2 q.1.1 ∨ R q.2.2 q.1.2 ∨ R q.2.2 q.2.1))).card : ℝ) := by
  classical
  set T : Finset (QuadG G) := Finset.univ.filter (fun q : QuadG G =>
      (R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2)
      ∧ (R q.1.2 q.1.1 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2)
      ∧ (R q.2.1 q.1.1 ∨ R q.2.1 q.1.2 ∨ R q.2.1 q.2.2)
      ∧ (R q.2.2 q.1.1 ∨ R q.2.2 q.1.2 ∨ R q.2.2 q.2.1)) with hT
  have hexp : ∀ X : A, (∑ L : G, D L X) ^ 4
      = ∑ q : QuadG G, D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X := by
    intro X
    calc (∑ L : G, D L X) ^ 4
        = ((∑ L : G, D L X) * (∑ L : G, D L X))
          * ((∑ L : G, D L X) * (∑ L : G, D L X)) := by ring
      _ = (∑ p : G × G, D p.1 X * D p.2 X) * (∑ p : G × G, D p.1 X * D p.2 X) := by
          rw [sum_mul_sum_prod (fun L : G => D L X) (fun L : G => D L X)]
      _ = ∑ q : QuadG G, (D q.1.1 X * D q.1.2 X) * (D q.2.1 X * D q.2.2 X) :=
          sum_mul_sum_prod _ _
      _ = ∑ q : QuadG G, D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X :=
          Finset.sum_congr rfl (fun q _ => by ring)
  rw [congrArg Probability.avg (funext hexp),
    avg_sum (fun (q : QuadG G) (X : A) => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)]
  have hzero : ∀ q ∈ (Finset.univ : Finset (QuadG G)), q ∉ T →
      Probability.avg (fun X : A => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X) = 0 := by
    intro q _ hq
    have hor : ¬ ((R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2)
        ∧ (R q.1.2 q.1.1 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2)
        ∧ (R q.2.1 q.1.1 ∨ R q.2.1 q.1.2 ∨ R q.2.1 q.2.2)
        ∧ (R q.2.2 q.1.1 ∨ R q.2.2 q.1.2 ∨ R q.2.2 q.2.1)) := fun h =>
      hq (by rw [hT]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ q, h⟩)
    by_cases c1 : R q.1.1 q.1.2 ∨ R q.1.1 q.2.1 ∨ R q.1.1 q.2.2
    · by_cases c2 : R q.1.2 q.1.1 ∨ R q.1.2 q.2.1 ∨ R q.1.2 q.2.2
      · by_cases c3 : R q.2.1 q.1.1 ∨ R q.2.1 q.1.2 ∨ R q.2.1 q.2.2
        · have c4 : ¬ (R q.2.2 q.1.1 ∨ R q.2.2 q.1.2 ∨ R q.2.2 q.2.1) := by
            intro h
            exact absurd ⟨c1, c2, c3, h⟩ hor
          push Not at c4
          rw [show (fun X : A => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)
              = (fun X : A => D q.2.2 X * D q.1.1 X * D q.1.2 X * D q.2.1 X) from
            funext fun X => by ring]
          exact hvanish _ _ _ _ c4.1 c4.2.1 c4.2.2
        · push Not at c3
          rw [show (fun X : A => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)
              = (fun X : A => D q.2.1 X * D q.1.1 X * D q.1.2 X * D q.2.2 X) from
            funext fun X => by ring]
          exact hvanish _ _ _ _ c3.1 c3.2.1 c3.2.2
      · push Not at c2
        rw [show (fun X : A => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X)
            = (fun X : A => D q.1.2 X * D q.1.1 X * D q.2.1 X * D q.2.2 X) from
          funext fun X => by ring]
        exact hvanish _ _ _ _ c2.1 c2.2.1 c2.2.2
    · push Not at c1
      exact hvanish _ _ _ _ c1.1 c1.2.1 c1.2.2
  rw [← Finset.sum_subset (Finset.subset_univ T) hzero]
  have hone : ∀ q ∈ T,
      Probability.avg (fun X : A => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X) ≤ 1 := by
    intro q _
    refine le_trans (le_abs_self _) ?_
    refine abs_avg_le_one ?_
    intro X
    calc |D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X|
        = |D q.1.1 X| * |D q.1.2 X| * |D q.2.1 X| * |D q.2.2 X| := by
          rw [abs_mul, abs_mul, abs_mul]
      _ ≤ 1 * 1 * 1 * 1 :=
          mul_le_mul (mul_le_mul (mul_le_mul (hbnd q.1.1 X) (hbnd q.1.2 X)
              (abs_nonneg _) (by norm_num)) (hbnd q.2.1 X) (abs_nonneg _) (by norm_num))
            (hbnd q.2.2 X) (abs_nonneg _) (by norm_num)
      _ = 1 := by norm_num
  calc (∑ q ∈ T, Probability.avg (fun X : A => D q.1.1 X * D q.1.2 X * D q.2.1 X * D q.2.2 X))
      ≤ ∑ _q ∈ T, (1 : ℝ) := Finset.sum_le_sum hone
    _ = (T.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]

/-- **Proposition C.1, abstractly**.  Markov's inequality on the fourth moment: the
fraction of sample points at which `∑_L D L` deviates by `t` is at most `7·(|G|·B)⁴/t⁴`. -/
theorem card_filter_dev_le (D : G → A → ℝ) (R : G → G → Prop) [DecidableRel R]
    (hsymm : ∀ a b, R a b → R b a) (hbnd : ∀ L X, |D L X| ≤ 1)
    (hvanish : ∀ L M P N : G, ¬ R L M → ¬ R L P → ¬ R L N →
      Probability.avg (fun X => D L X * D M X * D P X * D N X) = 0)
    {B : ℕ} (hB : ∀ a : G, (Finset.univ.filter (fun b => R a b)).card ≤ B)
    {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun X : A => t ≤ |∑ L : G, D L X|)).card : ℝ)
      / (Fintype.card A : ℝ)
      ≤ 7 * ((Fintype.card G : ℝ) * B) ^ 2 / t ^ 4 := by
  classical
  set f : A → ℝ := fun X => (∑ L : G, D L X) ^ 4 with hf
  have hnn : ∀ X, 0 ≤ f X := fun X => by positivity
  have hfilter : (Finset.univ.filter (fun X : A => t ≤ |∑ L : G, D L X|))
      = Finset.univ.filter (fun X => t ^ 4 ≤ f X) :=
    Finset.filter_congr (fun X _ => le_abs_iff_pow_four_le ht.le)
  have hmark := card_filter_div_le f hnn (t := t ^ 4) (by positivity)
  rw [hfilter]
  refine le_trans hmark ?_
  have havg : Probability.avg f ≤ 7 * ((Fintype.card G : ℝ) * B) ^ 2 := by
    refine le_trans (avg_sum_pow_four_le D R hbnd hvanish) ?_
    exact_mod_cast card_relNoIsolated_le R hsymm hB
  exact div_le_div_of_nonneg_right havg (by positivity) |>.trans_eq rfl

end GenericMoment


omit [DecidableEq V] in
/-- The number of `ℓ`-spaces above a fixed `q`-space is `[k-q, ℓ-q]`. -/
theorem card_grSlice_top_finrank {ell q : ℕ} (hq : q ≤ ell) {T : Submodule F2 V}
    (hT : Module.finrank F2 T = q) :
    (grSlice ell T ⊤).card = gauss2 (Module.finrank F2 V - q) (ell - q) := by
  classical
  have hell' : ell = q + (ell - q) := by omega
  rw [card_grSlice_eq_card_grVertex (le_top) hT hell',
    ← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  congr 1
  have h := finrank_intervalAmbient_top T
  rw [hT] at h
  omega

open Boolean
open Classical in
/-- **The number of `ℓ`-spaces through `v` meeting `L` above `v`** is at most
`(2^ℓ-1)·[k-2, ℓ-2]`: such a space contains a plane `Span{v,u}` with `u` a nonzero point of
`L` other than `v`.  This is the zoom-in analogue of `card_meets_le`. -/
theorem card_meets_star_le {ell : ℕ} (hell : 2 ≤ ell) {v : V} (hv0 : v ≠ 0)
    (L : GrVertex ell V) :
    ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).filter
        (fun M : GrVertex ell V =>
          ¬ ((L : Submodule F2 V) ⊓ (M : Submodule F2 V)
              ≤ Submodule.span F2 ({v} : Set V)))).card
      ≤ (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 2) (ell - 2) := by
  classical
  have hsub : ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).filter
      (fun M : GrVertex ell V =>
        ¬ ((L : Submodule F2 V) ⊓ (M : Submodule F2 V)
            ≤ Submodule.span F2 ({v} : Set V))))
      ⊆ ((nzPts (L : Submodule F2 V)).erase v).biUnion
          (fun w => grSlice ell (Submodule.span F2 ({v, w} : Set V)) ⊤) := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨hMslice, hMne⟩ := hM
    rw [mem_grSlice] at hMslice
    have hvM : v ∈ (M : Submodule F2 V) :=
      hMslice.1 (Submodule.mem_span_singleton_self v)
    obtain ⟨u, hu, hunot⟩ := IsConcreteLE.not_le_iff_exists.mp hMne
    have huL : u ∈ (L : Submodule F2 V) := (Submodule.mem_inf.mp hu).1
    have huM : u ∈ (M : Submodule F2 V) := (Submodule.mem_inf.mp hu).2
    have hu0 : u ≠ 0 := by rintro rfl; exact hunot (Submodule.zero_mem _)
    have huv : u ≠ v := by
      rintro rfl
      exact hunot (Submodule.mem_span_singleton_self u)
    refine Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩
    · refine Finset.mem_erase.mpr ⟨huv, ?_⟩
      unfold nzPts
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huL, hu0⟩
    · rw [mem_grSlice]
      refine ⟨?_, le_top⟩
      rw [Submodule.span_le]
      rintro z hz
      rcases hz with hz | hz
      · rw [hz]; exact hvM
      · rw [Set.mem_singleton_iff] at hz; rw [hz]; exact huM
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hconst : ∀ w ∈ (nzPts (L : Submodule F2 V)).erase v,
      (grSlice ell (Submodule.span F2 ({v, w} : Set V)) ⊤).card
        = gauss2 (Module.finrank F2 V - 2) (ell - 2) := by
    intro w hw
    have hwv : w ≠ v := (Finset.mem_erase.mp hw).1
    have hw0 : w ≠ 0 := by
      have := (Finset.mem_erase.mp hw).2
      unfold nzPts at this
      exact (Finset.mem_filter.mp this).2.2
    refine card_grSlice_top_finrank (by omega) ?_
    exact finrank_span_pair_eq_two_iff'.mpr ⟨hw0, hv0, fun h => hwv h.symm⟩
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul]
  refine Nat.mul_le_mul_right _ ?_
  calc ((nzPts (L : Submodule F2 V)).erase v).card
      ≤ (nzPts (L : Submodule F2 V)).card := Finset.card_erase_le
    _ = 2 ^ ell - 1 := card_nzPts L

/-- The star of `v`: the `ℓ`-spaces through `v`, as a type. -/
abbrev Star (ell : ℕ) (v : V) : Type u :=
  ↥(grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤)

omit [DecidableEq V] in
/-- The star of a nonzero point `v` — the `ℓ`-spaces through `v` — has `[k-1, ℓ-1]`
members. -/
theorem card_Star {ell : ℕ} (hell : 1 ≤ ell) {v : V} (hv0 : v ≠ 0) :
    Fintype.card (Star ell v) = gauss2 (Module.finrank F2 V - 1) (ell - 1) := by
  rw [Fintype.card_coe]
  exact card_grSlice_line hell hv0

/-- Every space in the star of `v` counts `v` among its nonzero points. -/
theorem mem_nzPts_of_mem_Star {ell : ℕ} {v : V} (hv0 : v ≠ 0) (L : Star ell v) :
    v ∈ nzPts ((L : GrVertex ell V) : Submodule F2 V) := by
  classical
  have hL := (mem_grSlice (ell := ell)).mp L.2
  have hvL : v ∈ ((L : GrVertex ell V) : Submodule F2 V) :=
    hL.1 (Submodule.mem_span_singleton_self v)
  unfold nzPts
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨hvL, hv0⟩

open Boolean
open Classical in
/-- **The zoom-in analogue of Proposition C.1**.  Conditioned on `X_v = +1`, the
count of accepted `ℓ`-spaces through `v` concentrates: the fraction of sign patterns on which
it deviates by `t` is at most `7·([k-1 ℓ-1]·(2^ℓ-1)·[k-2 ℓ-2])²/t⁴`. -/
theorem card_filter_star_dev_le {ell : ℕ} (hell : 2 ≤ ell) {v : V} (hv0 : v ≠ 0) (j : ℕ)
    (b : Bool) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun X : V → Bool =>
        t ≤ |∑ L : Star ell v, devQv ell j v b (L : GrVertex ell V) X|)).card : ℝ)
      / (Fintype.card (V → Bool) : ℝ)
      ≤ 7 * ((gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
          * (((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℕ) : ℝ)) ^ 2
        / t ^ 4 := by
  classical
  set R : Star ell v → Star ell v → Prop := fun a b =>
    ¬ ((((a : GrVertex ell V) : Submodule F2 V)
          ⊓ ((b : GrVertex ell V) : Submodule F2 V))
        ≤ Submodule.span F2 ({v} : Set V)) with hR
  have hsymm : ∀ a b : Star ell v, R a b → R b a := by
    intro a b hab
    simp only [hR] at hab ⊢
    rwa [inf_comm]
  have hbnd : ∀ (L : Star ell v) (X : V → Bool),
      |devQv ell j v b (L : GrVertex ell V) X| ≤ 1 := fun L X => abs_devQv_le ell j v b _ X
  have hvanish : ∀ L M P N : Star ell v, ¬ R L M → ¬ R L P → ¬ R L N →
      Probability.avg (fun X : V → Bool =>
        devQv ell j v b (L : GrVertex ell V) X * devQv ell j v b (M : GrVertex ell V) X
          * devQv ell j v b (P : GrVertex ell V) X
          * devQv ell j v b (N : GrVertex ell V) X) = 0 := by
    intro L M P N hM hP hN
    simp only [hR, not_not] at hM hP hN
    exact avg_devQv_quad_eq_zero ell j v b _ _ _ _ (mem_nzPts_of_mem_Star hv0 L) hM hP hN
  have hB : ∀ a : Star ell v,
      (Finset.univ.filter (fun b : Star ell v => R a b)).card
        ≤ (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 2) (ell - 2) := by
    intro a
    have hcoe := card_filter_coe_prop
      (A := grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤)
      (P := fun M : GrVertex ell V =>
        ¬ ((((a : GrVertex ell V) : Submodule F2 V) ⊓ (M : Submodule F2 V))
            ≤ Submodule.span F2 ({v} : Set V)))
    have hmain := card_meets_star_le (V := V) hell hv0 (a : GrVertex ell V)
    rw [← hcoe] at hmain
    convert hmain using 2
  have := card_filter_dev_le
    (fun (L : Star ell v) (X : V → Bool) => devQv ell j v b (L : GrVertex ell V) X)
    R hsymm hbnd hvanish hB ht
  rw [card_Star (by omega) hv0] at this
  exact this


omit [DecidableEq V] in
/-- The size of an interval of the Grassmann graph: `|Gr[A,B]| = [k-a-c, ℓ-a]` where `a` is
the dimension of `A` and `c` the codimension of `B`. -/
theorem card_grSlice_finrank {ell a c : ℕ} {A B : Submodule F2 V} (hAB : A ≤ B)
    (ha : Module.finrank F2 A = a) (hc : submoduleCodim B = c) (hle : a ≤ ell) :
    (grSlice ell A B).card = gauss2 (Module.finrank F2 V - a - c) (ell - a) := by
  classical
  have hell' : ell = a + (ell - a) := by omega
  rw [card_grSlice_eq_card_grVertex hAB ha hell', ← Nat.card_eq_fintype_card,
    card_grVertex_eq_gauss2]
  congr 1
  have h := finrank_intervalAmbient hAB
  rw [grCoorder, ha, hc] at h
  omega

/-- The `ℓ`-spaces inside a hyperplane, as a type. -/
abbrev OutSlice (ell : ℕ) (W : Submodule F2 V) : Type u := ↥(grSlice ell ⊥ W)

omit [DecidableEq V] in
/-- The `ℓ`-spaces inside a hyperplane number `[k-1, ℓ]`. -/
theorem card_OutSlice {ell : ℕ} {W : Submodule F2 V} (hW : submoduleCodim W = 1) :
    Fintype.card (OutSlice ell W) = gauss2 (Module.finrank F2 V - 1) ell := by
  classical
  rw [Fintype.card_coe,
    card_grSlice_finrank (a := 0) (c := 1) bot_le (finrank_bot F2 V) hW (Nat.zero_le _)]
  simp

open Boolean
open Classical in
/-- **The number of `ℓ`-spaces inside `W` meeting `L`** is at most `(2^ℓ-1)·[k-2, ℓ-1]`.
This is the zoom-out analogue of `card_meets_le`. -/
theorem card_meets_out_le {ell : ℕ} (hell : 1 ≤ ell) {W : Submodule F2 V}
    (hW : submoduleCodim W = 1) (L : GrVertex ell V) (hLW : (L : Submodule F2 V) ≤ W) :
    ((grSlice ell ⊥ W).filter (fun M : GrVertex ell V =>
        (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥)).card
      ≤ (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1 - 1) (ell - 1) := by
  classical
  have hsub : ((grSlice ell ⊥ W).filter (fun M : GrVertex ell V =>
      (L : Submodule F2 V) ⊓ (M : Submodule F2 V) ≠ ⊥))
      ⊆ (nzPts (L : Submodule F2 V)).biUnion
          (fun u => grSlice ell (Submodule.span F2 ({u} : Set V)) W) := by
    intro M hM
    rw [Finset.mem_filter] at hM
    obtain ⟨hMslice, hMne⟩ := hM
    rw [mem_grSlice] at hMslice
    obtain ⟨u, hu, hu0⟩ := (Submodule.ne_bot_iff _).mp hMne
    have huL : u ∈ (L : Submodule F2 V) := (Submodule.mem_inf.mp hu).1
    have huM : u ∈ (M : Submodule F2 V) := (Submodule.mem_inf.mp hu).2
    refine Finset.mem_biUnion.mpr ⟨u, ?_, ?_⟩
    · unfold nzPts
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨huL, hu0⟩
    · rw [mem_grSlice]
      refine ⟨?_, hMslice.2⟩
      rw [Submodule.span_le]
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact huM
  refine le_trans (Finset.card_le_card hsub) ?_
  refine le_trans Finset.card_biUnion_le ?_
  have hconst : ∀ u ∈ nzPts (L : Submodule F2 V),
      (grSlice ell (Submodule.span F2 ({u} : Set V)) W).card
        = gauss2 (Module.finrank F2 V - 1 - 1) (ell - 1) := by
    intro u hu
    unfold nzPts at hu
    have hu' := Finset.mem_filter.mp hu
    have huL : u ∈ (L : Submodule F2 V) := hu'.2.1
    have hu0 : u ≠ 0 := hu'.2.2
    have hle : Submodule.span F2 ({u} : Set V) ≤ W := by
      rw [Submodule.span_le]
      rintro z hz
      rw [Set.mem_singleton_iff] at hz
      rw [hz]
      exact hLW huL
    exact card_grSlice_finrank hle (finrank_span_singleton (K := F2) hu0) hW hell
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul, card_nzPts L]

omit [DecidableEq V] in
/-- Members of the out-slice of `W` are contained in `W`. -/
theorem le_of_mem_OutSlice {ell : ℕ} {W : Submodule F2 V} (L : OutSlice ell W) :
    ((L : GrVertex ell V) : Submodule F2 V) ≤ W :=
  ((mem_grSlice (ell := ell)).mp L.2).2

open Boolean
open Classical in
/-- **The zoom-out analogue of Proposition C.1**.  The number of accepted
`ℓ`-spaces inside a hyperplane `W` concentrates, by the same fourth-moment argument. -/
theorem card_filter_out_dev_le {ell : ℕ} (hell : 1 ≤ ell) {W : Submodule F2 V}
    (hW : submoduleCodim W = 1) (j : ℕ) {t : ℝ} (ht : 0 < t) :
    ((Finset.univ.filter (fun X : V → Bool =>
        t ≤ |∑ L : OutSlice ell W, devQ ell j (L : GrVertex ell V) X|)).card : ℝ)
      / (Fintype.card (V → Bool) : ℝ)
      ≤ 7 * ((gauss2 (Module.finrank F2 V - 1) ell : ℝ)
          * (((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1 - 1) (ell - 1) : ℕ) : ℝ)) ^ 2
        / t ^ 4 := by
  classical
  set R : OutSlice ell W → OutSlice ell W → Prop := fun a b =>
    (((a : GrVertex ell V) : Submodule F2 V) ⊓ ((b : GrVertex ell V) : Submodule F2 V))
      ≠ ⊥ with hR
  have hsymm : ∀ a b : OutSlice ell W, R a b → R b a := by
    intro a b hab
    simp only [hR] at hab ⊢
    rwa [inf_comm]
  have hbnd : ∀ (L : OutSlice ell W) (X : V → Bool),
      |devQ ell j (L : GrVertex ell V) X| ≤ 1 := fun L X => abs_devQ_le ell j _ X
  have hvanish : ∀ L M P N : OutSlice ell W, ¬ R L M → ¬ R L P → ¬ R L N →
      Probability.avg (fun X : V → Bool =>
        devQ ell j (L : GrVertex ell V) X * devQ ell j (M : GrVertex ell V) X
          * devQ ell j (P : GrVertex ell V) X * devQ ell j (N : GrVertex ell V) X) = 0 := by
    intro L M P N hM hP hN
    simp only [hR, not_not] at hM hP hN
    exact avg_devQ_quad_eq_zero ell j _ _ _ _ hM hP hN
  have hB : ∀ a : OutSlice ell W,
      (Finset.univ.filter (fun b : OutSlice ell W => R a b)).card
        ≤ (2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1 - 1) (ell - 1) := by
    intro a
    have hcoe := card_filter_coe_prop
      (A := grSlice ell (⊥ : Submodule F2 V) W)
      (P := fun M : GrVertex ell V =>
        (((a : GrVertex ell V) : Submodule F2 V) ⊓ (M : Submodule F2 V)) ≠ ⊥)
    have hmain := card_meets_out_le (V := V) hell hW (a : GrVertex ell V)
      (le_of_mem_OutSlice a)
    rw [← hcoe] at hmain
    convert hmain using 2
  have := card_filter_dev_le
    (fun (L : OutSlice ell W) (X : V → Bool) => devQ ell j (L : GrVertex ell V) X)
    R hsymm hbnd hvanish hB ht
  rw [card_OutSlice hW] at this
  exact this


/-- Subtracting a constant from an average pushes it inside the sum.  This is the step that
turns the zoom-average deviation into an average of `devQ`. -/
theorem avgOn_sub_of_card_ne_zero {α : Type*} [DecidableEq α] (s : Finset α) (f : α → ℝ)
    (m : ℝ) (hs : s.card ≠ 0) :
    Probability.avgOn s f - m = (∑ L ∈ s, (f L - m)) / (s.card : ℝ) := by
  classical
  unfold Probability.avgOn
  rw [dite_eq_right hs, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, sub_div]
  have hc : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
  field_simp

open Boolean
open Classical in
/-- **The zoom-out density deviates by the centred count.** -/
theorem zoomAvg_out_sub (ell j : ℕ) {W : Submodule F2 V}
    (hs : (grSlice ell (⊥ : Submodule F2 V) W).card ≠ 0) (X : V → Bool) :
    zoomAvg ell ⊥ W (grIndicator (randSet ell j X)) - binTail (2 ^ ell - 1) j
      = (∑ L : OutSlice ell W, devQ ell j (L : GrVertex ell V) X)
        / ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) := by
  classical
  rw [Finset.sum_coe_sort (grSlice ell (⊥ : Submodule F2 V) W)
    (fun L => devQ ell j L X)]
  unfold zoomAvg
  rw [avgOn_sub_of_card_ne_zero _ _ _ hs]
  congr 1

open Boolean
open Classical in
/-- **The zoom-in density deviates by the conditioned centred count**, on the event that the
sign at `v` is the one being conditioned on. -/
theorem zoomAvg_star_sub (ell j : ℕ) {v : V} (b : Bool) (X : V → Bool) (hX : X v = b)
    (hs : (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card ≠ 0) :
    zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤ (grIndicator (randSet ell (j + 1) X))
        - binTail (2 ^ ell - 2) (if b then j else j + 1)
      = (∑ L : Star ell v, devQv ell j v b (L : GrVertex ell V) X)
        / ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) := by
  classical
  have hupd : Function.update X v b = X := by
    funext u
    by_cases h : u = v
    · rw [h, Function.update_self, hX]
    · rw [Function.update_of_ne h]
  rw [Finset.sum_coe_sort (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤)
    (fun L => devQv ell j v b L X)]
  unfold zoomAvg
  rw [avgOn_sub_of_card_ne_zero _ _ _ hs]
  congr 1
  refine Finset.sum_congr rfl (fun L _ => ?_)
  unfold devQv grIndicator
  rw [hupd]

/-- **The union bound, in the form Appendix C needs it**.  If the fractions of the
sample space cut out by one distinguished bad set and two families of bad sets add up to less
than `1`, a sample point avoiding all of them exists. -/
theorem exists_notMem_of_frac_sum_lt {A : Type*} [Fintype A] [Nonempty A] [DecidableEq A]
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B0 : Finset A) (B1 : ι → Finset A) (B2 : κ → Finset A)
    (h : ((B0.card : ℝ) + ∑ i : ι, ((B1 i).card : ℝ) + ∑ k : κ, ((B2 k).card : ℝ))
      / (Fintype.card A : ℝ) < 1) :
    ∃ a : A, a ∉ B0 ∧ (∀ i : ι, a ∉ B1 i) ∧ (∀ k : κ, a ∉ B2 k) := by
  classical
  have hN : (0 : ℝ) < (Fintype.card A : ℝ) := by exact_mod_cast Fintype.card_pos
  set U : Finset A :=
    B0 ∪ (Finset.univ.biUnion B1) ∪ (Finset.univ.biUnion B2) with hU
  have hcard : (U.card : ℝ)
      ≤ (B0.card : ℝ) + ∑ i : ι, ((B1 i).card : ℝ) + ∑ k : κ, ((B2 k).card : ℝ) := by
    have h1 : U.card ≤ (B0 ∪ Finset.univ.biUnion B1).card + (Finset.univ.biUnion B2).card :=
      Finset.card_union_le _ _
    have h2 : (B0 ∪ Finset.univ.biUnion B1).card
        ≤ B0.card + (Finset.univ.biUnion B1).card := Finset.card_union_le _ _
    have h3 : (Finset.univ.biUnion B1).card ≤ ∑ i : ι, (B1 i).card := Finset.card_biUnion_le
    have h4 : (Finset.univ.biUnion B2).card ≤ ∑ k : κ, (B2 k).card := Finset.card_biUnion_le
    have : U.card ≤ B0.card + ∑ i : ι, (B1 i).card + ∑ k : κ, (B2 k).card := by omega
    calc (U.card : ℝ) ≤ ((B0.card + ∑ i : ι, (B1 i).card + ∑ k : κ, (B2 k).card : ℕ) : ℝ) := by
          exact_mod_cast this
      _ = (B0.card : ℝ) + ∑ i : ι, ((B1 i).card : ℝ) + ∑ k : κ, ((B2 k).card : ℝ) := by
          push_cast
          ring
  have hlt : (U.card : ℝ) < (Fintype.card A : ℝ) := by
    rw [div_lt_one hN] at h
    linarith
  have hUlt : U.card < Fintype.card A := by exact_mod_cast hlt
  have hne : (Finset.univ \ U).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff, Finset.card_univ,
      Finset.inter_eq_left.mpr (Finset.subset_univ U)]
    omega
  obtain ⟨a, ha⟩ := hne
  rw [Finset.mem_sdiff] at ha
  have hnot := ha.2
  refine ⟨a, ?_, ?_, ?_⟩
  · intro hmem
    exact hnot (by rw [hU]; exact Finset.mem_union_left _ (Finset.mem_union_left _ hmem))
  · intro i hmem
    refine hnot ?_
    rw [hU]
    exact Finset.mem_union_left _
      (Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨i, Finset.mem_univ i, hmem⟩))
  · intro k hmem
    refine hnot ?_
    rw [hU]
    exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hmem⟩)

/-- The shape the fourth-moment bound takes once the threshold is set to `|G|/q`. -/
theorem seven_bound {Nv B q c : ℝ} (hNv : 0 < Nv) (hB : 0 ≤ B) (hq : 0 < q) (hratio : B ≤ Nv * c) :
    7 * (Nv * B) ^ 2 / (Nv / q) ^ 4 ≤ 7 * q ^ 4 * c ^ 2 := by
  have hpow : (Nv / q) ^ 4 = Nv ^ 4 / q ^ 4 := by rw [div_pow]
  rw [hpow, div_div_eq_mul_div, div_le_iff₀ (by positivity)]
  have hsq : B ^ 2 ≤ (Nv * c) ^ 2 := by nlinarith
  have h2 : Nv ^ 2 * B ^ 2 ≤ Nv ^ 2 * (Nv * c) ^ 2 :=
    mul_le_mul_of_nonneg_left hsq (sq_nonneg Nv)
  have h3 : q ^ 4 * (Nv ^ 2 * B ^ 2) ≤ q ^ 4 * (Nv ^ 2 * (Nv * c) ^ 2) :=
    mul_le_mul_of_nonneg_left h2 (pow_pos hq 4).le
  nlinarith [h3]

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

omit [Fintype V] [DecidableEq V] in
/-- **The degree-to-size ratio of the star** is at most `2^{2ℓ+1-k}`. -/
theorem star_ratio_le {ell : ℕ} (hell : 2 ≤ ell) (hle : ell ≤ Module.finrank F2 V) :
    (((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 2) (ell - 2) : ℕ) : ℝ)
      ≤ (gauss2 (Module.finrank F2 V - 1) (ell - 1) : ℝ)
        * ((2 : ℝ) ^ (2 * ell + 1) / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  set k := Module.finrank F2 V with hk
  have hg : (0 : ℝ) < (gauss2 (k - 1) (ell - 1) : ℝ) := by
    have : 0 < gauss2 (k - 1) (ell - 1) := gauss2_pos (by omega)
    exact_mod_cast this
  have hratio : (gauss2 (k - 1 - 1) (ell - 1 - 1) : ℝ) / (gauss2 (k - 1) (ell - 1) : ℝ)
      ≤ (2 : ℝ) ^ (ell - 1 + 1) / (2 : ℝ) ^ (k - 1) :=
    gauss2_ratio_pred_le (by omega) (by omega)
  rw [show k - 1 - 1 = k - 2 from by omega, show ell - 1 - 1 = ell - 2 from by omega,
    show ell - 1 + 1 = ell from by omega] at hratio
  have hstep : (gauss2 (k - 2) (ell - 2) : ℝ)
      ≤ (gauss2 (k - 1) (ell - 1) : ℝ) * ((2 : ℝ) ^ ell / (2 : ℝ) ^ (k - 1)) :=
    (div_le_iff₀' hg).mp hratio
  have h2 : ((2 ^ ell - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ell := by
    have h1 : (1 : ℕ) ≤ 2 ^ ell := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    linarith
  have hpow : (2 : ℝ) ^ (2 * ell + 1) / (2 : ℝ) ^ k
      = (2 : ℝ) ^ ell * ((2 : ℝ) ^ ell / (2 : ℝ) ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, show 2 * ell + 1 = ell + ell + 1 from by ring, pow_succ, pow_add, pow_succ]
    field_simp
    ring_nf
    congr 1
    omega
  rw [hpow]
  have hgn : (0 : ℝ) ≤ (gauss2 (k - 2) (ell - 2) : ℝ) := by positivity
  push_cast
  calc ((2 ^ ell - 1 : ℕ) : ℝ) * (gauss2 (k - 2) (ell - 2) : ℝ)
      ≤ (2 : ℝ) ^ ell * (gauss2 (k - 2) (ell - 2) : ℝ) := by nlinarith
    _ ≤ (2 : ℝ) ^ ell
          * ((gauss2 (k - 1) (ell - 1) : ℝ) * ((2 : ℝ) ^ ell / (2 : ℝ) ^ (k - 1))) := by
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (gauss2 (k - 1) (ell - 1) : ℝ)
          * ((2 : ℝ) ^ ell * ((2 : ℝ) ^ ell / (2 : ℝ) ^ (k - 1))) := by ring

omit [Fintype V] [DecidableEq V] in
/-- **The degree-to-size ratio of a hyperplane's slice** is at most `2^{2ℓ+2-k}`. -/
theorem out_ratio_le {ell : ℕ} (hell : 1 ≤ ell) (hle : ell + 1 ≤ Module.finrank F2 V) :
    (((2 ^ ell - 1) * gauss2 (Module.finrank F2 V - 1 - 1) (ell - 1) : ℕ) : ℝ)
      ≤ (gauss2 (Module.finrank F2 V - 1) ell : ℝ)
        * ((2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ (Module.finrank F2 V)) := by
  classical
  set k := Module.finrank F2 V with hk
  have hg : (0 : ℝ) < (gauss2 (k - 1) ell : ℝ) := by
    have : 0 < gauss2 (k - 1) ell := gauss2_pos (by omega)
    exact_mod_cast this
  have hratio : (gauss2 (k - 1 - 1) (ell - 1) : ℝ) / (gauss2 (k - 1) ell : ℝ)
      ≤ (2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ (k - 1) :=
    gauss2_ratio_pred_le hell (by omega)
  have hstep : (gauss2 (k - 1 - 1) (ell - 1) : ℝ)
      ≤ (gauss2 (k - 1) ell : ℝ) * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ (k - 1)) :=
    (div_le_iff₀' hg).mp hratio
  have h2 : ((2 ^ ell - 1 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ell := by
    have h1 : (1 : ℕ) ≤ 2 ^ ell := Nat.one_le_two_pow
    push_cast [Nat.cast_sub h1]
    linarith
  have hpow : (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ k
      = (2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ (k - 1)) := by
    have hk1 : k = (k - 1) + 1 := by omega
    rw [hk1, show 2 * ell + 2 = ell + (ell + 1) + 1 from by ring, pow_succ, pow_add, pow_succ]
    field_simp
    ring_nf
    rw [show 1 + (k - 1) - 1 = k - 1 from by omega]
  rw [hpow]
  have hgn : (0 : ℝ) ≤ (gauss2 (k - 1 - 1) (ell - 1) : ℝ) := by positivity
  push_cast
  calc ((2 ^ ell - 1 : ℕ) : ℝ) * (gauss2 (k - 1 - 1) (ell - 1) : ℝ)
      ≤ (2 : ℝ) ^ ell * (gauss2 (k - 1 - 1) (ell - 1) : ℝ) := by nlinarith
    _ ≤ (2 : ℝ) ^ ell
          * ((gauss2 (k - 1) ell : ℝ) * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ (k - 1))) := by
        exact mul_le_mul_of_nonneg_left hstep (by positivity)
    _ = (gauss2 (k - 1) ell : ℝ)
          * ((2 : ℝ) ^ ell * ((2 : ℝ) ^ (ell + 1) / (2 : ℝ) ^ (k - 1))) := by ring


open Boolean
open Classical in
/-- **The zoom-in failure probability at one point and one sign** is `O(2^{8ℓ-2k})`. -/
theorem frac_star_bad_le {ell : ℕ} (hell : 2 ≤ ell) (hle : ell ≤ Module.finrank F2 V)
    {v : V} (hv0 : v ≠ 0) (j : ℕ) (b : Bool) :
    ((Finset.univ.filter (fun X : V → Bool =>
        ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) / 2 ^ ell
          ≤ |∑ L : Star ell v, devQv ell j v b (L : GrVertex ell V) X|)).card : ℝ)
      / (Fintype.card (V → Bool) : ℝ)
      ≤ 28 * (2 : ℝ) ^ (8 * ell) / (2 : ℝ) ^ (2 * Module.finrank F2 V) := by
  classical
  set k := Module.finrank F2 V with hk
  have hcard : ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ)
      = (gauss2 (k - 1) (ell - 1) : ℝ) := by
    rw [card_grSlice_line (by omega) hv0]
  have hNv : (0 : ℝ) < (gauss2 (k - 1) (ell - 1) : ℝ) := by
    have : 0 < gauss2 (k - 1) (ell - 1) := gauss2_pos (by omega)
    exact_mod_cast this
  have ht : (0 : ℝ) < (gauss2 (k - 1) (ell - 1) : ℝ) / 2 ^ ell := by positivity
  have hdev := card_filter_star_dev_le (V := V) hell hv0 j b (t := (gauss2 (k - 1) (ell - 1) : ℝ) / 2 ^ ell) ht
  rw [hcard]
  refine le_trans hdev ?_
  have hsb := seven_bound (Nv := (gauss2 (k - 1) (ell - 1) : ℝ))
    (B := (((2 ^ ell - 1) * gauss2 (k - 2) (ell - 2) : ℕ) : ℝ))
    (q := (2 : ℝ) ^ ell) (c := (2 : ℝ) ^ (2 * ell + 1) / (2 : ℝ) ^ k)
    hNv (by positivity) (by positivity) (star_ratio_le hell hle)
  refine le_trans hsb ?_
  rw [div_pow, ← pow_mul, ← pow_mul]
  have e1 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have e2 : (7 : ℝ) * 2 ^ (ell * 4) * 2 ^ ((2 * ell + 1) * 2) = 28 * 2 ^ (8 * ell) := by
    rw [mul_assoc, ← pow_add, show ell * 4 + (2 * ell + 1) * 2 = 8 * ell + 2 from by ring,
      pow_add]
    ring
  rw [e1, ← mul_div_assoc, e2]

open Boolean
open Classical in
/-- **The zoom-out failure probability at one hyperplane** is `O(2^{8ℓ-2k})`. -/
theorem frac_out_bad_le {ell : ℕ} (hell : 1 ≤ ell) (hle : ell + 1 ≤ Module.finrank F2 V)
    {W : Submodule F2 V} (hW : submoduleCodim W = 1) (j : ℕ) :
    ((Finset.univ.filter (fun X : V → Bool =>
        ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) / 2 ^ ell
          ≤ |∑ L : OutSlice ell W, devQ ell j (L : GrVertex ell V) X|)).card : ℝ)
      / (Fintype.card (V → Bool) : ℝ)
      ≤ 112 * (2 : ℝ) ^ (8 * ell) / (2 : ℝ) ^ (2 * Module.finrank F2 V) := by
  classical
  set k := Module.finrank F2 V with hk
  have hcard : ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) = (gauss2 (k - 1) ell : ℝ) := by
    rw [card_grSlice_finrank (a := 0) (c := 1) bot_le (finrank_bot F2 V) hW (Nat.zero_le _)]
    simp only [Nat.sub_zero]
    rw [← hk]
  have hNv : (0 : ℝ) < (gauss2 (k - 1) ell : ℝ) := by
    have : 0 < gauss2 (k - 1) ell := gauss2_pos (by omega)
    exact_mod_cast this
  have ht : (0 : ℝ) < (gauss2 (k - 1) ell : ℝ) / 2 ^ ell := by positivity
  have hdev := card_filter_out_dev_le (V := V) hell hW j
    (t := (gauss2 (k - 1) ell : ℝ) / 2 ^ ell) ht
  rw [hcard]
  refine le_trans hdev ?_
  have hsb := seven_bound (Nv := (gauss2 (k - 1) ell : ℝ))
    (B := (((2 ^ ell - 1) * gauss2 (k - 1 - 1) (ell - 1) : ℕ) : ℝ))
    (q := (2 : ℝ) ^ ell) (c := (2 : ℝ) ^ (2 * ell + 2) / (2 : ℝ) ^ k)
    hNv (by positivity) (by positivity) (out_ratio_le hell hle)
  refine le_trans hsb ?_
  rw [div_pow, ← pow_mul, ← pow_mul]
  have e1 : ((2 : ℝ) ^ k) ^ 2 = (2 : ℝ) ^ (2 * k) := by rw [← pow_mul, mul_comm]
  have e2 : (7 : ℝ) * 2 ^ (ell * 4) * 2 ^ ((2 * ell + 2) * 2) = 112 * 2 ^ (8 * ell) := by
    rw [mul_assoc, ← pow_add, show ell * 4 + (2 * ell + 2) * 2 = 8 * ell + 4 from by ring,
      pow_add]
    ring
  rw [e1, ← mul_div_assoc, e2]

/-- Adding up the three families of failure fractions. -/
theorem frac_sum_le {A : Type*} [Fintype A] {ι κ : Type*} [Fintype ι] [Fintype κ]
    (B0 : Finset A) (B1 : ι → Finset A) (B2 : κ → Finset A) {N c0 c1 c2 : ℝ}
    (h0 : (B0.card : ℝ) / N ≤ c0) (h1 : ∀ i, ((B1 i).card : ℝ) / N ≤ c1)
    (h2 : ∀ y, ((B2 y).card : ℝ) / N ≤ c2) :
    ((B0.card : ℝ) + ∑ i : ι, ((B1 i).card : ℝ) + ∑ y : κ, ((B2 y).card : ℝ)) / N
      ≤ c0 + Fintype.card ι * c1 + Fintype.card κ * c2 := by
  classical
  rw [add_div, add_div, Finset.sum_div, Finset.sum_div]
  have e1 : (∑ i : ι, ((B1 i).card : ℝ) / N) ≤ Fintype.card ι * c1 := by
    calc (∑ i : ι, ((B1 i).card : ℝ) / N) ≤ ∑ _i : ι, c1 := Finset.sum_le_sum (fun i _ => h1 i)
      _ = Fintype.card ι * c1 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have e2 : (∑ y : κ, ((B2 y).card : ℝ) / N) ≤ Fintype.card κ * c2 := by
    calc (∑ y : κ, ((B2 y).card : ℝ) / N) ≤ ∑ _y : κ, c2 := Finset.sum_le_sum (fun y _ => h2 y)
      _ = Fintype.card κ * c2 := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  linarith

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- `|V| = 2^k`. -/
theorem card_V_eq {k : ℕ} (hk : Module.finrank F2 V = k) : Fintype.card V = 2 ^ k := by
  rw [← Nat.card_eq_fintype_card, card_eq_two_pow_finrank, hk]

omit [DecidableEq V] in
/-- The hyperplanes of `V` number `2^k - 1`. -/
theorem card_hyperplanes_le {k : ℕ} (hk : Module.finrank F2 V = k) (hk1 : 1 ≤ k) :
    Fintype.card (GrVertex (k - 1) V) ≤ 2 ^ k := by
  rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2, hk]
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  have h := gauss2_pred n
  simp only [Nat.add_sub_cancel]
  omega

/-- There are at most `2^k` nonzero vectors — a crude bound, but all the union bound
needs. -/
theorem card_nonzero_le {k : ℕ} (hk : Module.finrank F2 V = k) :
    Fintype.card {v : V // v ≠ 0} ≤ 2 ^ k := by
  calc Fintype.card {v : V // v ≠ 0} ≤ Fintype.card V := Fintype.card_subtype_le _
    _ = 2 ^ k := card_V_eq hk

/-- The numeric core of Appendix C's union bound: with `k ≥ 8ℓ + 8` the three failure
fractions add up to less than `1`. -/
theorem union_budget_lt_one {P Q : ℝ} (hP : 1 ≤ P) (hQ : 256 * P ≤ Q) :
    28 * P / Q ^ 2 + 2 * Q * (28 * P / Q ^ 2) + Q * (112 * P / Q ^ 2) < 1 := by
  have hQpos : (0 : ℝ) < Q := by linarith
  have hQ2 : (0 : ℝ) < Q ^ 2 := by positivity
  have hrw : 28 * P / Q ^ 2 + 2 * Q * (28 * P / Q ^ 2) + Q * (112 * P / Q ^ 2)
      = (28 * P + 56 * Q * P + 112 * Q * P) / Q ^ 2 := by
    field_simp
    ring
  rw [hrw, div_lt_one hQ2]
  nlinarith [hP, hQ, hQpos, sq_nonneg (Q - 256 * P)]

open Boolean
open Classical in
/-- **Appendix C's good sign pattern exists**.  A union bound over the density,
over the `2^k - 1` zoom-ins (each with both signs at the zoomed point) and over the `2^k - 1`
zoom-outs leaves a sign pattern on which all three counts are within `2^{-ℓ}` of their
means. -/
theorem exists_good_signs {ell : ℕ} (hell : 2 ≤ ell) (j : ℕ)
    (hk : 8 * ell + 8 ≤ Module.finrank F2 V) :
    ∃ X : V → Bool,
      |grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1)| < 1 / 2 ^ ell
      ∧ (∀ v : V, v ≠ 0 → ∀ b : Bool,
          |∑ L : Star ell v, devQv ell j v b (L : GrVertex ell V) X|
            < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) / 2 ^ ell)
      ∧ (∀ W : Submodule F2 V, submoduleCodim W = 1 →
          |∑ L : OutSlice ell W, devQ ell (j + 1) (L : GrVertex ell V) X|
            < ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) / 2 ^ ell) := by
  classical
  set k := Module.finrank F2 V with hkdef
  have hkpos : 1 ≤ k := by omega
  have hlek : ell ≤ k := by omega
  have hlek1 : ell + 1 ≤ k := by omega
  set N : ℝ := (Fintype.card (V → Bool) : ℝ) with hNdef
  have hN : (0 : ℝ) < N := by
    rw [hNdef]
    exact_mod_cast Fintype.card_pos
  set P : ℝ := (2 : ℝ) ^ (8 * ell) with hPdef
  set Q : ℝ := (2 : ℝ) ^ k with hQdef
  have hQsq : (2 : ℝ) ^ (2 * k) = Q ^ 2 := by rw [hQdef, ← pow_mul, mul_comm]
  have hP1 : (1 : ℝ) ≤ P := one_le_pow₀ (by norm_num)
  have hPQ : 256 * P ≤ Q := by
    rw [hPdef, hQdef, show (256 : ℝ) = 2 ^ 8 from by norm_num, ← pow_add]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  set B0 : Finset (V → Bool) := Finset.univ.filter (fun X =>
      (1 : ℝ) / 2 ^ ell
        ≤ |grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1)|) with hB0
  set B1 : ({v : V // v ≠ 0} × Bool) → Finset (V → Bool) := fun p =>
      Finset.univ.filter (fun X =>
        ((grSlice ell (Submodule.span F2 ({(p.1 : V)} : Set V)) ⊤).card : ℝ) / 2 ^ ell
          ≤ |∑ L : Star ell (p.1 : V),
              devQv ell j (p.1 : V) p.2 (L : GrVertex ell V) X|) with hB1
  set B2 : GrVertex (k - 1) V → Finset (V → Bool) := fun Y =>
      Finset.univ.filter (fun X =>
        ((grSlice ell (⊥ : Submodule F2 V) (Y : Submodule F2 V)).card : ℝ) / 2 ^ ell
          ≤ |∑ L : OutSlice ell (Y : Submodule F2 V),
              devQ ell (j + 1) (L : GrVertex ell V) X|) with hB2
  have hcodim : ∀ Y : GrVertex (k - 1) V, submoduleCodim (Y : Submodule F2 V) = 1 := by
    intro Y
    have h := Y.2
    unfold submoduleCodim
    rw [h, ← hkdef]
    omega
  have h0 : (B0.card : ℝ) / N ≤ 28 * P / Q ^ 2 := by
    rw [hPdef, ← hQsq]
    exact prop_C1_density ell (j + 1) (by omega) hlek
  have h1 : ∀ p : {v : V // v ≠ 0} × Bool, ((B1 p).card : ℝ) / N ≤ 28 * P / Q ^ 2 := by
    intro p
    rw [hPdef, ← hQsq]
    exact frac_star_bad_le hell hlek p.1.2 j p.2
  have h2 : ∀ Y : GrVertex (k - 1) V, ((B2 Y).card : ℝ) / N ≤ 112 * P / Q ^ 2 := by
    intro Y
    rw [hPdef, ← hQsq]
    exact frac_out_bad_le (by omega) hlek1 (hcodim Y) (j + 1)
  have hsum := frac_sum_le B0 B1 B2 h0 h1 h2
  have hcard1 : (Fintype.card ({v : V // v ≠ 0} × Bool) : ℝ) ≤ 2 * Q := by
    rw [Fintype.card_prod, Fintype.card_bool]
    have := card_nonzero_le (V := V) (k := k) hkdef.symm
    have hc : ((Fintype.card {v : V // v ≠ 0} : ℕ) : ℝ) ≤ (2 : ℝ) ^ k := by
      exact_mod_cast this
    push_cast
    rw [hQdef]
    linarith
  have hcard2 : (Fintype.card (GrVertex (k - 1) V) : ℝ) ≤ Q := by
    have := card_hyperplanes_le (V := V) (k := k) hkdef.symm hkpos
    rw [hQdef]
    exact_mod_cast this
  have hpos1 : (0 : ℝ) ≤ 28 * P / Q ^ 2 := by positivity
  have hpos2 : (0 : ℝ) ≤ 112 * P / Q ^ 2 := by positivity
  have hfinal : ((B0.card : ℝ) + ∑ i, ((B1 i).card : ℝ) + ∑ y, ((B2 y).card : ℝ)) / N < 1 := by
    refine lt_of_le_of_lt hsum ?_
    have hstep1 : (Fintype.card ({v : V // v ≠ 0} × Bool) : ℝ) * (28 * P / Q ^ 2)
        ≤ 2 * Q * (28 * P / Q ^ 2) := mul_le_mul_of_nonneg_right hcard1 hpos1
    have hstep2 : (Fintype.card (GrVertex (k - 1) V) : ℝ) * (112 * P / Q ^ 2)
        ≤ Q * (112 * P / Q ^ 2) := mul_le_mul_of_nonneg_right hcard2 hpos2
    have := union_budget_lt_one hP1 hPQ
    linarith
  obtain ⟨X, hX0, hX1, hX2⟩ := exists_notMem_of_frac_sum_lt B0 B1 B2 hfinal
  refine ⟨X, ?_, ?_, ?_⟩
  · have : ¬ ((1 : ℝ) / 2 ^ ell
        ≤ |grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1)|) := by
      intro h
      exact hX0 (by rw [hB0]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, h⟩)
    linarith [not_le.mp this]
  · intro v hv0 b
    have h := hX1 (⟨v, hv0⟩, b)
    by_contra hcon
    push Not at hcon
    exact h (by rw [hB1]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, hcon⟩)
  · intro W hW
    have hfin : Module.finrank F2 W = k - 1 := by
      have hle : Module.finrank F2 W ≤ k := by
        rw [hkdef]
        exact Submodule.finrank_le W
      unfold submoduleCodim at hW
      rw [← hkdef] at hW
      omega
    have h := hX2 ⟨W, hfin⟩
    by_contra hcon
    push Not at hcon
    exact h (by rw [hB2]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ X, hcon⟩)

/-- `2^{-ℓ/2} = 1/√(2^ℓ)`. -/
theorem two_rpow_neg_half (ell : ℕ) :
    (2 : ℝ) ^ (-(ell : ℝ) / 2) = 1 / Real.sqrt ((2 : ℝ) ^ ell) := by
  rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast (2 : ℝ) ell, ← Real.rpow_mul (by norm_num),
    one_div, ← Real.rpow_neg_one, ← Real.rpow_mul (by norm_num)]
  congr 1
  ring

/-- Half an atom of `Binomial(2^ℓ-2, 1/2)` is at most `2^{-ℓ/2}`. -/
theorem half_inv_sqrt_le {ell : ℕ} (hell : 1 ≤ ell) :
    1 / (2 * Real.sqrt (((2 ^ ell - 2 : ℕ) : ℝ) + 1)) ≤ (2 : ℝ) ^ (-(ell : ℝ) / 2) := by
  have h2 : (2 : ℕ) ≤ 2 ^ ell := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) hell
  have hcast : (((2 ^ ell - 2 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ ell - 1 := by
    push_cast [Nat.cast_sub h2]
    ring
  rw [hcast, two_rpow_neg_half]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
  have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ ell := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) hell
  have hs1 : 0 < Real.sqrt ((2 : ℝ) ^ ell - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt ((2 : ℝ) ^ ell) := Real.sqrt_pos.mpr (by linarith)
  rw [div_le_div_iff₀ (by positivity) hs2, one_mul]
  have hsq1 : Real.sqrt ((2 : ℝ) ^ ell) * Real.sqrt ((2 : ℝ) ^ ell) = (2 : ℝ) ^ ell :=
    Real.mul_self_sqrt (by linarith)
  have hsq2 : Real.sqrt ((2 : ℝ) ^ ell - 1) * Real.sqrt ((2 : ℝ) ^ ell - 1)
      = (2 : ℝ) ^ ell - 1 := Real.mul_self_sqrt (by linarith)
  nlinarith [hs1, hs2, hsq1, hsq2]

/-- `2/2^ℓ ≤ 2^{-ℓ/2}` for `ℓ ≥ 2`. -/
theorem two_div_pow_le {ell : ℕ} (hell : 2 ≤ ell) :
    2 / (2 : ℝ) ^ ell ≤ (2 : ℝ) ^ (-(ell : ℝ) / 2) := by
  rw [two_rpow_neg_half]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have hs : 0 < Real.sqrt ((2 : ℝ) ^ ell) := Real.sqrt_pos.mpr hpos
  have hsq : Real.sqrt ((2 : ℝ) ^ ell) * Real.sqrt ((2 : ℝ) ^ ell) = (2 : ℝ) ^ ell :=
    Real.mul_self_sqrt hpos.le
  have h4 : (4 : ℝ) ≤ (2 : ℝ) ^ ell := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) hell
  rw [div_le_div_iff₀ hpos hs, one_mul]
  nlinarith [hs, hsq, h4]

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

omit [DecidableEq V] in
/-- A hyperplane of `V` contains at least one `ℓ`-space once `ℓ + 1 ≤ k`, so the zoom-out
average is well defined. -/
theorem card_grSlice_out_ne_zero {ell : ℕ} {W : Submodule F2 V}
    (hW : submoduleCodim W = 1) (hle : ell + 1 ≤ Module.finrank F2 V) :
    (grSlice ell (⊥ : Submodule F2 V) W).card ≠ 0 := by
  classical
  rw [card_grSlice_finrank (a := 0) (c := 1) bot_le (finrank_bot F2 V) hW (Nat.zero_le _)]
  simp only [Nat.sub_zero]
  have := gauss2_pos (k := Module.finrank F2 V - 1) (i := ell) (by omega)
  omega

omit [DecidableEq V] in
/-- A nonzero point lies in at least one `ℓ`-space once `ℓ ≤ k`, so the zoom-in average is
well defined. -/
theorem card_grSlice_star_ne_zero {ell : ℕ} {v : V} (hv0 : v ≠ 0) (hell : 1 ≤ ell)
    (hle : ell ≤ Module.finrank F2 V) :
    (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card ≠ 0 := by
  classical
  rw [card_grSlice_line hell hv0]
  have := gauss2_pos (k := Module.finrank F2 V - 1) (i := ell - 1) (by omega)
  omega

open Boolean
open Classical in
/-- **The pseudorandomness of Appendix C's set**.  On the good sign pattern every
zoom-out is within `2^{-ℓ}` of the mean and every zoom-in is within `2^{-ℓ}` of its
*conditional* mean, which Proposition C.2 places within half an atom of the mean. -/
theorem pseudorandom_of_good {ell : ℕ} (hell : 2 ≤ ell)
    (hk : ell + 1 ≤ Module.finrank F2 V) {j : ℕ} (hj : j ≤ 2 ^ ell - 2) (X : V → Bool)
    (hdens : |grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1)| < 1 / 2 ^ ell)
    (hstar : ∀ v : V, v ≠ 0 → ∀ b : Bool,
      |∑ L : Star ell v, devQv ell j v b (L : GrVertex ell V) X|
        < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) / 2 ^ ell)
    (hout : ∀ W : Submodule F2 V, submoduleCodim W = 1 →
      |∑ L : OutSlice ell W, devQ ell (j + 1) (L : GrVertex ell V) X|
        < ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) / 2 ^ ell) :
    PseudorandomFun ell 1 (2 * (2 : ℝ) ^ (-(ell : ℝ) / 2))
      (grIndicator (randSet ell (j + 1) X)) := by
  classical
  have hn : 2 ^ ell - 2 + 1 = 2 ^ ell - 1 := by
    have : (2 : ℕ) ≤ 2 ^ ell := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have htwo : 2 / (2 : ℝ) ^ ell ≤ (2 : ℝ) ^ (-(ell : ℝ) / 2) := two_div_pow_le hell
  have hhalf : 1 / (2 * Real.sqrt (((2 ^ ell - 2 : ℕ) : ℝ) + 1))
      ≤ (2 : ℝ) ^ (-(ell : ℝ) / 2) := half_inv_sqrt_le (by omega)
  have hshift : binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1)
      ≤ 1 / (2 * Real.sqrt (((2 ^ ell - 2 : ℕ) : ℝ) + 1)) := by
    have h := binTail_sub_succ_le (2 ^ ell - 2) j hj
    rwa [hn] at h
  have hshift0 : 0 ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
    have h := binTail_succ_left_le (2 ^ ell - 2) j
    rw [hn] at h
    linarith
  have hmid : binTail (2 ^ ell - 1) (j + 1) - binTail (2 ^ ell - 2) (j + 1)
      = binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
    have h := binTail_succ_left (2 ^ ell - 2) j
    rw [hn] at h
    linarith
  intro Q W hQW hQle hWge hdim
  rw [grMu_grIndicator]
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  rcases Nat.eq_zero_or_pos (Module.finrank F2 Q) with hQ0 | hQpos
  · -- zoom-out
    have hQbot : Q = ⊥ := Submodule.finrank_eq_zero.mp hQ0
    have hWcod : submoduleCodim W = 1 := by omega
    subst hQbot
    have hcard := card_grSlice_out_ne_zero (V := V) (ell := ell) hWcod hk
    have hcardR : (0 : ℝ) < ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) := by
      have : 0 < (grSlice ell (⊥ : Submodule F2 V) W).card := Nat.pos_of_ne_zero hcard
      exact_mod_cast this
    have heq := zoomAvg_out_sub (V := V) ell (j + 1) hcard X
    have hb := hout W hWcod
    have hb' : |∑ L : OutSlice ell W, devQ ell (j + 1) (L : GrVertex ell V) X| * 2 ^ ell
        < ((grSlice ell (⊥ : Submodule F2 V) W).card : ℝ) := by
      rw [lt_div_iff₀ hpow] at hb
      exact hb
    have hlt : |zoomAvg ell (⊥ : Submodule F2 V) W (grIndicator (randSet ell (j + 1) X))
        - binTail (2 ^ ell - 1) (j + 1)| < 1 / 2 ^ ell := by
      rw [heq, abs_div, abs_of_pos hcardR, div_lt_div_iff₀ hcardR hpow]
      linarith
    have htri : |zoomAvg ell (⊥ : Submodule F2 V) W (grIndicator (randSet ell (j + 1) X))
        - grDensity (randSet ell (j + 1) X)| < 2 / 2 ^ ell := by
      have h1 := abs_sub_le
        (zoomAvg ell (⊥ : Submodule F2 V) W (grIndicator (randSet ell (j + 1) X)))
        (binTail (2 ^ ell - 1) (j + 1)) (grDensity (randSet ell (j + 1) X))
      have h2 : |binTail (2 ^ ell - 1) (j + 1) - grDensity (randSet ell (j + 1) X)|
          < 1 / 2 ^ ell := by rwa [abs_sub_comm]
      have : (1 : ℝ) / 2 ^ ell + 1 / 2 ^ ell = 2 / 2 ^ ell := by ring
      linarith
    have hnn : (0 : ℝ) ≤ (2 : ℝ) ^ (-(ell : ℝ) / 2) := by positivity
    linarith
  · -- zoom-in
    have hQ1 : Module.finrank F2 Q = 1 := by omega
    have hWcod : submoduleCodim W = 0 := by omega
    have hWtop : W = ⊤ := by
      refine Submodule.eq_top_of_finrank_eq ?_
      have hle : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
      unfold submoduleCodim at hWcod
      omega
    subst hWtop
    have hQne : Q ≠ ⊥ := by
      intro h
      rw [h, finrank_bot] at hQ1
      omega
    obtain ⟨v, hvQ, hv0⟩ := (Submodule.ne_bot_iff Q).mp hQne
    have hspan : Submodule.span F2 ({v} : Set V) = Q := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rw [Submodule.span_le]
        rintro z hz
        rw [Set.mem_singleton_iff] at hz
        rw [hz]
        exact hvQ
      · rw [finrank_span_singleton hv0, hQ1]
    rw [← hspan]
    have hcard := card_grSlice_star_ne_zero (V := V) (ell := ell) hv0 (by omega) (by omega)
    have hcardR : (0 : ℝ)
        < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) := by
      have : 0 < (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card :=
        Nat.pos_of_ne_zero hcard
      exact_mod_cast this
    have heq := zoomAvg_star_sub (V := V) ell j (X v) X rfl hcard
    have hb := hstar v hv0 (X v)
    have hb' : |∑ L : Star ell v, devQv ell j v (X v) (L : GrVertex ell V) X| * 2 ^ ell
        < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) := by
      rw [lt_div_iff₀ hpow] at hb
      exact hb
    have hlt : |zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
          (grIndicator (randSet ell (j + 1) X))
        - binTail (2 ^ ell - 2) (if X v then j else j + 1)| < 1 / 2 ^ ell := by
      rw [heq, abs_div, abs_of_pos hcardR, div_lt_div_iff₀ hcardR hpow]
      linarith
    have hmb : |binTail (2 ^ ell - 2) (if X v then j else j + 1)
        - binTail (2 ^ ell - 1) (j + 1)|
        ≤ 1 / (2 * Real.sqrt (((2 ^ ell - 2 : ℕ) : ℝ) + 1)) := by
      cases hbv : X v
      · simp only [Bool.false_eq_true, ite_false]
        rw [abs_of_nonpos (by linarith), neg_sub]
        linarith
      · simp only [ite_true]
        rw [abs_of_nonneg hshift0]
        exact hshift
    have h1 := abs_sub_le
      (zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤ (grIndicator (randSet ell (j + 1) X)))
      (binTail (2 ^ ell - 2) (if X v then j else j + 1))
      (grDensity (randSet ell (j + 1) X))
    have h2 := abs_sub_le (binTail (2 ^ ell - 2) (if X v then j else j + 1))
      (binTail (2 ^ ell - 1) (j + 1)) (grDensity (randSet ell (j + 1) X))
    have h3 : |binTail (2 ^ ell - 1) (j + 1) - grDensity (randSet ell (j + 1) X)|
        < 1 / 2 ^ ell := by rwa [abs_sub_comm]
    have hsum : (1 : ℝ) / 2 ^ ell + 1 / 2 ^ ell = 2 / 2 ^ ell := by ring
    linarith


omit [DecidableEq V] in
/-- Every `1`-space of `V` is the span of a nonzero vector. -/
theorem exists_span_of_grVertex_one (L1 : GrVertex 1 V) :
    ∃ v : V, v ≠ 0 ∧ (L1 : Submodule F2 V) = Submodule.span F2 ({v} : Set V) := by
  classical
  have hne : (L1 : Submodule F2 V) ≠ ⊥ := by
    intro h
    have := L1.2
    rw [h, finrank_bot] at this
    omega
  obtain ⟨v, hvL, hv0⟩ := (Submodule.ne_bot_iff _).mp hne
  refine ⟨v, hv0, ?_⟩
  refine (Submodule.eq_of_le_of_finrank_eq ?_ ?_).symm
  · rw [Submodule.span_le]
    rintro z hz
    rw [Set.mem_singleton_iff] at hz
    rw [hz]
    exact hvL
  · rw [finrank_span_singleton hv0, L1.2]

omit [DecidableEq V] in
/-- `G(V, 1)` is nonempty once `V ≠ 0`. -/
theorem nonempty_grVertex_one (hk : 1 ≤ Module.finrank F2 V) :
    Nonempty (GrVertex 1 V) := by
  classical
  refine Fintype.card_pos_iff.mp ?_
  rw [← Nat.card_eq_fintype_card, card_grVertex_eq_gauss2]
  exact gauss2_pos hk

open Boolean
open Classical in
/-- **The level-one weight of Appendix C's set is bounded below**.  Every zoom-in
sits a full conditional shift away from the mean, and Proposition C.3 makes that shift
`Ω(2^{-ℓ/2}δ)`; so `E_{L₁}[f_{≈1}(L₁)²]` is at least the square of the shift. -/
theorem levelOne_avg_ge_of_good {ell : ℕ} (hell : 2 ≤ ell)
    (hk : ell + 1 ≤ Module.finrank F2 V) {j : ℕ} (X : V → Bool)
    (hdens : |grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1)| < 1 / 2 ^ ell)
    (hstar : ∀ v : V, v ≠ 0 → ∀ b : Bool,
      |∑ L : Star ell v, devQv ell j v b (L : GrVertex ell V) X|
        < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) / 2 ^ ell)
    {t : ℝ} (ht0 : 0 ≤ t)
    (htle : t + 2 / 2 ^ ell
      ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1)) :
    t ^ 2 ≤ Probability.avg (fun L1 : GrVertex 1 V =>
      fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1 ^ 2) := by
  classical
  have hne : Nonempty (GrVertex 1 V) := nonempty_grVertex_one (by omega)
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have h2pos : (0 : ℝ) < 2 / 2 ^ ell := by positivity
  have hshift0 : 0 ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by linarith
  have hn : 2 ^ ell - 2 + 1 = 2 ^ ell - 1 := by
    have : (2 : ℕ) ≤ 2 ^ ell := by
      calc (2 : ℕ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hmid : binTail (2 ^ ell - 1) (j + 1) - binTail (2 ^ ell - 2) (j + 1)
      = binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
    have h := binTail_succ_left (2 ^ ell - 2) j
    rw [hn] at h
    linarith
  have hkey : ∀ L1 : GrVertex 1 V,
      t ^ 2 ≤ fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1 ^ 2 := by
    intro L1
    obtain ⟨v, hv0, hspan⟩ := exists_span_of_grVertex_one L1
    have hcard := card_grSlice_star_ne_zero (V := V) (ell := ell) hv0 (by omega) (by omega)
    have hcardR : (0 : ℝ)
        < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) := by
      have : 0 < (grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card :=
        Nat.pos_of_ne_zero hcard
      exact_mod_cast this
    have heq := zoomAvg_star_sub (V := V) ell j (X v) X rfl hcard
    have hb := hstar v hv0 (X v)
    have hb' : |∑ L : Star ell v, devQv ell j v (X v) (L : GrVertex ell V) X| * 2 ^ ell
        < ((grSlice ell (Submodule.span F2 ({v} : Set V)) ⊤).card : ℝ) := by
      rw [lt_div_iff₀ hpow] at hb
      exact hb
    have hlt : |zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
          (grIndicator (randSet ell (j + 1) X))
        - binTail (2 ^ ell - 2) (if X v then j else j + 1)| < 1 / 2 ^ ell := by
      rw [heq, abs_div, abs_of_pos hcardR, div_lt_div_iff₀ hcardR hpow]
      linarith
    have hshiftabs : |binTail (2 ^ ell - 2) (if X v then j else j + 1)
        - binTail (2 ^ ell - 1) (j + 1)|
        = binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
      cases hbv : X v
      · simp only [Bool.false_eq_true, ite_false]
        rw [abs_of_nonpos (by linarith), neg_sub]
        linarith
      · simp only [ite_true]
        rw [abs_of_nonneg (by linarith)]
    have hfa : fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1
        = zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
            (grIndicator (randSet ell (j + 1) X))
          - grDensity (randSet ell (j + 1) X) := by
      rw [fApprox_one, hspan, zoomIn_def, grMu_grIndicator]
    have habs : t ≤ |fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1| := by
      rw [hfa]
      have h1 := abs_sub_abs_le_abs_sub
        (binTail (2 ^ ell - 2) (if X v then j else j + 1)
          - binTail (2 ^ ell - 1) (j + 1))
        (zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
            (grIndicator (randSet ell (j + 1) X)) - grDensity (randSet ell (j + 1) X))
      have h2 : |(binTail (2 ^ ell - 2) (if X v then j else j + 1)
            - binTail (2 ^ ell - 1) (j + 1))
          - (zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
              (grIndicator (randSet ell (j + 1) X)) - grDensity (randSet ell (j + 1) X))|
          < 2 / 2 ^ ell := by
        have e : (binTail (2 ^ ell - 2) (if X v then j else j + 1)
              - binTail (2 ^ ell - 1) (j + 1))
            - (zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
                (grIndicator (randSet ell (j + 1) X)) - grDensity (randSet ell (j + 1) X))
            = -(zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
                (grIndicator (randSet ell (j + 1) X))
              - binTail (2 ^ ell - 2) (if X v then j else j + 1))
              + (grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1)) := by
          ring
        rw [e]
        have h3 := abs_add_le
          (-(zoomAvg ell (Submodule.span F2 ({v} : Set V)) ⊤
              (grIndicator (randSet ell (j + 1) X))
            - binTail (2 ^ ell - 2) (if X v then j else j + 1)))
          (grDensity (randSet ell (j + 1) X) - binTail (2 ^ ell - 1) (j + 1))
        rw [abs_neg] at h3
        have hsum : (1 : ℝ) / 2 ^ ell + 1 / 2 ^ ell = 2 / 2 ^ ell := by ring
        linarith
      rw [hshiftabs] at h1
      linarith
    have h0 : (0 : ℝ) ≤ |fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1| :=
      abs_nonneg _
    calc t ^ 2 ≤ |fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1| ^ 2 := by
          nlinarith
      _ = fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1 ^ 2 := sq_abs _
  calc t ^ 2 = Probability.avg (fun _ : GrVertex 1 V => t ^ 2) := (Probability.avg_const _).symm
    _ ≤ Probability.avg (fun L1 : GrVertex 1 V =>
          fApprox ell (grIndicator (randSet ell (j + 1) X)) 1 L1 ^ 2) :=
        Probability.avg_le_avg hkey

/-- Proposition C.3 with the square root loosened to `√(2^ℓ)`. -/
theorem shift_lower {ell j : ℕ} (hell : 2 ≤ ell) (hj : j ≤ 2 ^ ell - 2)
    (hmu : binTail (2 ^ ell - 1) (j + 1) ≤ 1 / 8) :
    binTail (2 ^ ell - 1) (j + 1) / (8 * Real.sqrt ((2 : ℝ) ^ ell))
      ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
  have h2 : (2 : ℕ) ≤ 2 ^ ell := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hn : 2 ^ ell - 2 + 1 = 2 ^ ell - 1 := by omega
  have hcast : (((2 ^ ell - 2 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ ell - 1 := by
    push_cast [Nat.cast_sub h2]
    ring
  have hmu' : binTail (2 ^ ell - 2 + 1) (j + 1) ≤ 1 / 8 := by rwa [hn]
  have h := le_binTail_sub_succ (n := 2 ^ ell - 2) (j := j) hj hmu'
  rw [hn, hcast] at h
  refine le_trans ?_ h
  have hp : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ ell := one_le_pow₀ (by norm_num)
  have h4 : (2 : ℝ) ≤ (2 : ℝ) ^ ell := by
    calc (2 : ℝ) = (2 : ℝ) ^ 1 := (pow_one 2).symm
      _ ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) (by omega)
  have hs1 : 0 < Real.sqrt ((2 : ℝ) ^ ell - 1) := Real.sqrt_pos.mpr (by linarith)
  have hs2 : 0 < Real.sqrt ((2 : ℝ) ^ ell) := Real.sqrt_pos.mpr hp
  have hmono : Real.sqrt ((2 : ℝ) ^ ell - 1) ≤ Real.sqrt ((2 : ℝ) ^ ell) :=
    Real.sqrt_le_sqrt (by linarith)
  have hnum : (0 : ℝ) ≤ binTail (2 ^ ell - 1) (j + 1) := binTail_nonneg _ _
  refine div_le_div_of_nonneg_left hnum (by positivity) ?_
  linarith

/-- The threshold `j` of Appendix C, in the `j+1` form the later steps use. -/
theorem exists_threshold {ell : ℕ} (hell : 2 ≤ ell) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (hatom : ((2 ^ ell - 1).choose ((2 ^ ell - 1) / 2) : ℝ) / 2 ^ (2 ^ ell - 1) ≤ δ) :
    ∃ j : ℕ, j ≤ 2 ^ ell - 2 ∧ δ ≤ binTail (2 ^ ell - 1) (j + 1)
      ∧ binTail (2 ^ ell - 1) (j + 1) ≤ 2 * δ := by
  obtain ⟨j0, hlo, hhi⟩ := exists_binTail_mem (n := 2 ^ ell - 1) hδ0 (by linarith) hatom
  have hj0 : j0 ≠ 0 := by
    intro h
    rw [h, binTail_zero] at hlo hhi
    linarith
  obtain ⟨j, rfl⟩ : ∃ j, j0 = j + 1 := ⟨j0 - 1, by omega⟩
  refine ⟨j, ?_, hlo, hhi⟩
  by_contra hcon
  push Not at hcon
  have h2 : (2 : ℕ) ≤ 2 ^ ell := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
  rw [binTail_eq_zero (2 ^ ell - 1) (j + 1) (by omega)] at hlo
  linarith

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [DecidableEq V]

open Boolean
open Classical in
/-- **Appendix C's construction**.  For `δ ≤ 1/16` and `ℓ` large enough that
`√(2^ℓ) ≥ 32/δ`, and in a space of dimension at least `8ℓ+8`, there is a set of `ℓ`-spaces
of density `Θ(δ)` that is `(1, 2·2^{-ℓ/2})`-pseudorandom and whose level-one average is
`Ω(2^{-ℓ}δ²)`. -/
theorem appendixC_engine {ell : ℕ} (hell : 2 ≤ ell) {δ : ℝ} (hδ0 : 0 < δ) (hδ : δ ≤ 1 / 16)
    (hk8 : 8 * ell + 8 ≤ Module.finrank F2 V)
    (hsq : 32 / δ ≤ Real.sqrt ((2 : ℝ) ^ ell)) :
    ∃ S : Finset (GrVertex ell V),
      δ / 2 ≤ grDensity S ∧ grDensity S ≤ 3 * δ
      ∧ δ ^ 2 / (256 * (2 : ℝ) ^ ell) ≤ Probability.avg (fun L1 : GrVertex 1 V =>
          fApprox ell (grIndicator S) 1 L1 ^ 2)
      ∧ PseudorandomFun ell 1 (2 * (2 : ℝ) ^ (-(ell : ℝ) / 2)) (grIndicator S) := by
  classical
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  set sq : ℝ := Real.sqrt ((2 : ℝ) ^ ell) with hsqdef
  have hsqpos : 0 < sq := Real.sqrt_pos.mpr hpow
  have hsq2 : sq * sq = (2 : ℝ) ^ ell := Real.mul_self_sqrt hpow.le
  have hsqδ : 32 ≤ δ * sq := by
    rw [div_le_iff₀ hδ0] at hsq
    linarith
  have h2 : (2 : ℕ) ≤ 2 ^ ell := by
    calc (2 : ℕ) = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ ell := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hcast : (((2 ^ ell - 1 : ℕ) : ℝ) + 1) = (2 : ℝ) ^ ell := by
    push_cast [Nat.cast_sub (by omega : (1 : ℕ) ≤ 2 ^ ell)]
    ring
  have hatom : ((2 ^ ell - 1).choose ((2 ^ ell - 1) / 2) : ℝ) / 2 ^ (2 ^ ell - 1) ≤ δ := by
    refine le_trans (choose_middle_div_le (2 ^ ell - 1)) ?_
    rw [hcast, ← hsqdef]
    rw [div_le_iff₀ hsqpos]
    nlinarith
  obtain ⟨j, hj, hlo, hhi⟩ := exists_threshold hell hδ0 hδ hatom
  have hmu8 : binTail (2 ^ ell - 1) (j + 1) ≤ 1 / 8 := by linarith
  have hshiftlb := shift_lower hell hj hmu8
  rw [← hsqdef] at hshiftlb
  have hshift4 : 4 / (2 : ℝ) ^ ell
      ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
    refine le_trans ?_ hshiftlb
    rw [div_le_div_iff₀ hpow (by positivity), ← hsq2]
    nlinarith
  have hell1 : (1 : ℝ) / 2 ^ ell ≤ δ / 2 := by
    rw [div_le_div_iff₀ hpow (by norm_num), ← hsq2]
    nlinarith
  obtain ⟨X, hdens, hstar, hout⟩ := exists_good_signs (V := V) hell j hk8
  refine ⟨randSet ell (j + 1) X, ?_, ?_, ?_, ?_⟩
  · rw [abs_lt] at hdens
    linarith
  · rw [abs_lt] at hdens
    linarith
  · set t : ℝ := (binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1)) / 2 with htdef
    have ht0 : 0 ≤ t := by
      rw [htdef]
      have hp4 : (0 : ℝ) < 4 / 2 ^ ell := by positivity
      linarith
    have htle : t + 2 / 2 ^ ell
        ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
      rw [htdef]
      have e2 : (2 : ℝ) / 2 ^ ell + (2 : ℝ) / 2 ^ ell = 4 / 2 ^ ell := by ring
      linarith
    have hmain := levelOne_avg_ge_of_good (V := V) hell (by omega) X hdens hstar ht0 htle
    refine le_trans ?_ hmain
    have htlb : δ / (16 * sq) ≤ t := by
      rw [htdef]
      have h1 : δ / (8 * sq) ≤ binTail (2 ^ ell - 2) j - binTail (2 ^ ell - 1) (j + 1) := by
        refine le_trans ?_ hshiftlb
        exact div_le_div_of_nonneg_right hlo (by positivity)
      have e : δ / (16 * sq) = (δ / (8 * sq)) / 2 := by
        field_simp
        ring
      rw [e]
      linarith
    have hlb0 : (0 : ℝ) ≤ δ / (16 * sq) := by positivity
    calc δ ^ 2 / (256 * (2 : ℝ) ^ ell) = (δ / (16 * sq)) ^ 2 := by
          rw [div_pow, ← hsq2]
          ring
      _ ≤ t ^ 2 := by nlinarith
  · exact pseudorandom_of_good (V := V) hell (by omega) hj X hdens hstar hout


open Boolean
omit [DecidableEq V] in
open Classical in
/-- **Claim 6.2 turns the level-one average into the level-one weight.**  Let `ℓ ≥ 2`,
`k = dim V ≥ 27ℓ⁴`, and let `Fc` be a level family of the indicator of a set of `ℓ`-spaces. If
`E_{L₁}[f_{≈1}(L₁)²] ≥ δ²/(256·2^ℓ)` and `2^ℓ` times the error term `4·2^{13ℓ⁴}/2^{⌊k/2⌋}` of
Claim 6.2 is at most `δ²/1024`, then the level-one weight is at least `δ²/1024`. -/
theorem levelWeight_lower {ell : ℕ} (hell : 2 ≤ ell)
    (hk : 27 * ell ^ 4 ≤ Module.finrank F2 V)
    {S : Finset (GrVertex ell V)} {Fc : ℕ → GrVertex ell V → ℝ}
    (hFc : IsLevelFamily ell (grIndicator S) Fc)
    {δ : ℝ}
    (hE : δ ^ 2 / (256 * (2 : ℝ) ^ ell) ≤ Probability.avg (fun L1 : GrVertex 1 V =>
        fApprox ell (grIndicator S) 1 L1 ^ 2))
    (herr : (2 : ℝ) ^ ell
        * (4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2))
      ≤ δ ^ 2 / 1024) :
    δ ^ 2 / 1024 ≤ levelWeight Fc 1 := by
  classical
  have hbool : ∀ L, grIndicator S L = 0 ∨ grIndicator S L = 1 := by
    intro L
    unfold grIndicator
    split_ifs
    · exact Or.inr rfl
    · exact Or.inl rfl
  have h62 := claim62 (V := V) (ell := ell) (r := 1) le_rfl (by omega) hell hk hbool hFc rfl
  rw [gauss2_one_real] at h62
  set err : ℝ := 4 * (2 : ℝ) ^ (13 * ell ^ 4) / (2 : ℝ) ^ (Module.finrank F2 V / 2) with herrdef
  set E : ℝ := Probability.avg (fun L1 : GrVertex 1 V =>
    fApprox ell (grIndicator S) 1 L1 ^ 2) with hEdef
  set eta : ℝ := levelWeight Fc 1 with hetadef
  have hpow : (0 : ℝ) < (2 : ℝ) ^ ell := by positivity
  have h2 : (4 : ℝ) ≤ (2 : ℝ) ^ ell := by
    calc (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
      _ ≤ (2 : ℝ) ^ ell := pow_le_pow_right₀ (by norm_num) hell
  have hden : (0 : ℝ) < (2 : ℝ) ^ ell - 1 := by linarith
  have habs := abs_le.mp h62
  have hlow : E - err ≤ eta / ((2 : ℝ) ^ ell - 1) := by linarith [habs.1]
  have hmul : (E - err) * ((2 : ℝ) ^ ell - 1) ≤ eta := by
    rw [le_div_iff₀ hden] at hlow
    linarith
  have herr0 : (0 : ℝ) ≤ err := by
    rw [herrdef]
    positivity
  have hstep1 : δ ^ 2 / (256 * (2 : ℝ) ^ ell) * ((2 : ℝ) ^ ell - 1) ≥ δ ^ 2 / 512 := by
    rw [ge_iff_le, div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
    nlinarith [sq_nonneg δ, hpow, h2]
  have hstep2 : err * ((2 : ℝ) ^ ell - 1) ≤ δ ^ 2 / 1024 := by
    calc err * ((2 : ℝ) ^ ell - 1) ≤ err * (2 : ℝ) ^ ell := by nlinarith
      _ = (2 : ℝ) ^ ell * err := by ring
      _ ≤ δ ^ 2 / 1024 := herr
  nlinarith [hmul, hstep1, hstep2, hE, hden]

end Grassmann.NonExpanding
