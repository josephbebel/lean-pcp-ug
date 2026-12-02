import Boolean.KindlerSafra.Degree

/-!
# A p-biased Friedgut–Kalai–Naor theorem

The case `t = 1` of `ks_degree_uniform`: a Boolean `f` whose `μ_p` Fourier weight above level `1`
is at most `ε` is `O(ε)`-close (squared `L²(μ_p)`, equivalently `μ_p`-measure of disagreement) to
a constant, a dictator `x ↦ 1[i ∈ x]` or an anti-dictator `x ↦ 1[i ∉ x]`, uniformly for
`p ∈ [a, b]`.

The classification step `isBoolean_degree_le_one`: a Boolean function of Fourier degree `≤ 1` is
`0`, `1`, a dictator or an anti-dictator. Its Möbius coefficients vanish above level `1`
(`mobius_eq_zero_of_fhat`); the pair coefficient `h{i,j} - h{i} - h{j} + h∅ = 0` and Booleanity
allow at most one `i` with `h{i} ≠ h∅`; and a function is determined by its Möbius coefficients
(`eq_of_mobius_eq`).
-/

open Finset

namespace Boolean.KindlerSafra
section
open Boolean.Friedgut

noncomputable section

variable {n : ℕ} {p : ℝ}

/-! ### Möbius transform identities -/

theorem mobius_sub' (f g : Finset (Fin n) → ℝ) (A : Finset (Fin n)) :
    mobius (fun x => f x - g x) A = mobius f A - mobius g A := by
  unfold mobius
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun B _ => by ring

/-- A function with vanishing Möbius transform is zero. -/
theorem eq_zero_of_mobius_eq_zero {f : Finset (Fin n) → ℝ} (h : ∀ A, mobius f A = 0) :
    ∀ x, f x = 0 := by
  intro x
  induction x using Finset.strongInduction with
  | H A ih =>
    have hA := h A
    unfold mobius at hA
    rw [← sum_erase_add _ _ (mem_powerset_self A)] at hA
    simp only [sdiff_self, bot_eq_empty, card_empty, pow_zero, one_mul] at hA
    have : ∑ B ∈ A.powerset.erase A, (-1 : ℝ) ^ (A \ B).card * f B = 0 := by
      refine sum_eq_zero fun B hB => ?_
      have hBA : B ⊂ A := ssubset_of_subset_of_ne (mem_powerset.mp (mem_of_mem_erase hB))
        (ne_of_mem_erase hB)
      rw [ih B hBA, mul_zero]
    linarith

/-- A function is determined by its Möbius transform. -/
theorem eq_of_mobius_eq {f g : Finset (Fin n) → ℝ} (h : ∀ A, mobius f A = mobius g A) :
    f = g := by
  funext x
  have := eq_zero_of_mobius_eq_zero (f := fun x => f x - g x)
    (fun A => by rw [mobius_sub', h A, sub_self]) x
  linarith

theorem mobius_empty (f : Finset (Fin n) → ℝ) : mobius f ∅ = f ∅ := by
  simp [mobius]

theorem sum_powerset_singleton' (F : Finset (Fin n) → ℝ) (j : Fin n) :
    ∑ B ∈ ({j} : Finset (Fin n)).powerset, F B = F ∅ + F {j} := by
  rw [← insert_empty_eq j, sum_powerset_insert (notMem_empty j), powerset_empty, sum_singleton,
    sum_singleton]

theorem mobius_singleton (f : Finset (Fin n) → ℝ) (i : Fin n) :
    mobius f {i} = f {i} - f ∅ := by
  unfold mobius
  rw [sum_powerset_singleton']
  simp
  ring

theorem mobius_pair (f : Finset (Fin n) → ℝ) {i j : Fin n} (hij : i ≠ j) :
    mobius f {i, j} = f {i, j} - f {i} - f {j} + f ∅ := by
  unfold mobius
  have hi : i ∉ ({j} : Finset (Fin n)) := by simpa using hij
  rw [show ({i, j} : Finset (Fin n)) = insert i {j} from rfl, sum_powerset_insert hi,
    sum_powerset_singleton', sum_powerset_singleton']
  have e2 : insert i {j} \ ({j} : Finset (Fin n)) = {i} := by
    ext k; simp only [mem_sdiff, mem_insert, mem_singleton]; constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact h1
      · exact absurd h1 h2
    · rintro rfl; exact ⟨Or.inl rfl, hij⟩
  have e3 : insert i {j} \ insert i (∅ : Finset (Fin n)) = {j} := by
    ext k; simp only [mem_sdiff, mem_insert, mem_singleton, notMem_empty, or_false]
    constructor
    · rintro ⟨h1 | h1, h2⟩
      · exact absurd h1 h2
      · exact h1
    · rintro rfl; exact ⟨Or.inr rfl, fun h => hij h.symm⟩
  rw [e2, e3, sdiff_self, sdiff_empty, insert_empty_eq]
  rw [show (insert i {j} : Finset (Fin n)) = {i, j} from rfl, card_pair hij]
  simp only [bot_eq_empty, card_singleton, card_empty]
  ring

/-- The Möbius transform of `x ↦ if i ∈ x then u else v` vanishes above level `1`. -/
theorem mobius_select_eq_zero (i : Fin n) (u v : ℝ) {A : Finset (Fin n)} (hA : 1 < A.card) :
    mobius (fun x => if i ∈ x then u else v) A = 0 := by
  obtain ⟨j, hjA, hji⟩ : ∃ j ∈ A, j ≠ i := by
    by_contra hcon
    push Not at hcon
    have : A ⊆ {i} := fun k hk => mem_singleton.mpr (hcon k hk)
    have := card_le_card this
    rw [card_singleton] at this
    omega
  refine mobius_eq_zero_of_insert_invariant hjA fun B => ?_
  simp [mem_insert, Ne.symm hji]

theorem mobius_const_eq_zero (u : ℝ) {A : Finset (Fin n)} (hA : A.Nonempty) :
    mobius (fun _ => u) A = 0 := by
  obtain ⟨j, hj⟩ := hA
  exact mobius_eq_zero_of_insert_invariant hj fun _ => rfl

/-! ### Classification of Boolean functions of degree `≤ 1` -/

/-- A Boolean function whose Möbius coefficients vanish above level `1` is `0`, `1`, a dictator
or an anti-dictator. -/
theorem isBoolean_of_mobius_le_one {h : Finset (Fin n) → ℝ} (hh : IsBoolean h)
    (hmob : ∀ A : Finset (Fin n), 1 < A.card → mobius h A = 0) :
    h = (fun _ => 0) ∨ h = (fun _ => 1) ∨
      ∃ i : Fin n, h = (fun x => if i ∈ x then 1 else 0) ∨
        h = (fun x => if i ∈ x then 0 else 1) := by
  by_cases hD : ∃ i : Fin n, h {i} ≠ h ∅
  · obtain ⟨i, hi⟩ := hD
    -- every other singleton agrees with `h ∅`
    have hj : ∀ j : Fin n, j ≠ i → h {j} = h ∅ := by
      intro j hji
      by_contra hj
      have hpair := hmob {i, j} (by rw [card_pair (Ne.symm hji)]; norm_num)
      rw [mobius_pair h (Ne.symm hji)] at hpair
      rcases hh ∅ with e0 | e0 <;> rcases hh {i} with ei | ei <;> rcases hh {j} with ej | ej <;>
        rcases hh {i, j} with eij | eij <;> rw [e0] at hi hj <;>
        (simp_all; try linarith)
    have hsel : h = fun x => if i ∈ x then h {i} else h ∅ := by
      refine eq_of_mobius_eq fun A => ?_
      rcases Nat.lt_or_ge 1 A.card with hA | hA
      · rw [hmob A hA, mobius_select_eq_zero i _ _ hA]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with hA | hA
      · rw [card_eq_zero.mp hA, mobius_empty, mobius_empty]; simp
      · obtain ⟨k, rfl⟩ := card_eq_one.mp hA
        rw [mobius_singleton, mobius_singleton]
        by_cases hki : k = i
        · subst hki; simp
        · simp [Ne.symm hki, hj k hki]
    right; right
    refine ⟨i, ?_⟩
    rcases hh ∅ with e0 | e0 <;> rcases hh {i} with ei | ei <;> rw [e0, ei] at hsel <;>
      rw [e0, ei] at hi <;> simp at hi
    · left; exact hsel
    · right; exact hsel
  · push Not at hD
    have hc : h = fun _ => h ∅ := by
      refine eq_of_mobius_eq fun A => ?_
      rcases Nat.lt_or_ge 1 A.card with hA | hA
      · rw [hmob A hA, mobius_const_eq_zero _ (card_pos.mp (by omega))]
      rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hA with hA | hA
      · rw [card_eq_zero.mp hA, mobius_empty, mobius_empty]
      · obtain ⟨k, rfl⟩ := card_eq_one.mp hA
        rw [mobius_singleton, mobius_singleton, hD k]
    rcases hh ∅ with e0 | e0 <;> rw [e0] at hc
    · left; exact hc
    · right; left; exact hc

/-- **Boolean functions of Fourier degree `≤ 1`** (for `μ_p`, `0 < p < 1`) are exactly the
constants `0`, `1`, the dictators `x ↦ 1[i ∈ x]` and the anti-dictators `x ↦ 1[i ∉ x]`. -/
theorem isBoolean_degree_le_one (hp0 : 0 < p) (hp1 : p < 1) {h : Finset (Fin n) → ℝ}
    (hh : IsBoolean h) (hdeg : ∀ S : Finset (Fin n), 1 < S.card → fhat p h S = 0) :
    h = (fun _ => 0) ∨ h = (fun _ => 1) ∨
      ∃ i : Fin n, h = (fun x => if i ∈ x then 1 else 0) ∨
        h = (fun x => if i ∈ x then 0 else 1) :=
  isBoolean_of_mobius_le_one hh fun _ hA => mobius_eq_zero_of_fhat hp0 hp1 h hdeg hA

/-! ### The p-biased FKN theorem -/

/-- `x ↦ 1[i ∈ x]` is the indicator of the `1`-umvirate `{x : {i} ⊆ x}`. -/
theorem dictator_eq_indicator (i : Fin n) :
    (fun x : Finset (Fin n) => if i ∈ x then (1 : ℝ) else 0) =
      indicator' (univ.filter fun x : Finset (Fin n) => {i} ⊆ x) := by
  funext x; simp [indicator']

/-- A dictator has Fourier degree `≤ 1`, i.e. zero tail weight above level `1`. -/
theorem tailWeight_dictator (hp0 : 0 < p) (hp1 : p < 1) (i : Fin n) :
    tailWeight p 1 (fun x : Finset (Fin n) => if i ∈ x then (1 : ℝ) else 0) = 0 := by
  unfold tailWeight
  refine sum_eq_zero fun S hS => ?_
  rw [dictator_eq_indicator,
    fhat_eq_zero_of_isUmvirate hp0 hp1 ⟨{i}, card_singleton i, rfl⟩ (mem_filter.mp hS).2]
  simp

/-- The case `ε = 0`: a Boolean function with no Fourier weight above level `1` is `0`, `1`, a
dictator or an anti-dictator. -/
theorem isBoolean_of_tailWeight_one_eq_zero (hp0 : 0 < p) (hp1 : p < 1)
    {f : Finset (Fin n) → ℝ} (hf : IsBoolean f) (h0 : tailWeight p 1 f = 0) :
    f = (fun _ => 0) ∨ f = (fun _ => 1) ∨
      ∃ i : Fin n, f = (fun x => if i ∈ x then 1 else 0) ∨
        f = (fun x => if i ∈ x then 0 else 1) := by
  refine isBoolean_degree_le_one hp0 hp1 hf fun S hS => ?_
  unfold tailWeight at h0
  have := (sum_eq_zero_iff_of_nonneg fun S _ => sq_nonneg (fhat p f S)).mp h0 S
    (by simp [hS])
  exact pow_eq_zero_iff two_ne_zero |>.mp this

/-- **p-biased FKN theorem**, uniform on compact `p`-ranges: the case `t = 1` of
`ks_degree_uniform`, with the degree-`≤ 1` junta classified by `isBoolean_degree_le_one`. -/
theorem fkn_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p 1 f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ,
              (h = (fun _ => 0) ∨ h = (fun _ => 1) ∨
                ∃ i : Fin n, h = (fun x => if i ∈ x then 1 else 0) ∨
                  h = (fun x => if i ∈ x then 0 else 1)) ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε := by
  obtain ⟨ε₀, hε₀, c, hc, K, H⟩ := ks_degree_uniform ha hb 1 le_rfl
  refine ⟨ε₀, hε₀, c, hc, fun p hap hpb n f hf ε hε hεlt => ?_⟩
  have hp0 : 0 < p := by linarith
  have hp1 : p < 1 := by linarith
  obtain ⟨h, hh, -, hdeg, hdist, hne⟩ := H p hap hpb n f hf ε hε hεlt
  exact ⟨h, isBoolean_degree_le_one hp0 hp1 hh hdeg, hdist, hne⟩

end

end
end Boolean.KindlerSafra

namespace Boolean.KindlerSafra
open Boolean.Friedgut

/-- **Friedgut–Kalai–Naor theorem on the p-biased cube**, uniform on compact `p`-ranges.
For `0 < a`, `b < 1` there are `ε₀ > 0` and `c > 0`, depending only on `a, b`, such that for every
`p ∈ [a, b]`, every `{0,1}`-valued `f` on `{0,1}ⁿ` with `∑_{|S| ≥ 2} f̂(S)² ≤ ε < ε₀`
(Fourier coefficients w.r.t. `μ_p`) is within squared `L²(μ_p)` distance `c ε` of — and disagrees
on a set of `μ_p`-measure `≤ c ε` with — one of: the constant `0`, the constant `1`, a dictator
`x ↦ 1[i ∈ x]`, or an anti-dictator `x ↦ 1[i ∉ x]`. -/
theorem fkn_pbiased_uniform {a b : ℝ} (ha : 0 < a) (hb : b < 1) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∃ c : ℝ, 0 < c ∧
      ∀ p : ℝ, a ≤ p → p ≤ b →
        ∀ (n : ℕ) (f : Finset (Fin n) → ℝ), IsBoolean f →
          ∀ ε : ℝ, tailWeight p 1 f ≤ ε → ε < ε₀ →
            ∃ h : Finset (Fin n) → ℝ,
              (h = (fun _ => 0) ∨ h = (fun _ => 1) ∨
                ∃ i : Fin n, h = (fun x => if i ∈ x then 1 else 0) ∨
                  h = (fun x => if i ∈ x then 0 else 1)) ∧
              Boolean.Friedgut.expect p (fun x => (f x - h x) ^ 2) ≤ c * ε ∧
              Boolean.Friedgut.expect p (fun x => if f x = h x then 0 else 1) ≤ c * ε :=
  Boolean.KindlerSafra.fkn_uniform ha hb

end Boolean.KindlerSafra
