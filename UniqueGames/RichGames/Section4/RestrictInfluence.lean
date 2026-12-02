import UniqueGames.RichGames.Analytic

/-!
# The average influence of a restriction (§4.1, Lemma 4.6)

Reference: M. Braverman, S. Khot, D. Minzer, *On Rich 2-to-1 Games* (ECCC TR19-141), Remark 4.3,
Remark 4.5 and Lemma 4.6.

Lemma 4.6 says: for `g : [m]^{2n} → ℝ` supported on `K`-roughly balanced inputs,

`E_π[I_n[g|_π]] ≤ C(K, m) (I_{2n-1}[g] + I_{2n}[g])`,

the expectation being over `π ∈ S_{2n,n}` conditioned on `π(2n-1) = π(2n) = n`. Remark 4.5 says
the choice of the three indices is notational, so it is proved here (`influence_restrict_le`) for
arbitrary `j` and `i ≠ i'` with `π(i) = π(i') = j`.

The paper's proof has four steps, all carried out here:

1. **Lemma 2.4** turns `I_j[g|_π]` into an expected squared difference. This is the exact
   identity `UniqueGames.RichGames.sum_sq_unitShift_eq` of `UniqueGames.RichGames.Influence`.
2. **The pull-back intertwines the shifts**: `π⁻¹(x + s e_j) = π⁻¹(x) + s e_i + s e_{i'}`, because
   the fibre of `π` over `j` is exactly `{i, i'}`. This is `pullback_add_unitShift`.
3. **Remark 4.3 + Lemma 4.4** pass from the conditional pull-back distribution `ν̃_{2n,m}` to the
   uniform distribution. This is `expectation_pullbackDistCond_le`, derived here from the exact
   identity `ν̃(z) · (#{l : z_l = z_i} - 1) = ν(z) · (2n - 1)`
   (`pullbackDistCond_mul_symbolCount`) together with Lemma 4.2.
4. **`(a - b)² ≤ 2(a - c)² + 2(c - b)²`** splits the two-coordinate shift into two
   one-coordinate shifts, each of which is `2 I_i[g]` resp. `2 I_{i'}[g]` by Lemma 2.4 again.
   This is `sum_sqDiffPair_le`.
-/

namespace UniqueGames.RichGames

open Finset
open scoped BigOperators

noncomputable section

/-! ## The fibre of a 2-to-1 map -/

/-- If a 2-to-1 map sends two distinct points `i ≠ i'` to `j`, then its fibre over `j` is exactly
`{i, i'}`. -/
theorem twoToOne_fiber_eq {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (π : A → B) (hπ : IsDToOne 2 π) {i i' : A} {j : B} (hii' : i ≠ i')
    (hi : π i = j) (hi' : π i' = j) :
    (univ.filter fun l => π l = j) = {i, i'} := by
  classical
  have hsub : ({i, i'} : Finset A) ⊆ univ.filter fun l => π l = j := by
    intro l hl
    rcases Finset.mem_insert.1 hl with rfl | hl'
    · exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi⟩
    · rw [Finset.mem_singleton] at hl'
      subst hl'
      exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hi'⟩
  have hcard : ({i, i'} : Finset A).card = 2 := by
    rw [Finset.card_insert_of_notMem (by simpa using hii'), Finset.card_singleton]
  exact (Finset.eq_of_subset_of_card_le hsub (by rw [hcard, hπ j])).symm

/-- Membership form of `twoToOne_fiber_eq`. -/
theorem twoToOne_mem_fiber_iff {A B : Type*} [Fintype A] [DecidableEq A] [DecidableEq B]
    (π : A → B) (hπ : IsDToOne 2 π) {i i' : A} {j : B} (hii' : i ≠ i')
    (hi : π i = j) (hi' : π i' = j) (l : A) :
    π l = j ↔ (l = i ∨ l = i') := by
  classical
  have h := twoToOne_fiber_eq π hπ hii' hi hi'
  constructor
  · intro hl
    have : l ∈ ({i, i'} : Finset A) := by
      rw [← h]; exact Finset.mem_filter.2 ⟨Finset.mem_univ _, hl⟩
    simpa using this
  · rintro (rfl | rfl) <;> assumption

/-! ## The pull-back intertwines the shifts -/

/-- **The pull-back turns a shift of the `j`-th coordinate into a simultaneous shift of the two
coordinates of the fibre.**  This is what makes `I_j[g|_π]` an influence-like quantity of `g`. -/
theorem pullback_add_unitShift {m n : ℕ} [NeZero m] (π : TwoToOne (Fin (2 * n)) (Fin n))
    {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i') (hi : π.1 i = j) (hi' : π.1 i' = j)
    (x : LongCodePoint m n) (s : ZMod m) :
    pullback π.1 (x + unitShift j s)
      = pullback π.1 x + unitShift i s + unitShift i' s := by
  classical
  funext l
  have hmem := twoToOne_mem_fiber_iff π.1 π.2 hii' hi hi' l
  show x (π.1 l) + unitShift j s (π.1 l)
      = x (π.1 l) + unitShift i s l + unitShift i' s l
  by_cases hl : l = i
  · subst hl
    rw [hi]
    simp [hii']
  · by_cases hl' : l = i'
    · subst hl'
      rw [hi']
      simp [hl]
    · have : π.1 l ≠ j := fun hc => by
        rcases hmem.1 hc with h | h
        · exact hl h
        · exact hl' h
      simp [unitShift_apply, this, hl, hl']

/-! ## The paired squared difference -/

/-- `∑_s (g(z) - g(z + s e_i + s e_{i'}))²`, the quantity Lemma 2.4 turns `I_j[g|_π]` into. -/
def sqDiffPair {m N : ℕ} [NeZero m] (g : LongCodeRealFunc m N) (i i' : Fin N)
    (z : LongCodePoint m N) : ℝ :=
  ∑ s : ZMod m, (g z - g (z + unitShift i s + unitShift i' s)) ^ 2

theorem sqDiffPair_nonneg {m N : ℕ} [NeZero m] (g : LongCodeRealFunc m N) (i i' : Fin N)
    (z : LongCodePoint m N) : 0 ≤ sqDiffPair g i i' z :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- **Step 1 + 2 of the paper's proof of Lemma 4.6.**  For a single `π` with `π(i) = π(i') = j`,
Lemma 2.4 and `pullback_add_unitShift` identify `I_j[g|_π]` with the average of `sqDiffPair` over
the pull-backs. -/
theorem influence_restrict_eq {m n : ℕ} [NeZero m] (g : LongCodeRealFunc m (2 * n))
    (π : TwoToOne (Fin (2 * n)) (Fin n)) {i i' : Fin (2 * n)} {j : Fin n} (hii' : i ≠ i')
    (hi : π.1 i = j) (hi' : π.1 i' = j) :
    2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) * longCodeInfluence (restrict g π) j
      = ∑ x : LongCodePoint m n, sqDiffPair g i i' (pullback π.1 x) := by
  classical
  rw [← sum_sq_unitShift_eq (restrict g π) j]
  refine Finset.sum_congr rfl fun x _ => ?_
  refine Finset.sum_congr rfl fun s _ => ?_
  have : restrict g π (x + unitShift j s)
      = g (pullback π.1 x + unitShift i s + unitShift i' s) := by
    show g (pullback π.1 (x + unitShift j s)) = _
    rw [pullback_add_unitShift π hii' hi hi']
  rw [this]
  rfl

/-! ## The conditional pull-back distribution (Remark 4.3) -/

/-- The 2-to-1 maps that send both `i` and `i'` to `j`. -/
def condMaps (n : ℕ) (i i' : Fin (2 * n)) (j : Fin n) :
    Finset (TwoToOne (Fin (2 * n)) (Fin n)) :=
  univ.filter fun π => π.1 i = j ∧ π.1 i' = j

/-- The pairs `(π, x)` with `π` sending both `i` and `i'` to `j` and `π⁻¹(x) = z`. -/
def pullbackCondCount (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    (z : LongCodePoint m (2 * n)) : ℕ :=
  (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      (p.1.1 i = j ∧ p.1.1 i' = j) ∧ pullback p.1.1 p.2 = z).card

/-- **`ν̃_{2n,m}`** (Remark 4.3): the pull-back distribution with `π` conditioned on
`π(i) = π(i') = j`. Sample `π` uniformly among those maps and `x ∈ [m]^n` uniformly, and output
`z = π⁻¹(x)`. -/
def pullbackDistCond (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    (z : LongCodePoint m (2 * n)) : ℝ :=
  (pullbackCondCount m n i i' j z : ℝ)
    / (((condMaps n i i' j).card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ))

theorem pullbackDistCond_nonneg {m n : ℕ} [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    (z : LongCodePoint m (2 * n)) : 0 ≤ pullbackDistCond m n i i' j z := by
  unfold pullbackDistCond
  positivity

/-- Summing a function of the pull-back over the conditioned pairs, fibrewise. -/
theorem sum_cond_pullback (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    (Φ : LongCodePoint m (2 * n) → ℝ) :
    (∑ π ∈ condMaps n i i' j, ∑ x : LongCodePoint m n, Φ (pullback π.1 x))
      = ∑ z : LongCodePoint m (2 * n), (pullbackCondCount m n i i' j z : ℝ) * Φ z := by
  classical
  set S : Finset (TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n) :=
    univ.filter fun p => p.1.1 i = j ∧ p.1.1 i' = j with hS
  have hprod : (∑ p ∈ S, Φ (pullback p.1.1 p.2))
      = ∑ π ∈ condMaps n i i' j, ∑ x : LongCodePoint m n, Φ (pullback π.1 x) := by
    rw [hS, Finset.sum_filter, Fintype.sum_prod_type, condMaps, Finset.sum_filter]
    refine Finset.sum_congr rfl fun π _ => ?_
    by_cases hπ : π.1 i = j ∧ π.1 i' = j
    · simp [hπ]
    · simp [hπ]
  have hfib : (∑ z : LongCodePoint m (2 * n),
        ∑ p ∈ S.filter fun p => pullback p.1.1 p.2 = z, Φ (pullback p.1.1 p.2))
      = ∑ p ∈ S, Φ (pullback p.1.1 p.2) :=
    Finset.sum_fiberwise_of_maps_to (fun p _ => Finset.mem_univ (pullback p.1.1 p.2)) _
  rw [← hprod, ← hfib]
  refine Finset.sum_congr rfl fun z _ => ?_
  have hset : S.filter (fun p => pullback p.1.1 p.2 = z)
      = univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          (p.1.1 i = j ∧ p.1.1 i' = j) ∧ pullback p.1.1 p.2 = z := by
    rw [hS, Finset.filter_filter]
  rw [Finset.sum_congr rfl fun p hp => (by
      rw [(Finset.mem_filter.1 hp).2] : Φ (pullback p.1.1 p.2) = Φ z),
    Finset.sum_const, hset, nsmul_eq_mul, pullbackCondCount]

/-! ## The exact effect of the conditioning (Remark 4.3)

Remark 4.3 asserts that Lemma 4.2 survives the conditioning of `π` on `π(i) = π(i') = j`. The
paper re-runs the whole argument one size down, on `S_{2n-2,n-1}`, which in Lean would need the
index surgery `Fin (2n) \ {i,i'} ≃ Fin (2(n-1))`. Here instead the effect of the conditioning is
computed exactly, at size `n`:

`ν̃_{2n,m}(z) · (#{l : z_l = z_i} - 1) = ν_{2n,m}(z) · (2n - 1)`,

by two symmetry arguments (`partnerCount_swap` over the domain, `pullbackCondCount_swap` over the
range). On a roughly balanced point `#{l : z_l = z_i} ≈ 2n/m`, so the conditioning inflates the
distribution by a factor `Θ(m)`, which is a constant. -/

/-- The pairs `(π, x)` that pull back to `z` and in which `l` is the *partner* of `i`: the other
element of the fibre of `π` through `i`. -/
def partnerCount (m n : ℕ) [NeZero m] (i l : Fin (2 * n)) (z : LongCodePoint m (2 * n)) : ℕ :=
  (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      p.1.1 l = p.1.1 i ∧ pullback p.1.1 p.2 = z).card

/-- A partner of `i` must carry the same symbol as `i`. -/
theorem partnerCount_eq_zero_of_ne {m n : ℕ} [NeZero m] {i l : Fin (2 * n)}
    {z : LongCodePoint m (2 * n)} (h : z l ≠ z i) : partnerCount m n i l z = 0 := by
  classical
  rw [partnerCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
  rintro p -
  rintro ⟨hpl, hpb⟩
  exact h (by rw [← hpb]; show p.2 (p.1.1 l) = p.2 (p.1.1 i); rw [hpl])

/-- **The domain symmetry.**  Two candidate partners of `i` carrying the same symbol are
interchangeable: transposing them is a permutation of `[2n]` fixing `i` and preserving `z`. -/
theorem partnerCount_swap {m n : ℕ} [NeZero m] {i l l' : Fin (2 * n)}
    (hl : i ≠ l) (hl' : i ≠ l') {z : LongCodePoint m (2 * n)} (hz : z l = z l') :
    partnerCount m n i l z = partnerCount m n i l' z := by
  classical
  set σ : Equiv.Perm (Fin (2 * n)) := Equiv.swap l l' with hσ
  have hzσ : ∀ a, z (σ a) = z a := by
    intro a
    rcases eq_or_ne a l with rfl | hal
    · rw [hσ, Equiv.swap_apply_left]; exact hz.symm
    · rcases eq_or_ne a l' with rfl | hal'
      · rw [hσ, Equiv.swap_apply_right]; exact hz
      · rw [hσ, Equiv.swap_apply_of_ne_of_ne hal hal']
  have hσi : σ i = i := by
    rw [hσ, Equiv.swap_apply_of_ne_of_ne hl hl']
  have hσσ : ∀ a, σ (σ a) = a := fun a => by rw [hσ]; exact Equiv.swap_apply_self l l' a
  -- the involution `(π, x) ↦ (π ∘ σ, x)`
  set F : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n →
      TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n :=
    fun p => (⟨p.1.1 ∘ σ, isDToOne_comp σ.bijective p.1.2⟩, p.2) with hF
  have hFF : ∀ p, F (F p) = p := by
    intro p
    rw [hF]
    refine Prod.ext ?_ rfl
    refine Subtype.ext (funext fun a => ?_)
    show p.1.1 (σ (σ a)) = p.1.1 a
    rw [hσσ]
  have hpb : ∀ p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n,
      pullback p.1.1 p.2 = z → pullback (F p).1.1 (F p).2 = z := by
    intro p hp
    funext a
    show p.2 (p.1.1 (σ a)) = z a
    have : pullback p.1.1 p.2 (σ a) = z (σ a) := by rw [hp]
    rw [hzσ a] at this
    exact this
  refine Finset.card_nbij' F F ?_ ?_ (fun p _ => hFF p) (fun p _ => hFF p)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, hpb p hp.2⟩
    show p.1.1 (σ l') = p.1.1 (σ i)
    rw [hσi, hσ, Equiv.swap_apply_right]
    exact hp.1
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨?_, hpb p hp.2⟩
    show p.1.1 (σ l) = p.1.1 (σ i)
    rw [hσi, hσ, Equiv.swap_apply_left]
    exact hp.1

/-- Every `(π, x)` has exactly one partner of `i`: the fibre of `π` through `i` has two
elements. -/
theorem card_partner_eq_one {n : ℕ} (π : TwoToOne (Fin (2 * n)) (Fin n)) (i : Fin (2 * n)) :
    ((univ.erase i).filter fun l => π.1 l = π.1 i).card = 1 := by
  classical
  rw [Finset.filter_erase, Finset.card_erase_of_mem
    (show i ∈ univ.filter (fun l => π.1 l = π.1 i) from
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩), π.2 (π.1 i)]

/-- **Counting the pairs `(π, x)` pulling back to `z` by the partner of `i`.** -/
theorem pullbackCount_eq_sum_partnerCount (m n : ℕ) [NeZero m] (i : Fin (2 * n))
    (z : LongCodePoint m (2 * n)) :
    pullbackCount m n z = ∑ l ∈ univ.erase i, partnerCount m n i l z := by
  classical
  simp only [partnerCount, pullbackCount, Finset.card_filter]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun p _ => ?_
  by_cases hpb : pullback p.1.1 p.2 = z
  · simp only [hpb, and_true]
    rw [← Finset.card_filter, card_partner_eq_one p.1 i]
    simp
  · simp [hpb]

/-- Removing `i` from its own colour class. -/
theorem card_erase_filter_symbolCount {m N : ℕ} [NeZero m] (z : LongCodePoint m N)
    (i : Fin N) : ((univ.erase i).filter fun l => z l = z i).card = symbolCount z (z i) - 1 := by
  classical
  rw [Finset.filter_erase, Finset.card_erase_of_mem
    (show i ∈ univ.filter (fun l => z l = z i) from
      Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩)]
  rfl

/-- **The pull-back count in terms of the partner count of a fixed pair.**  All the
`#{l : z_l = z_i} - 1` candidate partners of `i` contribute equally. -/
theorem pullbackCount_eq_mul_partnerCount (m n : ℕ) [NeZero m] {i i' : Fin (2 * n)}
    (hii' : i ≠ i') {z : LongCodePoint m (2 * n)} (hz : z i = z i') :
    pullbackCount m n z = (symbolCount z (z i) - 1) * partnerCount m n i i' z := by
  classical
  rw [pullbackCount_eq_sum_partnerCount m n i z]
  have hsplit : ∑ l ∈ univ.erase i, partnerCount m n i l z
      = ∑ l ∈ (univ.erase i).filter (fun l => z l = z i), partnerCount m n i l z := by
    refine (Finset.sum_subset (Finset.filter_subset _ _) ?_).symm
    intro l hl hnot
    exact partnerCount_eq_zero_of_ne fun hc => hnot (Finset.mem_filter.2 ⟨hl, hc⟩)
  rw [hsplit]
  have hconst : ∀ l ∈ (univ.erase i).filter (fun l => z l = z i),
      partnerCount m n i l z = partnerCount m n i i' z := by
    intro l hl
    rw [Finset.mem_filter, Finset.mem_erase] at hl
    exact partnerCount_swap (Ne.symm hl.1.1) hii' (by rw [hl.2, hz])
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, smul_eq_mul,
    card_erase_filter_symbolCount z i]

/-- **The range symmetry.**  The value `j` the conditioned fibre is sent to is immaterial:
postcomposing `π` with the transposition `(j j')` and reindexing `x` by it is a bijection. -/
theorem pullbackCondCount_swap (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j j' : Fin n)
    (z : LongCodePoint m (2 * n)) :
    pullbackCondCount m n i i' j z = pullbackCondCount m n i i' j' z := by
  classical
  set τ : Equiv.Perm (Fin n) := Equiv.swap j j' with hτ
  have hττ : ∀ b, τ (τ b) = b := fun b => by rw [hτ]; exact Equiv.swap_apply_self j j' b
  have hτj : τ j = j' := by rw [hτ, Equiv.swap_apply_left]
  have hτj' : τ j' = j := by rw [hτ, Equiv.swap_apply_right]
  set F : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n →
      TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n :=
    fun p => (⟨τ ∘ p.1.1, isDToOne_postcomp τ.bijective p.1.2⟩, fun b => p.2 (τ b)) with hF
  have hFF : ∀ p, F (F p) = p := by
    intro p
    rw [hF]
    refine Prod.ext (Subtype.ext (funext fun a => ?_)) (funext fun b => ?_)
    · show τ (τ (p.1.1 a)) = p.1.1 a
      rw [hττ]
    · show p.2 (τ (τ b)) = p.2 b
      rw [hττ]
  have hpb : ∀ p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n,
      pullback p.1.1 p.2 = z → pullback (F p).1.1 (F p).2 = z := by
    intro p hp
    funext a
    show p.2 (τ (τ (p.1.1 a))) = z a
    rw [hττ]
    have : pullback p.1.1 p.2 a = z a := by rw [hp]
    exact this
  refine Finset.card_nbij' F F ?_ ?_ (fun p _ => hFF p) (fun p _ => hFF p)
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨⟨?_, ?_⟩, hpb p hp.2⟩
    · show τ (p.1.1 i) = j'
      rw [hp.1.1, hτj]
    · show τ (p.1.1 i') = j'
      rw [hp.1.2, hτj]
  · intro p hp
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    refine ⟨⟨?_, ?_⟩, hpb p hp.2⟩
    · show τ (p.1.1 i) = j
      rw [hp.1.1, hτj']
    · show τ (p.1.1 i') = j
      rw [hp.1.2, hτj']

/-- **The partner count in terms of the conditional pull-back count.**  All `n` values of
`j = π(i) = π(i')` contribute equally. -/
theorem partnerCount_eq_mul_condCount (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    (z : LongCodePoint m (2 * n)) :
    partnerCount m n i i' z = n * pullbackCondCount m n i i' j z := by
  classical
  rw [partnerCount, Finset.card_eq_sum_card_fiberwise
    (f := fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n => p.1.1 i)
    (t := (univ : Finset (Fin n))) (fun p _ => Finset.mem_univ _)]
  have hterm : ∀ j' ∈ (univ : Finset (Fin n)),
      ((univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
          p.1.1 i' = p.1.1 i ∧ pullback p.1.1 p.2 = z).filter fun p => p.1.1 i = j').card
        = pullbackCondCount m n i i' j z := by
    intro j' _
    rw [pullbackCondCount_swap m n i i' j j' z, pullbackCondCount, Finset.filter_filter]
    congr 1
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨h3, by rw [h1, h3]⟩, h2⟩
    · rintro ⟨⟨h1, h2⟩, h3⟩
      exact ⟨⟨by rw [h1, h2], h3⟩, h1⟩
  rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul]

/-- **The exact effect of the conditioning, at the level of counts.**  Combining the two
symmetries: the pairs pulling back to `z` are `(#{l : z_l = z_i} - 1) · n` times as many as those
that additionally send the fixed pair `{i, i'}` to the fixed value `j`. -/
theorem pullbackCount_eq_condCount_mul (m n : ℕ) [NeZero m] {i i' : Fin (2 * n)}
    (hii' : i ≠ i') (j : Fin n) {z : LongCodePoint m (2 * n)} (hz : z i = z i') :
    pullbackCount m n z
      = (symbolCount z (z i) - 1) * (n * pullbackCondCount m n i i' j z) := by
  rw [pullbackCount_eq_mul_partnerCount m n hii' hz, partnerCount_eq_mul_condCount m n i i' j z]

/-! ### The size of the conditioned set of maps

Specializing the count identity to `m = 1`, where `[m]^N` is a single point and every pair
`(π, x)` pulls back to it, computes `|{π : π(i) = π(i') = j}|` itself. -/

/-- With `m = 1` every pair pulls back to the (unique) point. -/
theorem pullbackCount_one (n : ℕ) (z : LongCodePoint 1 (2 * n)) :
    pullbackCount 1 n z = Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) := by
  classical
  rw [pullbackCount, Finset.filter_true_of_mem (fun p _ => Subsingleton.elim _ _),
    Finset.card_univ, Fintype.card_prod, card_longCodePoint]
  simp

/-- With `m = 1` the conditional pull-back count is the size of `condMaps`. -/
theorem pullbackCondCount_one (n : ℕ) (i i' : Fin (2 * n)) (j : Fin n)
    (z : LongCodePoint 1 (2 * n)) :
    pullbackCondCount 1 n i i' j z = (condMaps n i i' j).card := by
  classical
  rw [pullbackCondCount]
  have hset : (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint 1 n =>
      (p.1.1 i = j ∧ p.1.1 i' = j) ∧ pullback p.1.1 p.2 = z)
      = condMaps n i i' j ×ˢ (univ : Finset (LongCodePoint 1 n)) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, condMaps,
      and_true]
    exact ⟨fun h => h.1, fun h => ⟨h, Subsingleton.elim _ _⟩⟩
  rw [hset, Finset.card_product, Finset.card_univ, card_longCodePoint]
  simp

/-- The `m = 1` colour class is everything. -/
theorem symbolCount_one (n : ℕ) (z : LongCodePoint 1 (2 * n)) (s : ZMod 1) :
    symbolCount z s = 2 * n := by
  classical
  rw [symbolCount, Finset.filter_true_of_mem (fun l _ => Subsingleton.elim _ _),
    Finset.card_univ, Fintype.card_fin]

/-- **The number of 2-to-1 maps sending a fixed pair `{i, i'}` to a fixed `j`.**  It is
`|S_{2n,n}| / (n (2n-1))`, stated multiplicatively. -/
theorem card_condMaps_mul (n : ℕ) {i i' : Fin (2 * n)} (hii' : i ≠ i') (j : Fin n) :
    Fintype.card (TwoToOne (Fin (2 * n)) (Fin n))
      = (2 * n - 1) * (n * (condMaps n i i' j).card) := by
  classical
  have h := pullbackCount_eq_condCount_mul 1 n hii' j
    (z := (fun _ => 0 : LongCodePoint 1 (2 * n))) (Subsingleton.elim _ _)
  rwa [pullbackCount_one, pullbackCondCount_one, symbolCount_one] at h

/-- `condMaps` is non-empty (`n ≥ 1` because `Fin (2n)` is inhabited). -/
theorem card_condMaps_pos (n : ℕ) {i i' : Fin (2 * n)} (hii' : i ≠ i') (j : Fin n) :
    0 < (condMaps n i i' j).card := by
  by_contra hcon
  have hzero : (condMaps n i i' j).card = 0 := by omega
  have h := card_condMaps_mul n hii' j
  rw [hzero, Nat.mul_zero, Nat.mul_zero] at h
  have hpos : 0 < Fintype.card (TwoToOne (Fin (2 * n)) (Fin n)) := Fintype.card_pos
  omega

/-! ### Remark 4.3 as an exact identity between distributions -/

/-- The colour class of `z_i` is non-empty: it contains `i`. -/
theorem one_le_symbolCount_self {m N : ℕ} [NeZero m] (z : LongCodePoint m N) (i : Fin N) :
    1 ≤ symbolCount z (z i) := by
  classical
  rw [symbolCount]
  exact Finset.card_pos.2 ⟨i, Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩⟩

/-- **Remark 4.3, exactly.** For `i ≠ i'` and `z_i = z_{i'}`, conditioning `π` on
`π(i) = π(i') = j` multiplies the pull-back distribution at `z` by exactly
`(2n - 1) / (#{l : z_l = z_i} - 1)`, stated multiplicatively. -/
theorem pullbackDistCond_mul_symbolCount (m n : ℕ) [NeZero m] {i i' : Fin (2 * n)}
    (hii' : i ≠ i') (j : Fin n) {z : LongCodePoint m (2 * n)} (hz : z i = z i') :
    pullbackDistCond m n i i' j z * ((symbolCount z (z i) : ℝ) - 1)
      = pullbackDist m n z * ((2 * n : ℝ) - 1) := by
  classical
  have hn : 0 < n := j.pos
  have hSc : 1 ≤ symbolCount z (z i) := one_le_symbolCount_self z i
  have hT : 0 < (condMaps n i i' j).card := card_condMaps_pos n hii' j
  have hM : 0 < Fintype.card (LongCodePoint m n) := Fintype.card_pos
  have hS := card_condMaps_mul n hii' j
  have hPC := pullbackCount_eq_condCount_mul m n hii' j hz
  have hTR : ((condMaps n i i' j).card : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hT.ne'
  have hMR : (Fintype.card (LongCodePoint m n) : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hM.ne'
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hn.ne'
  have h2n : (1 : ℕ) ≤ 2 * n := by omega
  have h2nR : (2 * (n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    intro hc; linarith
  have h2nR' : (-1 + (n : ℝ) * 2) ≠ 0 := by
    intro hc; exact h2nR (by linarith)
  rw [pullbackDistCond, pullbackDist_eq_count, hPC, hS]
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hSc,
    Nat.cast_sub h2n, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  rw [div_mul_eq_mul_div, div_mul_eq_mul_div, div_eq_div_iff (mul_ne_zero hTR hMR)
    (mul_ne_zero (mul_ne_zero h2nR (mul_ne_zero hnR hTR)) hMR)]
  ring

/-- The conditioned distribution is supported on the points with `z_i = z_{i'}`. -/
theorem pullbackDistCond_eq_zero_of_ne (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    {z : LongCodePoint m (2 * n)} (h : z i ≠ z i') : pullbackDistCond m n i i' j z = 0 := by
  classical
  have hzero : pullbackCondCount m n i i' j z = 0 := by
    rw [pullbackCondCount, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    rintro p -
    rintro ⟨⟨h1, h2⟩, h3⟩
    refine h ?_
    rw [← h3]
    show p.2 (p.1.1 i) = p.2 (p.1.1 i')
    rw [h1, h2]
  rw [pullbackDistCond, hzero, Nat.cast_zero, zero_div]

/-- `ν̃_{2n,m}` is a probability distribution, so it never exceeds `1`.  (This is the crude bound
that covers the finitely many small `n`.) -/
theorem pullbackDistCond_le_one (m n : ℕ) [NeZero m] (i i' : Fin (2 * n)) (j : Fin n)
    (z : LongCodePoint m (2 * n)) : pullbackDistCond m n i i' j z ≤ 1 := by
  classical
  have hsub : (univ.filter fun p : TwoToOne (Fin (2 * n)) (Fin n) × LongCodePoint m n =>
      (p.1.1 i = j ∧ p.1.1 i' = j) ∧ pullback p.1.1 p.2 = z)
      ⊆ condMaps n i i' j ×ˢ (univ : Finset (LongCodePoint m n)) := by
    intro p hp
    rw [Finset.mem_filter] at hp
    exact Finset.mem_product.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hp.2.1⟩,
      Finset.mem_univ _⟩
  have hcard : pullbackCondCount m n i i' j z
      ≤ (condMaps n i i' j).card * Fintype.card (LongCodePoint m n) := by
    rw [pullbackCondCount]
    refine le_trans (Finset.card_le_card hsub) ?_
    rw [Finset.card_product, Finset.card_univ]
  rw [pullbackDistCond]
  rcases Nat.eq_zero_or_pos (condMaps n i i' j).card with hT | hT
  · rw [hT]
    simp
  · rw [div_le_one (by
      have h1 : (0 : ℝ) < ((condMaps n i i' j).card : ℝ) := by exact_mod_cast hT
      have h2 : (0 : ℝ) < (Fintype.card (LongCodePoint m n) : ℝ) := by
        exact_mod_cast Fintype.card_pos
      positivity)]
    exact_mod_cast hcard

/-! ## `K`-rough balance up to a two-coordinate shift -/

/-- `z` is `K`-roughly balanced up to two coordinates: it differs from some `K`-roughly balanced
point in at most two coordinates. This is the support condition arising in the proof of
Lemma 4.6: `sqDiffPair g i i' z` can be non-zero because `g` is non-zero at
`z + s e_i + s e_{i'}`, which differs from `z` in the two coordinates `i, i'`.

The paper handles the same slack by moving from `K` to `K + 1` (Remark 4.3). -/
def IsNearlyRoughlyBalanced (m n : ℕ) [NeZero m] (K : ℝ) (z : LongCodePoint m (2 * n)) : Prop :=
  ∃ z' : LongCodePoint m (2 * n), IsRoughlyBalanced m n K z' ∧
    (univ.filter fun l => z l ≠ z' l).card ≤ 2

theorem isNearlyRoughlyBalanced_of_isRoughlyBalanced {m n : ℕ} [NeZero m] {K : ℝ}
    {z : LongCodePoint m (2 * n)} (h : IsRoughlyBalanced m n K z) :
    IsNearlyRoughlyBalanced m n K z := by
  classical
  refine ⟨z, h, ?_⟩
  have : (univ.filter fun l : Fin (2 * n) => z l ≠ z l) = ∅ := by
    ext l; simp
  rw [this]
  simp

/-- A point differing from a `K`-roughly balanced point in at most the two coordinates `i, i'` is
nearly `K`-roughly balanced. -/
theorem isNearlyRoughlyBalanced_of_pairShift {m n : ℕ} [NeZero m] {K : ℝ}
    {z : LongCodePoint m (2 * n)} (i i' : Fin (2 * n)) (s : ZMod m)
    (h : IsRoughlyBalanced m n K (z + unitShift i s + unitShift i' s)) :
    IsNearlyRoughlyBalanced m n K z := by
  classical
  refine ⟨z + unitShift i s + unitShift i' s, h, ?_⟩
  have hsub : (univ.filter fun l : Fin (2 * n) =>
      z l ≠ (z + unitShift i s + unitShift i' s) l) ⊆ {i, i'} := by
    intro l hl
    rw [Finset.mem_filter] at hl
    by_contra hcon
    have hli : l ≠ i := fun h => hcon (by simp [h])
    have hli' : l ≠ i' := fun h => hcon (by simp [h])
    exact hl.2 (by simp [hli, hli'])
  refine le_trans (Finset.card_le_card hsub) ?_
  exact le_trans (Finset.card_insert_le _ _) (by simp)

/-! ### Rough balance is stable under a two-coordinate change -/

/-- Changing at most `k` coordinates changes every colour count by at most `k`. -/
theorem symbolCount_le_add_of_hamming {m N : ℕ} [NeZero m] {z z' : LongCodePoint m N} {k : ℕ}
    (h : (univ.filter fun l => z l ≠ z' l).card ≤ k) (s : ZMod m) :
    symbolCount z s ≤ symbolCount z' s + k := by
  classical
  have hsub : (univ.filter fun l => z l = s)
      ⊆ (univ.filter fun l => z' l = s) ∪ (univ.filter fun l => z l ≠ z' l) := by
    intro l hl
    rw [Finset.mem_filter] at hl
    by_cases hd : z l = z' l
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, by rw [← hd, hl.2]⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨Finset.mem_univ _, hd⟩)
  calc symbolCount z s
      ≤ ((univ.filter fun l => z' l = s) ∪ (univ.filter fun l => z l ≠ z' l)).card :=
        Finset.card_le_card hsub
    _ ≤ symbolCount z' s + (univ.filter fun l => z l ≠ z' l).card := Finset.card_union_le _ _
    _ ≤ symbolCount z' s + k := by omega

/-- The two-sided form of `symbolCount_le_add_of_hamming`. -/
theorem abs_symbolCount_sub_le_of_hamming {m N : ℕ} [NeZero m] {z z' : LongCodePoint m N} {k : ℕ}
    (h : (univ.filter fun l => z l ≠ z' l).card ≤ k) (s : ZMod m) :
    |(symbolCount z s : ℝ) - symbolCount z' s| ≤ k := by
  classical
  have hsymm : (univ.filter fun l => z' l ≠ z l).card ≤ k := by
    have : (univ.filter fun l => z' l ≠ z l) = univ.filter fun l => z l ≠ z' l := by
      ext l; simp [ne_comm]
    rw [this]; exact h
  have h1 := symbolCount_le_add_of_hamming h s
  have h2 := symbolCount_le_add_of_hamming hsymm s
  have h1' : (symbolCount z s : ℝ) ≤ (symbolCount z' s : ℝ) + k := by exact_mod_cast h1
  have h2' : (symbolCount z' s : ℝ) ≤ (symbolCount z s : ℝ) + k := by exact_mod_cast h2
  rw [abs_le]
  constructor <;> linarith

/-- A point within Hamming distance `2` of a `K`-roughly balanced point is `4K`-roughly balanced,
provided `n` is large enough that the balance radius `√(K log m · n/m)` is at least `2`.

This is the quantitative form of the paper's "replace `K` by `K + 1`" in Remark 4.3. -/
theorem isRoughlyBalanced_four_of_nearly {m n : ℕ} [NeZero m] {K : ℝ}
    {z : LongCodePoint m (2 * n)} (h : IsNearlyRoughlyBalanced m n K z)
    (hth : 4 ≤ K * Real.log m * ((n : ℝ) / m)) :
    IsRoughlyBalanced m n (4 * K) z := by
  classical
  obtain ⟨z', hz', hd⟩ := h
  refine isRoughlyBalanced_iff.2 fun s => ?_
  set c : ℝ := K * Real.log m * ((n : ℝ) / m) with hc
  have hc0 : (0 : ℝ) ≤ c := by linarith
  have hsq : Real.sqrt (4 * K * Real.log m * ((n : ℝ) / m)) = 2 * Real.sqrt c := by
    rw [show 4 * K * Real.log m * ((n : ℝ) / m) = 2 ^ 2 * c by rw [hc]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  have h2c : (2 : ℝ) ≤ Real.sqrt c := by
    have hle : Real.sqrt 4 ≤ Real.sqrt c := Real.sqrt_le_sqrt hth
    rwa [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)] at hle
  have hdiff := abs_symbolCount_sub_le_of_hamming hd s
  have hz's := isRoughlyBalanced_iff.1 hz' s
  rw [hsq]
  calc |(symbolCount z s : ℝ) - 2 * n / m|
      ≤ |(symbolCount z s : ℝ) - symbolCount z' s|
        + |(symbolCount z' s : ℝ) - 2 * n / m| := abs_sub_le _ _ _
    _ ≤ 2 + Real.sqrt c := by
        refine add_le_add ?_ hz's
        simpa using hdiff
    _ ≤ 2 * Real.sqrt c := by linarith

/-- On a `4K`-roughly balanced point every colour class has at least `n/m + 1` elements, once
`n/m` is large enough. -/
theorem symbolCount_ge_of_isRoughlyBalanced {m n : ℕ} [NeZero m] {K : ℝ} (hK : 0 < K)
    {z : LongCodePoint m (2 * n)} (hz : IsRoughlyBalanced m n (4 * K) z)
    (h2 : 2 ≤ (n : ℝ) / m)
    (hth : 4 * (K * Real.log m * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2) (s : ZMod m) :
    (n : ℝ) / m + 1 ≤ symbolCount z s := by
  have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
  have hlog : 0 ≤ Real.log m := Real.log_nonneg hm1
  set u : ℝ := (n : ℝ) / m with hu
  set c : ℝ := K * Real.log m * u with hc
  have hc0 : (0 : ℝ) ≤ c := by rw [hc]; positivity
  have h1 := isRoughlyBalanced_iff.1 hz s
  have hsq : Real.sqrt (4 * K * Real.log m * u) = 2 * Real.sqrt c := by
    rw [show 4 * K * Real.log m * u = 2 ^ 2 * c by rw [hc]; ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num)]
  rw [hsq] at h1
  have hle : 2 * Real.sqrt c ≤ u - 1 := by
    have hhalf : Real.sqrt c ≤ (u - 1) / 2 := by
      rw [show (u - 1) / 2 = Real.sqrt (((u - 1) / 2) ^ 2) from
        (Real.sqrt_sq (by linarith)).symm]
      exact Real.sqrt_le_sqrt (by nlinarith)
    linarith
  have h2u : 2 * (n : ℝ) / m = 2 * u := by rw [hu]; ring
  rw [h2u] at h1
  have := (abs_le.1 h1).1
  linarith

/-- The threshold computation: `u ≥ max(2, 8KL + 1)` forces `4KLu ≤ (u-1)²`. -/
theorem four_mul_le_sq_sub_one {K L u : ℝ} (h2 : 2 ≤ u)
    (h8 : 8 * K * L + 1 ≤ u) : 4 * (K * L * u) ≤ (u - 1) ^ 2 := by
  nlinarith

theorem pullbackDist_nonneg (m n : ℕ) [NeZero m] (z : LongCodePoint m (2 * n)) :
    0 ≤ pullbackDist m n z := by
  unfold pullbackDist
  positivity

/-- **The pointwise form of Remark 4.3.**  Above the threshold, the conditional pull-back
distribution obeys Lemma 4.2's bound with the constant multiplied by `2m`, on points that are
`K`-roughly balanced *up to two coordinates*. -/
theorem pullbackDistCond_le_uniform_of_nearly {m n : ℕ} [NeZero m] {K C₁ : ℝ} (hK : 0 < K)
    (hC₁ : 0 < C₁)
    (hb : ∀ z : LongCodePoint m (2 * n), IsRoughlyBalanced m n (4 * K) z →
      pullbackDist m n z ≤ C₁ * (m : ℝ) ^ (-(2 * n : ℤ)))
    (hth1 : 4 ≤ K * Real.log m * ((n : ℝ) / m))
    (hth2 : 2 ≤ (n : ℝ) / m)
    (hth3 : 4 * (K * Real.log m * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2)
    {i i' : Fin (2 * n)} (hii' : i ≠ i') (j : Fin n) {z : LongCodePoint m (2 * n)}
    (hz : IsNearlyRoughlyBalanced m n K z) :
    pullbackDistCond m n i i' j z ≤ 2 * m * C₁ * (m : ℝ) ^ (-(2 * n : ℤ)) := by
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  have hP : (0 : ℝ) < (m : ℝ) ^ (-(2 * n : ℤ)) := zpow_pos hm0 _
  rcases eq_or_ne (z i) (z i') with heq | hne
  · have hbal := isRoughlyBalanced_four_of_nearly hz hth1
    have hsc := symbolCount_ge_of_isRoughlyBalanced hK hbal hth2 hth3 (z i)
    have hkey := pullbackDistCond_mul_symbolCount m n hii' j heq
    have hu0 : (0 : ℝ) < (n : ℝ) / m := by linarith
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by
      have : (n : ℝ) / m * m ≤ (n : ℝ) := by rw [div_mul_cancel₀]; exact hm0.ne'
      have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
      nlinarith
    have hnu := hb z hbal
    have hnu0 := pullbackDist_nonneg m n z
    have hcond0 := pullbackDistCond_nonneg (m := m) (n := n) i i' j z
    have hstep : pullbackDistCond m n i i' j z * ((n : ℝ) / m)
        ≤ (2 * m * C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * ((n : ℝ) / m) := by
      have h1 : pullbackDistCond m n i i' j z * ((n : ℝ) / m)
          ≤ pullbackDistCond m n i i' j z * ((symbolCount z (z i) : ℝ) - 1) :=
        mul_le_mul_of_nonneg_left (by linarith) hcond0
      have h2 : pullbackDist m n z * (2 * (n : ℝ) - 1)
          ≤ (C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * (2 * (n : ℝ)) :=
        mul_le_mul hnu (by linarith) (by linarith) (by positivity)
      have h3 : (C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * (2 * (n : ℝ))
          = (2 * m * C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * ((n : ℝ) / m) := by
        field_simp
      calc pullbackDistCond m n i i' j z * ((n : ℝ) / m)
          ≤ pullbackDistCond m n i i' j z * ((symbolCount z (z i) : ℝ) - 1) := h1
        _ = pullbackDist m n z * (2 * (n : ℝ) - 1) := hkey
        _ ≤ (C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * (2 * (n : ℝ)) := h2
        _ = (2 * m * C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * ((n : ℝ) / m) := h3
    exact le_of_mul_le_mul_right hstep hu0
  · rw [pullbackDistCond_eq_zero_of_ne m n i i' j hne]
    positivity

/-! ## Remark 4.3 -/

/-- **Remark 4.3 together with Lemma 4.4.** There is `C > 0` such that for every `n`, `i ≠ i'`
and `j`, the conditional pull-back distribution `ν̃_{2n,m}` obeys the same bound as `ν_{2n,m}`
does in `expectation_pullbackDist_le`, on nonnegative functions supported on points that are
`K`-roughly balanced up to two coordinates.

The paper re-runs Lemma 4.2 one size down, on `S_{2n-2,n-1}`. Here the effect of the
conditioning is computed exactly at size `n` (`pullbackDistCond_mul_symbolCount`): it is a factor
`(2n-1)/(#{l : z_l = z_i} - 1)`, which on a roughly balanced point is at most `2m`. The constant
is uniform in `n`: below the threshold `N₀` where the balance radius `√(K log m · n/m)` stops
dominating the two-coordinate slack, the bound `ν̃ ≤ 1` is used and `m^{2N₀}` is absorbed into
`C`, as in Lemma A.4. -/
theorem expectation_pullbackDistCond_le (m : ℕ) [NeZero m] (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ (i i' : Fin (2 * n)) (j : Fin n), i ≠ i' →
      ∀ h : LongCodeRealFunc m (2 * n),
        (∀ z, 0 ≤ h z) → (∀ z, ¬ IsNearlyRoughlyBalanced m n K z → h z = 0) →
        (∑ z : LongCodePoint m (2 * n), pullbackDistCond m n i i' j z * h z)
          ≤ C * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) := by
  classical
  have hm0 : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  by_cases hm1 : m = 1
  · -- `[m]^N` is a single point; `ν̃ ≤ 1` is all that is needed.
    refine ⟨1, one_pos, ?_⟩
    intro n i i' j _ h hpos _
    have hmR : (m : ℝ) = 1 := by rw [hm1]; norm_num
    rw [hmR, one_pow, div_one, one_mul]
    calc (∑ z : LongCodePoint m (2 * n), pullbackDistCond m n i i' j z * h z)
        ≤ ∑ z : LongCodePoint m (2 * n), 1 * h z :=
          Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_right (pullbackDistCond_le_one m n i i' j z) (hpos z)
      _ = ∑ z : LongCodePoint m (2 * n), h z := by simp
  · have hm2 : (2 : ℝ) ≤ (m : ℝ) := by
      have h2 : 2 ≤ m := by
        have := Nat.one_le_iff_ne_zero.2 (NeZero.ne m)
        omega
      exact_mod_cast h2
    set L : ℝ := Real.log m with hLdef
    have hL : 0 < L := Real.log_pos (by linarith)
    have hKL : 0 < K * L := by positivity
    set V : ℝ := max (max 2 (8 * K * L + 1)) (4 / (K * L)) with hV
    obtain ⟨N₀, hN₀⟩ := exists_nat_ge ((m : ℝ) * V)
    obtain ⟨C₁, hC₁, hb⟩ := pullbackDist_le_uniform m (4 * K) (by linarith)
    refine ⟨max (2 * (m : ℝ) * C₁) ((m : ℝ) ^ (2 * N₀)), lt_max_of_lt_left (by positivity), ?_⟩
    intro n i i' j hii' h hpos hsupp
    have hsum0 : 0 ≤ ∑ z : LongCodePoint m (2 * n), h z :=
      Finset.sum_nonneg fun z _ => hpos z
    have hmpow : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
    rcases lt_or_ge n N₀ with hsmall | hbig
    · -- below the threshold: the crude bound `ν̃ ≤ 1`
      have hpow : (m : ℝ) ^ (2 * n) ≤ (m : ℝ) ^ (2 * N₀) :=
        pow_le_pow_right₀ (by linarith) (by omega)
      calc (∑ z : LongCodePoint m (2 * n), pullbackDistCond m n i i' j z * h z)
          ≤ ∑ z : LongCodePoint m (2 * n), 1 * h z :=
            Finset.sum_le_sum fun z _ =>
              mul_le_mul_of_nonneg_right (pullbackDistCond_le_one m n i i' j z) (hpos z)
        _ = ∑ z : LongCodePoint m (2 * n), h z := by simp
        _ = (m : ℝ) ^ (2 * n) * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) := by
            field_simp
        _ ≤ max (2 * (m : ℝ) * C₁) ((m : ℝ) ^ (2 * N₀))
              * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) :=
            mul_le_mul_of_nonneg_right (hpow.trans (le_max_right _ _)) (by positivity)
    · -- above the threshold: Lemma 4.2 at `4K`, inflated by the conditioning factor `2m`
      have hu : V ≤ (n : ℝ) / m := by
        rw [le_div_iff₀ hm0]
        have hnN : (N₀ : ℝ) ≤ (n : ℝ) := by exact_mod_cast hbig
        linarith
      have hth2 : (2 : ℝ) ≤ (n : ℝ) / m :=
        le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
      have hV8 : 8 * K * L + 1 ≤ (n : ℝ) / m :=
        le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
      have hV4 : 4 / (K * L) ≤ (n : ℝ) / m := le_trans (le_max_right _ _) hu
      have hth1 : 4 ≤ K * L * ((n : ℝ) / m) := by
        have := (div_le_iff₀ hKL).1 hV4
        linarith
      have hth3 : 4 * (K * L * ((n : ℝ) / m)) ≤ ((n : ℝ) / m - 1) ^ 2 :=
        four_mul_le_sq_sub_one hth2 hV8
      have hpt : ∀ z : LongCodePoint m (2 * n),
          pullbackDistCond m n i i' j z * h z
            ≤ (2 * (m : ℝ) * C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * h z := by
        intro z
        by_cases hz : IsNearlyRoughlyBalanced m n K z
        · exact mul_le_mul_of_nonneg_right
            (pullbackDistCond_le_uniform_of_nearly hK hC₁ (fun w hw => hb n w hw)
              hth1 hth2 hth3 hii' j hz) (hpos z)
        · rw [hsupp z hz, mul_zero, mul_zero]
      have hzpow : (m : ℝ) ^ (-(2 * n : ℤ)) = 1 / (m : ℝ) ^ (2 * n) := by
        rw [zpow_neg, ← zpow_natCast (m : ℝ) (2 * n)]
        push_cast
        rw [one_div]
      calc (∑ z : LongCodePoint m (2 * n), pullbackDistCond m n i i' j z * h z)
          ≤ ∑ z : LongCodePoint m (2 * n), (2 * (m : ℝ) * C₁ * (m : ℝ) ^ (-(2 * n : ℤ))) * h z :=
            Finset.sum_le_sum fun z _ => hpt z
        _ = 2 * (m : ℝ) * C₁
              * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) := by
            rw [← Finset.mul_sum, hzpow]; ring
        _ ≤ max (2 * (m : ℝ) * C₁) ((m : ℝ) ^ (2 * N₀))
              * ((∑ z : LongCodePoint m (2 * n), h z) / (m : ℝ) ^ (2 * n)) :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)

/-! ## Step 4: splitting the two-coordinate shift -/

/-- Reindexing: for a fixed `s`, translating by `s e_i` is a bijection of `[m]^N`. -/
theorem sum_sq_shifted {m N : ℕ} [NeZero m] (g : LongCodeRealFunc m N) (i i' : Fin N) :
    (∑ z : LongCodePoint m N, ∑ s : ZMod m,
        (g (z + unitShift i s) - g (z + unitShift i s + unitShift i' s)) ^ 2)
      = ∑ z : LongCodePoint m N, ∑ s : ZMod m, (g z - g (z + unitShift i' s)) ^ 2 := by
  classical
  rw [Finset.sum_comm, Finset.sum_comm (γ := LongCodePoint m N)]
  refine Finset.sum_congr rfl fun s _ => ?_
  exact Fintype.sum_equiv (Equiv.addRight (unitShift i s)) _ _ fun z => rfl

/-- **Step 4 of the paper's proof of Lemma 4.6.**  `(a - b)² ≤ 2(a - c)² + 2(c - b)²` splits the
paired squared difference into two single-coordinate ones, and Lemma 2.4 evaluates each. -/
theorem sum_sqDiffPair_le {m N : ℕ} [NeZero m] (g : LongCodeRealFunc m N) (i i' : Fin N) :
    (∑ z : LongCodePoint m N, sqDiffPair g i i' z)
      ≤ 4 * (m : ℝ) * (Fintype.card (LongCodePoint m N) : ℝ)
          * (longCodeInfluence g i + longCodeInfluence g i') := by
  classical
  have hpt : ∀ z : LongCodePoint m N, sqDiffPair g i i' z
      ≤ (∑ s : ZMod m, 2 * (g z - g (z + unitShift i s)) ^ 2)
        + ∑ s : ZMod m, 2 * (g (z + unitShift i s)
            - g (z + unitShift i s + unitShift i' s)) ^ 2 := by
    intro z
    rw [sqDiffPair, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun s _ => ?_
    nlinarith [sq_nonneg (g z - 2 * g (z + unitShift i s)
      + g (z + unitShift i s + unitShift i' s))]
  refine le_trans (Finset.sum_le_sum fun z _ => hpt z) ?_
  rw [Finset.sum_add_distrib]
  have h1 : (∑ z : LongCodePoint m N, ∑ s : ZMod m, 2 * (g z - g (z + unitShift i s)) ^ 2)
      = 2 * (2 * (m : ℝ) * (Fintype.card (LongCodePoint m N) : ℝ) * longCodeInfluence g i) := by
    rw [← sum_sq_unitShift_eq g i, Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  have h2 : (∑ z : LongCodePoint m N, ∑ s : ZMod m,
        2 * (g (z + unitShift i s) - g (z + unitShift i s + unitShift i' s)) ^ 2)
      = 2 * (2 * (m : ℝ) * (Fintype.card (LongCodePoint m N) : ℝ) * longCodeInfluence g i') := by
    rw [← sum_sq_unitShift_eq g i', ← sum_sq_shifted g i i', Finset.mul_sum]
    exact Finset.sum_congr rfl fun z _ => by rw [Finset.mul_sum]
  rw [h1, h2]
  ring_nf
  rfl

/-- The support condition needed by `expectation_pullbackDistCond_le`: if `g` vanishes off the
`K`-roughly balanced points, then `sqDiffPair g i i'` vanishes off the *nearly* `K`-roughly
balanced points. -/
theorem sqDiffPair_eq_zero_of_not_nearlyBalanced {m n : ℕ} [NeZero m] {K : ℝ}
    (g : LongCodeRealFunc m (2 * n)) (hsupp : ∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0)
    (i i' : Fin (2 * n)) {z : LongCodePoint m (2 * n)}
    (hz : ¬ IsNearlyRoughlyBalanced m n K z) : sqDiffPair g i i' z = 0 := by
  classical
  have hgz : g z = 0 := hsupp z fun hb => hz (isNearlyRoughlyBalanced_of_isRoughlyBalanced hb)
  refine Finset.sum_eq_zero fun s _ => ?_
  have hshift : g (z + unitShift i s + unitShift i' s) = 0 :=
    hsupp _ fun hb => hz (isNearlyRoughlyBalanced_of_pairShift i i' s hb)
  rw [hgz, hshift]
  ring

/-! ## Lemma 4.6 -/

/-- **Lemma 4.6**, in the general form Remark 4.5 allows: there is `C(K, m) > 0` such that for
every `n`, every `g` supported on the `K`-roughly balanced points, every right coordinate `j` and
any two distinct left coordinates `i ≠ i'`, the average over the 2-to-1 maps that send both `i`
and `i'` to `j` of the influence of `j` on the restriction `g|_π` is at most
`C(K, m) (I_i[g] + I_{i'}[g])`.

The paper states the case `j = n`, `i = 2n-1`, `i' = 2n`, and Remark 4.5 says this is only
notational convenience.

The support hypothesis on `g` is the reason §4 truncates `f^{≤d}` to `g = f^{≤d} 1_E`.

Proved from `influence_restrict_eq` (Lemma 2.4 plus `pullback_add_unitShift`),
`sum_cond_pullback` (the change of variables to `ν̃_{2n,m}`), `sum_sqDiffPair_le` (the splitting
of the paired shift) and `expectation_pullbackDistCond_le` (Remark 4.3). -/
theorem influence_restrict_le (m : ℕ) [NeZero m] (K : ℝ) (hK : 0 < K) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, ∀ g : LongCodeRealFunc m (2 * n),
      (∀ z, ¬ IsRoughlyBalanced m n K z → g z = 0) →
      ∀ (j : Fin n) (i i' : Fin (2 * n)), i ≠ i' →
        (∑ π ∈ univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) => π.1 i = j ∧ π.1 i' = j,
            longCodeInfluence (restrict g π) j)
            / ((univ.filter fun π : TwoToOne (Fin (2 * n)) (Fin n) =>
                π.1 i = j ∧ π.1 i' = j).card : ℝ)
          ≤ C * (longCodeInfluence g i + longCodeInfluence g i') := by
  classical
  obtain ⟨C, hC, hbridge⟩ := expectation_pullbackDistCond_le m K hK
  refine ⟨2 * C, by linarith, ?_⟩
  intro n g hsupp j i i' hii'
  have hInonneg : 0 ≤ longCodeInfluence g i + longCodeInfluence g i' :=
    add_nonneg (longCodeInfluence_nonneg g i) (longCodeInfluence_nonneg g i')
  have hm : (0 : ℝ) < (m : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  set T : Finset (TwoToOne (Fin (2 * n)) (Fin n)) := condMaps n i i' j with hT
  set A : ℝ := ∑ π ∈ T, longCodeInfluence (restrict g π) j with hA
  show A / (T.card : ℝ) ≤ 2 * C * (longCodeInfluence g i + longCodeInfluence g i')
  rcases Nat.eq_zero_or_pos T.card with hTc | hTc
  · rw [hTc]
    simp only [Nat.cast_zero, div_zero]
    positivity
  -- from here on `condMaps n i i' j` is nonempty
  have hTcR : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hTc
  have hN₁ : (0 : ℝ) < (Fintype.card (LongCodePoint m n) : ℝ) := by exact_mod_cast Fintype.card_pos
  have hN₁ne : (Fintype.card (LongCodePoint m n) : ℝ) ≠ 0 := ne_of_gt hN₁
  have hTne : ((condMaps n i i' j).card : ℝ) ≠ 0 := by rw [← hT]; exact ne_of_gt hTcR
  set Q : ℝ := ∑ z : LongCodePoint m (2 * n),
    (pullbackCondCount m n i i' j z : ℝ) * sqDiffPair g i i' z with hQdef
  set P : ℝ := ∑ z : LongCodePoint m (2 * n),
    pullbackDistCond m n i i' j z * sqDiffPair g i i' z with hPdef
  -- (1) the conditional sum of influences, via Lemma 2.4
  have h1 : 2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) * A = Q := by
    rw [hQdef, ← sum_cond_pullback m n i i' j (sqDiffPair g i i'), hA, Finset.mul_sum]
    refine Finset.sum_congr rfl fun π hπ => ?_
    have hπ' := (Finset.mem_filter.1 hπ).2
    exact influence_restrict_eq g π hii' hπ'.1 hπ'.2
  -- (2) `P` is `Q` normalized
  have h2 : P * ((T.card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) = Q := by
    rw [hPdef, hQdef, Finset.sum_mul]
    refine Finset.sum_congr rfl fun z _ => ?_
    unfold pullbackDistCond
    rw [hT]
    field_simp
  -- (3) Remark 4.3, `expectation_pullbackDistCond_le`
  have h3 : P ≤ C * ((∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z) / (m : ℝ) ^ (2 * n)) :=
    hbridge n i i' j hii' (sqDiffPair g i i') (fun z => sqDiffPair_nonneg g i i' z)
      (fun z hz => sqDiffPair_eq_zero_of_not_nearlyBalanced g hsupp i i' hz)
  -- (4) the splitting of the paired shift
  have h4 : (∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z)
      ≤ 4 * (m : ℝ) * (m : ℝ) ^ (2 * n)
          * (longCodeInfluence g i + longCodeInfluence g i') := by
    have := sum_sqDiffPair_le g i i'
    rwa [show ((Fintype.card (LongCodePoint m (2 * n)) : ℝ)) = (m : ℝ) ^ (2 * n) by
      rw [card_longCodePoint]; push_cast; ring] at this
  have hmpow : (0 : ℝ) < (m : ℝ) ^ (2 * n) := by positivity
  have h5 : P ≤ 4 * C * (m : ℝ) * (longCodeInfluence g i + longCodeInfluence g i') := by
    refine h3.trans ?_
    have hle : (∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z) / (m : ℝ) ^ (2 * n)
        ≤ 4 * (m : ℝ) * (longCodeInfluence g i + longCodeInfluence g i') := by
      rw [div_le_iff₀ hmpow]
      calc (∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z)
          ≤ 4 * (m : ℝ) * (m : ℝ) ^ (2 * n)
              * (longCodeInfluence g i + longCodeInfluence g i') := h4
        _ = 4 * (m : ℝ) * (longCodeInfluence g i + longCodeInfluence g i')
              * (m : ℝ) ^ (2 * n) := by ring
    calc C * ((∑ z : LongCodePoint m (2 * n), sqDiffPair g i i' z) / (m : ℝ) ^ (2 * n))
        ≤ C * (4 * (m : ℝ) * (longCodeInfluence g i + longCodeInfluence g i')) :=
          mul_le_mul_of_nonneg_left hle hC.le
      _ = 4 * C * (m : ℝ) * (longCodeInfluence g i + longCodeInfluence g i') := by ring
  -- (5) cancel the size of `[m]^n`
  have h6 : 2 * (m : ℝ) * A = P * (T.card : ℝ) := by
    refine mul_right_cancel₀ hN₁ne ?_
    calc 2 * (m : ℝ) * A * (Fintype.card (LongCodePoint m n) : ℝ)
        = 2 * (m : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) * A := by ring
      _ = Q := h1
      _ = P * ((T.card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ)) := h2.symm
      _ = P * (T.card : ℝ) * (Fintype.card (LongCodePoint m n) : ℝ) := by ring
  -- assemble
  rw [div_le_iff₀ hTcR]
  have h7 : 2 * (m : ℝ) * A
      ≤ 2 * (m : ℝ)
        * (2 * C * (longCodeInfluence g i + longCodeInfluence g i') * (T.card : ℝ)) := by
    rw [h6]
    nlinarith [mul_le_mul_of_nonneg_right h5 hTcR.le]
  exact le_of_mul_le_mul_left h7 (by positivity)

end

end UniqueGames.RichGames
