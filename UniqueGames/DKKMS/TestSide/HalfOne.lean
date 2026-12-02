import UniqueGames.DKKMS.TestSide.AgreeSpace
import UniqueGames.DKKMS.TestSide.Shear
import UniqueGames.DKKMS.TestSide.TrivialMeet

/-!
# The test-side lemma, first half: disagreement on `W ⊓ H` bounds the agreement

This file proves the counting core of the first half of the test-side lemma of Section 3.5 of
Dinur–Khot–Kindler–Minzer–Safra (DKKMS), "Towards a proof of the 2-to-1 Games Conjecture?".
If `g` disagrees with the side condition `(H, h)` somewhere on `W ⊓ H`, then among the members of
the window `Zoom[Q, W]` that meet `H` trivially, those on which the assignment matches `g` are at
most a `2^{q-ℓ}` share (`card_agree_mul_pow_le`).  Adding the members that meet `H`, which step (a)
bounds, gives the agreement bound `2^{q-ℓ} + 2^{dim H + ℓ + 1 - dim W}` (`avgOn_agreesWith_le`),
and `exists_ell0_agreement_small` gives the threshold `ℓ₀` beyond which this is below any fixed
positive constant.

The witness `v` of the disagreement is the vector along which step (b) shears, and the hyperplane
step (b) needs is `agreeSpace g f` for `f` the class function.  By
`agreeSpace_extend_eq_of_class` this subspace is the same for every member of a class.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell q : ℕ}

omit [Finite V] [Module.Finite F2 V] in
/-- A disagreement forces the witness to be nonzero: both functions are linear. -/
theorem ne_zero_of_ne_sideCondition {W : Submodule F2 V} {sc : SideCondition V}
    {g : LocalFun W} {v : V} (hvW : v ∈ W) (hvH : v ∈ sc.H)
    (hvne : g ⟨v, hvW⟩ ≠ sc.h ⟨v, hvH⟩) : v ≠ 0 := by
  rintro rfl
  refine hvne ?_
  have h1 : (⟨(0 : V), hvW⟩ : ↥W) = 0 := Subtype.ext rfl
  have h2 : (⟨(0 : V), hvH⟩ : ↥sc.H) = 0 := Subtype.ext rfl
  rw [h1, h2, map_zero, map_zero]

open Boolean Grassmann
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- Reading the agreement indicator: value `1` on a member of the window means the table's value
there *is* the restriction of `g`. -/
theorem eq_resLE_of_agreesWith {F : Assignment ell V} {W : Submodule F2 V} {g : LocalFun W}
    {L : GrVertex ell V} (hLW : (L : Submodule F2 V) ≤ W)
    (h : agreesWith F ⟨W, g⟩ L = 1) : F L = resLE hLW g := by
  classical
  rw [agreesWith, dite_eq_left hLW] at h
  by_contra hne
  rw [ite_eq_right hne] at h
  exact zero_ne_one h

open Boolean Grassmann
open Classical in
/-- Step (b) applied to a disagreement.  If `g v ≠ h v` for some `v ∈ W ⊓ H`, then the members of
`Zoom[Q, W]` that meet `H` trivially and on which `F` agrees with `g`, multiplied by `2^{ℓ-q}`,
number at most the members of `Zoom[Q, W]` that meet `H` trivially. -/
theorem card_agree_mul_pow_le {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {Q W : Submodule F2 V} (g : LocalFun W)
    (hQ : Module.finrank F2 Q = q) {v : V} (hvW : v ∈ W) (hvH : v ∈ sc.H)
    (hvne : g ⟨v, hvW⟩ ≠ sc.h ⟨v, hvH⟩) :
    ((zoom ell Q W).filter fun L : GrVertex ell V =>
        (L : Submodule F2 V) ⊓ sc.H = ⊥ ∧ agreesWith F ⟨W, g⟩ L = 1).card * 2 ^ (ell - q)
      ≤ ((zoom ell Q W).filter fun L : GrVertex ell V =>
          (L : Submodule F2 V) ⊓ sc.H = ⊥).card := by
  classical
  have hv0 : v ≠ 0 := ne_zero_of_ne_sideCondition hvW hvH hvne
  refine card_mul_pow_le_of_agree_hyperplane (H := sc.H) (W := W) hvH hvW hv0 hQ _ _ ?_ ?_ ?_
  · -- the hyperplane: the agreement space of `g` and the class function
    intro L hL
    obtain ⟨hLmem, hLH, hLagr⟩ := Finset.mem_filter.1 hL
    have hLW : (L : Submodule F2 V) ≤ W := (mem_zoom.1 hLmem).2
    refine ⟨agreeSpace g (extend hLH (F L) sc.h), ?_, ?_, ?_⟩
    · exact not_mem_agreeSpace_of_ne_sideCondition (le_sup_right)
        (extend_restrict_right hLH (F L) sc.h) hvW hvH hvne
    · exact le_agreeSpace_of_agrees hinv hLH g hLW rfl (eq_resLE_of_agreesWith hLW hLagr)
    · intro L' hL' hcl
      obtain ⟨hL'mem, hL'H, hL'agr⟩ := Finset.mem_filter.1 hL'
      have hL'W : (L' : Submodule F2 V) ≤ W := (mem_zoom.1 hL'mem).2
      rw [← agreeSpace_extend_eq_of_class hinv hLH hL'H hcl g]
      exact le_agreeSpace_of_agrees hinv hL'H g hL'W rfl (eq_resLE_of_agreesWith hL'W hL'agr)
  · intro L hL
    obtain ⟨hLmem, hLH, -⟩ := Finset.mem_filter.1 hL
    exact ⟨(mem_zoom.1 hLmem).1, (mem_zoom.1 hLmem).2, hLH⟩
  · intro M hQM hMW hMH
    exact Finset.mem_filter.2 ⟨mem_zoom.2 ⟨hQM, hMW⟩, hMH⟩

/-! ## From counts to the agreement rate

`agrWith` is `avgOn` of `agreesWith`, and `agreesWith` is a `{0,1}`-indicator, so its sum over the
window is the number of agreeing members.
-/

open Grassmann Boolean
omit [Finite V] [Module.Finite F2 V] in
open Classical in
theorem agreesWith_eq_zero_or_one (F : Assignment ell V) (p : Pair V) (L : GrVertex ell V) :
    agreesWith F p L = 0 ∨ agreesWith F p L = 1 := by
  classical
  rw [agreesWith]
  split
  · split
    · exact Or.inr rfl
    · exact Or.inl rfl
  · exact Or.inl rfl

open Boolean Grassmann
omit [Finite V] [Module.Finite F2 V] in
open Classical in
/-- The sum of the `{0,1}`-valued indicator `agreesWith F p` over `s` is the number of members of
`s` on which it is `1`. -/
theorem sum_agreesWith_eq_card (F : Assignment ell V) (p : Pair V) (s : Finset (GrVertex ell V)) :
    ∑ L ∈ s, agreesWith F p L = ((s.filter fun L => agreesWith F p L = 1).card : ℝ) := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not s fun L => agreesWith F p L = 1]
  have hone : ∑ L ∈ s.filter fun L => agreesWith F p L = 1, agreesWith F p L
      = ((s.filter fun L => agreesWith F p L = 1).card : ℝ) := by
    rw [Finset.sum_congr rfl fun L hL => (Finset.mem_filter.1 hL).2, Finset.sum_const,
      nsmul_eq_mul, mul_one]
  have hzero : ∑ L ∈ s.filter fun L => ¬ agreesWith F p L = 1, agreesWith F p L = 0 := by
    refine Finset.sum_eq_zero fun L hL => ?_
    rcases agreesWith_eq_zero_or_one F p L with h | h
    · exact h
    · exact absurd h (Finset.mem_filter.1 hL).2
  rw [hone, hzero, add_zero]

/-! ## The two bounds combined

Cleared of division: with `A` the agreeing members, `Z` the window, `w = dim W` and
`h = dim H`, steps (a) and (b) give

    A · 2^{ℓ-q} · 2^w  ≤  Z · 2^w  +  2^{h+ℓ+1} · Z · 2^{ℓ-q}

whose two terms are the paper's `2^{q-ℓ}` and `2^{r+1-ℓ}` shares.
-/

section Combined

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Fintype V] [Module.Finite F2 V]

open Boolean Grassmann
open Classical in
/-- The count bound of the first half.  If `g` disagrees with the side condition at some
`v ∈ W ⊓ H`, `Q ⊓ H = ⊥`, `Q ≤ W`, `q < ℓ ≤ dim W`, then with `A` the members of `Z = Zoom[Q, W]`
on which `F` agrees with `g`,
`|A| · 2^{ℓ-q} · 2^{dim W} ≤ |Z| · 2^{dim W} + 2^{dim H + ℓ + 1} · |Z| · 2^{ℓ-q}`. -/
theorem card_agree_total_mul_le {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {Q W : Submodule F2 V} (g : LocalFun W)
    (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W) (hq : q < ell)
    (hell : ell ≤ Module.finrank F2 W) (hQH : Q ⊓ sc.H = ⊥)
    {v : V} (hvW : v ∈ W) (hvH : v ∈ sc.H)
    (hvne : g ⟨v, hvW⟩ ≠ sc.h ⟨v, hvH⟩) :
    ((zoom ell Q W).filter fun L : GrVertex ell V => agreesWith F ⟨W, g⟩ L = 1).card
        * (2 ^ (ell - q) * 2 ^ Module.finrank F2 W)
      ≤ (zoom ell Q W).card * 2 ^ Module.finrank F2 W
        + 2 ^ (Module.finrank F2 sc.H + ell + 1) * (zoom ell Q W).card * 2 ^ (ell - q) := by
  classical
  set Z := zoom ell Q W with hZ
  set good := Z.filter fun L : GrVertex ell V => (L : Submodule F2 V) ⊓ sc.H = ⊥ with hgood
  set bad := Z.filter fun L : GrVertex ell V =>
    ((L : Submodule F2 V) ⊓ sc.H : Submodule F2 V) ≠ ⊥ with hbad
  set A := Z.filter fun L : GrVertex ell V => agreesWith F ⟨W, g⟩ L = 1 with hA
  set AG := Z.filter fun L : GrVertex ell V =>
    (L : Submodule F2 V) ⊓ sc.H = ⊥ ∧ agreesWith F ⟨W, g⟩ L = 1 with hAG
  -- split the agreeing members by whether they meet `H`
  have hsplit : A.card ≤ AG.card + bad.card := by
    refine le_trans (Finset.card_le_card (fun L hL => ?_ : A ⊆ AG ∪ bad)) (Finset.card_union_le _ _)
    obtain ⟨hLZ, hLa⟩ := Finset.mem_filter.1 hL
    by_cases hd : (L : Submodule F2 V) ⊓ sc.H = ⊥
    · exact Finset.mem_union_left _ (Finset.mem_filter.2 ⟨hLZ, hd, hLa⟩)
    · exact Finset.mem_union_right _ (Finset.mem_filter.2 ⟨hLZ, hd⟩)
  -- step (b)
  have hb : AG.card * 2 ^ (ell - q) ≤ good.card :=
    card_agree_mul_pow_le hinv g hQ hvW hvH hvne
  have hgZ : good.card ≤ Z.card := Finset.card_le_card (Finset.filter_subset _ _)
  -- step (a)
  have ha : bad.card * 2 ^ Module.finrank F2 W
      ≤ 2 ^ (Module.finrank F2 sc.H + ell + 1) * Z.card :=
    card_zoom_bad_mul_pow_le hQH hQW hQ hq hell
  -- add the two bounds
  calc A.card * (2 ^ (ell - q) * 2 ^ Module.finrank F2 W)
      ≤ (AG.card + bad.card) * (2 ^ (ell - q) * 2 ^ Module.finrank F2 W) :=
        Nat.mul_le_mul_right _ hsplit
    _ = AG.card * 2 ^ (ell - q) * 2 ^ Module.finrank F2 W
          + bad.card * 2 ^ Module.finrank F2 W * 2 ^ (ell - q) := by ring
    _ ≤ Z.card * 2 ^ Module.finrank F2 W
          + 2 ^ (Module.finrank F2 sc.H + ell + 1) * Z.card * 2 ^ (ell - q) :=
        Nat.add_le_add (Nat.mul_le_mul_right _ (le_trans hb hgZ))
          (Nat.mul_le_mul_right _ ha)

open Boolean Grassmann
open Classical in
/-- The agreement bound of the first half.  Under the hypotheses of `card_agree_total_mul_le`, the
average of `agreesWith F ⟨W, g⟩` over `Zoom[Q, W]` is at most
`1/2^{ℓ-q} + 2^{dim H + ℓ + 1}/2^{dim W}`. -/
theorem avgOn_agreesWith_le {F : Assignment ell V} {sc : SideCondition V}
    (hinv : IsInvariant F sc) {Q W : Submodule F2 V} (g : LocalFun W)
    (hQ : Module.finrank F2 Q = q) (hQW : Q ≤ W) (hq : q < ell)
    (hell : ell ≤ Module.finrank F2 W) (hQH : Q ⊓ sc.H = ⊥)
    {v : V} (hvW : v ∈ W) (hvH : v ∈ sc.H)
    (hvne : g ⟨v, hvW⟩ ≠ sc.h ⟨v, hvH⟩) :
    Probability.avgOn (zoom ell Q W) (agreesWith F ⟨W, g⟩)
      ≤ 1 / 2 ^ (ell - q)
        + (2 : ℝ) ^ (Module.finrank F2 sc.H + ell + 1) / 2 ^ Module.finrank F2 W := by
  classical
  have hZne : (zoom ell Q W).Nonempty := zoom_nonempty hQW (by rw [hQ]; omega) hell
  have hZpos : 0 < (zoom ell Q W).card := Finset.card_pos.2 hZne
  have hZR : (0 : ℝ) < ((zoom ell Q W).card : ℝ) := by exact_mod_cast hZpos
  have hcount := card_agree_total_mul_le hinv g hQ hQW hq hell hQH hvW hvH hvne
  have hcastR : (((zoom ell Q W).filter fun L : GrVertex ell V =>
        agreesWith F ⟨W, g⟩ L = 1).card : ℝ) * (2 ^ (ell - q) * 2 ^ Module.finrank F2 W)
      ≤ ((zoom ell Q W).card : ℝ) * 2 ^ Module.finrank F2 W
        + 2 ^ (Module.finrank F2 sc.H + ell + 1) * ((zoom ell Q W).card : ℝ)
          * 2 ^ (ell - q) := by
    exact_mod_cast hcount
  rw [Probability.avgOn, dite_eq_right (by omega), sum_agreesWith_eq_card, div_le_iff₀ hZR]
  have ha : (0 : ℝ) < 2 ^ (ell - q) := by positivity
  have hb : (0 : ℝ) < (2 : ℝ) ^ Module.finrank F2 W := by positivity
  rw [div_add_div _ _ (ne_of_gt ha) (ne_of_gt hb), div_mul_eq_mul_div,
    le_div_iff₀ (by positivity)]
  exact le_trans hcastR (le_of_eq (by ring))

/-! ## The exponent arithmetic

Two numeric facts.  The first uses the dimension hypothesis `dim H + 2ℓ ≤ n` and the codimension
bound `n ≤ dim W + r`; the second produces the threshold `ℓ₀`.
-/

/-- If `h + 2ℓ ≤ n` and `n ≤ w + r`, then `2^{h+ℓ+1}/2^w ≤ 2^{r+1}/2^ℓ`: the share of members
meeting `H` is at most `2^{r+1-ℓ}`. -/
theorem pow_div_le_of_dim {h ell w n r : ℕ} (hdim : h + 2 * ell ≤ n) (hw : n ≤ w + r) :
    (2 : ℝ) ^ (h + ell + 1) / 2 ^ w ≤ 2 ^ (r + 1) / 2 ^ ell := by
  rw [div_le_div_iff₀ (by positivity) (by positivity), ← pow_add, ← pow_add]
  exact pow_le_pow_right₀ (by norm_num) (by omega)

/-- `1/2^{ℓ-q} = 2^q/2^ℓ`. -/
theorem one_div_pow_sub {q ell : ℕ} (h : q ≤ ell) :
    1 / (2 : ℝ) ^ (ell - q) = 2 ^ q / 2 ^ ell := by
  have hsplit : (2 : ℝ) ^ ell = 2 ^ q * 2 ^ (ell - q) := by
    rw [← pow_add]
    congr 1
    omega
  rw [hsplit]
  rw [div_eq_div_iff (by positivity) (by positivity)]
  ring

/-- For every `q`, `r` and `m > 0` there is `ℓ₀ > q` such that for all `ℓ ≥ ℓ₀`,
`1/2^{ℓ-q} + 2^{r+1}/2^ℓ < m`. -/
theorem exists_ell0_agreement_small (q r : ℕ) {m : ℝ} (hm : 0 < m) :
    ∃ ℓ₀ : ℕ, q < ℓ₀ ∧ ∀ ell ≥ ℓ₀,
      1 / (2 : ℝ) ^ (ell - q) + 2 ^ (r + 1) / 2 ^ ell < m := by
  obtain ⟨N, hN⟩ := exists_nat_gt (2 * (2 ^ q + 2 ^ (r + 1)) / m)
  refine ⟨max (q + 1) N, by omega, fun ell hell => ?_⟩
  have hqe : q ≤ ell := by omega
  have hNe : N ≤ ell := by omega
  -- `2^ℓ` dominates `N`, hence the constant
  have hpow : ((N : ℝ)) ≤ 2 ^ ell := by
    calc ((N : ℝ)) ≤ 2 ^ N := by
          have : (N : ℝ) < 2 ^ N := by exact_mod_cast Nat.lt_two_pow_self (n := N)
          linarith
      _ ≤ 2 ^ ell := pow_le_pow_right₀ (by norm_num) hNe
  have hbig : 2 * (2 ^ q + 2 ^ (r + 1)) / m < (2 : ℝ) ^ ell := lt_of_lt_of_le hN hpow
  have hpos : (0 : ℝ) < 2 ^ ell := by positivity
  rw [one_div_pow_sub hqe, ← add_div, div_lt_iff₀ hpos]
  rw [div_lt_iff₀ hm] at hbig
  nlinarith [hbig, hpos, hm]

end Combined

end UniqueGames.DKKMS
