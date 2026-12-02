import Hardness.FourToOne.Inner.ColumnSpace

/-!
# Fixed-mass saturated mixed codes, orbit regularity, and the uniform extension lemma

This file develops the fixed-mass saturated mixed codes underlying §6.2 of TR26-179 ("On the
Hardness of 4-to-1 Games with Perfect Completeness"). Propositions 6.23 and 6.24 and Lemma 6.25
(`Hardness.FourToOne.Inner.LowRankExtension`) and the shadow-sampler counts of
`Hardness.FourToOne.Inner.Shadow` are derived from its three main statements.

## Numbering

The file numbers its own sections and statements; these labels are not those of TR26-179, whose
results are always cited with the paper's name or as "Definition 6.13", "Equation (6.1)", etc.

* §2: the setting, fixed-mass saturated codes and their elementary properties;
* §3: orbit regularity. Lemma 3.1 is `exists_preservesCodes_basis`, Corollary 3.2 is
  `condProb_satAdvice_prefixSpan_eq`, Equation (3.1) is the set `codeExt` of codes containing a
  given subspace, and Equation (3.2) is its cardinality formula `card_codeExt_eq`;
* §4: the quantitative uniform extension lemma. Theorem 4.1 is `prob_code_le_bounds`, and
  Equation (4.1) defines its error `epsExt`;
* §12: the parameter conditions (12.1)-(12.2) of `epsExt_lt_tenth`.

Each labelled statement is stated in full at its declaration.

## The setting (§2)

`V = ⊕_{j=1}^t Mat_{n_j}(𝔽₂)` is `packetSpace Es` (with `n_j = |E_j|`), the mixed-type advice of
Definition 6.13 is `MixedAdvice`, and the code family at *level* `d` is

* `satMult R d = s_d = R / 2^d` — the multiplicity,
* `satMass R d = m_d = (2^d - 1)·s_d = R - R/2^d` — the critical mass,
* `CodeAt J Es R d = C_J(d) = MGr_J(ℰ', d, s_d)`.

Three elementary properties are proved: parameter symmetry (`exists_satAdvice_reparam`,
`exists_satAdvice_rhoAdv_eq`), restriction (`code_prefix`, `code_restrict`), and the column and
row dimensions (`finrank_colSpaceAt_code`, `finrank_rowSpaceAt_code`). The fact that lets the
raw estimate of §4 survive averaging is `isSatAdvice_of_sigmaAdv_eq_code`: raw level-`p` advice
whose image is a known saturated level-`p` code is already saturated.

## Orbit regularity (§3)

Lemma 3.1 (`exists_preservesCodes_basis`) is stated in the ordered-basis form, together with the
lift `Φ` of the ambient map to advice; the measure transport of Corollary 3.2 uses the lift. The
rest of §3 is derived from it: `exists_preservesCodes_flag` (the form through a common prefix
basis, using `exists_satAdvice_of_basis`), `exists_preservesCodes_map_eq` (the span form),
`satFiber_card_eq` (the transport of Corollary 3.2) and `card_codeExt_eq` (Equation (3.2)).

The ambient map of Lemma 3.1 is built from four pieces:

* `tensorAct L R` (`X ↦ L X Rᵀ`) is the tensor action of a pair of maps of `𝔽₂^ι` on the matrix
  space, and `tensorActEquiv` is its invertible form;
* `exists_linearEquiv_of_families` produces the invertible left and right maps matching the two
  advice frames of a critical block, by extending both independent families to bases of
  `𝔽₂^{E_c}` and then of the whole space (`exists_fin_extend` twice);
* `blockAct` applies the per-block tensor actions to the ambient space, and `shearEquiv`
  transports the noncritical components along an anchor critical block `c₀ ∈ J`, whose
  parameter map `u ↦ Lvec(A_{c₀},u)` is injective by `tensorRank_Lvec`. This is where `0 < s_d`
  is used: `LinearMap.exists_leftInverse_of_injective` supplies the shear `θ`;
* `twistAdvice`/`shearAdvice` are the same two moves read on advice, `liftAdvice` is their
  composite `Φ`, and `Mvec_liftAdvice` is the equation `Mvec_J(Φ𝒜,u) = g (Mvec_J(𝒜,u))` that
  makes `Φ` a lift of `g` at every level, as `PreservesCodes` requires.

Corollary 3.2 (`condProb_satAdvice_prefixSpan_eq`) conditions on the span of the level-`p`
prefix, not on a raw advice tuple; its docstring gives a finite counterexample for the raw-tuple
form.

## The quantitative uniform extension lemma (§4)

Theorem 4.1 is `prob_code_le_bounds`, with `epsExt` the error `ε` of Equation (4.1). Its three
parts are `prob_raw_sigmaAdv_le_bounds` (a), `condProb_prefixSpan_of_raw` (b) and
`prob_not_satAdvice_le` (c). Everything is stated for a general finite critical set `J`, which
covers the one- and two-critical instances used in Section 6 of the paper.

Part (c), the union bound over the `2|J|` independent families, is `prob_not_satAdvice_le`. Its
counting core is `finsetProb_vec_mem_span_le`: conditioned on the level-`p` prefix, a vector
entry of a critical block beyond the prefix is uniform in `𝔽₂^{E'_c}`, because `updVec`, which
replaces that one entry, is a bijection of the conditioning event onto itself for each legal
value. `exists_mem_span_predecessors` turns a dependent family with an independent prefix into
one free vector lying in the span of its predecessors, and `finsetProb_le_sum_of_cover` is the
union bound over the `m_d - m_p` free positions and over the `2|J|` families.

## The parameter conditions (§12)

`epsExt_lt_tenth` proves that the parameter conditions (12.1)-(12.2) give `ε < 1/10` uniformly,
via the binomial bound `(1+e)^a ≤ 1/(1-ae)` (`one_add_pow_mul_one_sub_le`, in product form).
-/

namespace Hardness.FourToOne.Inner

open scoped BigOperators Classical

open Games FourToOne.Outer FourToOne.Middle

noncomputable section

/-! ## Elementary facts about `finsetProb`

Three counting facts used in §4, for an arbitrary finite sample space. As in
`Hardness.FourToOne.Inner.LowRankGrassmann`, they go through `finsetProb_eq_card_div` rather than
unfolding `finsetProb`, whose filter uses the classical `Decidable` instance. -/

/-- The uniform probability of the whole (nonempty) sample space is `1`. -/
theorem finsetProb_true {α : Type*} {S : Finset α} (hS : S.Nonempty) :
    finsetProb S (fun _ => True) = 1 := by
  classical
  rw [finsetProb_eq_card_div]
  have hcard : (S.filter fun _ => True) = S := by
    ext a; simp
  rw [hcard, div_self]
  exact_mod_cast (Finset.card_pos.2 hS).ne'

/-- The complement rule for `finsetProb` on a nonempty sample space. -/
theorem finsetProb_not {α : Type*} {S : Finset α} (hS : S.Nonempty) (E : α → Prop) :
    finsetProb S (fun a => ¬ E a) = 1 - finsetProb S E := by
  classical
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div]
  have hsplit : (S.filter E).card + (S.filter fun a => ¬ E a).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  have hsplitR : ((S.filter E).card : ℝ) + ((S.filter fun a => ¬ E a).card : ℝ) = (S.card : ℝ) := by
    exact_mod_cast hsplit
  field_simp
  linarith

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Averaging a fibrewise two-sided estimate.** If the conditional probability of `Ev` on
every nonempty fibre of `g` lies in `[lo, hi]`, then so does `P[Ev]`: a weighted average of
numbers in `[lo, hi]` stays in `[lo, hi]`. Unlike `finsetProb_bounds_of_fiberwise`, it needs
neither `0 ≤ lo` nor a restriction to good fibres; this is the form used in §4(b). -/
theorem finsetProb_mem_of_fiberwise {α β : Type*} [DecidableEq β] {T : Finset α} (g : α → β)
    (Ev : α → Prop) {lo hi : ℝ} (hT : T.Nonempty)
    (hbnd : ∀ b ∈ T.image g, lo ≤ finsetProb (T.filter fun a => g a = b) Ev ∧
      finsetProb (T.filter fun a => g a = b) Ev ≤ hi) :
    lo ≤ finsetProb T Ev ∧ finsetProb T Ev ≤ hi := by
  classical
  have hone : finsetProb T (fun _ => True) = 1 := finsetProb_true hT
  have hfibne : ∀ b ∈ T.image g, (T.filter fun a => g a = b).Nonempty := by
    intro b hb
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 hb
    exact ⟨a, Finset.mem_filter.2 ⟨ha, rfl⟩⟩
  constructor
  · -- the lower bound, through the complementary event
    have hfib : ∀ b ∈ T.image g,
        (0 : ℝ) ≤ finsetProb (T.filter fun a => g a = b) (fun a => ¬ Ev a) ∧
          finsetProb (T.filter fun a => g a = b) (fun a => ¬ Ev a) ≤ 1 - lo := by
      intro b hb
      refine ⟨finsetProb_nonneg _ _, ?_⟩
      rw [finsetProb_not (hfibne b hb)]
      linarith [(hbnd b hb).1]
    have hcompl := (finsetProb_bounds_of_fiberwise T g (fun a => ¬ Ev a) (fun _ => True)
      (le_refl (0 : ℝ)) (fun _ _ _ => trivial) (fun b hb _ => hfib b hb)).2
    rw [hone, mul_one, finsetProb_not hT] at hcompl
    linarith
  · have hup := (finsetProb_bounds_of_fiberwise T g Ev (fun _ => True) (le_refl (0 : ℝ))
      (fun _ _ _ => trivial) (fun b hb _ => ⟨finsetProb_nonneg _ _, (hbnd b hb).2⟩)).2
    rwa [hone, mul_one] at hup

/-! ## §2: fixed-mass saturated mixed codes -/

/-- **§2**: the multiplicity `s_d = R/2^d` at level `d`. -/
def satMult (R d : ℕ) : ℕ := R / 2 ^ d

/-- **§2**: the critical mass `m_d = (2^d - 1)·s_d`, which equals
`R - R/2^d` whenever `2^d ∣ R`. -/
def satMass (R d : ℕ) : ℕ := (2 ^ d - 1) * satMult R d

/-- `m_d` is the `r_d` (`rCol`) of `Hardness.FourToOne.Inner.ColumnSpace`. -/
theorem satMass_eq_rCol (R d : ℕ) : satMass R d = rCol R d := rfl

@[simp] theorem satMult_zero (R : ℕ) : satMult R 0 = R := by simp [satMult]

@[simp] theorem satMass_zero (R : ℕ) : satMass R 0 = 0 := by simp [satMass]

theorem satMult_of_eq {R d m : ℕ} (h : R = 2 ^ d * m) : satMult R d = m := by
  rw [satMult, h, Nat.mul_div_cancel_left _ (Nat.two_pow_pos d)]

/-- **§2, restriction**: the multiplicity at a lower level `p ≤ d` is `2^{d-p}` times the
multiplicity at level `d`, when `2^d ∣ R`: `2^{d-p}` characters lie above each nonzero
restricted character. -/
theorem satMult_of_le {R p d : ℕ} (hpd : p ≤ d) (hdvd : 2 ^ d ∣ R) :
    satMult R p = 2 ^ (d - p) * satMult R d := by
  obtain ⟨m, rfl⟩ := hdvd
  have hsplit : (2 : ℕ) ^ d * m = 2 ^ p * (2 ^ (d - p) * m) := by
    rw [← mul_assoc, ← pow_add]
    congr 2
    omega
  rw [satMult_of_eq rfl, satMult, hsplit, Nat.mul_div_cancel_left _ (Nat.two_pow_pos p)]

/-- **§2**: `m_d = R - R/2^d` when `2^d ∣ R`. -/
theorem satMass_eq_sub {R d : ℕ} (hdvd : 2 ^ d ∣ R) : satMass R d = R - satMult R d := by
  obtain ⟨m, rfl⟩ := hdvd
  rw [satMass, satMult_of_eq rfl, Nat.sub_mul, one_mul]

/-- **§2**: `m_d ≤ R`. -/
theorem satMass_le (R d : ℕ) : satMass R d ≤ R := by
  have h1 : (2 ^ d - 1) * (R / 2 ^ d) ≤ 2 ^ d * (R / 2 ^ d) :=
    Nat.mul_le_mul_right _ (Nat.sub_le _ _)
  have h2 : 2 ^ d * (R / 2 ^ d) ≤ R := by
    rw [Nat.mul_comm]
    exact Nat.div_mul_le_self R (2 ^ d)
  exact le_trans h1 h2

/-- **§2**: the level-`d` code family
`C_J(d) = MGr_J(ℰ', d, s_d)` at fixed total mass `R`. -/
def CodeAt {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R d : ℕ)
    (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) : Prop :=
  MGr J Es d (satMult R d) K

/-- **§2**: `C_J(d)` as a `Finset`, the sample space of §§3-4. -/
def codeFinset {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R d : ℕ) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :=
  mgrFinset J Es d (satMult R d)

theorem mem_codeFinset {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R d : ℕ}
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    K ∈ codeFinset J Es R d ↔ CodeAt J Es R d K := mem_mgrFinset

theorem CodeAt.le_packetSpace {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R d : ℕ}
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hK : CodeAt J Es R d K) :
    K ≤ packetSpace Es := MGr.le_packetSpace hK

/-- **§2**: every member of `C_J(d)` is `d`-dimensional. -/
theorem CodeAt.finrank_eq {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R d : ℕ}
    (hJ : J.Nonempty) (hs : 0 < satMult R d) (hd : 0 < d)
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hK : CodeAt J Es R d K) :
    Module.finrank (ZMod 2) K = d := MGr.finrank_eq hJ hs hd hK

/-! ### §2, restriction: truncating saturated advice -/

/-- **§2, restriction** (the advice-level statement): truncating a saturated advice component of
parameters `(ℓ, s)` to its first `q₁ ≥ advLength q₀ (2^{ℓ-q₀}s)` entries gives a saturated advice
component of parameters `(q₀, 2^{ℓ-q₀}s)`.  The independent families of the truncation are
sub-families of the original ones. -/
theorem isSaturated_castLE {ℓ q₀ s q q₁ : ℕ} (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁) {A : Fin q → F2Vec ι}
    (hA : IsSaturated ℓ s A) :
    IsSaturated q₀ (2 ^ (ℓ - q₀) * s) (fun m : Fin q₁ => A (Fin.castLE hq m)) := by
  classical
  set s' := 2 ^ (ℓ - q₀) * s with hs'
  have hlen : 2 * (s' * (2 ^ q₀ - 1)) ≤ 2 * (s * (2 ^ ℓ - 1)) := by
    have h := advLength_sub_le (ℓ := ℓ) (q₀ := q₀) (s := s) hℓ
    unfold advLength at h
    calc 2 * (s' * (2 ^ q₀ - 1)) = 2 * (2 ^ (ℓ - q₀) * s) * (2 ^ q₀ - 1) := by rw [hs']; ring
      _ ≤ 2 * s * (2 ^ ℓ - 1) := h
      _ = 2 * (s * (2 ^ ℓ - 1)) := by ring
  have hcard : s' * (2 ^ q₀ - 1) ≤ s * (2 ^ ℓ - 1) := by omega
  have hq₁' : 2 * (s' * (2 ^ q₀ - 1)) ≤ q₁ := by
    calc 2 * (s' * (2 ^ q₀ - 1)) = advLength q₀ s' := by unfold advLength; ring
      _ ≤ q₁ := hq₁
  have hentry : ∀ m : ℕ, m < s' * (2 ^ q₀ - 1) →
      (advEntry (fun n : Fin q₁ => A (Fin.castLE hq n)) (2 * m)
          = advEntry A (2 * m) ∧
        advEntry (fun n : Fin q₁ => A (Fin.castLE hq n)) (2 * m + 1)
          = advEntry A (2 * m + 1)) := by
    intro m hm
    refine ⟨advEntry_castLE hq A (by omega), advEntry_castLE hq A (by omega)⟩
  have hginj : Function.Injective (Fin.castLE hcard) := fun a b hab => by
    simpa [Fin.ext_iff] using hab
  constructor
  · have hfun : ((fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ)))
        ∘ Fin.castLE hcard)
        = fun m : Fin (s' * (2 ^ q₀ - 1)) =>
            advEntry (fun n : Fin q₁ => A (Fin.castLE hq n)) (2 * (m : ℕ)) := by
      funext m
      exact ((hentry (m : ℕ) m.2).1).symm
    rw [← hfun]
    exact hA.1.comp _ hginj
  · have hfun : ((fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ) + 1))
        ∘ Fin.castLE hcard)
        = fun m : Fin (s' * (2 ^ q₀ - 1)) =>
            advEntry (fun n : Fin q₁ => A (Fin.castLE hq n)) (2 * (m : ℕ) + 1) := by
      funext m
      exact ((hentry (m : ℕ) m.2).2).symm
    rw [← hfun]
    exact hA.2.comp _ hginj

/-- **§2, restriction**: the sub-advice of a *saturated* mixed-type advice sequence is
saturated. -/
theorem isSatAdvice_subAdvice {t ℓ q q₀ q₁ s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q) (hq₁ : advLength q₀ (2 ^ (ℓ - q₀) * s) ≤ q₁)
    {A : MixedAdvice ι t ℓ q} (hA : IsSatAdvice ℓ s J Es A) :
    IsSatAdvice q₀ (2 ^ (ℓ - q₀) * s) J Es (subAdvice hℓ hq A) :=
  ⟨isAdvice_subAdvice hℓ hq hA.1, fun c hc => isSaturated_castLE hℓ hq hq₁ (hA.2 c hc)⟩

/-- **§2, restriction** (standard parameter subspace): the span of the first `p` parameter
directions of a level-`d` saturated advice sequence is a member of `C_J(p)`.  This is the
restriction property for the *standard* `p`-dimensional parameter subspace `𝔽₂^p ⊆ 𝔽₂^d`; the
general statement `code_restrict` follows from it by parameter symmetry. -/
theorem code_prefix {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hpd : p ≤ d) (hdvd : 2 ^ d ∣ R)
    {A : MixedAdvice ι t d (advLength d (satMult R d))}
    (hA : IsSatAdvice d (satMult R d) J Es A) :
    CodeAt J Es R p (Mspan J (satMult R d) A (lowSpace hpd)) := by
  rw [Mspan_lowSpace J (satMult R d) hpd (advLength_sub_le hpd) le_rfl]
  unfold CodeAt
  rw [satMult_of_le hpd hdvd]
  exact ⟨subAdvice hpd (advLength_sub_le hpd) A,
    isSatAdvice_subAdvice hpd (advLength_sub_le hpd) le_rfl hA, rfl⟩

/-- The prefix span sits inside the full span. -/
theorem Mspan_lowSpace_le {t ℓ q q₀ : ℕ} (J : Finset (Fin t)) (s : ℕ) (hℓ : q₀ ≤ ℓ)
    (A : MixedAdvice ι t ℓ q) : Mspan J s A (lowSpace hℓ) ≤ sigmaAdv J s A := by
  rw [sigmaAdv_eq_Mspan_top]
  exact Submodule.map_mono le_top

/-! ### §2, parameter symmetry: the Hadamard characters are *all* the characters

Equation (6.1) (`Lvec`, Definition 6.11) is indexed by the nonzero characters of `𝔽₂^d`, presented
as `u ↦ Had_d(u,k)` for `k ∈ {1, …, 2^d-1}`. Reparameterizing `u` by `g ∈ GL(𝔽₂^d)` turns the `k`-th
character into another character, hence into the `π(k)`-th one, and `π` is a permutation. The four
lemmas below set that up: `Had` evaluated on a standard basis vector reads off a bit, every
functional is a `Had`, distinct indices below `2^d` give distinct characters, and nonzero indices
give nonzero characters. -/

/-- Any vector of `𝔽₂^κ` is the sum of its coordinates times the standard basis. -/
theorem eq_sum_smul_stdBasis {κ : Type*} [Fintype κ] [DecidableEq κ] (x : F2Vec κ) :
    x = ∑ b : κ, x b • stdBasis b := by
  funext b
  rw [Finset.sum_apply, Finset.sum_eq_single b]
  · simp [stdBasis]
  · intro c _ hc; simp [stdBasis, Ne.symm hc]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- `Had_ℓ(e_a, k)` is the `rev a`-th bit of `k`. -/
theorem Had_stdBasis {ℓ : ℕ} (k : ℕ) (a : Fin ℓ) :
    Had ℓ (stdBasis a) k = bitsOf ℓ k (Fin.rev a) := by
  rw [Had, Finset.sum_eq_single a]
  · rw [stdBasis_apply, if_pos rfl, one_mul]
    rfl
  · intro b _ hb
    rw [stdBasis_apply, if_neg hb, zero_mul]
  · intro h; exact absurd (Finset.mem_univ a) h

/-- **Every** linear functional on `𝔽₂^ℓ` is one of the `2^ℓ` Hadamard characters. -/
theorem exists_had_index {ℓ : ℕ} (φ : F2Vec (Fin ℓ) →ₗ[ZMod 2] ZMod 2) :
    ∃ k < 2 ^ ℓ, ∀ u, Had ℓ u k = φ u := by
  classical
  have hφ : ∀ u : F2Vec (Fin ℓ), φ u = ∑ b : Fin ℓ, u b * φ (stdBasis b) := by
    intro u
    conv_lhs => rw [eq_sum_smul_stdBasis u]
    rw [map_sum]
    exact Finset.sum_congr rfl fun b _ => by rw [map_smul, smul_eq_mul]
  have hmem : (fun b : Fin ℓ => φ (stdBasis (Fin.rev b)))
      ∈ (Finset.range (2 ^ ℓ)).image (bitsOf ℓ) := by
    rw [image_bitsOf ℓ]
    exact Finset.mem_univ _
  obtain ⟨k, hk, hbits⟩ := Finset.mem_image.1 hmem
  refine ⟨k, Finset.mem_range.1 hk, fun u => ?_⟩
  rw [hφ u, Had]
  refine Finset.sum_congr rfl fun b _ => ?_
  have h := congrFun hbits (Fin.rev b)
  rw [Fin.rev_rev] at h
  rw [show Bit k ((Fin.rev b : Fin ℓ) : ℕ) = bitsOf ℓ k (Fin.rev b) from rfl, h]

/-- Distinct indices below `2^ℓ` give distinct characters. -/
theorem had_index_inj {ℓ k k' : ℕ} (hk : k < 2 ^ ℓ) (hk' : k' < 2 ^ ℓ)
    (h : ∀ u, Had ℓ u k = Had ℓ u k') : k = k' := by
  refine bitsOf_injOn ℓ (by simpa using hk) (by simpa using hk') (funext fun b => ?_)
  have hb := h (stdBasis (Fin.rev b))
  rw [Had_stdBasis, Had_stdBasis, Fin.rev_rev] at hb
  exact hb

/-- A nonzero index below `2^ℓ` gives a nonzero character. -/
theorem exists_Had_ne_zero {ℓ k : ℕ} (hk : k < 2 ^ ℓ) (hk0 : k ≠ 0) :
    ∃ u, Had ℓ u k ≠ 0 := by
  classical
  by_contra hcon
  push_neg at hcon
  refine hk0 (had_index_inj hk (Nat.two_pow_pos ℓ) fun u => ?_)
  rw [hcon u, Had_zero_index]

/-- The index of the character `u ↦ Had_ℓ(g u, k)`. -/
def hadPerm {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) (k : ℕ) : ℕ :=
  Classical.choose (exists_had_index ((hadLin ℓ k).comp
    (g : F2Vec (Fin ℓ) →ₗ[ZMod 2] F2Vec (Fin ℓ))))

theorem hadPerm_lt {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) (k : ℕ) :
    hadPerm g k < 2 ^ ℓ :=
  (Classical.choose_spec (exists_had_index ((hadLin ℓ k).comp
    (g : F2Vec (Fin ℓ) →ₗ[ZMod 2] F2Vec (Fin ℓ))))).1

@[simp] theorem Had_hadPerm {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) (k : ℕ)
    (u : F2Vec (Fin ℓ)) : Had ℓ u (hadPerm g k) = Had ℓ (g u) k :=
  (Classical.choose_spec (exists_had_index ((hadLin ℓ k).comp
    (g : F2Vec (Fin ℓ) →ₗ[ZMod 2] F2Vec (Fin ℓ))))).2 u

theorem hadPerm_hadPerm {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {k : ℕ}
    (hk : k < 2 ^ ℓ) : hadPerm g (hadPerm g.symm k) = k := by
  refine had_index_inj (hadPerm_lt _ _) hk fun u => ?_
  rw [Had_hadPerm, Had_hadPerm, g.symm_apply_apply]

theorem hadPerm_ne_zero {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {k : ℕ}
    (hk : k < 2 ^ ℓ) (hk0 : k ≠ 0) : hadPerm g k ≠ 0 := by
  obtain ⟨u, hu⟩ := exists_Had_ne_zero hk hk0
  intro hzero
  refine hu ?_
  have h := Had_hadPerm g k (g.symm u)
  rw [hzero, g.apply_symm_apply, Had_zero_index] at h
  exact h.symm

/-- The permutation of the `2s`-blocks of Equation (6.1) induced by `g`: block `i` carries the
character of index `2^ℓ - i - 1`, and `g` sends that character to the one of index
`hadPerm g (2^ℓ - i - 1)`, i.e. to block `blkFwd g i`. -/
def blkFwd {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) (i : ℕ) : ℕ :=
  2 ^ ℓ - hadPerm g (2 ^ ℓ - i - 1) - 1

theorem blkFwd_lt {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {i : ℕ}
    (hi : i < 2 ^ ℓ - 1) : blkFwd g i < 2 ^ ℓ - 1 := by
  have hp : (1 : ℕ) ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h1 : 2 ^ ℓ - i - 1 < 2 ^ ℓ := by omega
  have h2 : 2 ^ ℓ - i - 1 ≠ 0 := by omega
  have h3 := hadPerm_lt g (2 ^ ℓ - i - 1)
  have h4 := hadPerm_ne_zero g h1 h2
  unfold blkFwd
  omega

theorem char_blkFwd {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {i : ℕ}
    (hi : i < 2 ^ ℓ - 1) : 2 ^ ℓ - blkFwd g i - 1 = hadPerm g (2 ^ ℓ - i - 1) := by
  have hp : (1 : ℕ) ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h1 : 2 ^ ℓ - i - 1 < 2 ^ ℓ := by omega
  have h3 := hadPerm_lt g (2 ^ ℓ - i - 1)
  unfold blkFwd
  omega

theorem blkFwd_symm_blkFwd {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {i : ℕ}
    (hi : i < 2 ^ ℓ - 1) : blkFwd g.symm (blkFwd g i) = i := by
  have hp : (1 : ℕ) ≤ 2 ^ ℓ := Nat.one_le_two_pow
  have h1 : 2 ^ ℓ - i - 1 < 2 ^ ℓ := by omega
  have hchar := char_blkFwd g hi
  have hinv : hadPerm g.symm (hadPerm g (2 ^ ℓ - i - 1)) = 2 ^ ℓ - i - 1 := by
    have := hadPerm_hadPerm g.symm (k := 2 ^ ℓ - i - 1) h1
    rwa [LinearEquiv.symm_symm] at this
  have hfwd : blkFwd g.symm (blkFwd g i)
      = 2 ^ ℓ - hadPerm g.symm (2 ^ ℓ - blkFwd g i - 1) - 1 := rfl
  rw [hfwd, hchar, hinv]
  omega

theorem blkFwd_blkFwd_symm {ℓ : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {i : ℕ}
    (hi : i < 2 ^ ℓ - 1) : blkFwd g (blkFwd g.symm i) = i := by
  have := blkFwd_symm_blkFwd g.symm hi
  rwa [LinearEquiv.symm_symm] at this

/-! ### §2, parameter symmetry: the induced permutation of the advice entries -/

/-- `c·k + r < c·n` when `k < n` and `r < c`: a flat index stays inside its block range. -/
theorem block_lt {c k r n : ℕ} (hk : k < n) (hr : r < c) : c * k + r < c * n := by
  calc c * k + r < c * k + c := by omega
    _ = c * (k + 1) := by ring
    _ ≤ c * n := Nat.mul_le_mul_left _ hk

/-- The flat-index permutation of a critical advice component induced by `g`: the `2s`-block that
ends up at position `i` is the one that used to sit at `blkFwd g⁻¹ i`. -/
def permFlat {ℓ : ℕ} (s : ℕ) (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) (m : ℕ) : ℕ :=
  2 * s * blkFwd g.symm (m / (2 * s)) + m % (2 * s)

theorem permFlat_lt {ℓ : ℕ} (s : ℕ) (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ)) {m : ℕ}
    (hm : m < advLength ℓ s) : permFlat s g m < advLength ℓ s := by
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact absurd hm (by simp [advLength])
  have h2s : 0 < 2 * s := by omega
  have hadv : advLength ℓ s = 2 * s * (2 ^ ℓ - 1) := rfl
  rw [hadv] at hm ⊢
  exact block_lt (blkFwd_lt _ (Nat.div_lt_of_lt_mul hm)) (Nat.mod_lt _ h2s)

theorem permFlat_block {ℓ : ℕ} (s : ℕ) (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ))
    (i r : ℕ) (hr : r < 2 * s) :
    permFlat s g (2 * s * i + r) = 2 * s * blkFwd g.symm i + r := by
  have h2s : 0 < 2 * s := by omega
  have hdiv : (2 * s * i + r) / (2 * s) = i := by
    rw [add_comm, Nat.add_mul_div_left _ _ h2s, Nat.div_eq_of_lt hr, zero_add]
  have hmod : (2 * s * i + r) % (2 * s) = r := by
    rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
  rw [permFlat, hdiv, hmod]

/-- The critical advice component reparameterized by `g`. -/
def reparamVec {ℓ : ℕ} (s : ℕ) (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ))
    (B : Fin (advLength ℓ s) → F2Vec ι) : Fin (advLength ℓ s) → F2Vec ι :=
  fun m => B ⟨permFlat s g (m : ℕ), permFlat_lt s g m.2⟩

theorem advEntry_reparamVec {ℓ s : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ))
    (B : Fin (advLength ℓ s) → F2Vec ι) {n : ℕ} (hn : n < advLength ℓ s) :
    advEntry (reparamVec s g B) n = advEntry B (permFlat s g n) := by
  rw [advEntry_of_lt _ hn, advEntry_of_lt _ (permFlat_lt s g hn)]
  rfl

theorem lvecBlock_reparamVec {ℓ s : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ))
    (B : Fin (advLength ℓ s) → F2Vec ι) {i : ℕ} (hi : i < 2 ^ ℓ - 1) :
    lvecBlock s (reparamVec s g B) i = lvecBlock s B (blkFwd g.symm i) := by
  have hadv : advLength ℓ s = 2 * s * (2 ^ ℓ - 1) := rfl
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [Finset.mem_range] at hj
  have h1 : 2 * s * i + 2 * j < advLength ℓ s := by rw [hadv]; exact block_lt hi (by omega)
  have he2 : 2 * s * i + 2 * j + 1 = 2 * s * i + (2 * j + 1) := by ring
  have h2 : 2 * s * i + 2 * j + 1 < advLength ℓ s := by
    rw [hadv, he2]; exact block_lt hi (by omega)
  have hA1 : advEntry (reparamVec s g B) (2 * s * i + 2 * j)
      = advEntry B (2 * s * blkFwd g.symm i + 2 * j) := by
    rw [advEntry_reparamVec g B h1, permFlat_block s g i (2 * j) (by omega)]
  have hA2 : advEntry (reparamVec s g B) (2 * s * i + 2 * j + 1)
      = advEntry B (2 * s * blkFwd g.symm i + 2 * j + 1) := by
    rw [he2, advEntry_reparamVec g B (by rw [← he2]; exact h2),
      permFlat_block s g i (2 * j + 1) (by omega), ← add_assoc]
  rw [hA1, hA2]

/-- **§2, parameter symmetry, the critical block**: reparameterizing the advice by `g` is
the same as reparameterizing `u` by `g`. -/
theorem Lvec_reparamVec {ℓ s : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ))
    (B : Fin (advLength ℓ s) → F2Vec ι) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s (reparamVec s g B) u = Lvec ℓ s B (g u) := by
  classical
  rw [Lvec, Lvec]
  refine Finset.sum_nbij' (fun i => blkFwd g.symm i) (fun i => blkFwd g i) ?_ ?_ ?_ ?_ ?_
  · intro i hi
    exact Finset.mem_range.2 (blkFwd_lt _ (Finset.mem_range.1 hi))
  · intro i hi
    exact Finset.mem_range.2 (blkFwd_lt _ (Finset.mem_range.1 hi))
  · intro i hi
    exact blkFwd_blkFwd_symm g (Finset.mem_range.1 hi)
  · intro i hi
    exact blkFwd_symm_blkFwd g (Finset.mem_range.1 hi)
  · intro i hi
    rw [Finset.mem_range] at hi
    rw [lvecBlock_reparamVec g B hi, char_blkFwd g.symm hi, Had_hadPerm, g.symm_apply_apply]

/-- A multiplicity of zero makes `IsSaturated` vacuous: both independent families are indexed by
the empty type. -/
theorem isSaturated_of_mult_zero {ℓ q : ℕ} (A : Fin q → F2Vec ι) : IsSaturated ℓ 0 A := by
  haveI : IsEmpty (Fin (0 * (2 ^ ℓ - 1))) := by
    rw [Nat.zero_mul]
    infer_instance
  exact ⟨linearIndependent_empty_type, linearIndependent_empty_type⟩

/-- **§2, parameter symmetry, saturation**: the block permutation reindexes each of the two
independent families of Definition 6.13 by a bijection, so it preserves saturation. -/
theorem isSaturated_reparamVec {ℓ s : ℕ} (g : F2Vec (Fin ℓ) ≃ₗ[ZMod 2] F2Vec (Fin ℓ))
    {B : Fin (advLength ℓ s) → F2Vec ι} (hB : IsSaturated ℓ s B) :
    IsSaturated ℓ s (reparamVec s g B) := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact isSaturated_of_mult_zero _
  have hadv : advLength ℓ s = 2 * s * (2 ^ ℓ - 1) := rfl
  have hdivlt : ∀ m : Fin (s * (2 ^ ℓ - 1)), (m : ℕ) / s < 2 ^ ℓ - 1 :=
    fun m => Nat.div_lt_of_lt_mul m.2
  -- the reindexing bijection of the family index
  set ψ : Fin (s * (2 ^ ℓ - 1)) → Fin (s * (2 ^ ℓ - 1)) := fun m =>
    ⟨s * blkFwd g.symm ((m : ℕ) / s) + (m : ℕ) % s,
      block_lt (blkFwd_lt _ (hdivlt m)) (Nat.mod_lt _ hs)⟩ with hψ
  have hψinj : Function.Injective ψ := by
    intro m m' hmm
    have hval : s * blkFwd g.symm ((m : ℕ) / s) + (m : ℕ) % s
        = s * blkFwd g.symm ((m' : ℕ) / s) + (m' : ℕ) % s := congrArg Fin.val hmm
    have hmodlt : (m : ℕ) % s < s := Nat.mod_lt _ hs
    have hmodlt' : (m' : ℕ) % s < s := Nat.mod_lt _ hs
    have hd : blkFwd g.symm ((m : ℕ) / s) = blkFwd g.symm ((m' : ℕ) / s) := by
      have h1 : (s * blkFwd g.symm ((m : ℕ) / s) + (m : ℕ) % s) / s
          = blkFwd g.symm ((m : ℕ) / s) := by
        rw [add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hmodlt, zero_add]
      have h2 : (s * blkFwd g.symm ((m' : ℕ) / s) + (m' : ℕ) % s) / s
          = blkFwd g.symm ((m' : ℕ) / s) := by
        rw [add_comm, Nat.add_mul_div_left _ _ hs, Nat.div_eq_of_lt hmodlt', zero_add]
      rw [← h1, ← h2, hval]
    have hr : (m : ℕ) % s = (m' : ℕ) % s := by
      have h1 : (s * blkFwd g.symm ((m : ℕ) / s) + (m : ℕ) % s) % s = (m : ℕ) % s := by
        rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmodlt]
      have h2 : (s * blkFwd g.symm ((m' : ℕ) / s) + (m' : ℕ) % s) % s = (m' : ℕ) % s := by
        rw [add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hmodlt']
      rw [← h1, ← h2, hval]
    have hq : (m : ℕ) / s = (m' : ℕ) / s := by
      have h1 := blkFwd_blkFwd_symm g (hdivlt m)
      have h2 := blkFwd_blkFwd_symm g (hdivlt m')
      rw [← h1, ← h2, hd]
    have hm := Nat.div_add_mod (m : ℕ) s
    have hm' := Nat.div_add_mod (m' : ℕ) s
    exact Fin.ext (by rw [← hm, ← hm', hq, hr])
  -- the two family identities
  have hentry : ∀ (m : Fin (s * (2 ^ ℓ - 1))) (r : ℕ), r < 2 →
      advEntry (reparamVec s g B) (2 * (m : ℕ) + r) = advEntry B (2 * (ψ m : ℕ) + r) := by
    intro m r hr
    have hdm := Nat.div_add_mod (m : ℕ) s
    have hsplit : 2 * (m : ℕ) + r = 2 * s * ((m : ℕ) / s) + (2 * ((m : ℕ) % s) + r) :=
      calc 2 * (m : ℕ) + r = 2 * (s * ((m : ℕ) / s) + (m : ℕ) % s) + r := by rw [hdm]
        _ = 2 * s * ((m : ℕ) / s) + (2 * ((m : ℕ) % s) + r) := by ring
    have hrlt : 2 * ((m : ℕ) % s) + r < 2 * s := by
      have := Nat.mod_lt (m : ℕ) hs
      omega
    have hlt : 2 * (m : ℕ) + r < advLength ℓ s := by
      rw [hadv, hsplit]
      exact block_lt (hdivlt m) hrlt
    rw [advEntry_reparamVec g B hlt, hsplit, permFlat_block s g _ _ hrlt]
    congr 1
    rw [hψ]
    ring
  constructor
  · have hfun : (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry (reparamVec s g B) (2 * (m : ℕ)))
        = (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry B (2 * (m : ℕ))) ∘ ψ := by
      funext m
      simpa using hentry m 0 (by norm_num)
    rw [hfun]
    exact hB.1.comp ψ hψinj
  · have hfun : (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry (reparamVec s g B) (2 * (m : ℕ) + 1))
        = (fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry B (2 * (m : ℕ) + 1)) ∘ ψ := by
      funext m
      exact hentry m 1 (by norm_num)
    rw [hfun]
    exact hB.2.comp ψ hψinj

/-- Transporting the noncritical parameter map `u ↦ ∑_b u_b T_b` by `g`: replacing each generator
`T_{b'}` by `∑_b (g e_{b'})_b T_b` gives the map `u ↦ ∑_b (g u)_b T_b`. -/
theorem sum_smul_reparamTensor {d : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) (T : Fin d → M) (u : F2Vec (Fin d)) :
    ∑ b' : Fin d, u b' • (∑ b : Fin d, (g (stdBasis b')) b • T b)
      = ∑ b : Fin d, (g u) b • T b := by
  classical
  have hgu : ∀ b : Fin d, (g u) b = ∑ b' : Fin d, u b' * (g (stdBasis b')) b := by
    intro b
    conv_lhs => rw [eq_sum_smul_stdBasis u]
    rw [map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl fun b' _ => by rw [map_smul]; rfl
  calc ∑ b' : Fin d, u b' • (∑ b : Fin d, (g (stdBasis b')) b • T b)
      = ∑ b' : Fin d, ∑ b : Fin d, (u b' * (g (stdBasis b')) b) • T b := by
        refine Finset.sum_congr rfl fun b' _ => ?_
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun b _ => by rw [smul_smul]
    _ = ∑ b : Fin d, ∑ b' : Fin d, (u b' * (g (stdBasis b')) b) • T b := Finset.sum_comm
    _ = ∑ b : Fin d, (∑ b' : Fin d, u b' * (g (stdBasis b')) b) • T b := by
        exact Finset.sum_congr rfl fun b _ => by rw [← Finset.sum_smul]
    _ = ∑ b : Fin d, (g u) b • T b :=
        Finset.sum_congr rfl fun b _ => by rw [hgu b]

/-! ### §2, parameter symmetry -/

/-- **§2, parameter symmetry**.  Reparameterizing `u` by an invertible linear map of `𝔽₂^d`
permutes the nonzero characters occurring in Equation (6.1), so it permutes the blocks of a
saturated critical component: for every saturated advice sequence `𝒜` and every
`g ∈ GL(𝔽₂^d)` there is a saturated advice sequence `𝒜'` with
`Mvec_J(𝒜', u) = Mvec_J(𝒜, g u)` for all `u`. -/
theorem exists_satAdvice_reparam {t d s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t d (advLength d s)} (hA : IsSatAdvice d s J Es A)
    (g : F2Vec (Fin d) ≃ₗ[ZMod 2] F2Vec (Fin d)) :
    ∃ A' : MixedAdvice ι t d (advLength d s), IsSatAdvice d s J Es A' ∧
      ∀ u, Mvec J s A' u = Mvec J s A (g u) := by
  classical
  refine ⟨⟨fun j b' => ∑ b : Fin d, (g (stdBasis b')) b • A.tensor j b,
    fun j => reparamVec s g (A.vec j)⟩,
    ⟨⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩, fun c hc => ⟨fun m => ?_, fun b => ?_⟩⟩,
      fun c hc => ?_⟩, fun u => ?_⟩
  · show (∑ b0 : Fin d, (g (stdBasis b)) b0 • A.tensor j b0) ∈ coordSubspace (Es j ×ˢ Es j)
    exact Submodule.sum_mem _ fun b0 _ => Submodule.smul_mem _ _ ((hA.1.1 j hj).1 b0)
  · exact (hA.1.1 j hj).2 _
  · exact (hA.1.2 c hc).1 _
  · show (∑ b0 : Fin d, (g (stdBasis b)) b0 • A.tensor c b0) = 0
    exact Finset.sum_eq_zero fun b0 _ => by rw [(hA.1.2 c hc).2 b0, smul_zero]
  · exact isSaturated_reparamVec g (hA.2 c hc)
  · rw [Mvec, Mvec]
    congr 1
    · exact Finset.sum_congr rfl fun c _ => congrArg (block c) (Lvec_reparamVec g (A.vec c) u)
    · exact Finset.sum_congr rfl fun j _ =>
        congrArg (block j) (sum_smul_reparamTensor g (A.tensor j) u)

/-- **§2, parameter symmetry** (representation form): *every* ordered basis of a member of
`C_J(d)` has a saturated-advice representation, i.e. arises as `ρ(𝒜)` for some saturated `𝒜`. -/
theorem exists_satAdvice_rhoAdv_eq {t d s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < s) (hd : 0 < d)
    {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hK : MGr J Es d s K)
    (v : Fin d → F2Vec (Fin t × ι × ι)) (hv : ∀ b, v b ∈ K)
    (hvind : LinearIndependent (ZMod 2) v) :
    ∃ A' : MixedAdvice ι t d (advLength d s), IsSatAdvice d s J Es A' ∧ rhoAdv J s A' = v := by
  classical
  obtain ⟨A, hA, rfl⟩ := hK
  -- every basis vector has a parameter preimage, because `σ(𝒜)` is the range of `Mvec_J(𝒜,·)`
  have hpre : ∀ b : Fin d, ∃ u : F2Vec (Fin d), mvecLin J s A u = v b := fun b => hv b
  choose u hu using hpre
  -- the parameter change sending the standard basis to the chosen preimages
  set g : F2Vec (Fin d) →ₗ[ZMod 2] F2Vec (Fin d) :=
    ∑ b : Fin d, (LinearMap.proj b : F2Vec (Fin d) →ₗ[ZMod 2] ZMod 2).smulRight (u b) with hgdef
  have hgapply : ∀ x : F2Vec (Fin d), g x = ∑ b : Fin d, x b • u b := by
    intro x
    simp only [hgdef, LinearMap.sum_apply, LinearMap.smulRight_apply, LinearMap.proj_apply]
  have hgbasis : ∀ b : Fin d, g (stdBasis b) = u b := by
    intro b
    rw [hgapply, Finset.sum_eq_single b]
    · rw [stdBasis_apply, if_pos rfl, one_smul]
    · intro b' _ hb'
      rw [stdBasis_apply, if_neg hb', zero_smul]
    · intro h; exact absurd (Finset.mem_univ b) h
  have hginj : Function.Injective g := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker, hgapply] at hx
    have hzero : ∑ b : Fin d, x b • v b = 0 := by
      have := congrArg (mvecLin J s A) hx
      rw [map_sum, map_zero] at this
      refine this.symm.trans ?_ |>.symm
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [map_smul, hu b]
    funext b
    exact Fintype.linearIndependent_iff.1 hvind x hzero b
  -- upgrade to an automorphism and apply parameter symmetry
  obtain ⟨A', hA', hcomp⟩ :=
    exists_satAdvice_reparam hA (LinearEquiv.ofInjectiveEndo g hginj)
  refine ⟨A', hA', funext fun b => ?_⟩
  rw [rhoAdv, hcomp]
  show Mvec J s A (g (stdBasis b)) = v b
  rw [hgbasis b, ← mvecLin_apply, hu b]

/-! ### Basis extension inside a subspace

Both saturated-extension arguments of §§2-3 (`code_restrict` and `exists_satAdvice_prefixSpan`)
need the same finite-dimensional input: a linearly independent family inside a subspace `W`
extends to a longer one inside `W`, as long as the target length is at most `dim W`. -/

/-- Basis extension, `Fin`-indexed, in the `m + k` form used by the induction. -/
theorem exists_fin_extend_add {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {W : Submodule (ZMod 2) M} {m : ℕ} (v : Fin m → M)
    (hv : LinearIndependent (ZMod 2) v) (hvW : ∀ i, v i ∈ W) :
    ∀ k : ℕ, m + k ≤ Module.finrank (ZMod 2) W →
      ∃ w : Fin (m + k) → M, LinearIndependent (ZMod 2) w ∧ (∀ i, w i ∈ W) ∧
        ∀ i : Fin m, w ⟨(i : ℕ), lt_of_lt_of_le i.2 (Nat.le_add_right m k)⟩ = v i := by
  intro k
  induction k with
  | zero =>
      intro _
      exact ⟨v, hv, hvW, fun i => congrArg v (Fin.ext rfl)⟩
  | succ k ih =>
      intro hk
      obtain ⟨w, hw, hwW, hwv⟩ := ih (by omega)
      have hspan_le : Submodule.span (ZMod 2) (Set.range w) ≤ W :=
        Submodule.span_le.2 (by rintro z ⟨i, rfl⟩; exact hwW i)
      have hrank : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range w)) = m + k := by
        rw [finrank_span_eq_card hw, Fintype.card_fin]
      have hne : Submodule.span (ZMod 2) (Set.range w) ≠ W := by
        intro h
        rw [h] at hrank
        omega
      obtain ⟨x, hxW, hxs⟩ := SetLike.exists_of_lt (lt_of_le_of_ne hspan_le hne)
      refine ⟨Fin.snoc w x, linearIndependent_finSnoc.2 ⟨hw, hxs⟩, ?_, ?_⟩
      · refine Fin.lastCases ?_ ?_
        · rw [Fin.snoc_last]; exact hxW
        · intro i; rw [Fin.snoc_castSucc]; exact hwW i
      · intro i
        have hcast : (⟨(i : ℕ), lt_of_lt_of_le i.2 (Nat.le_add_right m (k + 1))⟩ :
              Fin (m + k + 1))
            = Fin.castSucc ⟨(i : ℕ), lt_of_lt_of_le i.2 (Nat.le_add_right m k)⟩ := Fin.ext rfl
        rw [hcast, Fin.snoc_castSucc]
        exact hwv i

/-- **Basis extension inside a subspace.**  A linearly independent family of `m` vectors of `W`
extends to a linearly independent family of `n` vectors of `W`, for every `m ≤ n ≤ dim W`. -/
theorem exists_fin_extend {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {W : Submodule (ZMod 2) M} {m n : ℕ} (hmn : m ≤ n) (hn : n ≤ Module.finrank (ZMod 2) W)
    (v : Fin m → M) (hv : LinearIndependent (ZMod 2) v) (hvW : ∀ i, v i ∈ W) :
    ∃ w : Fin n → M, LinearIndependent (ZMod 2) w ∧ (∀ i, w i ∈ W) ∧
      ∀ i : Fin m, w (Fin.castLE hmn i) = v i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hmn
  obtain ⟨w, hw, hwW, hwv⟩ := exists_fin_extend_add v hv hvW k hn
  exact ⟨w, hw, hwW, hwv⟩

/-! ### The prefix span as the span of the first `p` parameter vectors -/

/-- The standard basis of `𝔽₂^κ` spans. -/
theorem top_eq_span_stdBasis (κ : Type*) [Fintype κ] [DecidableEq κ] :
    (⊤ : Submodule (ZMod 2) (F2Vec κ))
      = Submodule.span (ZMod 2) (Set.range (stdBasis : κ → F2Vec κ)) := by
  refine (eq_top_iff.2 fun x _ => ?_).symm
  have hx : x = ∑ b : κ, x b • stdBasis b := by
    funext b
    rw [Finset.sum_apply, Finset.sum_eq_single b]
    · simp [stdBasis]
    · intro c _ hc; simp [stdBasis, Ne.symm hc]
    · intro h; exact absurd (Finset.mem_univ b) h
  rw [hx]
  exact Submodule.sum_mem _ fun b _ =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨b, rfl⟩)

/-- The range of a linear map out of `𝔽₂^κ` is the span of the images of the standard basis. -/
theorem range_eq_span_image_stdBasis {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] (f : F2Vec κ →ₗ[ZMod 2] M) :
    LinearMap.range f = Submodule.span (ZMod 2) (Set.range fun i => f (stdBasis i)) := by
  rw [LinearMap.range_eq_map, top_eq_span_stdBasis, Submodule.map_span, ← Set.range_comp]
  rfl

/-- The inclusion `𝔽₂^p ⊆ 𝔽₂^ℓ` sends standard basis vectors to standard basis vectors. -/
theorem embedLow_stdBasis {p ℓ : ℕ} (h : p ≤ ℓ) (i : Fin p) :
    embedLow h (stdBasis i) = stdBasis (Fin.castLE h i) := by
  funext b
  rw [embedLow_apply, stdBasis_apply]
  by_cases hb : (b : ℕ) < p
  · rw [dif_pos hb, stdBasis_apply]
    simp only [Fin.ext_iff, Fin.coe_castLE]
  · rw [dif_neg hb, if_neg (fun hc : b = Fin.castLE h i => hb (by simpa [hc] using i.2))]

/-- **§2**: the prefix span `Mspan_J(𝒜, 𝔽₂^p)` is the span of the first `p` parameter vectors
`ρ(𝒜)_0, …, ρ(𝒜)_{p-1}`. -/
theorem Mspan_lowSpace_eq_span_rho {t ℓ q p : ℕ} (J : Finset (Fin t)) (s : ℕ) (h : p ≤ ℓ)
    (A : MixedAdvice ι t ℓ q) :
    Mspan J s A (lowSpace h)
      = Submodule.span (ZMod 2) (Set.range fun i : Fin p => rhoAdv J s A (Fin.castLE h i)) := by
  have hfun : (fun i : Fin p => ((mvecLin J s A).comp (embedLow h)) (stdBasis i))
      = fun i : Fin p => rhoAdv J s A (Fin.castLE h i) := by
    funext i
    rw [LinearMap.comp_apply, embedLow_stdBasis h i, mvecLin_apply]
    rfl
  rw [Mspan, lowSpace, ← LinearMap.range_comp,
    range_eq_span_image_stdBasis ((mvecLin J s A).comp (embedLow h)), hfun]

/-- **§2, restriction** (general form): every `p`-dimensional subspace of a member of `C_J(d)`
lies in `C_J(p)`.  Restriction to a `p`-dimensional parameter subspace groups exactly `2^{d-p}`
characters above each nonzero restricted character, so the multiplicity becomes `R/2^p`. -/
theorem code_restrict {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hpd : p ≤ d) (hdvd : 2 ^ d ∣ R) (hJ : J.Nonempty) (hd : 0 < d)
    (hs : 0 < satMult R d)
    {K P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hK : CodeAt J Es R d K)
    (hPK : P ≤ K) (hP : Module.finrank (ZMod 2) P = p) :
    CodeAt J Es R p P := by
  classical
  have hKrank : Module.finrank (ZMod 2) K = d := CodeAt.finrank_eq hJ hs hd hK
  -- an ordered basis of `P`, as a family of ambient vectors
  set bP := Module.finBasisOfFinrankEq (ZMod 2) P hP with hbP
  set v : Fin p → F2Vec (Fin t × ι × ι) := fun i => ((bP i : P) : F2Vec (Fin t × ι × ι)) with hvdef
  have hvind : LinearIndependent (ZMod 2) v :=
    bP.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have hvK : ∀ i, v i ∈ K := fun i => hPK (bP i).2
  have hspanv : Submodule.span (ZMod 2) (Set.range v) = P := by
    have h1 : Submodule.span (ZMod 2) (Set.range bP) = ⊤ := bP.span_eq
    have h2 := congrArg (Submodule.map P.subtype) h1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at h2
    exact h2
  -- extend it to an ordered basis of `K` and realize the extension as saturated advice
  obtain ⟨w, hw, hwK, hwv⟩ := exists_fin_extend hpd (le_of_eq hKrank.symm) v hvind hvK
  obtain ⟨A, hA, hrho⟩ := exists_satAdvice_rhoAdv_eq hJ hs hd hK w hwK hw
  have hMspan : Mspan J (satMult R d) A (lowSpace hpd) = P := by
    rw [Mspan_lowSpace_eq_span_rho, hrho, show (fun i : Fin p => w (Fin.castLE hpd i)) = v from
      funext hwv, hspanv]
  rw [← hMspan]
  exact code_prefix hpd hdvd hA

/-! ### §2, column and row dimensions -/

/-- **§2, column dimension**: in every critical block `c ∈ J` the column span of a member of
`C_J(d)` has dimension exactly `m_d`. (For a fixed `u`, independence of the right vectors makes
the matrix image the span of the left functionals whose characters evaluate to one; summing over
`u` activates every character.) This is `MGr.finrank_colSpaceAt`
(`Hardness.FourToOne.Inner.ColumnSpace`) at the fixed-mass parameters. -/
theorem finrank_colSpaceAt_code {t R d : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : CodeAt J Es R d K) :
    Module.finrank (ZMod 2) (colSpaceAt c K) = satMass R d :=
  MGr.finrank_colSpaceAt hc hK

/-- Transposition of a matrix of `𝔽₂^ι ⊗ 𝔽₂^ι`. -/
def transposeLin : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι) where
  toFun X := fun p => X (p.2, p.1)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp] theorem transposeLin_apply (X : F2Vec (ι × ι)) (p : ι × ι) :
    transposeLin X p = X (p.2, p.1) := rfl

theorem transposeLin_tensorOf (x y : F2Vec ι) :
    transposeLin (tensorOf x y) = tensorOf y x := by
  funext p
  simp [transposeLin, tensorOf, mul_comm]

/-- **§2, row space**: the row span `R_c(T)` of the critical block `c` of `T`, i.e. the column
span of the transposed matrices. -/
def rowSpaceAt {t : ℕ} (c : Fin t) (T : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Submodule (ZMod 2) (F2Vec ι →ₗ[ZMod 2] ZMod 2) :=
  colSpace ((T.map (unblock c)).map transposeLin)

/-- The canonical-form computation of `ColumnSpace.colSpace_lvec_range`, stated for an abstract
pair of families so that it can be used on both the column and the row side. -/
theorem iSup_imSpace_canonical {ℓ s : ℕ} (x y : ℕ × ℕ → F2Vec ι)
    (hx : ∀ S : Finset (ℕ × ℕ), S ⊆ lvecIndex ℓ s →
      LinearIndependent (ZMod 2) fun p : S => x (p : ℕ × ℕ)) :
    (⨆ u : F2Vec (Fin ℓ), imSpace (∑ p ∈ hadActive ℓ u ×ˢ Finset.range s,
        tensorOf (x p) (y p)))
      = Submodule.span (ZMod 2)
          ((fun p => funOfCoeff (y p)) '' (lvecIndex ℓ s : Set (ℕ × ℕ))) := by
  classical
  refine le_antisymm (iSup_le fun u => ?_) ?_
  · rw [imSpace_sum_tensorOf_finset _ x y (hx _ (hadActive_prod_subset ℓ s u))]
    exact Submodule.span_mono (Set.image_mono
      (by exact_mod_cast Finset.coe_subset.2 (hadActive_prod_subset ℓ s u)))
  · rw [Submodule.span_le]
    rintro z ⟨p, hp, rfl⟩
    have hp' : p ∈ lvecIndex ℓ s := hp
    rw [lvecIndex, Finset.mem_product, Finset.mem_range, Finset.mem_range] at hp'
    obtain ⟨u, hu⟩ := exists_Had_eq_one (ℓ := ℓ) (k := 2 ^ ℓ - p.1 - 1)
      (by have := Nat.one_le_two_pow (n := ℓ); omega)
      (by have := Nat.one_le_two_pow (n := ℓ); omega)
    have hmem : p ∈ hadActive ℓ u ×ˢ Finset.range s := by
      rw [Finset.mem_product, hadActive, Finset.mem_filter, Finset.mem_range, Finset.mem_range]
      exact ⟨⟨hp'.1, hu⟩, hp'.2⟩
    have hz : funOfCoeff (y p)
        ∈ imSpace (∑ p ∈ hadActive ℓ u ×ˢ Finset.range s, tensorOf (x p) (y p)) := by
      rw [imSpace_sum_tensorOf_finset _ x y (hx _ (hadActive_prod_subset ℓ s u))]
      exact Submodule.subset_span ⟨p, hmem, rfl⟩
    exact le_iSup (fun u : F2Vec (Fin ℓ) =>
      imSpace (∑ p ∈ hadActive ℓ u ×ˢ Finset.range s, tensorOf (x p) (y p))) u hz

/-- The dimension of the canonical span, for an abstract pair of families. -/
theorem finrank_iSup_imSpace_canonical {ℓ s : ℕ} (x y : ℕ × ℕ → F2Vec ι)
    (hx : ∀ S : Finset (ℕ × ℕ), S ⊆ lvecIndex ℓ s →
      LinearIndependent (ZMod 2) fun p : S => x (p : ℕ × ℕ))
    (hy : LinearIndependent (ZMod 2)
      fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => y (p : ℕ × ℕ)) :
    Module.finrank (ZMod 2) ↥(⨆ u : F2Vec (Fin ℓ),
        imSpace (∑ p ∈ hadActive ℓ u ×ˢ Finset.range s, tensorOf (x p) (y p)))
      = (2 ^ ℓ - 1) * s := by
  classical
  have hind : LinearIndependent (ZMod 2)
      fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => funOfCoeff (y (p : ℕ × ℕ)) :=
    hy.map' (funOfCoeffLin (ι := ι)) (LinearMap.ker_eq_bot.2 funOfCoeffLin_injective)
  have hrange : ((fun p => funOfCoeff (y p)) '' (lvecIndex ℓ s : Set (ℕ × ℕ)))
      = Set.range fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => funOfCoeff (y (p : ℕ × ℕ)) := by
    ext z
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨⟨p, hp⟩, rfl⟩
    · rintro ⟨p, rfl⟩
      exact ⟨(p : ℕ × ℕ), p.2, rfl⟩
  rw [iSup_imSpace_canonical x y hx, hrange, finrank_span_eq_card hind, Fintype.card_coe,
    card_lvecIndex]

/-- The transposed critical block of `σ(𝒜)`, in canonical form. -/
theorem transposeLin_Lvec {ℓ s q : ℕ} (A : Fin q → F2Vec ι) (u : F2Vec (Fin ℓ)) :
    transposeLin (Lvec ℓ s A u)
      = ∑ p ∈ hadActive ℓ u ×ˢ Finset.range s,
          tensorOf (lvecRight s A p) (lvecLeft s A p) := by
  rw [Lvec_canonical ℓ s A u, map_sum]
  exact Finset.sum_congr rfl fun p _ => transposeLin_tensorOf _ _

/-- The row space of the critical block of `σ(𝒜)` is the span of the *left* functionals. -/
theorem rowSpaceAt_sigmaAdv {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) :
    rowSpaceAt c (sigmaAdv J s A)
      = ⨆ u : F2Vec (Fin ℓ), imSpace (transposeLin (Lvec ℓ s (A.vec c) u)) := by
  rw [rowSpaceAt, map_unblock_sigmaAdv hc, ← LinearMap.range_comp, colSpace_range]
  exact iSup_congr fun u => by rw [LinearMap.comp_apply, lvecLin_apply]

/-- **§2, row dimension**: in every critical block the row span of a member of `C_J(d)` has
dimension exactly `m_d`, by the same canonical-form computation with the roles of the left and
right families exchanged. -/
theorem finrank_rowSpaceAt_sigmaAdv {t ℓ s q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {A : MixedAdvice ι t ℓ q} (hA : IsSatAdvice ℓ s J Es A) :
    Module.finrank (ZMod 2) (rowSpaceAt c (sigmaAdv J s A)) = (2 ^ ℓ - 1) * s := by
  rw [rowSpaceAt_sigmaAdv hc]
  have hrw : (⨆ u : F2Vec (Fin ℓ), imSpace (transposeLin (Lvec ℓ s (A.vec c) u)))
      = ⨆ u : F2Vec (Fin ℓ), imSpace (∑ p ∈ hadActive ℓ u ×ˢ Finset.range s,
          tensorOf (lvecRight s (A.vec c) p) (lvecLeft s (A.vec c) p)) :=
    iSup_congr fun u => by rw [transposeLin_Lvec]
  rw [hrw]
  exact finrank_iSup_imSpace_canonical _ _
    (fun S hS => linearIndependent_lvecRight (hA.2 c hc) hS)
    (linearIndependent_lvecLeft (hA.2 c hc) (le_refl _))

/-- **§2, row dimension** for a member of `C_J(d)`. -/
theorem finrank_rowSpaceAt_code {t R d : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : CodeAt J Es R d K) :
    Module.finrank (ZMod 2) (rowSpaceAt c K) = satMass R d := by
  obtain ⟨A, hA, rfl⟩ := hK
  exact finrank_rowSpaceAt_sigmaAdv hc hA

/-! ### §2, the consequence: a raw prefix with a saturated image is saturated -/

/-- The image of a sum of pure tensors always lies in the span of the right functionals; no
independence is needed for this direction. -/
theorem imSpace_sum_le_span {κ : Type*} [DecidableEq κ] (S : Finset κ) (x y : κ → F2Vec ι) :
    imSpace (∑ m ∈ S, tensorOf (x m) (y m))
      ≤ Submodule.span (ZMod 2) ((fun m => funOfCoeff (y m)) '' (S : Set κ)) := by
  classical
  rintro z ⟨v, rfl⟩
  have hlin : bilinOfCoeff (∑ m ∈ S, tensorOf (x m) (y m))
      = ∑ m ∈ S, bilinOfCoeff (tensorOf (x m) (y m)) := by
    have h := map_sum (tensorEquivBilin (ι := ι)) (fun m : κ => tensorOf (x m) (y m)) S
    simpa only [tensorEquivBilin_apply] using h
  have hval : bilinOfCoeff (∑ m ∈ S, tensorOf (x m) (y m)) v
      = ∑ m ∈ S, funOfCoeff (x m) v • funOfCoeff (y m) := by
    rw [hlin, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun m _ => ?_
    refine LinearMap.ext fun w => ?_
    rw [bilinOfCoeff_tensorOf, LinearMap.smul_apply, smul_eq_mul]
  rw [hval]
  exact Submodule.sum_mem _ fun m hm =>
    Submodule.smul_mem _ _ (Submodule.subset_span ⟨m, hm, rfl⟩)

/-- The critical-block column space of `σ(𝒜)` is contained in the span of the right functionals
of `A_c`, for *any* (not necessarily saturated) advice sequence. -/
theorem colSpaceAt_sigmaAdv_le_span {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    colSpaceAt c (sigmaAdv J s A)
      ≤ Submodule.span (ZMod 2)
          ((fun p => funOfCoeff (lvecRight s (A.vec c) p)) '' (lvecIndex ℓ s : Set (ℕ × ℕ))) := by
  classical
  rw [colSpaceAt_sigmaAdv hc]
  refine iSup_le fun u => ?_
  rw [Lvec_canonical ℓ s (A.vec c) u]
  refine le_trans (imSpace_sum_le_span _ _ _) (Submodule.span_mono (Set.image_mono ?_))
  exact_mod_cast Finset.coe_subset.2 (hadActive_prod_subset ℓ s u)

/-- The critical-block row space of `σ(𝒜)` is contained in the span of the left functionals
of `A_c`, for *any* advice sequence. -/
theorem rowSpaceAt_sigmaAdv_le_span {t ℓ q : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    (s : ℕ) (A : MixedAdvice ι t ℓ q) :
    rowSpaceAt c (sigmaAdv J s A)
      ≤ Submodule.span (ZMod 2)
          ((fun p => funOfCoeff (lvecLeft s (A.vec c) p)) '' (lvecIndex ℓ s : Set (ℕ × ℕ))) := by
  classical
  rw [rowSpaceAt_sigmaAdv hc]
  refine iSup_le fun u => ?_
  rw [transposeLin_Lvec]
  refine le_trans (imSpace_sum_le_span _ _ _) (Submodule.span_mono (Set.image_mono ?_))
  exact_mod_cast Finset.coe_subset.2 (hadActive_prod_subset ℓ s u)

/-- A finite family spanning (at least) a space of its own cardinality is linearly independent. -/
theorem linearIndependent_of_le_finrank_span {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    [Module.Finite (ZMod 2) M] {κ : Type*} [Fintype κ] (f : κ → M)
    (W : Submodule (ZMod 2) M) (hW : W ≤ Submodule.span (ZMod 2) (Set.range f))
    (hcard : Fintype.card κ ≤ Module.finrank (ZMod 2) W) :
    LinearIndependent (ZMod 2) f := by
  rw [linearIndependent_iff_card_le_finrank_span]
  exact le_trans hcard (Submodule.finrank_mono hW)

/-- The `(a,j) ↦ s·a + j` reindexing of the canonical index set, as a map out of
`Fin (s·(2^ℓ-1))`. -/
def lvecUnindex (s : ℕ) (m : ℕ) : ℕ × ℕ := (m / s, m % s)

theorem lvecUnindex_mem {ℓ s : ℕ} (hs : 0 < s) {m : ℕ} (hm : m < s * (2 ^ ℓ - 1)) :
    lvecUnindex s m ∈ lvecIndex ℓ s := by
  rw [lvecIndex, Finset.mem_product, Finset.mem_range, Finset.mem_range]
  refine ⟨?_, Nat.mod_lt _ hs⟩
  exact Nat.div_lt_of_lt_mul hm

theorem lvecLeft_unindex {q s : ℕ} (A : Fin q → F2Vec ι) (m : ℕ) :
    lvecLeft s A (lvecUnindex s m) = advEntry A (2 * m) := by
  have h : 2 * s * (m / s) + 2 * (m % s) = 2 * m := by
    have h0 := Nat.div_add_mod m s
    rw [mul_assoc]
    omega
  rw [lvecLeft, lvecUnindex]
  exact congrArg _ h

theorem lvecRight_unindex {q s : ℕ} (A : Fin q → F2Vec ι) (m : ℕ) :
    lvecRight s A (lvecUnindex s m) = advEntry A (2 * m + 1) := by
  have h : 2 * s * (m / s) + 2 * (m % s) + 1 = 2 * m + 1 := by
    have h0 := Nat.div_add_mod m s
    rw [mul_assoc]
    omega
  rw [lvecRight, lvecUnindex]
  exact congrArg _ h

/-- The canonical-index family and the `IsSaturated` family are the same family, reindexed. -/
theorem isSaturated_of_linearIndependent_canonical {ℓ s q : ℕ} (hs : 0 < s)
    {A : Fin q → F2Vec ι}
    (hleft : LinearIndependent (ZMod 2)
      fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => lvecLeft s A (p : ℕ × ℕ))
    (hright : LinearIndependent (ZMod 2)
      fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => lvecRight s A (p : ℕ × ℕ)) :
    IsSaturated ℓ s A := by
  classical
  set g : Fin (s * (2 ^ ℓ - 1)) → (lvecIndex ℓ s : Finset (ℕ × ℕ)) :=
    fun m => ⟨lvecUnindex s (m : ℕ), lvecUnindex_mem hs m.2⟩ with hg
  have hginj : Function.Injective g := by
    intro a b hab
    have h : lvecUnindex s (a : ℕ) = lvecUnindex s (b : ℕ) := by
      simpa [hg] using congrArg Subtype.val hab
    have h1 : (a : ℕ) / s = (b : ℕ) / s := congrArg Prod.fst h
    have h2 : (a : ℕ) % s = (b : ℕ) % s := congrArg Prod.snd h
    have ha := Nat.div_add_mod (a : ℕ) s
    have hb := Nat.div_add_mod (b : ℕ) s
    rw [h1, h2] at ha
    exact Fin.ext (by omega)
  constructor
  · have hfun : ((fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => lvecLeft s A (p : ℕ × ℕ)) ∘ g)
        = fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ)) := by
      funext m
      simpa [hg] using lvecLeft_unindex A (m : ℕ)
    rw [← hfun]
    exact hleft.comp g hginj
  · have hfun : ((fun p : (lvecIndex ℓ s : Finset (ℕ × ℕ)) => lvecRight s A (p : ℕ × ℕ)) ∘ g)
        = fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry A (2 * (m : ℕ) + 1) := by
      funext m
      simpa [hg] using lvecRight_unindex A (m : ℕ)
    rw [← hfun]
    exact hright.comp g hginj

/-- **§2, row dimension** for a vertex of the mixed-type Grassmann graph. -/
theorem MGr.finrank_rowSpaceAt {t ℓ s : ℕ} {J : Finset (Fin t)} {c : Fin t} (hc : c ∈ J)
    {Es : Fin t → Finset ι} {L : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hL : MGr J Es ℓ s L) :
    Module.finrank (ZMod 2) (rowSpaceAt c L) = (2 ^ ℓ - 1) * s := by
  obtain ⟨A, hA, rfl⟩ := hL
  exact finrank_rowSpaceAt_sigmaAdv hc hA

/-- **§2, the consequence**: if raw level-`p` advice has image equal to a known saturated
level-`p` code, then its critical advice is already saturated.

Its `m_p` right vectors span a space containing the `m_p`-dimensional column span of the code
(`MGr.finrank_colSpaceAt`), so they are a basis; the analogous argument on the row side handles
the left vectors. This is what lets the raw estimate of §4(a) survive averaging over all
representations of the prefix span in §4(b).

It is stated for a general multiplicity `s`; `isSatAdvice_of_sigmaAdv_eq_code` is the case
`s = satMult R p`. -/
theorem isSatAdvice_of_sigmaAdv_MGr {t p s : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t p (advLength p s)} (hA : IsAdvice J Es A)
    (hcode : MGr J Es p s (sigmaAdv J s A)) :
    IsSatAdvice p s J Es A := by
  classical
  rcases Nat.eq_zero_or_pos s with rfl | hs
  · exact ⟨hA, fun c _ => isSaturated_of_mult_zero _⟩
  refine ⟨hA, fun c hc => ?_⟩
  have hcardIdx :
      Fintype.card (lvecIndex p s : Finset (ℕ × ℕ)) = (2 ^ p - 1) * s := by
    rw [Fintype.card_coe, card_lvecIndex]
  have hcol : Module.finrank (ZMod 2)
      (colSpaceAt c (sigmaAdv J s A)) = (2 ^ p - 1) * s :=
    MGr.finrank_colSpaceAt hc hcode
  have hrow : Module.finrank (ZMod 2)
      (rowSpaceAt c (sigmaAdv J s A)) = (2 ^ p - 1) * s :=
    MGr.finrank_rowSpaceAt hc hcode
  have himg : ∀ f : ℕ × ℕ → F2Vec ι,
      ((fun q => funOfCoeff (f q)) '' (lvecIndex p s : Set (ℕ × ℕ)))
        = Set.range fun q : (lvecIndex p s : Finset (ℕ × ℕ)) =>
            funOfCoeff (f (q : ℕ × ℕ)) := by
    intro f
    ext z
    constructor
    · rintro ⟨q, hq, rfl⟩
      exact ⟨⟨q, hq⟩, rfl⟩
    · rintro ⟨q, rfl⟩
      exact ⟨(q : ℕ × ℕ), q.2, rfl⟩
  have hrightFun : LinearIndependent (ZMod 2)
      fun q : (lvecIndex p s : Finset (ℕ × ℕ)) =>
        funOfCoeff (lvecRight s (A.vec c) (q : ℕ × ℕ)) := by
    refine linearIndependent_of_le_finrank_span _
      (colSpaceAt c (sigmaAdv J s A)) ?_ ?_
    · rw [← himg]
      exact colSpaceAt_sigmaAdv_le_span hc s A
    · rw [hcol, hcardIdx]
  have hleftFun : LinearIndependent (ZMod 2)
      fun q : (lvecIndex p s : Finset (ℕ × ℕ)) =>
        funOfCoeff (lvecLeft s (A.vec c) (q : ℕ × ℕ)) := by
    refine linearIndependent_of_le_finrank_span _
      (rowSpaceAt c (sigmaAdv J s A)) ?_ ?_
    · rw [← himg]
      exact rowSpaceAt_sigmaAdv_le_span hc s A
    · rw [hrow, hcardIdx]
  refine isSaturated_of_linearIndependent_canonical hs ?_ ?_
  · exact hleftFun.of_comp (funOfCoeffLin (ι := ι))
  · exact hrightFun.of_comp (funOfCoeffLin (ι := ι))


/-- **§2, the consequence**, at the fixed-mass parameters. -/
theorem isSatAdvice_of_sigmaAdv_eq_code {t p R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {A : MixedAdvice ι t p (advLength p (satMult R p))} (hA : IsAdvice J Es A)
    (hcode : CodeAt J Es R p (sigmaAdv J (satMult R p) A)) :
    IsSatAdvice p (satMult R p) J Es A :=
  isSatAdvice_of_sigmaAdv_MGr hA hcode

/-! ## §3: orbit regularity -/

/-- **§3**: an ambient linear automorphism *preserves the mixed-code families* when it maps every
level-`e` code to a level-`e` code. -/
def PreservesCodes {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R : ℕ)
    (g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) : Prop :=
  ∀ (e : ℕ) (K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))),
    CodeAt J Es R e K → CodeAt J Es R e (K.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] _))

/-- **§3, Lemma 3.1, the noncritical shear.** After the critical blocks have been matched by
invertible left and right maps, the noncritical components still have to be transported. Choose an
anchor critical block `c₀`; on its image define the linear map `θ` to the noncritical blocks equal
to the difference between the desired and the current noncritical parameter maps, and add it as a
shear.

`shearEquiv c₀ θ hθ : Z ↦ Z + θ (unblock c₀ Z)` is a linear automorphism. It is block
triangular: `hθ` says `θ` does not feed back into the anchor block, so `Z ↦ Z - θ (unblock c₀ Z)`
is a two-sided inverse. -/
def shearEquiv {t : ℕ} (c₀ : Fin t) (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))
    (hθ : ∀ X, unblock c₀ (θ X) = 0) :
    F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι) where
  toFun Z := Z + θ (unblock c₀ Z)
  map_add' Z W := by
    simp only [map_add]
    abel
  map_smul' c Z := by
    simp only [map_smul, RingHom.id_apply, smul_add]
  invFun Z := Z - θ (unblock c₀ Z)
  left_inv Z := by
    have h : unblock c₀ (Z + θ (unblock c₀ Z)) = unblock c₀ Z := by
      rw [map_add, hθ, add_zero]
    simp only [h]
    abel
  right_inv Z := by
    have h : unblock c₀ (Z - θ (unblock c₀ Z)) = unblock c₀ Z := by
      rw [map_sub, hθ, sub_zero]
    simp only [h]
    abel

@[simp] theorem shearEquiv_apply {t : ℕ} (c₀ : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (hθ : ∀ X, unblock c₀ (θ X) = 0)
    (Z : F2Vec (Fin t × ι × ι)) : shearEquiv c₀ θ hθ Z = Z + θ (unblock c₀ Z) := rfl

/-- **§3, Lemma 3.1, the shear fixes the prefix pointwise.**  In the proof of Lemma 3.1 the map
`θ` is the difference between the desired and the current noncritical parameter maps, which
vanishes on the common first `p` parameter vectors — i.e. exactly on the anchor block of `P`. -/
theorem shearEquiv_eq_self {t : ℕ} (c₀ : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (hθ : ∀ X, unblock c₀ (θ X) = 0)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hfix : ∀ z ∈ P, θ (unblock c₀ z) = 0) {z : F2Vec (Fin t × ι × ι)} (hz : z ∈ P) :
    shearEquiv c₀ θ hθ z = z := by
  rw [shearEquiv_apply, hfix z hz, add_zero]

/-- A lift of `g` to advice transports every parameter span by `g`. -/
theorem Mspan_of_Mvec_eq {t d q : ℕ} {J : Finset (Fin t)} {s : ℕ}
    {A B : MixedAdvice ι t d q} {g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι)}
    (h : ∀ u, Mvec J s B u = g (Mvec J s A u)) (U : Submodule (ZMod 2) (F2Vec (Fin d))) :
    Mspan J s B U
      = (Mspan J s A U).map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) := by
  ext z
  simp only [Mspan, Submodule.mem_map]
  constructor
  · rintro ⟨u, hu, rfl⟩
    exact ⟨Mvec J s A u, ⟨u, hu, mvecLin_apply _ _ _ _⟩,
      by rw [mvecLin_apply, h u]; rfl⟩
  · rintro ⟨y, ⟨u, hu, rfl⟩, rfl⟩
    exact ⟨u, hu, by rw [mvecLin_apply, mvecLin_apply, h u]; rfl⟩

theorem sigmaAdv_of_Mvec_eq {t d q : ℕ} {J : Finset (Fin t)} {s : ℕ}
    {A B : MixedAdvice ι t d q} {g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι)}
    (h : ∀ u, Mvec J s B u = g (Mvec J s A u)) :
    sigmaAdv J s B
      = (sigmaAdv J s A).map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) := by
  rw [sigmaAdv_eq_Mspan_top, sigmaAdv_eq_Mspan_top, Mspan_of_Mvec_eq h]

/-! ### §3, Lemma 3.1: the tensor action `X ↦ L X Rᵀ` -/

/-- Two linear maps out of `𝔽₂^κ` agreeing on the standard basis are equal. -/
theorem linearMap_ext_stdBasis {κ : Type*} [Fintype κ] [DecidableEq κ] {M : Type*}
    [AddCommGroup M] [Module (ZMod 2) M] {f g : F2Vec κ →ₗ[ZMod 2] M}
    (h : ∀ i, f (stdBasis i) = g (stdBasis i)) : f = g := by
  refine LinearMap.ext fun x => ?_
  calc f x = f (∑ b : κ, x b • stdBasis b) := by rw [← eq_sum_smul_stdBasis]
    _ = ∑ b : κ, x b • f (stdBasis b) := by
        rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
    _ = ∑ b : κ, x b • g (stdBasis b) := Finset.sum_congr rfl fun i _ => by rw [h i]
    _ = g (∑ b : κ, x b • stdBasis b) := by
        rw [map_sum]; exact (Finset.sum_congr rfl fun i _ => map_smul _ _ _).symm
    _ = g x := by rw [← eq_sum_smul_stdBasis]

/-- The standard basis vector of `F2Vec (ι × ι)` is the pure tensor of the two factors. -/
theorem stdBasis_prod (q : ι × ι) :
    (stdBasis q : F2Vec (ι × ι)) = tensorOf (stdBasis q.1) (stdBasis q.2) := by
  rw [tensorOf_stdBasis]
  rfl

/-- **§3, Lemma 3.1**: the tensor action `X ↦ L X Rᵀ` of a pair of linear maps of `𝔽₂^ι` on the
matrix space `F2Vec (ι × ι)`.  It is determined by `x ⊗ y ↦ L x ⊗ R y`. -/
def tensorAct (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) :
    F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι) :=
  ∑ q : ι × ι, (LinearMap.proj q : F2Vec (ι × ι) →ₗ[ZMod 2] ZMod 2).smulRight
    (tensorOf (L (stdBasis q.1)) (R (stdBasis q.2)))

theorem tensorAct_apply (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (X : F2Vec (ι × ι)) :
    tensorAct L R X = ∑ q : ι × ι, X q • tensorOf (L (stdBasis q.1)) (R (stdBasis q.2)) := by
  simp [tensorAct, LinearMap.sum_apply]

theorem tensorAct_tensorOf (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (x y : F2Vec ι) :
    tensorAct L R (tensorOf x y) = tensorOf (L x) (R y) := by
  have hx : L x = ∑ i : ι, x i • L (stdBasis i) := by
    calc L x = L (∑ i : ι, x i • stdBasis i) := by rw [← eq_sum_smul_stdBasis]
      _ = ∑ i : ι, x i • L (stdBasis i) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun i _ => map_smul _ _ _
  have hy : R y = ∑ j : ι, y j • R (stdBasis j) := by
    calc R y = R (∑ j : ι, y j • stdBasis j) := by rw [← eq_sum_smul_stdBasis]
      _ = ∑ j : ι, y j • R (stdBasis j) := by
          rw [map_sum]; exact Finset.sum_congr rfl fun j _ => map_smul _ _ _
  have key : tensorMap (L x) (R y)
      = ∑ i : ι, ∑ j : ι, (x i * y j) • tensorOf (L (stdBasis i)) (R (stdBasis j)) := by
    rw [Finset.sum_comm, hx, hy, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_sum, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, LinearMap.smul_apply, smul_smul, mul_comm (y j) (x i)]
    rfl
  rw [tensorAct_apply, Fintype.sum_prod_type,
    show tensorOf (L x) (R y) = tensorMap (L x) (R y) from rfl, key]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => rfl

theorem tensorAct_comp (L R L' R' : F2Vec ι →ₗ[ZMod 2] F2Vec ι) :
    (tensorAct L R).comp (tensorAct L' R') = tensorAct (L.comp L') (R.comp R') := by
  refine linearMap_ext_stdBasis fun q => ?_
  rw [LinearMap.comp_apply, stdBasis_prod, tensorAct_tensorOf, tensorAct_tensorOf,
    tensorAct_tensorOf]
  rfl

theorem tensorAct_id :
    tensorAct (LinearMap.id : F2Vec ι →ₗ[ZMod 2] F2Vec ι) LinearMap.id = LinearMap.id := by
  refine linearMap_ext_stdBasis fun q => ?_
  rw [stdBasis_prod, tensorAct_tensorOf]
  rfl

/-- The tensor action of a pair of linear **equivalences**, as an equivalence. -/
def tensorActEquiv (L R : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι) :
    F2Vec (ι × ι) ≃ₗ[ZMod 2] F2Vec (ι × ι) :=
  LinearEquiv.ofLinear (tensorAct (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R)
    (tensorAct (L.symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R.symm)
    (by
      rw [tensorAct_comp]
      rw [show (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι).comp (L.symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          = LinearMap.id from by ext x; simp,
        show (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι).comp (R.symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          = LinearMap.id from by ext x; simp]
      exact tensorAct_id)
    (by
      rw [tensorAct_comp]
      rw [show (L.symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι).comp (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          = LinearMap.id from by ext x; simp,
        show (R.symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι).comp (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι)
          = LinearMap.id from by ext x; simp]
      exact tensorAct_id)

@[simp] theorem tensorActEquiv_apply (L R : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι) (X : F2Vec (ι × ι)) :
    tensorActEquiv L R X = tensorAct (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R X := rfl

@[simp] theorem tensorActEquiv_toLinearMap (L R : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι) :
    (tensorActEquiv L R : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))
      = tensorAct (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R := rfl

theorem tensorAct_mem_coordSubspace {S : Finset ι} {L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι}
    (hL : ∀ x ∈ coordSubspace S, L x ∈ coordSubspace S)
    (hR : ∀ x ∈ coordSubspace S, R x ∈ coordSubspace S)
    {X : F2Vec (ι × ι)} (hX : X ∈ coordSubspace (S ×ˢ S)) :
    tensorAct L R X ∈ coordSubspace (S ×ˢ S) := by
  rw [tensorAct_apply]
  refine Submodule.sum_mem _ fun q _ => ?_
  by_cases hq : q ∈ S ×ˢ S
  · rw [Finset.mem_product] at hq
    exact Submodule.smul_mem _ _ (tensorOf_mem_coordSubspace
      (hL _ (stdBasis_mem_coordSubspace hq.1)) (hR _ (stdBasis_mem_coordSubspace hq.2)))
  · rw [mem_coordSubspace_iff] at hX
    rw [hX q hq, zero_smul]
    exact Submodule.zero_mem _

/-! ### §3, Lemma 3.1: block decomposition of the ambient space -/

/-- The ambient space is the direct sum of its blocks. -/
theorem sum_block_unblock {t : ℕ} (Z : F2Vec (Fin t × ι × ι)) :
    ∑ j : Fin t, block j (unblock j Z) = Z := by
  funext p
  rw [Finset.sum_apply, Finset.sum_eq_single p.1]
  · simp
  · intro j _ hj
    rw [block_apply, if_neg (Ne.symm hj)]
  · intro h; exact absurd (Finset.mem_univ p.1) h

/-- A vector with no critical component is the sum of its noncritical blocks. -/
theorem sum_block_unblock_of_crit {t : ℕ} {J : Finset (Fin t)} {Z : F2Vec (Fin t × ι × ι)}
    (h : ∀ c ∈ J, unblock c Z = 0) : ∑ j ∈ Jᶜ, block j (unblock j Z) = Z := by
  have hsum := Finset.sum_add_sum_compl J (fun j => block j (unblock j Z))
  have hz : ∑ j ∈ J, block j (unblock j Z) = 0 :=
    Finset.sum_eq_zero fun c hc => by rw [h c hc, map_zero]
  rw [hz, zero_add, sum_block_unblock] at hsum
  exact hsum

/-- The noncritical block of `Mvec_J(𝒜, u)` is `∑_b u_b a^{(j,b)}`. -/
theorem unblock_Mvec_noncrit {t ℓ q : ℕ} {J : Finset (Fin t)} {j : Fin t} (hj : j ∉ J) (s : ℕ)
    (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    unblock j (Mvec J s A u) = ∑ b : Fin ℓ, u b • A.tensor j b := by
  classical
  rw [Mvec, map_add, map_sum, map_sum]
  have h₁ : ∑ c ∈ J, unblock j (block c (Lvec ℓ s (A.vec c) u)) = 0 :=
    Finset.sum_eq_zero fun c hc =>
      unblock_block_of_ne (fun h => hj (by rw [h]; exact hc)) _
  have h₂ : ∑ k ∈ Jᶜ, unblock j (block k (∑ b : Fin ℓ, u b • A.tensor k b))
      = ∑ b : Fin ℓ, u b • A.tensor j b := by
    rw [Finset.sum_eq_single j]
    · exact unblock_block_self j _
    · intro k _ hk; exact unblock_block_of_ne (Ne.symm hk) _
    · intro h; exact absurd (Finset.mem_compl.2 hj) h
  rw [h₁, h₂, zero_add]

/-! ### §3, Lemma 3.1: matching two independent families by an invertible map -/

/-- **§3, Lemma 3.1**: two linearly independent families of the same length inside a coordinate
subspace are carried to one another by an invertible ambient map preserving that subspace (the
invertible left/right maps of the proof of Lemma 3.1).  Both families are extended to bases of
`𝔽₂^S` and then to bases of the whole space; the basis-to-basis map is the required one. -/
theorem exists_linearEquiv_of_families {S : Finset ι} {m : ℕ}
    (v₁ v₂ : Fin m → F2Vec ι) (h₁ : LinearIndependent (ZMod 2) v₁)
    (h₂ : LinearIndependent (ZMod 2) v₂)
    (hv₁ : ∀ i, v₁ i ∈ coordSubspace S) (hv₂ : ∀ i, v₂ i ∈ coordSubspace S) :
    ∃ L : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι,
      (∀ x ∈ coordSubspace S, L x ∈ coordSubspace S) ∧
        (∀ x ∈ coordSubspace S, L.symm x ∈ coordSubspace S) ∧
        ∀ i, L (v₁ i) = v₂ i := by
  classical
  set N := Fintype.card ι with hNdef
  have hrankS : Module.finrank (ZMod 2) (coordSubspace S) = S.card := finrank_coordSubspace S
  have hrankAll : Module.finrank (ZMod 2) (F2Vec ι) = N := by
    rw [hNdef, Module.finrank_fintype_fun_eq_card]
  have hSN : S.card ≤ N := by
    rw [hNdef, ← Finset.card_univ]
    exact Finset.card_le_card (Finset.subset_univ S)
  -- the common length is at most `dim 𝔽₂^S`
  have hmS : m ≤ S.card := by
    have hle : Submodule.span (ZMod 2) (Set.range v₁) ≤ coordSubspace S :=
      Submodule.span_le.2 (by rintro z ⟨i, rfl⟩; exact hv₁ i)
    have := Submodule.finrank_mono (R := ZMod 2) hle
    rwa [finrank_span_eq_card h₁, Fintype.card_fin, hrankS] at this
  -- extend both families to bases of `𝔽₂^S`, then to bases of the whole space
  obtain ⟨w₁, hw₁, hw₁S, hw₁v⟩ := exists_fin_extend hmS (le_of_eq hrankS.symm) v₁ h₁ hv₁
  obtain ⟨w₂, hw₂, hw₂S, hw₂v⟩ := exists_fin_extend hmS (le_of_eq hrankS.symm) v₂ h₂ hv₂
  have htop : Module.finrank (ZMod 2) (⊤ : Submodule (ZMod 2) (F2Vec ι)) = N := by
    rw [finrank_top, hrankAll]
  obtain ⟨W₁, hW₁, -, hW₁w⟩ :=
    exists_fin_extend (W := (⊤ : Submodule (ZMod 2) (F2Vec ι))) hSN (le_of_eq htop.symm) w₁ hw₁
      (fun _ => Submodule.mem_top)
  obtain ⟨W₂, hW₂, -, hW₂w⟩ :=
    exists_fin_extend (W := (⊤ : Submodule (ZMod 2) (F2Vec ι))) hSN (le_of_eq htop.symm) w₂ hw₂
      (fun _ => Submodule.mem_top)
  have hspanW : ∀ {W : Fin N → F2Vec ι}, LinearIndependent (ZMod 2) W →
      (⊤ : Submodule (ZMod 2) (F2Vec ι)) ≤ Submodule.span (ZMod 2) (Set.range W) := by
    intro W hW
    refine le_of_eq (Submodule.eq_top_of_finrank_eq ?_).symm
    rw [finrank_span_eq_card hW, Fintype.card_fin, hrankAll]
  set b₁ : Module.Basis (Fin N) (ZMod 2) (F2Vec ι) := Module.Basis.mk hW₁ (hspanW hW₁) with hb₁
  set b₂ : Module.Basis (Fin N) (ZMod 2) (F2Vec ι) := Module.Basis.mk hW₂ (hspanW hW₂) with hb₂
  have hb₁c : ∀ k, b₁ k = W₁ k := fun k => by rw [hb₁, Module.Basis.mk_apply]
  have hb₂c : ∀ k, b₂ k = W₂ k := fun k => by rw [hb₂, Module.Basis.mk_apply]
  set L := b₁.equiv b₂ (Equiv.refl (Fin N)) with hLdef
  have hLb : ∀ k, L (W₁ k) = W₂ k := by
    intro k
    rw [hLdef, ← hb₁c, ← hb₂c, Module.Basis.equiv_apply]
    rfl
  have hLw : ∀ k, L (w₁ k) = w₂ k := by
    intro k; rw [← hW₁w k, hLb, hW₂w k]
  have hcs₁ : coordSubspace S = Submodule.span (ZMod 2) (Set.range w₁) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (by rintro z ⟨k, rfl⟩; exact hw₁S k)) ?_).symm
    rw [finrank_span_eq_card hw₁, Fintype.card_fin, hrankS]
  have hcs₂ : coordSubspace S = Submodule.span (ZMod 2) (Set.range w₂) := by
    refine (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.2 (by rintro z ⟨k, rfl⟩; exact hw₂S k)) ?_).symm
    rw [finrank_span_eq_card hw₂, Fintype.card_fin, hrankS]
  have hmap : Submodule.map (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (coordSubspace S)
      = coordSubspace S := by
    conv_lhs => rw [hcs₁]
    rw [Submodule.map_span, ← Set.range_comp,
      show ((L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) ∘ w₁) = w₂ from funext hLw, ← hcs₂]
  refine ⟨L, ?_, ?_, ?_⟩
  · intro x hx
    rw [← hmap]
    exact Submodule.mem_map_of_mem hx
  · intro x hx
    rw [← hmap] at hx
    obtain ⟨y, hy, hxy⟩ := hx
    have : L.symm x = y := by rw [← hxy]; exact L.symm_apply_apply y
    rw [this]; exact hy
  · intro i
    rw [← hw₁v i, hLw, hw₂v i]

/-! ### §3, Lemma 3.1: the blockwise ambient action -/

/-- A family of blockwise linear maps, acting on the ambient space. -/
def blockActLin {t : ℕ} (τ : Fin t → (F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) :
    F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
  ∑ j : Fin t, (block j).comp ((τ j).comp (unblock j))

theorem blockActLin_apply {t : ℕ} (τ : Fin t → (F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
    (Z : F2Vec (Fin t × ι × ι)) :
    blockActLin τ Z = ∑ j : Fin t, block j (τ j (unblock j Z)) := by
  simp [blockActLin, LinearMap.sum_apply]

theorem unblock_blockActLin {t : ℕ} (τ : Fin t → (F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
    (k : Fin t) (Z : F2Vec (Fin t × ι × ι)) :
    unblock k (blockActLin τ Z) = τ k (unblock k Z) := by
  rw [blockActLin_apply, map_sum, Finset.sum_eq_single k]
  · exact unblock_block_self k _
  · intro j _ hj; exact unblock_block_of_ne (Ne.symm hj) _
  · intro h; exact absurd (Finset.mem_univ k) h

/-- A family of blockwise linear **equivalences**, acting on the ambient space. -/
def blockAct {t : ℕ} (τ : Fin t → (F2Vec (ι × ι) ≃ₗ[ZMod 2] F2Vec (ι × ι))) :
    F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
  { blockActLin (fun j => (τ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) with
    invFun := blockActLin (fun j => ((τ j).symm : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
    left_inv := by
      intro Z
      show blockActLin (fun j => ((τ j).symm : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
        (blockActLin (fun j => (τ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) Z) = Z
      rw [blockActLin_apply]
      rw [show (fun j : Fin t => block j (((τ j).symm : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))
            (unblock j (blockActLin (fun j => (τ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) Z))))
          = fun j : Fin t => block j (unblock j Z) from
        funext fun j => by rw [unblock_blockActLin]; simp]
      exact sum_block_unblock Z
    right_inv := by
      intro Z
      show blockActLin (fun j => (τ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι)))
        (blockActLin (fun j => ((τ j).symm : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) Z) = Z
      rw [blockActLin_apply]
      rw [show (fun j : Fin t => block j ((τ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))
            (unblock j (blockActLin
              (fun j => ((τ j).symm : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) Z))))
          = fun j : Fin t => block j (unblock j Z) from
        funext fun j => by rw [unblock_blockActLin]; simp]
      exact sum_block_unblock Z }

@[simp] theorem blockAct_apply {t : ℕ} (τ : Fin t → (F2Vec (ι × ι) ≃ₗ[ZMod 2] F2Vec (ι × ι)))
    (Z : F2Vec (Fin t × ι × ι)) :
    blockAct τ Z = blockActLin (fun j => (τ j : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (ι × ι))) Z := rfl

/-! ### §3, Lemma 3.1: the twist of a critical advice family -/

/-- The parity twist of a critical advice family: `L` on the even (left) entries, `R` on the odd
(right) ones.  This is the advice-level form of the tensor action `X ↦ L X Rᵀ`. -/
def twistVec (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) {q : ℕ} (V : Fin q → F2Vec ι) :
    Fin q → F2Vec ι :=
  fun m => if (m : ℕ) % 2 = 0 then L (V m) else R (V m)

theorem advEntry_twistVec (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) {q : ℕ} (V : Fin q → F2Vec ι)
    (m : ℕ) :
    advEntry (twistVec L R V) m
      = if m % 2 = 0 then L (advEntry V m) else R (advEntry V m) := by
  unfold advEntry twistVec
  by_cases h : m < q
  · rw [dif_pos h, dif_pos h]
  · rw [dif_neg h, dif_neg h]
    by_cases he : m % 2 = 0 <;> simp [he]

theorem advEntry_twistVec_even (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) {q : ℕ} (V : Fin q → F2Vec ι)
    (k : ℕ) : advEntry (twistVec L R V) (2 * k) = L (advEntry V (2 * k)) := by
  rw [advEntry_twistVec, if_pos (by omega)]

theorem advEntry_twistVec_odd (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) {q : ℕ} (V : Fin q → F2Vec ι)
    (k : ℕ) : advEntry (twistVec L R V) (2 * k + 1) = R (advEntry V (2 * k + 1)) := by
  rw [advEntry_twistVec, if_neg (by omega)]

theorem lvecBlock_twistVec (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (s : ℕ) {q : ℕ}
    (V : Fin q → F2Vec ι) (i : ℕ) :
    lvecBlock s (twistVec L R V) i = tensorAct L R (lvecBlock s V i) := by
  rw [lvecBlock, lvecBlock, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [tensorAct_tensorOf,
    show 2 * s * i + 2 * j = 2 * (s * i + j) from by ring,
    advEntry_twistVec_even, advEntry_twistVec_odd]

theorem Lvec_twistVec (L R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (ℓ s : ℕ) {q : ℕ}
    (V : Fin q → F2Vec ι) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s (twistVec L R V) u = tensorAct L R (Lvec ℓ s V u) := by
  rw [Lvec, Lvec, map_sum]
  exact Finset.sum_congr rfl fun i _ => by rw [map_smul, lvecBlock_twistVec]

theorem isSaturated_twistVec {L R : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι} {ℓ s q : ℕ}
    {V : Fin q → F2Vec ι} (hV : IsSaturated ℓ s V) :
    IsSaturated ℓ s (twistVec (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R V) := by
  constructor
  · have h : (fun m : Fin (s * (2 ^ ℓ - 1)) =>
        advEntry (twistVec (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R V) (2 * (m : ℕ)))
        = (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) ∘
          fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry V (2 * (m : ℕ)) :=
      funext fun m => advEntry_twistVec_even _ _ _ _
    rw [h]
    exact hV.1.map' _ (LinearEquiv.ker (L : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι))
  · have h : (fun m : Fin (s * (2 ^ ℓ - 1)) =>
        advEntry (twistVec (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R V) (2 * (m : ℕ) + 1))
        = (R : F2Vec ι →ₗ[ZMod 2] F2Vec ι) ∘
          fun m : Fin (s * (2 ^ ℓ - 1)) => advEntry V (2 * (m : ℕ) + 1) :=
      funext fun m => advEntry_twistVec_odd _ _ _ _
    rw [h]
    exact hV.2.map' _ (LinearEquiv.ker (R : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι))

/-- Expanding a linear map along the standard basis of the parameter space. -/
theorem sum_smul_apply_stdBasis {ℓ : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (F : F2Vec (Fin ℓ) →ₗ[ZMod 2] M) (u : F2Vec (Fin ℓ)) :
    ∑ b : Fin ℓ, u b • F (stdBasis b) = F u := by
  calc ∑ b : Fin ℓ, u b • F (stdBasis b) = F (∑ b : Fin ℓ, u b • stdBasis b) := by
        rw [map_sum]; exact (Finset.sum_congr rfl fun b _ => map_smul _ _ _).symm
    _ = F u := by rw [← eq_sum_smul_stdBasis]

theorem sum_smul_unblock_theta {t ℓ q : ℕ} (j : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (s : ℕ) (V : Fin q → F2Vec ι)
    (u : F2Vec (Fin ℓ)) :
    ∑ b : Fin ℓ, u b • unblock j (θ (Lvec ℓ s V (stdBasis b)))
      = unblock j (θ (Lvec ℓ s V u)) := by
  have h := sum_smul_apply_stdBasis ((unblock j).comp (θ.comp (lvecLin ℓ s V))) u
  simpa using h

/-! ### §3, Lemma 3.1: the advice-level lift -/

/-- The advice-level twist: apply the parity twist of Lemma 3.1 in every block. -/
def twistAdvice {t : ℕ} (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι)) {ℓ q : ℕ} :
    MixedAdvice ι t ℓ q ≃ MixedAdvice ι t ℓ q where
  toFun A := ⟨A.tensor, fun j => twistVec (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (R j) (A.vec j)⟩
  invFun A := ⟨A.tensor,
    fun j => twistVec ((L j).symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (R j).symm (A.vec j)⟩
  left_inv A := by
    refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
    simp only [twistVec]
    by_cases h : (m : ℕ) % 2 = 0 <;> simp [h]
  right_inv A := by
    refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
    simp only [twistVec]
    by_cases h : (m : ℕ) % 2 = 0 <;> simp [h]

@[simp] theorem twistAdvice_tensor {t : ℕ} (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι))
    {ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) : (twistAdvice L R A).tensor = A.tensor := rfl

@[simp] theorem twistAdvice_vec {t : ℕ} (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι))
    {ℓ q : ℕ} (A : MixedAdvice ι t ℓ q) (j : Fin t) :
    (twistAdvice L R A).vec j
      = twistVec (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (R j) (A.vec j) := rfl

/-- The advice-level shear along the anchor critical block `c₀`. -/
def shearAdvice {t : ℕ} (c₀ : Fin t) (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))
    (s : ℕ) {ℓ q : ℕ} : MixedAdvice ι t ℓ q ≃ MixedAdvice ι t ℓ q where
  toFun A := ⟨fun j b => A.tensor j b + unblock j (θ (Lvec ℓ s (A.vec c₀) (stdBasis b))), A.vec⟩
  invFun A := ⟨fun j b => A.tensor j b - unblock j (θ (Lvec ℓ s (A.vec c₀) (stdBasis b))), A.vec⟩
  left_inv A := MixedAdvice.ext (funext fun j => funext fun b => by simp) rfl
  right_inv A := MixedAdvice.ext (funext fun j => funext fun b => by simp) rfl

@[simp] theorem shearAdvice_tensor {t : ℕ} (c₀ : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (s : ℕ) {ℓ q : ℕ}
    (A : MixedAdvice ι t ℓ q) (j : Fin t) (b : Fin ℓ) :
    (shearAdvice c₀ θ s A).tensor j b
      = A.tensor j b + unblock j (θ (Lvec ℓ s (A.vec c₀) (stdBasis b))) := rfl

@[simp] theorem shearAdvice_vec {t : ℕ} (c₀ : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (s : ℕ) {ℓ q : ℕ}
    (A : MixedAdvice ι t ℓ q) : (shearAdvice c₀ θ s A).vec = A.vec := rfl

/-- **Lemma 3.1's advice lift** `Φ`: twist the critical frames, then shear the noncritical
generators along the anchor block. -/
def liftAdvice {t : ℕ} (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι)) (c₀ : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (s : ℕ) {ℓ q : ℕ} :
    MixedAdvice ι t ℓ q ≃ MixedAdvice ι t ℓ q :=
  (twistAdvice L R).trans (shearAdvice c₀ θ s)

/-- **Lemma 3.1's ambient map** `g`: the blockwise tensor action followed by the shear. -/
def liftAmbient {t : ℕ} (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι)) (c₀ : Fin t)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (hθ : ∀ X, unblock c₀ (θ X) = 0) :
    F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
  (blockAct fun j => tensorActEquiv (L j) (R j)).trans (shearEquiv c₀ θ hθ)

theorem blockAct_Mvec {t ℓ q : ℕ} {J : Finset (Fin t)} (s : ℕ)
    (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι))
    (hLnc : ∀ j ∉ J, (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id)
    (hRnc : ∀ j ∉ J, (R j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id)
    (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    (blockAct fun j => tensorActEquiv (L j) (R j)) (Mvec J s A u)
      = Mvec J s (twistAdvice L R A) u := by
  classical
  rw [blockAct_apply, blockActLin_apply]
  simp only [tensorActEquiv_toLinearMap]
  rw [← Finset.sum_add_sum_compl J
      (fun j : Fin t => block j (tensorAct (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (R j)
        (unblock j (Mvec J s A u))))]
  conv_rhs => rw [Mvec]
  congr 1
  · refine Finset.sum_congr rfl fun c hc => ?_
    rw [unblock_Mvec hc, ← Lvec_twistVec]
    rfl
  · refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_compl] at hj
    rw [unblock_Mvec_noncrit hj, hLnc j hj, hRnc j hj, tensorAct_id]
    rfl

theorem Mvec_shearAdvice {t ℓ q : ℕ} {J : Finset (Fin t)} {c₀ : Fin t} (hc₀ : c₀ ∈ J) (s : ℕ)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))
    (hθJ : ∀ (X : F2Vec (ι × ι)) (c : Fin t), c ∈ J → unblock c (θ X) = 0)
    (B : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    Mvec J s (shearAdvice c₀ θ s B) u = Mvec J s B u + θ (Lvec ℓ s (B.vec c₀) u) := by
  classical
  have hterm : ∀ j : Fin t, (∑ b : Fin ℓ, u b • (shearAdvice c₀ θ s B).tensor j b)
      = (∑ b : Fin ℓ, u b • B.tensor j b) + unblock j (θ (Lvec ℓ s (B.vec c₀) u)) := by
    intro j
    have hfun : (fun b : Fin ℓ => u b • (shearAdvice c₀ θ s B).tensor j b)
        = fun b : Fin ℓ => u b • B.tensor j b
            + u b • unblock j (θ (Lvec ℓ s (B.vec c₀) (stdBasis b))) := by
      funext b; rw [shearAdvice_tensor, smul_add]
    rw [hfun, Finset.sum_add_distrib, sum_smul_unblock_theta]
  have h2 : ∑ j ∈ Jᶜ, block j (∑ b : Fin ℓ, u b • (shearAdvice c₀ θ s B).tensor j b)
      = (∑ j ∈ Jᶜ, block j (∑ b : Fin ℓ, u b • B.tensor j b))
        + θ (Lvec ℓ s (B.vec c₀) u) := by
    have hfun : ∀ j ∈ Jᶜ, block j (∑ b : Fin ℓ, u b • (shearAdvice c₀ θ s B).tensor j b)
        = block j (∑ b : Fin ℓ, u b • B.tensor j b)
          + block j (unblock j (θ (Lvec ℓ s (B.vec c₀) u))) :=
      fun j _ => by rw [hterm j, map_add]
    rw [Finset.sum_congr rfl hfun, Finset.sum_add_distrib,
      sum_block_unblock_of_crit (fun c hc => hθJ _ c hc)]
  rw [Mvec, Mvec, shearAdvice_vec, h2]
  abel

/-- **Lemma 3.1's key identity**: the advice lift `Φ` lifts the ambient map `g`, i.e.
`Mvec_J(Φ𝒜, u) = g (Mvec_J(𝒜, u))` for every advice sequence and every parameter. -/
theorem Mvec_liftAdvice {t ℓ q : ℕ} {J : Finset (Fin t)} (s : ℕ)
    (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι)) {c₀ : Fin t} (hc₀ : c₀ ∈ J)
    (hLnc : ∀ j ∉ J, (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id)
    (hRnc : ∀ j ∉ J, (R j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id)
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) (hθ : ∀ X, unblock c₀ (θ X) = 0)
    (hθJ : ∀ (X : F2Vec (ι × ι)) (c : Fin t), c ∈ J → unblock c (θ X) = 0)
    (A : MixedAdvice ι t ℓ q) (u : F2Vec (Fin ℓ)) :
    Mvec J s (liftAdvice L R c₀ θ s A) u = liftAmbient L R c₀ θ hθ (Mvec J s A u) := by
  rw [liftAdvice, Equiv.trans_apply, Mvec_shearAdvice hc₀ s θ hθJ _ u, liftAmbient,
    LinearEquiv.trans_apply, shearEquiv_apply, blockAct_Mvec s L R hLnc hRnc A u,
    unblock_Mvec hc₀]

theorem twistVec_id {q : ℕ} (V : Fin q → F2Vec ι) :
    twistVec (LinearMap.id : F2Vec ι →ₗ[ZMod 2] F2Vec ι) LinearMap.id V = V := by
  funext m
  simp only [twistVec]
  by_cases h : (m : ℕ) % 2 = 0 <;> simp [h]

theorem twistVec_symm_twistVec (L R : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι) {q : ℕ}
    (V : Fin q → F2Vec ι) :
    twistVec (L.symm : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (R.symm)
        (twistVec (L : F2Vec ι →ₗ[ZMod 2] F2Vec ι) R V) = V := by
  funext m
  simp only [twistVec]
  by_cases h : (m : ℕ) % 2 = 0 <;> simp [h]

/-- **Lemma 3.1's lift preserves saturation**: if the left and right maps are the identity on
noncritical blocks and, together with their inverses, preserve the coordinate subspace of every
block, and `θ` vanishes on critical blocks and maps into the coordinate subspaces of the
noncritical ones, then `𝒜` is
saturated advice if and only if `liftAdvice L R c₀ θ s 𝒜` is. -/
theorem isSatAdvice_liftAdvice_iff {t ℓ q : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (s' s : ℕ) (L R : Fin t → (F2Vec ι ≃ₗ[ZMod 2] F2Vec ι)) (c₀ : Fin t)
    (hLnc : ∀ j ∉ J, (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id)
    (hRnc : ∀ j ∉ J, (R j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id)
    (hLc : ∀ c, ∀ x ∈ coordSubspace (Es c), L c x ∈ coordSubspace (Es c))
    (hRc : ∀ c, ∀ x ∈ coordSubspace (Es c), R c x ∈ coordSubspace (Es c))
    (hLc' : ∀ c, ∀ x ∈ coordSubspace (Es c), (L c).symm x ∈ coordSubspace (Es c))
    (hRc' : ∀ c, ∀ x ∈ coordSubspace (Es c), (R c).symm x ∈ coordSubspace (Es c))
    (θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))
    (hθJ : ∀ (X : F2Vec (ι × ι)) (c : Fin t), c ∈ J → unblock c (θ X) = 0)
    (hθnc : ∀ (X : F2Vec (ι × ι)) (j : Fin t), j ∉ J →
      unblock j (θ X) ∈ coordSubspace (Es j ×ˢ Es j))
    (A : MixedAdvice ι t ℓ q) :
    IsSatAdvice ℓ s' J Es A ↔ IsSatAdvice ℓ s' J Es (liftAdvice L R c₀ θ s A) := by
  classical
  set B := liftAdvice L R c₀ θ s A with hBdef
  have hBvec : ∀ j, B.vec j = twistVec (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (R j) (A.vec j) :=
    fun j => rfl
  have hBtensor : ∀ (j : Fin t) (b : Fin ℓ), B.tensor j b
      = A.tensor j b + unblock j (θ (Lvec ℓ s (B.vec c₀) (stdBasis b))) := fun j b => rfl
  constructor
  · rintro ⟨⟨hnc, hcr⟩, hsat⟩
    refine ⟨⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩, fun c hc => ⟨fun m => ?_, fun b => ?_⟩⟩,
      fun c hc => ?_⟩
    · exact Submodule.add_mem _ ((hnc j hj).1 b) (hθnc _ j hj)
    · rw [hBvec j, hLnc j hj, hRnc j hj, twistVec_id]
      exact (hnc j hj).2 m
    · rw [hBvec c]
      simp only [twistVec]
      by_cases h : (m : ℕ) % 2 = 0
      · rw [if_pos h]; exact hLc c _ ((hcr c hc).1 m)
      · rw [if_neg h]; exact hRc c _ ((hcr c hc).1 m)
    · rw [hBtensor c b, (hcr c hc).2 b, hθJ _ c hc, add_zero]
    · rw [hBvec c]
      exact isSaturated_twistVec (hsat c hc)
  · rintro ⟨⟨hnc, hcr⟩, hsat⟩
    refine ⟨⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩, fun c hc => ⟨fun m => ?_, fun b => ?_⟩⟩,
      fun c hc => ?_⟩
    · have hb := (hnc j hj).1 b
      rw [hBtensor j b] at hb
      have : A.tensor j b
          = B.tensor j b - unblock j (θ (Lvec ℓ s (B.vec c₀) (stdBasis b))) := by
        rw [hBtensor j b]; abel
      rw [this]
      exact Submodule.sub_mem _ ((hnc j hj).1 b) (hθnc _ j hj)
    · have hm := (hnc j hj).2 m
      rw [hBvec j, hLnc j hj, hRnc j hj, twistVec_id] at hm
      exact hm
    · have hm := (hcr c hc).1 m
      rw [hBvec c] at hm
      simp only [twistVec] at hm
      by_cases h : (m : ℕ) % 2 = 0
      · rw [if_pos h] at hm
        have := hLc' c _ hm
        simpa using this
      · rw [if_neg h] at hm
        have := hRc' c _ hm
        simpa using this
    · have hb := (hcr c hc).2 b
      rw [hBtensor c b, hθJ _ c hc, add_zero] at hb
      exact hb
    · have hc' := hsat c hc
      rw [hBvec c] at hc'
      have := isSaturated_twistVec (L := (L c).symm) (R := (R c).symm) hc'
      rwa [twistVec_symm_twistVec] at this

/-! ### §3, Lemma 3.1: small index and support facts -/

theorem advEntry_val {q : ℕ} (V : Fin q → F2Vec ι) (m : Fin q) : advEntry V (m : ℕ) = V m := by
  rw [advEntry_of_lt _ m.2]

theorem advEntry_mem {q : ℕ} {V : Fin q → F2Vec ι} {W : Submodule (ZMod 2) (F2Vec ι)}
    (hV : ∀ m, V m ∈ W) (n : ℕ) : advEntry V n ∈ W := by
  unfold advEntry
  by_cases h : n < q
  · rw [dif_pos h]; exact hV _
  · rw [dif_neg h]; exact Submodule.zero_mem _

theorem Lvec_zero_fun (ℓ s q : ℕ) (u : F2Vec (Fin ℓ)) :
    Lvec ℓ s (fun _ : Fin q => (0 : F2Vec ι)) u = 0 := by
  have hb : ∀ i : ℕ, lvecBlock s (fun _ : Fin q => (0 : F2Vec ι)) i = 0 := by
    intro i
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [show advEntry (fun _ : Fin q => (0 : F2Vec ι)) (2 * s * i + 2 * j) = 0 from
      advEntry_mem (W := ⊥) (fun _ => Submodule.mem_bot _ |>.2 rfl) _]
    funext z
    simp
  rw [Lvec]
  exact Finset.sum_eq_zero fun i _ => by rw [hb i, smul_zero]

theorem sum_smul_stdBasis_apply {ℓ : ℕ} {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    (X : Fin ℓ → M) (b : Fin ℓ) : ∑ b' : Fin ℓ, (stdBasis b : F2Vec (Fin ℓ)) b' • X b' = X b := by
  rw [Finset.sum_eq_single b]
  · rw [stdBasis_apply, if_pos rfl, one_smul]
  · intro b' _ hb'; rw [stdBasis_apply, if_neg hb', zero_smul]
  · intro h; exact absurd (Finset.mem_univ b) h

/-- **Lemma 3.1**, in the form from which the rest of §3 is derived.

The group is that of invertible ambient linear maps preserving the mixed-code families and fixing
`P ∈ C_J(p)` pointwise. Given two saturated level-`d` advice sequences whose first `p` parameter
vectors agree and span `P`, it produces a group element `g` carrying the ordered basis `ρ(𝒜₁)` to
`ρ(𝒜₂)`, together with its lift `Φ` to advice.

The lift is not determined by `g` alone (`g` acts on the ambient space, `Φ` on the decomposition
data), but it comes from the same construction: on the critical components `Φ` applies the
invertible left and right maps matching the two advice frames, and on each noncritical generator
it adds the specified linear image of the transformed anchor-critical generator. The equation
`Mvec_J(Φ𝒜, u) = g (Mvec_J(𝒜, u))` says `Φ` lifts `g`, and it implies the transport of every
parameter span, `Mspan_J(Φ𝒜, U) = g(Mspan_J(𝒜, U))`.

The rest of §3 is derived from this statement: `exists_preservesCodes_map_eq` (the span form of
Lemma 3.1), `satFiber_card_eq` (the measure transport of Corollary 3.2, which uses `Φ`) and
`card_codeExt_eq` (Equation (3.2)).

The hypothesis `0 < s_d` is needed. At `s_d = 0` the members of `C_J(d)` need not all have
dimension `d` (`MGr.finrank_eq` needs `0 < s`), no invertible map carries a subspace to one of a
different dimension, and the anchor block's parameter map `u ↦ Lvec(A_{c₀},u)`, whose injectivity
supplies the shear, is identically zero. -/
theorem exists_preservesCodes_basis {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hd : 0 < d) (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P)
    {A₁ A₂ : MixedAdvice ι t d (advLength d (satMult R d))}
    (hA₁ : IsSatAdvice d (satMult R d) J Es A₁) (hA₂ : IsSatAdvice d (satMult R d) J Es A₂)
    (hpre : ∀ b : Fin d, (b : ℕ) < p → rhoAdv J (satMult R d) A₁ b
      = rhoAdv J (satMult R d) A₂ b)
    (hP₁ : Mspan J (satMult R d) A₁ (lowSpace hpd) = P) :
    ∃ g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι),
      PreservesCodes J Es R g ∧ (∀ z ∈ P, g z = z) ∧
        (∀ b, g (rhoAdv J (satMult R d) A₁ b) = rhoAdv J (satMult R d) A₂ b) ∧
        ∃ Φ : MixedAdvice ι t d (advLength d (satMult R d))
              ≃ MixedAdvice ι t d (advLength d (satMult R d)),
          (∀ A, IsSatAdvice d (satMult R d) J Es A ↔ IsSatAdvice d (satMult R d) J Es (Φ A)) ∧
            ∀ A u, Mvec J (satMult R d) (Φ A) u = g (Mvec J (satMult R d) A u) := by
  classical
  obtain ⟨c₀, hc₀⟩ := hJ
  have hlen : advLength d (satMult R d) = 2 * (satMult R d * (2 ^ d - 1)) := by rw [advLength]; ring
  -- (1) the invertible left maps, block by block
  have hLex : ∀ j : Fin t, ∃ Lj : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι,
      (∀ x ∈ coordSubspace (Es j), Lj x ∈ coordSubspace (Es j)) ∧
        (∀ x ∈ coordSubspace (Es j), Lj.symm x ∈ coordSubspace (Es j)) ∧
        (j ∉ J → (Lj : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id) ∧
        (j ∈ J → ∀ k : Fin (satMult R d * (2 ^ d - 1)),
          Lj (advEntry (A₁.vec j) (2 * (k : ℕ))) = advEntry (A₂.vec j) (2 * (k : ℕ))) := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨Lj, h1, h2, h3⟩ := exists_linearEquiv_of_families (S := Es j)
        (fun k : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A₁.vec j) (2 * (k : ℕ)))
        (fun k : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A₂.vec j) (2 * (k : ℕ)))
        (hA₁.2 j hj).1 (hA₂.2 j hj).1
        (fun _ => advEntry_mem (hA₁.1.2 j hj).1 _) (fun _ => advEntry_mem (hA₂.1.2 j hj).1 _)
      exact ⟨Lj, h1, h2, fun h => absurd hj h, fun _ => h3⟩
    · exact ⟨LinearEquiv.refl _ _, fun _ hx => hx, fun _ hx => hx, fun _ => rfl,
        fun h => absurd h hj⟩
  choose L hLmem hLmem' hLid hLmap using hLex
  -- (2) the invertible right maps, block by block
  have hRex : ∀ j : Fin t, ∃ Rj : F2Vec ι ≃ₗ[ZMod 2] F2Vec ι,
      (∀ x ∈ coordSubspace (Es j), Rj x ∈ coordSubspace (Es j)) ∧
        (∀ x ∈ coordSubspace (Es j), Rj.symm x ∈ coordSubspace (Es j)) ∧
        (j ∉ J → (Rj : F2Vec ι →ₗ[ZMod 2] F2Vec ι) = LinearMap.id) ∧
        (j ∈ J → ∀ k : Fin (satMult R d * (2 ^ d - 1)),
          Rj (advEntry (A₁.vec j) (2 * (k : ℕ) + 1))
            = advEntry (A₂.vec j) (2 * (k : ℕ) + 1)) := by
    intro j
    by_cases hj : j ∈ J
    · obtain ⟨Rj, h1, h2, h3⟩ := exists_linearEquiv_of_families (S := Es j)
        (fun k : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A₁.vec j) (2 * (k : ℕ) + 1))
        (fun k : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A₂.vec j) (2 * (k : ℕ) + 1))
        (hA₁.2 j hj).2 (hA₂.2 j hj).2
        (fun _ => advEntry_mem (hA₁.1.2 j hj).1 _) (fun _ => advEntry_mem (hA₂.1.2 j hj).1 _)
      exact ⟨Rj, h1, h2, fun h => absurd hj h, fun _ => h3⟩
    · exact ⟨LinearEquiv.refl _ _, fun _ hx => hx, fun _ hx => hx, fun _ => rfl,
        fun h => absurd h hj⟩
  choose Rm hRmem hRmem' hRid hRmap using hRex
  -- (3) the twist carries the critical frames of `A₁` to those of `A₂`
  have hvec : ∀ (j : Fin t) (m : Fin (advLength d (satMult R d))),
      twistVec (L j : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (Rm j) (A₁.vec j) m = A₂.vec j m := by
    intro j m
    by_cases hj : j ∈ J
    · have hmlt : (m : ℕ) < 2 * (satMult R d * (2 ^ d - 1)) := by rw [← hlen]; exact m.2
      simp only [twistVec]
      by_cases h : (m : ℕ) % 2 = 0
      · rw [if_pos h]
        have hk : (m : ℕ) / 2 < satMult R d * (2 ^ d - 1) := by omega
        have h2k : 2 * ((⟨(m : ℕ) / 2, hk⟩ : Fin (satMult R d * (2 ^ d - 1))) : ℕ) = (m : ℕ) := by
          simp only []; omega
        have hkey := hLmap j hj ⟨(m : ℕ) / 2, hk⟩
        rw [h2k, advEntry_val, advEntry_val] at hkey
        exact hkey
      · rw [if_neg h]
        have hk : (m : ℕ) / 2 < satMult R d * (2 ^ d - 1) := by omega
        have h2k : 2 * ((⟨(m : ℕ) / 2, hk⟩ : Fin (satMult R d * (2 ^ d - 1))) : ℕ) + 1
            = (m : ℕ) := by
          simp only []; omega
        have hkey := hRmap j hj ⟨(m : ℕ) / 2, hk⟩
        rw [h2k, advEntry_val, advEntry_val] at hkey
        exact hkey
    · rw [hLid j hj, hRid j hj, twistVec_id, (hA₁.1.1 j hj).2 m, (hA₂.1.1 j hj).2 m]
  -- (4) the anchor's parameter map is injective, so the shear `θ` exists
  have hker : LinearMap.ker (lvecLin d (satMult R d) (A₂.vec c₀)) = ⊥ := by
    rw [LinearMap.ker_eq_bot']
    intro u hu
    by_contra hne
    rw [lvecLin_apply] at hu
    have hr := tensorRank_Lvec (A₂.vec c₀) (hA₂.2 c₀ hc₀) hne
    rw [hu, tensorRank_zero] at hr
    have hpos : 0 < 2 ^ (d - 1) * satMult R d := Nat.mul_pos (Nat.two_pow_pos _) hs
    omega
  obtain ⟨π, hπ⟩ := (lvecLin d (satMult R d) (A₂.vec c₀)).exists_leftInverse_of_injective hker
  set Adiff : MixedAdvice ι t d (advLength d (satMult R d)) :=
    ⟨fun j b => A₂.tensor j b - A₁.tensor j b, fun _ _ => 0⟩ with hAdiff
  set θ : F2Vec (ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι) :=
    (mvecLin J (satMult R d) Adiff).comp π with hθdef
  have hθJ : ∀ (X : F2Vec (ι × ι)) (c : Fin t), c ∈ J → unblock c (θ X) = 0 := by
    intro X c hc
    rw [hθdef, LinearMap.comp_apply, mvecLin_apply, unblock_Mvec hc]
    exact Lvec_zero_fun d (satMult R d) _ _
  have hθnc : ∀ (X : F2Vec (ι × ι)) (j : Fin t), j ∉ J →
      unblock j (θ X) ∈ coordSubspace (Es j ×ˢ Es j) := by
    intro X j hj
    rw [hθdef, LinearMap.comp_apply, mvecLin_apply, unblock_Mvec_noncrit hj]
    refine Submodule.sum_mem _ fun b _ => Submodule.smul_mem _ _ ?_
    exact Submodule.sub_mem _ ((hA₂.1.1 j hj).1 b) ((hA₁.1.1 j hj).1 b)
  have hθ : ∀ X, unblock c₀ (θ X) = 0 := fun X => hθJ X c₀ hc₀
  have hθX : ∀ b : Fin d,
      θ (Lvec d (satMult R d) (A₂.vec c₀) (stdBasis b))
        = Mvec J (satMult R d) Adiff (stdBasis b) := by
    intro b
    have hone := congrArg (fun f : F2Vec (Fin d) →ₗ[ZMod 2] F2Vec (Fin d) => f (stdBasis b)) hπ
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.id_apply] at hone
    rw [hθdef, LinearMap.comp_apply, ← lvecLin_apply, hone, mvecLin_apply]
  -- (5) the lift, and the fact that it carries `A₁` to `A₂`
  have hMv : ∀ (A : MixedAdvice ι t d (advLength d (satMult R d))) (u : F2Vec (Fin d)),
      Mvec J (satMult R d) (liftAdvice L Rm c₀ θ (satMult R d) A) u
        = liftAmbient L Rm c₀ θ hθ (Mvec J (satMult R d) A u) :=
    fun A u => Mvec_liftAdvice (satMult R d) L Rm hc₀ (fun j hj => hLid j hj)
      (fun j hj => hRid j hj) θ hθ hθJ A u
  have hΦ₁ : liftAdvice L Rm c₀ θ (satMult R d) A₁ = A₂ := by
    refine MixedAdvice.ext (funext fun j => funext fun b => ?_)
      (funext fun j => funext fun m => ?_)
    · show A₁.tensor j b
        + unblock j (θ (Lvec d (satMult R d) ((twistAdvice L Rm A₁).vec c₀) (stdBasis b)))
        = A₂.tensor j b
      rw [twistAdvice_vec,
        show twistVec (L c₀ : F2Vec ι →ₗ[ZMod 2] F2Vec ι) (Rm c₀) (A₁.vec c₀) = A₂.vec c₀ from
          funext (hvec c₀), hθX b]
      by_cases hj : j ∈ J
      · rw [unblock_Mvec hj, Lvec_zero_fun, add_zero, (hA₁.1.2 j hj).2 b, (hA₂.1.2 j hj).2 b]
      · rw [unblock_Mvec_noncrit hj, sum_smul_stdBasis_apply]
        show A₁.tensor j b + (A₂.tensor j b - A₁.tensor j b) = A₂.tensor j b
        abel
    · exact hvec j m
  have hgρ : ∀ b : Fin d, liftAmbient L Rm c₀ θ hθ (rhoAdv J (satMult R d) A₁ b)
      = rhoAdv J (satMult R d) A₂ b := by
    intro b
    rw [rhoAdv, rhoAdv, ← hMv A₁ (stdBasis b), hΦ₁]
  refine ⟨liftAmbient L Rm c₀ θ hθ, ?_, ?_, hgρ, liftAdvice L Rm c₀ θ (satMult R d), ?_, hMv⟩
  · -- `g` preserves the mixed-code families at every level
    rintro e K ⟨A, hA, rfl⟩
    refine ⟨liftAdvice L Rm c₀ θ (satMult R e) A, ?_, ?_⟩
    · exact (isSatAdvice_liftAdvice_iff (satMult R e) (satMult R e) L Rm c₀
        (fun j hj => hLid j hj) (fun j hj => hRid j hj) hLmem hRmem hLmem' hRmem' θ hθJ hθnc
        A).1 hA
    · exact sigmaAdv_of_Mvec_eq (fun u =>
        Mvec_liftAdvice (satMult R e) L Rm hc₀ (fun j hj => hLid j hj) (fun j hj => hRid j hj)
          θ hθ hθJ A u)
  · -- `g` fixes `P` pointwise
    rw [← hP₁, Mspan_lowSpace_eq_span_rho]
    intro z hz
    induction hz using Submodule.span_induction with
    | mem y hy =>
        obtain ⟨i, rfl⟩ := hy
        rw [hgρ]
        exact (hpre (Fin.castLE hpd i) (by simpa using i.2)).symm
    | zero => exact map_zero _
    | add x y _ _ hx hy => rw [map_add, hx, hy]
    | smul a x _ hx => rw [map_smul, hx]
  · exact fun A => isSatAdvice_liftAdvice_iff (satMult R d) (satMult R d) L Rm c₀
      (fun j hj => hLid j hj) (fun j hj => hRid j hj) hLmem hRmem hLmem' hRmem' θ hθJ hθnc A

/-- A level-`0` advice sequence spans the zero subspace. -/
theorem sigmaAdv_zero_eq_bot {t q : ℕ} (J : Finset (Fin t)) (s : ℕ) (A : MixedAdvice ι t 0 q) :
    sigmaAdv J s A = ⊥ := by
  refine (Submodule.eq_bot_iff _).2 ?_
  rintro z ⟨u, rfl⟩
  rw [show u = 0 from funext fun b => absurd b.2 (Nat.not_lt_zero _), map_zero]

/-- **§2**: every member of `C_J(p)` is `p`-dimensional, including at `p = 0`. -/
theorem CodeAt.finrank_eq' {t p R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hs : 0 < satMult R p)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P) :
    Module.finrank (ZMod 2) P = p := by
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · obtain ⟨A, -, rfl⟩ := hP
    rw [sigmaAdv_zero_eq_bot, finrank_bot]
  · exact CodeAt.finrank_eq hJ hs hp hP

/-- **§3, the common representation**: a fixed ordered basis of `P` extends to saturated level-`d`
advice for any prescribed `K ∈ C_J(d)` containing `P`.  This is what lets Lemma 3.1 be applied to
two codes through *the same* prefix. -/
theorem exists_satAdvice_of_basis {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hd : 0 < d) (hs : 0 < satMult R d)
    {P K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hK : CodeAt J Es R d K) (hPK : P ≤ K)
    (v : Fin p → F2Vec (Fin t × ι × ι)) (hvind : LinearIndependent (ZMod 2) v)
    (hvspan : Submodule.span (ZMod 2) (Set.range v) = P) :
    ∃ A : MixedAdvice ι t d (advLength d (satMult R d)),
      IsSatAdvice d (satMult R d) J Es A ∧ sigmaAdv J (satMult R d) A = K ∧
        Mspan J (satMult R d) A (lowSpace hpd) = P ∧
        ∀ i : Fin p, rhoAdv J (satMult R d) A (Fin.castLE hpd i) = v i := by
  classical
  have hKrank : Module.finrank (ZMod 2) K = d := CodeAt.finrank_eq hJ hs hd hK
  have hvK : ∀ i, v i ∈ K := fun i =>
    hPK (by rw [← hvspan]; exact Submodule.subset_span ⟨i, rfl⟩)
  obtain ⟨w, hw, hwK, hwv⟩ := exists_fin_extend hpd (le_of_eq hKrank.symm) v hvind hvK
  obtain ⟨A, hA, hrho⟩ := exists_satAdvice_rhoAdv_eq hJ hs hd hK w hwK hw
  refine ⟨A, hA, ?_, ?_, fun i => by rw [hrho]; exact hwv i⟩
  · rw [sigmaAdv_eq_span_rho, hrho]
    refine Submodule.eq_of_le_of_finrank_eq (Submodule.span_le.2 ?_) ?_
    · rintro z ⟨b, rfl⟩
      exact hwK b
    · rw [finrank_span_eq_card hw, Fintype.card_fin, hKrank]
  · rw [Mspan_lowSpace_eq_span_rho, hrho,
      show (fun i : Fin p => w (Fin.castLE hpd i)) = v from funext hwv, hvspan]

/-- **Lemma 3.1 through a common prefix basis.**  The form the rest of §3 uses: the group
element carrying `K₁` to `K₂`, *together with* its advice lift.  The two codes are represented by
saturated advice sequences built on one and the same ordered basis of `P`. -/
theorem exists_preservesCodes_flag {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hd : 0 < d) (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {P K₁ K₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hP : CodeAt J Es R p P) (hK₁ : CodeAt J Es R d K₁) (hK₂ : CodeAt J Es R d K₂)
    (h₁ : P ≤ K₁) (h₂ : P ≤ K₂) :
    ∃ g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι),
      PreservesCodes J Es R g ∧ (∀ z ∈ P, g z = z) ∧
        K₁.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] _) = K₂ ∧
        ∃ Φ : MixedAdvice ι t d (advLength d (satMult R d))
              ≃ MixedAdvice ι t d (advLength d (satMult R d)),
          (∀ A, IsSatAdvice d (satMult R d) J Es A ↔ IsSatAdvice d (satMult R d) J Es (Φ A)) ∧
            ∀ A u, Mvec J (satMult R d) (Φ A) u = g (Mvec J (satMult R d) A u) := by
  classical
  have hsp : 0 < satMult R p := by
    rw [satMult_of_le hpd hdvd]
    positivity
  have hPrank : Module.finrank (ZMod 2) P = p := CodeAt.finrank_eq' hJ hsp hP
  set bP := Module.finBasisOfFinrankEq (ZMod 2) P hPrank with hbP
  set v : Fin p → F2Vec (Fin t × ι × ι) := fun i => ((bP i : P) : F2Vec (Fin t × ι × ι)) with hvdef
  have hvind : LinearIndependent (ZMod 2) v :=
    bP.linearIndependent.map' P.subtype (Submodule.ker_subtype P)
  have hvspan : Submodule.span (ZMod 2) (Set.range v) = P := by
    have hh1 : Submodule.span (ZMod 2) (Set.range bP) = ⊤ := bP.span_eq
    have hh2 := congrArg (Submodule.map P.subtype) hh1
    rw [Submodule.map_span, Submodule.map_top, Submodule.range_subtype, ← Set.range_comp] at hh2
    exact hh2
  obtain ⟨A₁, hA₁, hσ₁, hM₁, hρ₁⟩ := exists_satAdvice_of_basis hJ hpd hd hs hK₁ h₁ v hvind hvspan
  obtain ⟨A₂, hA₂, hσ₂, hM₂, hρ₂⟩ := exists_satAdvice_of_basis hJ hpd hd hs hK₂ h₂ v hvind hvspan
  have hpre : ∀ b : Fin d, (b : ℕ) < p →
      rhoAdv J (satMult R d) A₁ b = rhoAdv J (satMult R d) A₂ b := by
    intro b hb
    have e1 := hρ₁ ⟨(b : ℕ), hb⟩
    have e2 := hρ₂ ⟨(b : ℕ), hb⟩
    rw [show (Fin.castLE hpd ⟨(b : ℕ), hb⟩ : Fin d) = b from Fin.ext rfl] at e1 e2
    rw [e1, e2]
  obtain ⟨g, hg, hfix, hbasis, Φ, hΦsat, hΦ⟩ :=
    exists_preservesCodes_basis hJ hpd hd hs hdvd hP hA₁ hA₂ hpre hM₁
  refine ⟨g, hg, hfix, ?_, Φ, hΦsat, hΦ⟩
  rw [← hσ₁, ← hσ₂, sigmaAdv_eq_span_rho, sigmaAdv_eq_span_rho, Submodule.map_span,
    ← Set.range_comp]
  congr 1
  exact congrArg Set.range (funext hbasis)

/-- **Lemma 3.1** (transitivity on saturated flags), span form: the
group of invertible ambient linear maps preserving the mixed-code families and fixing `P ∈ C_J(p)`
pointwise acts **transitively** on `{K ∈ C_J(d) : P ⊆ K}`. -/
theorem exists_preservesCodes_map_eq {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hd : 0 < d) (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {P K₁ K₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hP : CodeAt J Es R p P) (hK₁ : CodeAt J Es R d K₁) (hK₂ : CodeAt J Es R d K₂)
    (h₁ : P ≤ K₁) (h₂ : P ≤ K₂) :
    ∃ g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι),
      PreservesCodes J Es R g ∧ (∀ z ∈ P, g z = z) ∧
        K₁.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] _) = K₂ := by
  classical
  obtain ⟨g, hg, hfix, hbasis, -⟩ :=
    exists_preservesCodes_flag hJ hpd hd hs hdvd hP hK₁ hK₂ h₁ h₂
  exact ⟨g, hg, hfix, hbasis⟩

/-! ### §3, the fibers of the span map -/

/-- The fiber of the uniform saturated level-`d` advice over a code `K`, conditioned on the
level-`p` prefix **span** being `P`. -/
def satFiber {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R p d : ℕ) (hpd : p ≤ d)
    (P K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (MixedAdvice ι t d (advLength d (satMult R d))) := by
  classical
  exact (satAdviceFinset d (satMult R d) J Es).filter
    (fun A => Mspan J (satMult R d) A (lowSpace hpd) = P ∧ sigmaAdv J (satMult R d) A = K)

theorem mem_satFiber {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R p d : ℕ}
    {hpd : p ≤ d} {P K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    {A : MixedAdvice ι t d (advLength d (satMult R d))} :
    A ∈ satFiber J Es R p d hpd P K ↔
      IsSatAdvice d (satMult R d) J Es A ∧
        Mspan J (satMult R d) A (lowSpace hpd) = P ∧ sigmaAdv J (satMult R d) A = K := by
  classical
  simp only [satFiber, Finset.mem_filter, mem_satAdviceFinset, and_assoc]

/-- **Corollary 3.2, the measure transport.**  All fibers of the span map over
`{K ∈ C_J(d) : P ⊆ K}` have the same size: each ambient transformation of Lemma 3.1 lifts to a
*triangular bijection* on advice (on critical advice it applies the corresponding left/right
invertible maps; on each noncritical generator it adds the specified linear image of the
transformed anchor-critical generator), and this bijection preserves saturation and transports
prefix and full spans by the ambient map. -/
theorem satFiber_card_eq {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hd : 0 < d) (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {P K₁ K₂ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hP : CodeAt J Es R p P) (hK₁ : CodeAt J Es R d K₁) (hK₂ : CodeAt J Es R d K₂)
    (h₁ : P ≤ K₁) (h₂ : P ≤ K₂) :
    (satFiber J Es R p d hpd P K₁).card = (satFiber J Es R p d hpd P K₂).card := by
  classical
  obtain ⟨g, -, hfix, hgK, Φ, hΦsat, hΦ⟩ :=
    exists_preservesCodes_flag hJ hpd hd hs hdvd hP hK₁ hK₂ h₁ h₂
  have hginj : Function.Injective
      (⇑(g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))) := g.injective
  -- `g` fixes `P` pointwise, hence setwise
  have hPmap : P.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) = P := by
    refine le_antisymm ?_ fun z hz => ⟨z, hz, hfix z hz⟩
    rintro _ ⟨z, hz, rfl⟩
    have hgz : (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι)) z = z := hfix z hz
    rw [hgz]
    exact hz
  refine Finset.card_bij (fun A _ => Φ A) ?_ ?_ ?_
  · intro A hA
    rw [mem_satFiber] at hA ⊢
    refine ⟨(hΦsat A).1 hA.1, ?_, ?_⟩
    · rw [Mspan_of_Mvec_eq (hΦ A), hA.2.1, hPmap]
    · rw [sigmaAdv_of_Mvec_eq (hΦ A), hA.2.2, hgK]
  · intro A _ A' _ h
    exact Φ.injective h
  · intro B hB
    rw [mem_satFiber] at hB
    refine ⟨Φ.symm B, mem_satFiber.2 ⟨?_, ?_, ?_⟩, Φ.apply_symm_apply B⟩
    · exact (hΦsat (Φ.symm B)).2 (by rw [Φ.apply_symm_apply]; exact hB.1)
    · refine Submodule.map_injective_of_injective hginj ?_
      rw [← Mspan_of_Mvec_eq (hΦ (Φ.symm B)), Φ.apply_symm_apply, hB.2.1, hPmap]
    · refine Submodule.map_injective_of_injective hginj ?_
      rw [← sigmaAdv_of_Mvec_eq (hΦ (Φ.symm B)), Φ.apply_symm_apply, hB.2.2, hgK]

/-- **§2**: `C_J(0) = {0}` — the convention, in the direction that is used: the zero
subspace is a level-`0` code.  (Its advice components are all indexed by an empty `Fin`.) -/
theorem codeAt_zero_bot {t R : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) :
    CodeAt J Es R 0 (⊥ : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  have hempty : IsEmpty (Fin (satMult R 0 * (2 ^ 0 - 1))) := by
    simp only [pow_zero, Nat.sub_self, Nat.mul_zero]
    infer_instance
  refine ⟨⟨fun _ _ => 0, fun _ _ => 0⟩, ⟨⟨fun j _ => ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩,
    fun c _ => ⟨fun _ => Submodule.zero_mem _, fun _ => rfl⟩⟩, fun c _ => ?_⟩, ?_⟩
  · exact ⟨linearIndependent_empty_type, linearIndependent_empty_type⟩
  · refine (Submodule.eq_bot_iff _).2 ?_
    rintro z ⟨u, rfl⟩
    rw [show u = 0 from funext fun b => absurd b.2 (Nat.not_lt_zero _), map_zero]

/-- **Equation (3.2)**, the transport step: an ambient automorphism preserving the mixed-code
families acts as a bijection of the level-`d` code family with itself, since it is injective on a
finite set that it maps into itself. -/
theorem image_codeFinset_of_preservesCodes {t d R : ℕ} {J : Finset (Fin t)}
    {Es : Fin t → Finset ι} {g : F2Vec (Fin t × ι × ι) ≃ₗ[ZMod 2] F2Vec (Fin t × ι × ι)}
    (hg : PreservesCodes J Es R g) :
    (codeFinset J Es R d).image
        (fun K => K.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] _)) = codeFinset J Es R d := by
  classical
  have hginj : Function.Injective
      (⇑(g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))) := g.injective
  refine Finset.eq_of_subset_of_card_le ?_ ?_
  · intro K' hK'
    obtain ⟨K, hK, rfl⟩ := Finset.mem_image.1 hK'
    exact mem_codeFinset.2 (hg d K (mem_codeFinset.1 hK))
  · rw [Finset.card_image_of_injective _ (Submodule.map_injective_of_injective hginj)]

/-- **§3, nonemptiness.**  There is saturated level-`d` advice whose level-`p` prefix span is a
given `P ∈ C_J(p)`, provided every critical block is large enough (`n_c ≥ m_d`): choose saturated
prefix advice for `P` and extend its independent critical families. -/
theorem exists_satAdvice_prefixSpan {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hdvd : 2 ^ d ∣ R)
    (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P) :
    ∃ A : MixedAdvice ι t d (advLength d (satMult R d)),
      IsSatAdvice d (satMult R d) J Es A ∧ Mspan J (satMult R d) A (lowSpace hpd) = P := by
  classical
  set s := satMult R d with hs
  set s' := 2 ^ (d - p) * s with hs'
  have hq₁le : advLength p s' ≤ advLength d s := advLength_sub_le hpd
  -- saturated level-`p` advice representing `P`
  have hPm : MGr J Es p s' P := by
    rw [hs', hs, ← satMult_of_le hpd hdvd]
    exact hP
  obtain ⟨A', hA', hA'span⟩ := hPm
  -- the two independent-family lengths
  set mp := s' * (2 ^ p - 1) with hmp
  set md := s * (2 ^ d - 1) with hmd
  have hlenp : advLength p s' = 2 * mp := by rw [hmp]; unfold advLength; ring
  have hlend : advLength d s = 2 * md := by rw [hmd]; unfold advLength; ring
  have hmm : mp ≤ md := by omega
  have hmdn : ∀ c ∈ J, md ≤ Module.finrank (ZMod 2) (coordSubspace (Es c)) := by
    intro c hc
    rw [finrank_coordSubspace]
    have h := hn c hc
    rw [satMass, ← hs, mul_comm] at h
    exact h
  have hmemA' : ∀ c ∈ J, ∀ m : ℕ, advEntry (A'.vec c) m ∈ coordSubspace (Es c) := by
    intro c hc m
    dsimp only [advEntry]
    split
    · exact (hA'.1.2 c hc).1 _
    · exact Submodule.zero_mem _
  -- extend the two families of each critical block from length `m_p` to length `m_d`
  have hchoice : ∀ c : Fin t, ∃ EO : (Fin md → F2Vec ι) × (Fin md → F2Vec ι), c ∈ J →
      LinearIndependent (ZMod 2) EO.1 ∧ LinearIndependent (ZMod 2) EO.2 ∧
      (∀ m, EO.1 m ∈ coordSubspace (Es c)) ∧ (∀ m, EO.2 m ∈ coordSubspace (Es c)) ∧
      (∀ m : Fin mp, EO.1 (Fin.castLE hmm m) = advEntry (A'.vec c) (2 * (m : ℕ))) ∧
      (∀ m : Fin mp, EO.2 (Fin.castLE hmm m) = advEntry (A'.vec c) (2 * (m : ℕ) + 1)) := by
    intro c
    by_cases hc : c ∈ J
    · obtain ⟨E, hEind, hEmem, hEv⟩ := exists_fin_extend hmm (hmdn c hc)
        (fun m : Fin mp => advEntry (A'.vec c) (2 * (m : ℕ)))
        (hA'.2 c hc).1 (fun m => hmemA' c hc _)
      obtain ⟨O, hOind, hOmem, hOv⟩ := exists_fin_extend hmm (hmdn c hc)
        (fun m : Fin mp => advEntry (A'.vec c) (2 * (m : ℕ) + 1))
        (hA'.2 c hc).2 (fun m => hmemA' c hc _)
      exact ⟨(E, O), fun _ => ⟨hEind, hOind, hEmem, hOmem, hEv, hOv⟩⟩
    · exact ⟨(fun _ => 0, fun _ => 0), fun h => absurd h hc⟩
  choose EO hEO using hchoice
  -- the interleaved critical components, as a total function of a flat index
  set F : Fin t → ℕ → F2Vec ι := fun j n =>
    if j ∈ J then
      (if h : n / 2 < md then
        (if n % 2 = 0 then (EO j).1 ⟨n / 2, h⟩ else (EO j).2 ⟨n / 2, h⟩) else 0)
    else 0 with hF
  have hFnc : ∀ j : Fin t, j ∉ J → ∀ n, F j n = 0 := by
    intro j hj n
    simp only [hF, if_neg hj]
  have hFmem : ∀ c : Fin t, c ∈ J → ∀ n, F c n ∈ coordSubspace (Es c) := by
    intro c hc n
    simp only [hF, if_pos hc]
    split
    · split
      · exact (hEO c hc).2.2.1 _
      · exact (hEO c hc).2.2.2.1 _
    · exact Submodule.zero_mem _
  have hFeven : ∀ c : Fin t, c ∈ J → ∀ (k : ℕ) (hk : k < md), F c (2 * k) = (EO c).1 ⟨k, hk⟩ := by
    intro c hc k hk
    simp only [hF, if_pos hc]
    rw [dif_pos (show 2 * k / 2 < md by omega), if_pos (show 2 * k % 2 = 0 by omega)]
    exact congrArg (EO c).1 (Fin.ext (show (2 * k / 2 : ℕ) = k from by omega))
  have hFodd : ∀ c : Fin t, c ∈ J → ∀ (k : ℕ) (hk : k < md),
      F c (2 * k + 1) = (EO c).2 ⟨k, hk⟩ := by
    intro c hc k hk
    simp only [hF, if_pos hc]
    rw [dif_pos (show (2 * k + 1) / 2 < md by omega), if_neg (show ¬ (2 * k + 1) % 2 = 0 by omega)]
    exact congrArg (EO c).2 (Fin.ext (show ((2 * k + 1) / 2 : ℕ) = k from by omega))
  -- the level-`d` advice
  refine ⟨⟨fun j b => if hb : (b : ℕ) < p then A'.tensor j ⟨b, hb⟩ else 0,
    fun j i => F j (i : ℕ)⟩, ⟨⟨fun j hj => ⟨fun b => ?_, fun m => ?_⟩,
      fun c hc => ⟨fun m => ?_, fun b => ?_⟩⟩, fun c hc => ?_⟩, ?_⟩
  · show (if hb : ((b : Fin d) : ℕ) < p then A'.tensor j ⟨b, hb⟩ else 0)
        ∈ coordSubspace (Es j ×ˢ Es j)
    split
    · exact (hA'.1.1 j hj).1 _
    · exact Submodule.zero_mem _
  · exact hFnc j hj _
  · exact hFmem c hc _
  · show (if hb : ((b : Fin d) : ℕ) < p then A'.tensor c ⟨b, hb⟩ else 0) = 0
    split
    · exact (hA'.1.2 c hc).2 _
    · rfl
  · -- saturation of the critical component
    refine ⟨?_, ?_⟩
    · have hfun : (fun m : Fin (s * (2 ^ d - 1)) => advEntry (fun i : Fin (advLength d s) =>
          F c (i : ℕ)) (2 * (m : ℕ))) = (EO c).1 := by
        funext m
        have hm2 : (m : ℕ) < md := m.2
        have hlt : 2 * (m : ℕ) < advLength d s := by omega
        rw [advEntry_of_lt _ hlt]
        show F c (2 * (m : ℕ)) = (EO c).1 m
        rw [hFeven c hc (m : ℕ) hm2]
      rw [hfun]
      exact (hEO c hc).1
    · have hfun : (fun m : Fin (s * (2 ^ d - 1)) => advEntry (fun i : Fin (advLength d s) =>
          F c (i : ℕ)) (2 * (m : ℕ) + 1)) = (EO c).2 := by
        funext m
        have hm2 : (m : ℕ) < md := m.2
        have hlt : 2 * (m : ℕ) + 1 < advLength d s := by omega
        rw [advEntry_of_lt _ hlt]
        show F c (2 * (m : ℕ) + 1) = (EO c).2 m
        rw [hFodd c hc (m : ℕ) hm2]
      rw [hfun]
      exact (hEO c hc).2.1
  · -- the prefix span
    rw [Mspan_lowSpace J s hpd hq₁le le_rfl]
    have hsub : subAdvice hpd hq₁le
        (⟨fun j b => if hb : (b : ℕ) < p then A'.tensor j ⟨b, hb⟩ else 0,
          fun j i => F j (i : ℕ)⟩ : MixedAdvice ι t d (advLength d s)) = A' := by
      refine MixedAdvice.ext (funext fun j => funext fun b => ?_) (funext fun j => funext fun m => ?_)
      · show (if hb : ((Fin.castLE hpd b : Fin d) : ℕ) < p then A'.tensor j ⟨_, hb⟩ else 0)
            = A'.tensor j b
        rw [dif_pos (show ((Fin.castLE hpd b : Fin d) : ℕ) < p from b.2)]
        exact congrArg (A'.tensor j) (Fin.ext rfl)
      · show F j ((Fin.castLE hq₁le m : Fin (advLength d s)) : ℕ) = A'.vec j m
        have hval : ((Fin.castLE hq₁le m : Fin (advLength d s)) : ℕ) = (m : ℕ) := rfl
        rw [hval]
        by_cases hj : j ∈ J
        · have hmlt : (m : ℕ) < 2 * mp := by have := m.2; omega
          rcases Nat.even_or_odd (m : ℕ) with ⟨k, hk⟩ | ⟨k, hk⟩
          · have hk2 : (m : ℕ) = 2 * k := by omega
            have hkmp : k < mp := by omega
            have hkmd : k < md := lt_of_lt_of_le hkmp hmm
            rw [hk2, hFeven j hj k hkmd]
            have := (hEO j hj).2.2.2.2.1 ⟨k, hkmp⟩
            rw [show (Fin.castLE hmm ⟨k, hkmp⟩ : Fin md) = ⟨k, hkmd⟩ from Fin.ext rfl] at this
            rw [this, advEntry_of_lt _ (show 2 * k < advLength p s' by omega)]
            exact congrArg (A'.vec j) (Fin.ext (show (2 * k : ℕ) = (m : ℕ) from hk2.symm))
          · have hk2 : (m : ℕ) = 2 * k + 1 := by omega
            have hkmp : k < mp := by omega
            have hkmd : k < md := lt_of_lt_of_le hkmp hmm
            rw [hk2, hFodd j hj k hkmd]
            have := (hEO j hj).2.2.2.2.2 ⟨k, hkmp⟩
            rw [show (Fin.castLE hmm ⟨k, hkmp⟩ : Fin md) = ⟨k, hkmd⟩ from Fin.ext rfl] at this
            rw [this, advEntry_of_lt _ (show 2 * k + 1 < advLength p s' by omega)]
            exact congrArg (A'.vec j) (Fin.ext (show (2 * k + 1 : ℕ) = (m : ℕ) from hk2.symm))
        · rw [hFnc j hj]
          exact ((hA'.1.1 j hj).2 m).symm
    rw [hsub]
    exact hA'span

/-- The set `{K ∈ C_J(d) : P ⊆ K}` of Equation (3.1). -/
def codeExt {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R d : ℕ)
    (P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) :
    Finset (Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))) := by
  classical
  exact (codeFinset J Es R d).filter fun K => P ≤ K

theorem mem_codeExt {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι} {R d : ℕ}
    {P K : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} :
    K ∈ codeExt J Es R d P ↔ CodeAt J Es R d K ∧ P ≤ K := by
  classical
  simp only [codeExt, Finset.mem_filter, mem_codeFinset]

/-- **Equation (3.2)**: the number `N_{p,d} = #{K ∈ C_J(d) : P ⊆ K}` of level-`d` extensions of a
saturated level-`p` code does not depend on the particular `P`. -/
theorem card_codeExt_eq {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hs : 0 < satMult R d) (hdvd : 2 ^ d ∣ R)
    {P P' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))}
    (hP : CodeAt J Es R p P) (hP' : CodeAt J Es R p P') :
    (codeExt J Es R d P).card = (codeExt J Es R d P').card := by
  classical
  have hdvdp : 2 ^ p ∣ R := dvd_trans (pow_dvd_pow 2 hpd) hdvd
  have hsp : 0 < satMult R p := by
    rw [satMult_of_le hpd hdvd]
    positivity
  rcases Nat.eq_zero_or_pos p with rfl | hp
  · -- at level `0` there is only the zero code, so `P = P'`
    obtain ⟨A, -, rfl⟩ := hP
    obtain ⟨A', -, rfl⟩ := hP'
    rw [sigmaAdv_zero_eq_bot, sigmaAdv_zero_eq_bot]
  -- Lemma 3.1 at level `p` with the trivial prefix `⊥`
  obtain ⟨g, hg, -, hgP⟩ := exists_preservesCodes_map_eq (p := 0) (d := p) hJ (Nat.zero_le p)
    hp hsp hdvdp (codeAt_zero_bot J Es) hP hP' bot_le bot_le
  have hginj : Function.Injective
      (⇑(g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))) := g.injective
  have himg := image_codeFinset_of_preservesCodes (d := d) hg
  refine Finset.card_bij
    (fun K _ => K.map (g : F2Vec (Fin t × ι × ι) →ₗ[ZMod 2] F2Vec (Fin t × ι × ι))) ?_ ?_ ?_
  · intro K hK
    rw [mem_codeExt] at hK ⊢
    refine ⟨hg d K hK.1, ?_⟩
    rw [← hgP]
    exact Submodule.map_mono hK.2
  · intro K _ K' _ h
    exact Submodule.map_injective_of_injective hginj h
  · intro K' hK'
    rw [mem_codeExt] at hK'
    have hK'mem : K' ∈ codeFinset J Es R d := mem_codeFinset.2 hK'.1
    rw [← himg] at hK'mem
    obtain ⟨K, hK, hKeq⟩ := Finset.mem_image.1 hK'mem
    refine ⟨K, mem_codeExt.2 ⟨mem_codeFinset.1 hK, ?_⟩, hKeq⟩
    rw [← Submodule.map_le_map_iff_of_injective hginj, hgP, hKeq]
    exact hK'.2

/-- **§3, nonemptiness of the extension set (3.1)**: if every critical block has `n_c ≥ m_d`,
every `P ∈ C_J(p)` has at least one level-`d` extension `K ∈ C_J(d)` with `P ⊆ K`. -/
theorem codeExt_nonempty {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJ : J.Nonempty) (hpd : p ≤ d) (hdvd : 2 ^ d ∣ R)
    (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P) :
    (codeExt J Es R d P).Nonempty := by
  obtain ⟨A, hA, hspan⟩ := exists_satAdvice_prefixSpan hJ hpd hdvd hn hP
  refine ⟨sigmaAdv J (satMult R d) A, mem_codeExt.2 ⟨⟨A, hA, rfl⟩, ?_⟩⟩
  rw [← hspan]
  exact Mspan_lowSpace_le J (satMult R d) hpd A

/-! ### Corollary 3.2 -/

/-- **Corollary 3.2** (uniformity after fixing the prefix *span*).
Uniform saturated level-`d` advice, conditioned on the **span** of its level-`p` prefix being
`P ∈ C_J(p)`, induces the uniform measure on `{K ∈ C_J(d) : P ⊆ K}`.

The conditioning is on the prefix span, not on a particular raw advice tuple: a fixed raw prefix
carries extra decomposition data and does *not* sample all code extensions uniformly.  For
example, in `Mat₃(𝔽₂)` with `R = 4`, a rank-two prefix span has 48 saturated two-dimensional
code extensions, while one particular raw advice prefix reaches only 16 of them.

The proof is the measure transport `satFiber_card_eq`: all fibers over (3.1) have the same size,
so the pushforward of the uniform measure is uniform. -/
theorem condProb_satAdvice_prefixSpan_eq {t p d R : ℕ} {J : Finset (Fin t)}
    {Es : Fin t → Finset ι} (hJ : J.Nonempty) (hpd : p ≤ d) (hd : 0 < d) (hs : 0 < satMult R d)
    (hdvd : 2 ^ d ∣ R)
    (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P)
    (S : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop) :
    condProb (satAdviceFinset (q := advLength d (satMult R d)) d (satMult R d) J Es)
        (fun A => Mspan J (satMult R d) A (lowSpace hpd) = P)
        (fun A => S (sigmaAdv J (satMult R d) A))
      = finsetProb (codeExt J Es R d P) S := by
  classical
  rw [condProb_eq_finsetProb, finsetProb_eq_card_div, finsetProb_eq_card_div]
  -- the conditioning set, and the map to the code it spans
  set T := (satAdviceFinset (q := advLength d (satMult R d)) d (satMult R d) J Es).filter
    (fun A => Mspan J (satMult R d) A (lowSpace hpd) = P) with hT
  set Ext := codeExt J Es R d P with hExt
  have hmemT : ∀ A, A ∈ T ↔ (IsSatAdvice d (satMult R d) J Es A ∧
      Mspan J (satMult R d) A (lowSpace hpd) = P) := by
    intro A
    rw [hT, Finset.mem_filter, mem_satAdviceFinset]
  -- every conditioned advice sequence spans a member of the extension set
  have hmap : ∀ A ∈ T, sigmaAdv J (satMult R d) A ∈ Ext := by
    intro A hA
    rw [hmemT] at hA
    refine mem_codeExt.2 ⟨⟨A, hA.1, rfl⟩, ?_⟩
    rw [← hA.2]
    exact Mspan_lowSpace_le J (satMult R d) hpd A
  -- fibers are the `satFiber`s, and they all have the same size `c`
  have hfiber : ∀ K, T.filter (fun A => sigmaAdv J (satMult R d) A = K)
      = satFiber J Es R p d hpd P K := by
    intro K
    ext A
    simp only [Finset.mem_filter, hmemT, mem_satFiber]
    tauto
  obtain ⟨K₀, hK₀⟩ := codeExt_nonempty hJ hpd hdvd hn hP
  set c := (satFiber J Es R p d hpd P K₀).card with hc
  have hconst : ∀ K ∈ Ext, (satFiber J Es R p d hpd P K).card = c := by
    intro K hK
    rw [mem_codeExt] at hK hK₀
    exact satFiber_card_eq hJ hpd hd hs hdvd hP hK.1 hK₀.1 hK.2 hK₀.2
  -- `c` is positive
  obtain ⟨A₀, hA₀, hspan₀⟩ := exists_satAdvice_prefixSpan hJ hpd hdvd hn hP
  have hcpos : 0 < c := by
    have hA₀T : A₀ ∈ T := (hmemT A₀).2 ⟨hA₀, hspan₀⟩
    have hmem : A₀ ∈ satFiber J Es R p d hpd P (sigmaAdv J (satMult R d) A₀) :=
      mem_satFiber.2 ⟨hA₀, hspan₀, rfl⟩
    have h1 : 0 < (satFiber J Es R p d hpd P (sigmaAdv J (satMult R d) A₀)).card :=
      Finset.card_pos.2 ⟨A₀, hmem⟩
    rwa [hconst _ (hmap A₀ hA₀T)] at h1
  -- the two counting identities
  have hcount : ∀ (S' : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι)) → Prop),
      (T.filter fun A => S' (sigmaAdv J (satMult R d) A)).card = (Ext.filter S').card * c := by
    intro S'
    have hfib : (T.filter fun A => S' (sigmaAdv J (satMult R d) A)).card
        = ∑ K ∈ Ext.filter S',
            ((T.filter fun A => S' (sigmaAdv J (satMult R d) A)).filter
              fun A => sigmaAdv J (satMult R d) A = K).card := by
      refine Finset.card_eq_sum_card_fiberwise ?_
      intro A hA
      simp only [Finset.mem_coe, Finset.mem_filter] at hA ⊢
      exact ⟨hmap A hA.1, hA.2⟩
    rw [hfib]
    have hterm : ∀ K ∈ Ext.filter S',
        ((T.filter fun A => S' (sigmaAdv J (satMult R d) A)).filter
          fun A => sigmaAdv J (satMult R d) A = K).card = c := by
      intro K hK
      rw [Finset.mem_filter] at hK
      have heq : ((T.filter fun A => S' (sigmaAdv J (satMult R d) A)).filter
          fun A => sigmaAdv J (satMult R d) A = K)
          = T.filter fun A => sigmaAdv J (satMult R d) A = K := by
        ext A
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hA, _⟩, hAK⟩; exact ⟨hA, hAK⟩
        · rintro ⟨hA, hAK⟩
          exact ⟨⟨hA, by rw [hAK]; exact hK.2⟩, hAK⟩
      rw [heq, hfiber K, hconst K hK.1]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, smul_eq_mul]
  have hTcard : T.card = Ext.card * c := by
    have := hcount (fun _ => True)
    simpa using this
  rw [hTcard, hcount S, Nat.cast_mul, Nat.cast_mul]
  rcases Nat.eq_zero_or_pos Ext.card with hE | hE
  · rw [hE]
    simp
  · have hcR : (0 : ℝ) < (c : ℝ) := by exact_mod_cast hcpos
    have hER : (0 : ℝ) < (Ext.card : ℝ) := by exact_mod_cast hE
    field_simp

/-! ## §4: the quantitative uniform extension lemma -/

/-- **§4, Equation (4.1)**: `δ_sat = ∑_{c ∈ J} 2^{m_d - n_c + 1}`, the total failure probability
of extending the two independent families of each critical block. -/
def deltaSat {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (m : ℕ) : ℝ :=
  ∑ c ∈ J, 2 * ((2 : ℝ) ^ m / (2 : ℝ) ^ ((Es c).card))

theorem deltaSat_nonneg {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (m : ℕ) :
    0 ≤ deltaSat J Es m := by
  refine Finset.sum_nonneg fun c _ => ?_
  positivity

/-- **§4, Equation (4.1)**: `ε_{p,d,w} = (1 + 2^{w - s_d})^a - 1 + 2^{wa}·δ_sat` with
`a = d - p`. -/
def epsExt {t : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) (R p d w : ℕ) : ℝ :=
  (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) - 1
    + ((2 : ℝ) ^ w) ^ (d - p) * deltaSat J Es (satMass R d)

/-- **§4(a), one step.**  Conditioned on all previous raw advice, the probability that the new
parameter direction stays inside a codimension-`w` subspace `Z` lies in
`[2^{-w} - 2^{-s_j}, 2^{-w} + 2^{-s_j}]`: for every nonzero functional `f` the new vector has
character bias at most `2^{-s_j}` (zero if `f` is nonzero on a noncritical block, where a free
matrix generator makes it exactly unbiased; otherwise a fresh critical character slot contributes
`s_j` independent tensor pairs and `E(-1)^{f(xyᵀ)} = 2^{-rank f} ≤ 1/2`), and Fourier averaging
over `Z^⊥` turns this into the displayed interval.

This is Proposition 6.20 (`abs_condProb_sigmaAdv_le_sub_le`) read at the fixed-mass parameters.

The `hA'adv` premise excludes invalid prior advice: without it the conditioning event can be
empty, `condProb` is then `0` by convention, and the conclusion `|0 - 2^{-w}| ≤ 2^{-s_d}` is false
whenever `w < s_d`. Ambient saturation supplies this premise through `IsSatAdvice.1`. -/
theorem abs_condProb_step_sub_le {t d R w : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hd : 0 < d)
    {Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hZ : Z ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) Z + w = Module.finrank (ZMod 2) (packetSpace Es))
    (A' : MixedAdvice ι t (d - 1) (advLength (d - 1) (2 ^ (d - (d - 1)) * satMult R d)))
    (hA'adv : IsAdvice J Es A')
    (hA' : sigmaAdv J (2 ^ (d - (d - 1)) * satMult R d) A' ≤ Z) :
    |condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
        (fun A => subAdvice (Nat.sub_le d 1) (advLength_sub_le (Nat.sub_le d 1)) A = A')
        (fun A => sigmaAdv J (satMult R d) A ≤ Z)
      - (1 / 2 : ℝ) ^ w| ≤ (1 / 2 : ℝ) ^ (satMult R d) :=
  abs_condProb_sigmaAdv_le_sub_le hd J Es Z hZ hcodim A' hA'adv hA'

/-- **§4(a), the raw estimate.**  Fix a saturated raw prefix representing `P` and continue with
uniform raw advice.  Multiplying the `a = d - p` one-step conditional bounds shows that the raw
containment probability differs from `2^{-wa}` by relative error at most `(1 + 2^{w-s_d})^a - 1`. -/
theorem prob_raw_sigmaAdv_le_bounds {t p d R w : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJne : J.Nonempty) (hJ : J ≠ Finset.univ) (hEs : ∀ j, (Es j).Nonempty)
    (hpd : p < d) (hdvd : 2 ^ d ∣ R) (hsw : w ≤ satMult R d)
    {Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hZ : Z ≤ packetSpace Es)
    (hcodim : Module.finrank (ZMod 2) Z + w = Module.finrank (ZMod 2) (packetSpace Es))
    (A' : MixedAdvice ι t p (advLength p (2 ^ (d - p) * satMult R d)))
    (hA'sat : IsSatAdvice p (2 ^ (d - p) * satMult R d) J Es A')
    (hA' : sigmaAdv J (2 ^ (d - p) * satMult R d) A' ≤ Z) :
    (2 - (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p)) * (1 / 2 : ℝ) ^ (w * (d - p))
        ≤ condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
            (fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A')
            (fun A => sigmaAdv J (satMult R d) A ≤ Z) ∧
      condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
          (fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A')
          (fun A => sigmaAdv J (satMult R d) A ≤ Z)
        ≤ (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p)
            * (1 / 2 : ℝ) ^ (w * (d - p)) := by
  classical
  -- the relative error `e = 2^{w-s_d} ≤ 1`
  have hpows : (2 : ℝ) ^ w ≤ (2 : ℝ) ^ (satMult R d) :=
    pow_le_pow_right₀ (by norm_num) hsw
  have he1 : (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) ≤ 1 :=
    (div_le_one (by positivity)).2 hpows
  have he0 : (0 : ℝ) ≤ (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) := by positivity
  have hlow : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ (satMult R d) := by
    have := pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) ≤ 1) hsw
    linarith
  -- the multiplicative form of §4(a) is Corollary 6.21
  have hstep := condProb_sigmaAdv_le_pow_bounds J Es Z hZ hcodim hlow (d - p - 1) p hpd
    (by omega) A' hA'sat.1 hA'
  rw [show d - p - 1 + 1 = d - p from by omega] at hstep
  -- `((1/2)^w ± (1/2)^{s_d})^a = (1/2)^{wa}·(1 ± e)^a`
  have hplus : ((1 / 2 : ℝ) ^ w + (1 / 2 : ℝ) ^ (satMult R d)) ^ (d - p)
      = (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) * (1 / 2 : ℝ) ^ (w * (d - p)) := by
    rw [mul_comm, pow_mul, ← mul_pow]
    congr 1
    rw [div_pow, div_pow, one_pow, one_pow]
    field_simp
  have hminus : ((1 / 2 : ℝ) ^ w - (1 / 2 : ℝ) ^ (satMult R d)) ^ (d - p)
      = (1 - (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) * (1 / 2 : ℝ) ^ (w * (d - p)) := by
    rw [mul_comm, pow_mul, ← mul_pow]
    congr 1
    rw [div_pow, div_pow, one_pow, one_pow]
    field_simp
  refine ⟨?_, by rw [← hplus]; exact hstep.2⟩
  refine le_trans ?_ hstep.1
  rw [hminus]
  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
  -- Bernoulli in both directions: `(1-e)^a + (1+e)^a ≥ 2`
  have hb1 := one_add_mul_le_pow
    (a := -((2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d))) (by linarith) (d - p)
  have hb2 := one_add_mul_le_pow
    (a := (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) (by linarith) (d - p)
  have hr1 : (1 : ℝ) + -((2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d))
      = 1 - (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) := by ring
  rw [hr1] at hb1
  nlinarith [hb1, hb2]

/-- **§4(b).**  Conditioning on the prefix **span** rather than on a raw prefix preserves the
bounds of §4(a): every prefix representation in the fiber is saturated (by
`isSatAdvice_of_sigmaAdv_MGr`, the column/row argument of §2), so the raw estimate holds
uniformly over the fiber and therefore survives averaging over all prefix representations.

The event `Ev` is arbitrary — it need not factor through `σ(𝒜)`.  Theorem 4.1 uses both cases:
the containment event `σ(𝒜) ⊆ Z` of §4(a), which does, and the saturation-failure event of
§4(c), which does not. -/
theorem condProb_prefixSpan_of_raw {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hpd : p < d) (hdvd : 2 ^ d ∣ R)
    {P : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P)
    (Ev : MixedAdvice ι t d (advLength d (satMult R d)) → Prop) {lo hi : ℝ}
    (hraw : ∀ A' : MixedAdvice ι t p (advLength p (2 ^ (d - p) * satMult R d)),
      IsSatAdvice p (2 ^ (d - p) * satMult R d) J Es A' →
      sigmaAdv J (2 ^ (d - p) * satMult R d) A' = P →
      lo ≤ condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
            (fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A') Ev ∧
        condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
            (fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A') Ev ≤ hi) :
    lo ≤ condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
          (fun A => Mspan J (satMult R d) A (lowSpace hpd.le) = P) Ev ∧
      condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
          (fun A => Mspan J (satMult R d) A (lowSpace hpd.le) = P) Ev ≤ hi := by
  classical
  have hq₁le : advLength p (2 ^ (d - p) * satMult R d) ≤ advLength d (satMult R d) :=
    advLength_sub_le hpd.le
  have hPm : MGr J Es p (2 ^ (d - p) * satMult R d) P := by
    rw [← satMult_of_le hpd.le hdvd]
    exact hP
  -- the conditioning event, read through the sub-advice
  have hCiff : ∀ A : MixedAdvice ι t d (advLength d (satMult R d)),
      Mspan J (satMult R d) A (lowSpace hpd.le)
        = sigmaAdv J (2 ^ (d - p) * satMult R d) (subAdvice hpd.le hq₁le A) :=
    fun A => Mspan_lowSpace J (satMult R d) hpd.le hq₁le le_rfl A
  rw [condProb_eq_finsetProb]
  set T := (adviceFinset (q := advLength d (satMult R d)) J Es).filter
    (fun A => Mspan J (satMult R d) A (lowSpace hpd.le) = P) with hTdef
  -- every raw prefix occurring in the conditioning event is saturated and represents `P`
  have himg : ∀ A' ∈ T.image (subAdvice hpd.le hq₁le),
      IsSatAdvice p (2 ^ (d - p) * satMult R d) J Es A' ∧
        sigmaAdv J (2 ^ (d - p) * satMult R d) A' = P := by
    intro A' hA'
    obtain ⟨A, hA, rfl⟩ := Finset.mem_image.1 hA'
    rw [hTdef, Finset.mem_filter, mem_adviceFinset] at hA
    have hspan : sigmaAdv J (2 ^ (d - p) * satMult R d) (subAdvice hpd.le hq₁le A) = P := by
      rw [← hCiff A]; exact hA.2
    refine ⟨isSatAdvice_of_sigmaAdv_MGr (isAdvice_subAdvice hpd.le hq₁le hA.1) ?_, hspan⟩
    rw [hspan]
    exact hPm
  -- the fibres of the sub-advice map inside the conditioning event are the raw fibres
  have hfib : ∀ A' : MixedAdvice ι t p (advLength p (2 ^ (d - p) * satMult R d)),
      sigmaAdv J (2 ^ (d - p) * satMult R d) A' = P →
      (T.filter fun A => subAdvice hpd.le hq₁le A = A')
        = (adviceFinset (q := advLength d (satMult R d)) J Es).filter
            fun A => subAdvice hpd.le hq₁le A = A' := by
    intro A' hA'P
    ext A
    simp only [hTdef, Finset.mem_filter, mem_adviceFinset]
    constructor
    · rintro ⟨⟨h1, -⟩, h3⟩
      exact ⟨h1, h3⟩
    · rintro ⟨h1, h3⟩
      exact ⟨⟨h1, by rw [hCiff A, h3, hA'P]⟩, h3⟩
  -- the conditioning event is not null
  obtain ⟨A₀, hA₀, hA₀span⟩ := hPm
  have hTne : T.Nonempty := by
    refine ⟨extendAdvice hpd.le hq₁le A₀, ?_⟩
    rw [hTdef, Finset.mem_filter, mem_adviceFinset]
    exact ⟨isAdvice_extendAdvice hpd.le hq₁le hA₀.1,
      by rw [hCiff, subAdvice_extendAdvice, hA₀span]⟩
  refine finsetProb_mem_of_fiberwise (subAdvice hpd.le hq₁le) _ hTne ?_
  intro A' hA'
  obtain ⟨hsat, hspan⟩ := himg A' hA'
  rw [hfib A' hspan, ← condProb_eq_finsetProb]
  exact hraw A' hsat hspan

/-! ### §4(c): a dependent family with an independent prefix -/

/-- If a family is dependent but its first `m` members are independent, some later member lies in
the span of its predecessors.  (Contrapositive: extend the independent prefix one step at a time
with `linearIndependent_finSnoc`.) -/
theorem exists_mem_span_predecessors {M : Type*} [AddCommGroup M] [Module (ZMod 2) M]
    {n m : ℕ} (hmn : m ≤ n) (v : Fin n → M)
    (hpre : LinearIndependent (ZMod 2) fun k : Fin m => v (Fin.castLE hmn k))
    (hdep : ¬ LinearIndependent (ZMod 2) v) :
    ∃ k : ℕ, ∃ hk : k < n, m ≤ k ∧
      v ⟨k, hk⟩ ∈ Submodule.span (ZMod 2)
        (Set.range fun i : Fin k => v (Fin.castLE (le_of_lt hk) i)) := by
  by_contra hcon
  push_neg at hcon
  -- every prefix of length `j ≥ m` is independent
  have key : ∀ j : ℕ, ∀ hj : j ≤ n, m ≤ j →
      LinearIndependent (ZMod 2) fun i : Fin j => v (Fin.castLE hj i) := by
    intro j
    induction j with
    | zero => intro hj hm0; simpa [Nat.le_zero.1 hm0] using hpre
    | succ j ih =>
        intro hj hm
        rcases Nat.lt_or_ge m (j + 1) with hlt | hge
        · -- `m ≤ j`, so extend the length-`j` prefix
          have hmj : m ≤ j := by omega
          have hjn : j ≤ n := by omega
          have hind := ih hjn hmj
          have hjlt : j < n := by omega
          have hsnoc : (fun i : Fin (j + 1) => v (Fin.castLE hj i))
              = Fin.snoc (fun i : Fin j => v (Fin.castLE hjn i)) (v ⟨j, hjlt⟩) := by
            funext i
            refine Fin.lastCases ?_ ?_ i
            · rw [Fin.snoc_last]
              exact congrArg v (Fin.ext rfl)
            · intro i'
              rw [Fin.snoc_castSucc]
              exact congrArg v (Fin.ext rfl)
          rw [hsnoc]
          refine linearIndependent_finSnoc.2 ⟨hind, ?_⟩
          have := hcon j hjlt hmj
          intro hmem
          exact this (by
            refine Submodule.span_mono ?_ hmem
            rintro z ⟨i, rfl⟩
            exact ⟨i, rfl⟩)
        · -- `j + 1 ≤ m`, so `j + 1 = m`
          have : j + 1 = m := by omega
          subst this
          simpa using hpre
  have hn := key n le_rfl (hmn)
  simp only [Fin.castLE_rfl] at hn
  exact hdep (by simpa using hn)

/-! ### §4(c): updating one vector coordinate of an advice sequence -/

/-- Replace the vector entry at `(c, idx)` of an advice sequence by `v`. -/
def updVec {t ℓ q : ℕ} (c : Fin t) (idx : Fin q) (v : F2Vec ι) (A : MixedAdvice ι t ℓ q) :
    MixedAdvice ι t ℓ q :=
  ⟨A.tensor, fun j m => if j = c ∧ m = idx then v else A.vec j m⟩

@[simp] theorem updVec_tensor {t ℓ q : ℕ} (c : Fin t) (idx : Fin q) (v : F2Vec ι)
    (A : MixedAdvice ι t ℓ q) : (updVec c idx v A).tensor = A.tensor := rfl

@[simp] theorem updVec_vec_self {t ℓ q : ℕ} (c : Fin t) (idx : Fin q) (v : F2Vec ι)
    (A : MixedAdvice ι t ℓ q) : (updVec c idx v A).vec c idx = v := by
  simp [updVec]

theorem updVec_vec_of_ne {t ℓ q : ℕ} {c j : Fin t} {idx m : Fin q} {v : F2Vec ι}
    {A : MixedAdvice ι t ℓ q} (h : ¬ (j = c ∧ m = idx)) :
    (updVec c idx v A).vec j m = A.vec j m := by
  simp only [updVec, if_neg h]

theorem updVec_self {t ℓ q : ℕ} (c : Fin t) (idx : Fin q) (A : MixedAdvice ι t ℓ q) :
    updVec c idx (A.vec c idx) A = A := by
  refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
  by_cases h : j = c ∧ m = idx
  · obtain ⟨rfl, rfl⟩ := h
    rw [updVec_vec_self]
  · rw [updVec_vec_of_ne h]

theorem updVec_updVec {t ℓ q : ℕ} (c : Fin t) (idx : Fin q) (v w : F2Vec ι)
    (A : MixedAdvice ι t ℓ q) :
    updVec c idx v (updVec c idx w A) = updVec c idx v A := by
  refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
  by_cases h : j = c ∧ m = idx
  · obtain ⟨rfl, rfl⟩ := h
    rw [updVec_vec_self, updVec_vec_self]
  · rw [updVec_vec_of_ne h, updVec_vec_of_ne h, updVec_vec_of_ne h]

/-- `𝔽₂^S` has exactly `2^{|S|}` elements. -/
theorem card_filter_mem_coordSubspace (S : Finset ι) :
    (Finset.univ.filter fun x : F2Vec ι => x ∈ coordSubspace S).card = 2 ^ S.card := by
  classical
  rw [← Fintype.card_subtype]
  have h := Module.card_eq_pow_finrank (K := ZMod 2) (V := coordSubspace S)
  rw [ZMod.card, finrank_coordSubspace] at h
  simpa using h

/-- The span of `k` vectors has at most `2^k` elements. -/
theorem card_filter_mem_span_le {k : ℕ} (v : Fin k → F2Vec ι) :
    (Finset.univ.filter
        fun x : F2Vec ι => x ∈ Submodule.span (ZMod 2) (Set.range v)).card ≤ 2 ^ k := by
  classical
  rw [← Fintype.card_subtype]
  have h := Module.card_eq_pow_finrank (K := ZMod 2)
    (V := Submodule.span (ZMod 2) (Set.range v))
  rw [ZMod.card] at h
  have hle : Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) ≤ k := by
    refine le_trans (finrank_span_le_card (R := ZMod 2) (Set.range v)) ?_
    rw [Set.toFinset_range]
    exact le_trans (Finset.card_image_le) (by simp)
  calc Fintype.card {x : F2Vec ι // x ∈ Submodule.span (ZMod 2) (Set.range v)}
      = 2 ^ Module.finrank (ZMod 2) (Submodule.span (ZMod 2) (Set.range v)) := by simpa using h
    _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hle

/-! ### §4(c): one free vector coordinate is uniform in `𝔽₂^{E_c}` -/

/-- **§4(c), the one-step estimate.**  Conditioned on a fixed level-`q₀` prefix, the vector entry
at a critical `(c, idx)` beyond the prefix is uniform in `𝔽₂^{E'_c}`; so the probability that it
falls into the span of `k` vectors that do not themselves depend on that entry is at most
`2^{k - n_c}`.

The hypothesis `hg` ("`g` does not read the coordinate `(c, idx)`") is what makes the event
constant on the fibres of `A ↦ updVec c idx 0 A`, and `hidx` is what makes the coordinate free
(rather than pinned by the conditioning). -/
theorem finsetProb_vec_mem_span_le {t ℓ q q₀ q₁ k : ℕ} {J : Finset (Fin t)}
    {Es : Fin t → Finset ι} {c : Fin t} (hc : c ∈ J) (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A' : MixedAdvice ι t q₀ q₁) {idx : Fin q} (hidx : q₁ ≤ (idx : ℕ))
    (g : MixedAdvice ι t ℓ q → Fin k → F2Vec ι)
    (hg : ∀ (A : MixedAdvice ι t ℓ q) (v : F2Vec ι), g (updVec c idx v A) = g A) :
    finsetProb ((adviceFinset (q := q) J Es).filter fun A => subAdvice hℓ hq A = A')
        (fun A => A.vec c idx ∈ Submodule.span (ZMod 2) (Set.range (g A)))
      ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ ((Es c).card) := by
  classical
  set T := (adviceFinset (q := q) J Es).filter fun A => subAdvice hℓ hq A = A' with hTdef
  set Ev : MixedAdvice ι t ℓ q → Prop :=
    fun A => A.vec c idx ∈ Submodule.span (ZMod 2) (Set.range (g A)) with hEvdef
  -- updating the free coordinate by a legal value keeps us inside the conditioning event
  have hmemT : ∀ A ∈ T, ∀ v ∈ coordSubspace (Es c), updVec c idx v A ∈ T := by
    intro A hA v hv
    rw [hTdef, Finset.mem_filter, mem_adviceFinset] at hA ⊢
    refine ⟨⟨fun j hj => ⟨fun b => (hA.1.1 j hj).1 b, fun m => ?_⟩,
      fun c' hc' => ⟨fun m => ?_, fun b => (hA.1.2 c' hc').2 b⟩⟩, ?_⟩
    · rw [updVec_vec_of_ne (fun h => hj (by rw [h.1]; exact hc))]
      exact (hA.1.1 j hj).2 m
    · by_cases h : c' = c ∧ m = idx
      · obtain ⟨rfl, rfl⟩ := h
        rw [updVec_vec_self]
        exact hv
      · rw [updVec_vec_of_ne h]
        exact (hA.1.2 c' hc').1 m
    · rw [← hA.2]
      refine MixedAdvice.ext rfl (funext fun j => funext fun m => ?_)
      simp only [subAdvice_vec]
      refine updVec_vec_of_ne fun h => ?_
      have hm : (m : ℕ) < q₁ := m.2
      have : ((Fin.castLE hq m : Fin q) : ℕ) = (idx : ℕ) := by rw [h.2]
      simp only [Fin.coe_castLE] at this
      omega
  rcases T.eq_empty_or_nonempty with hTe | hTne
  · rw [hTe, finsetProb_eq_card_div]
    simp only [Finset.filter_empty, Finset.card_empty, Nat.cast_zero, zero_div]
    positivity
  refine (finsetProb_mem_of_fiberwise (lo := 0)
    (hi := (2 : ℝ) ^ k / (2 : ℝ) ^ ((Es c).card))
    (fun A => updVec c idx 0 A) Ev hTne ?_).2
  intro B hB
  refine ⟨finsetProb_nonneg _ _, ?_⟩
  obtain ⟨A₀, hA₀T, hA₀⟩ := Finset.mem_image.1 hB
  have hzero : (0 : F2Vec ι) ∈ coordSubspace (Es c) := Submodule.zero_mem _
  have hBT : B ∈ T := by rw [← hA₀]; exact hmemT A₀ hA₀T 0 hzero
  have hB0 : updVec c idx 0 B = B := by
    rw [← hA₀, updVec_updVec]
  set S := T.filter (fun A => updVec c idx 0 A = B) with hSdef
  -- every member of the fibre is `B` with its free coordinate replaced
  have hSrep : ∀ A ∈ S, updVec c idx (A.vec c idx) B = A := by
    intro A hA
    rw [hSdef, Finset.mem_filter] at hA
    rw [← hA.2, updVec_updVec, updVec_self]
  have hSmem : ∀ A ∈ S, A.vec c idx ∈ coordSubspace (Es c) := by
    intro A hA
    rw [hSdef, Finset.mem_filter, hTdef, Finset.mem_filter, mem_adviceFinset] at hA
    exact (hA.1.1.2 c hc).1 idx
  -- the fibre has exactly `2^{n_c}` members
  have hScard : S.card = 2 ^ (Es c).card := by
    rw [← card_filter_mem_coordSubspace (ι := ι) (Es c)]
    refine Finset.card_bij (fun A _ => A.vec c idx) ?_ ?_ ?_
    · intro A hA
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hSmem A hA
    · intro A hA A₂ hA₂ he
      rw [← hSrep A hA, ← hSrep A₂ hA₂, he]
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨updVec c idx v B, ?_, by rw [updVec_vec_self]⟩
      rw [hSdef, Finset.mem_filter]
      exact ⟨hmemT B hBT v hv, by rw [updVec_updVec, hB0]⟩
  -- on the fibre the event is membership in one fixed span
  have hSev : (S.filter Ev).card ≤ 2 ^ k := by
    refine le_trans ?_ (card_filter_mem_span_le (ι := ι) (g B))
    refine Finset.card_le_card_of_injOn (fun A => A.vec c idx) ?_ ?_
    · intro A hA
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA
      simp only [Finset.coe_filter, Finset.mem_univ, Set.mem_setOf_eq, true_and]
      have hgA : g A = g B := by
        conv_lhs => rw [← hSrep A hA.1]
        exact hg B (A.vec c idx)
      have h2 := hA.2
      rw [hEvdef] at h2
      rwa [hgA] at h2
    · intro A hA A₂ hA₂ he
      simp only [Finset.coe_filter, Set.mem_setOf_eq] at hA hA₂
      rw [← hSrep A hA.1, ← hSrep A₂ hA₂.1]
      exact congrArg (fun v => updVec c idx v B) he
  rw [finsetProb_eq_card_div, hScard]
  have hnum : ((S.filter Ev).card : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hSev
  have hden : (0 : ℝ) < ((2 ^ (Es c).card : ℕ) : ℝ) := by positivity
  rw [div_le_div_iff₀ hden (by positivity)]
  have : ((2 ^ (Es c).card : ℕ) : ℝ) = (2 : ℝ) ^ (Es c).card := by push_cast; ring
  rw [this]
  nlinarith [hnum, pow_pos (by norm_num : (0:ℝ) < 2) k,
    pow_pos (by norm_num : (0:ℝ) < 2) (Es c).card]

/-- The union bound for `finsetProb` over a finite index set. -/
theorem finsetProb_le_sum_of_cover {α β : Type*} [DecidableEq β] {T : Finset α} (Ev : α → Prop)
    (E : β → α → Prop) (I : Finset β) (hsub : ∀ a ∈ T, Ev a → ∃ i ∈ I, E i a) :
    finsetProb T Ev ≤ ∑ i ∈ I, finsetProb T (E i) := by
  classical
  have hcard : (T.filter Ev).card ≤ ∑ i ∈ I, (T.filter (E i)).card := by
    refine le_trans (Finset.card_le_card ?_) (Finset.card_biUnion_le)
    intro a ha
    rw [Finset.mem_filter] at ha
    obtain ⟨i, hiI, hi⟩ := hsub a ha.1 ha.2
    exact Finset.mem_biUnion.2 ⟨i, hiI, Finset.mem_filter.2 ⟨ha.1, hi⟩⟩
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · rw [finsetProb_eq_card_div, h0]
    simp only [Nat.cast_zero, div_zero]
    exact Finset.sum_nonneg fun i _ => finsetProb_nonneg _ _
  · rw [finsetProb_eq_card_div]
    have hTpos : (0 : ℝ) < (T.card : ℝ) := by exact_mod_cast hpos
    rw [div_le_iff₀ hTpos, Finset.sum_mul]
    have hstep : ∀ i ∈ I, finsetProb T (E i) * (T.card : ℝ) = ((T.filter (E i)).card : ℝ) := by
      intro i _
      rw [finsetProb_eq_card_div, div_mul_cancel₀ _ hTpos.ne']
    rw [Finset.sum_congr rfl hstep]
    have hcast : ((T.filter Ev).card : ℝ) ≤ ((∑ i ∈ I, (T.filter (E i)).card : ℕ) : ℝ) := by
      exact_mod_cast hcard
    rwa [Nat.cast_sum] at hcast

theorem advEntry_updVec_of_ne {t ℓ q : ℕ} (c : Fin t) (idx : Fin q) (v : F2Vec ι)
    (A : MixedAdvice ι t ℓ q) {n : ℕ} (hn : n ≠ (idx : ℕ)) :
    advEntry ((updVec c idx v A).vec c) n = advEntry (A.vec c) n := by
  unfold advEntry
  by_cases h : n < q
  · rw [dif_pos h, dif_pos h]
    exact updVec_vec_of_ne fun hh => hn (by rw [← hh.2])
  · rw [dif_neg h, dif_neg h]

/-- `finsetProb_vec_mem_span_le` in the `advEntry` form the saturation condition uses. -/
theorem finsetProb_advEntry_mem_span_le {t ℓ q q₀ q₁ k : ℕ} {J : Finset (Fin t)}
    {Es : Fin t → Finset ι} {c : Fin t} (hc : c ∈ J) (hℓ : q₀ ≤ ℓ) (hq : q₁ ≤ q)
    (A' : MixedAdvice ι t q₀ q₁) {n : ℕ} (hn : n < q) (hidx : q₁ ≤ n)
    (g : MixedAdvice ι t ℓ q → Fin k → F2Vec ι)
    (hg : ∀ (A : MixedAdvice ι t ℓ q) (v : F2Vec ι), g (updVec c ⟨n, hn⟩ v A) = g A) :
    finsetProb ((adviceFinset (q := q) J Es).filter fun A => subAdvice hℓ hq A = A')
        (fun A => advEntry (A.vec c) n ∈ Submodule.span (ZMod 2) (Set.range (g A)))
      ≤ (2 : ℝ) ^ k / (2 : ℝ) ^ ((Es c).card) := by
  have hfun : (fun A : MixedAdvice ι t ℓ q =>
        advEntry (A.vec c) n ∈ Submodule.span (ZMod 2) (Set.range (g A)))
      = fun A : MixedAdvice ι t ℓ q =>
        A.vec c ⟨n, hn⟩ ∈ Submodule.span (ZMod 2) (Set.range (g A)) := by
    funext A
    rw [advEntry_of_lt _ hn]
  rw [hfun]
  exact finsetProb_vec_mem_span_le hc hℓ hq A' (idx := ⟨n, hn⟩) hidx g hg

/-! ### §4(c): one of the `2|J|` independent families -/

/-- **§4(c), one independent family.**  Conditioned on a saturated level-`p` prefix, the
even-indexed (`r = 0`) or odd-indexed (`r = 1`) family of the critical block `c` fails to be
independent with probability less than `2^{m_d - n_c}`: the prefix of length `m_p` is already
independent, so failure forces one of the *free* vectors into the span of its predecessors, and
that vector is uniform in `𝔽₂^{E'_c}`. -/
theorem finsetProb_notIndep_le {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hpd : p < d)
    (A' : MixedAdvice ι t p (advLength p (2 ^ (d - p) * satMult R d)))
    (hA' : IsSatAdvice p (2 ^ (d - p) * satMult R d) J Es A')
    {c : Fin t} (hc : c ∈ J) {r : ℕ} (hr : r < 2) :
    finsetProb ((adviceFinset (q := advLength d (satMult R d)) J Es).filter
        fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A')
        (fun A => ¬ LinearIndependent (ZMod 2)
          fun kk : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A.vec c) (2 * (kk : ℕ) + r))
      ≤ (2 : ℝ) ^ (satMult R d * (2 ^ d - 1)) / (2 : ℝ) ^ ((Es c).card) := by
  classical
  have hle : advLength p (2 ^ (d - p) * satMult R d) ≤ advLength d (satMult R d) :=
    advLength_sub_le hpd.le
  have hqd : advLength d (satMult R d) = 2 * (satMult R d * (2 ^ d - 1)) := by
    rw [advLength]; ring
  have hqp : advLength p (2 ^ (d - p) * satMult R d)
      = 2 * (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) := by rw [advLength]; ring
  have hMp : 2 ^ (d - p) * satMult R d * (2 ^ p - 1) ≤ satMult R d * (2 ^ d - 1) := by
    refine Nat.le_of_mul_le_mul_left ?_ (by norm_num : 0 < 2)
    rw [← hqp, ← hqd]
    exact hle
  -- the conditioning event forces the level-`p` prefix of the family to be independent
  have hprefix : ∀ A ∈ (adviceFinset (q := advLength d (satMult R d)) J Es).filter
      (fun A => subAdvice hpd.le hle A = A'),
      LinearIndependent (ZMod 2)
        fun kk : Fin (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) =>
          advEntry (A.vec c) (2 * (kk : ℕ) + r) := by
    intro A hA
    have hAA' : subAdvice hpd.le hle A = A' := (Finset.mem_filter.1 hA).2
    have hent : ∀ n : ℕ, n < advLength p (2 ^ (d - p) * satMult R d) →
        advEntry (A.vec c) n = advEntry (A'.vec c) n := by
      intro n hn
      rw [advEntry_of_lt _ (lt_of_lt_of_le hn hle), advEntry_of_lt _ hn, ← hAA']
      rfl
    have hsat := hA'.2 c hc
    have hbnd : ∀ kk : Fin (2 ^ (d - p) * satMult R d * (2 ^ p - 1)),
        2 * (kk : ℕ) + r < advLength p (2 ^ (d - p) * satMult R d) := by
      intro kk
      have := kk.2
      omega
    rcases (by omega : r = 0 ∨ r = 1) with rfl | rfl
    · have hfe : (fun kk : Fin (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) =>
          advEntry (A.vec c) (2 * (kk : ℕ) + 0))
          = fun kk : Fin (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) =>
            advEntry (A'.vec c) (2 * (kk : ℕ)) := by
        funext kk
        rw [hent _ (hbnd kk), Nat.add_zero]
      rw [hfe]
      exact hsat.1
    · have hfe : (fun kk : Fin (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) =>
          advEntry (A.vec c) (2 * (kk : ℕ) + 1))
          = fun kk : Fin (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) =>
            advEntry (A'.vec c) (2 * (kk : ℕ) + 1) := by
        funext kk
        rw [hent _ (hbnd kk)]
      rw [hfe]
      exact hsat.2
  -- union bound over the free positions
  refine le_trans (finsetProb_le_sum_of_cover _
    (fun κ A => advEntry (A.vec c) (2 * κ + r) ∈ Submodule.span (ZMod 2)
      (Set.range fun i : Fin κ => advEntry (A.vec c) (2 * (i : ℕ) + r)))
    (Finset.Ico (2 ^ (d - p) * satMult R d * (2 ^ p - 1)) (satMult R d * (2 ^ d - 1))) ?_) ?_
  · intro A hA hdep
    obtain ⟨κ, hκ, hκge, hmem⟩ := exists_mem_span_predecessors hMp
      (fun kk : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A.vec c) (2 * (kk : ℕ) + r))
      (hprefix A hA) hdep
    exact ⟨κ, Finset.mem_Ico.2 ⟨hκge, hκ⟩, hmem⟩
  · -- each term is at most `2^κ / 2^{n_c}`
    have hterm : ∀ κ ∈ Finset.Ico (2 ^ (d - p) * satMult R d * (2 ^ p - 1))
        (satMult R d * (2 ^ d - 1)),
        finsetProb ((adviceFinset (q := advLength d (satMult R d)) J Es).filter
            fun A => subAdvice hpd.le hle A = A')
          (fun A => advEntry (A.vec c) (2 * κ + r) ∈ Submodule.span (ZMod 2)
            (Set.range fun i : Fin κ => advEntry (A.vec c) (2 * (i : ℕ) + r)))
          ≤ (2 : ℝ) ^ κ / (2 : ℝ) ^ ((Es c).card) := by
      intro κ hκ
      rw [Finset.mem_Ico] at hκ
      have hn : 2 * κ + r < advLength d (satMult R d) := by omega
      have hidx : advLength p (2 ^ (d - p) * satMult R d) ≤ 2 * κ + r := by omega
      refine finsetProb_advEntry_mem_span_le hc hpd.le hle A' hn hidx _ ?_
      intro A v
      funext i
      refine advEntry_updVec_of_ne c ⟨2 * κ + r, hn⟩ v A ?_
      have := i.2
      simp only []
      omega
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [← Finset.sum_div]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    calc ∑ κ ∈ Finset.Ico (2 ^ (d - p) * satMult R d * (2 ^ p - 1))
          (satMult R d * (2 ^ d - 1)), (2 : ℝ) ^ κ
        ≤ ∑ κ ∈ Finset.range (satMult R d * (2 ^ d - 1)), (2 : ℝ) ^ κ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun _ _ _ => by positivity)
          intro κ hκ
          rw [Finset.mem_Ico] at hκ
          exact Finset.mem_range.2 hκ.2
      _ = (2 : ℝ) ^ (satMult R d * (2 ^ d - 1)) - 1 := by
          rw [geom_sum_eq (by norm_num)]
          ring
      _ ≤ (2 : ℝ) ^ (satMult R d * (2 ^ d - 1)) := by linarith

/-- **§4(c), the saturation failure bound.** Conditioned on a fixed saturated raw level-`p`
prefix, uniform raw level-`d` advice fails to be saturated with probability at most `δ_sat`:
extending one independent family from length `m_p` to length `m_d` fails with probability less
than `∑_{v=m_p}^{m_d-1} 2^{v-n_c} < 2^{m_d-n_c}`, and there is a left and a right family per
critical block.

The conditioning must be on the prefix: for an arbitrary conditioning event the bound fails
(condition on non-saturation). -/
theorem prob_not_satAdvice_le {t p d R : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hpd : p < d) (hdvd : 2 ^ d ∣ R) (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card)
    (A' : MixedAdvice ι t p (advLength p (2 ^ (d - p) * satMult R d)))
    (hA' : IsSatAdvice p (2 ^ (d - p) * satMult R d) J Es A') :
    condProb (adviceFinset (q := advLength d (satMult R d)) J Es)
        (fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A')
        (fun A => ¬ IsSatAdvice d (satMult R d) J Es A)
      ≤ deltaSat J Es (satMass R d) := by
  classical
  rw [condProb_eq_finsetProb]
  refine le_trans (finsetProb_le_sum_of_cover _
    (fun cr : Fin t × ℕ => fun A => ¬ LinearIndependent (ZMod 2)
      fun kk : Fin (satMult R d * (2 ^ d - 1)) => advEntry (A.vec cr.1) (2 * (kk : ℕ) + cr.2))
    (J ×ˢ ({0, 1} : Finset ℕ)) ?_) ?_
  · intro A hA hbad
    rw [Finset.mem_filter, mem_adviceFinset] at hA
    have hsat : ¬ ∀ c ∈ J, IsSaturated d (satMult R d) (A.vec c) := fun h => hbad ⟨hA.1, h⟩
    push_neg at hsat
    obtain ⟨c, hc, hcbad⟩ := hsat
    rw [IsSaturated, not_and_or] at hcbad
    rcases hcbad with h | h
    · exact ⟨(c, 0), Finset.mem_product.2 ⟨hc, by simp⟩, by simpa using h⟩
    · exact ⟨(c, 1), Finset.mem_product.2 ⟨hc, by simp⟩, h⟩
  · have hterm : ∀ cr ∈ J ×ˢ ({0, 1} : Finset ℕ),
        finsetProb ((adviceFinset (q := advLength d (satMult R d)) J Es).filter
            fun A => subAdvice hpd.le (advLength_sub_le hpd.le) A = A')
          (fun A => ¬ LinearIndependent (ZMod 2)
            fun kk : Fin (satMult R d * (2 ^ d - 1)) =>
              advEntry (A.vec cr.1) (2 * (kk : ℕ) + cr.2))
          ≤ (2 : ℝ) ^ (satMult R d * (2 ^ d - 1)) / (2 : ℝ) ^ ((Es cr.1).card) := by
      intro cr hcr
      rw [Finset.mem_product] at hcr
      refine finsetProb_notIndep_le hpd A' hA' hcr.1 ?_
      have := hcr.2
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      omega
    refine le_trans (Finset.sum_le_sum hterm) ?_
    rw [Finset.sum_product, deltaSat,
      show satMass R d = satMult R d * (2 ^ d - 1) from by rw [satMass]; ring]
    refine Finset.sum_le_sum fun c _ => ?_
    rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)]
    ring_nf
    rfl

/-- **§4(c), the effect of conditioning on a high-probability event**: `|P[E] - P[E | M]|` is at
most `P[¬M]`.  (`P[E] - P[E|M] = P[¬M]·(P[E|¬M] - P[E|M])`, and both conditional probabilities lie
in `[0,1]`.)  With the `x/0 = 0` convention the degenerate case `P[M] = 0` is covered too, since
then `P[¬M] = 1`.

This is how the saturation failure probability `δ_sat` enters (4.1) additively. -/
theorem abs_finsetProb_sub_filter_le {α : Type*} (S : Finset α) (M E : α → Prop) :
    |finsetProb S E - finsetProb (S.filter M) E| ≤ finsetProb S (fun a => ¬ M a) := by
  classical
  rw [finsetProb_eq_card_div, finsetProb_eq_card_div, finsetProb_eq_card_div]
  rcases S.eq_empty_or_nonempty with rfl | hS
  · simp
  have hnpos : (0 : ℝ) < (S.card : ℝ) := by exact_mod_cast Finset.card_pos.2 hS
  -- split the numerator of `P[E]` along `M`
  have hsplit : ((S.filter M).filter E).card + ((S.filter fun a => ¬ M a).filter E).card
      = (S.filter E).card := by
    have h := Finset.card_filter_add_card_filter_not (s := S.filter E) (p := M)
    have h1 : (S.filter E).filter M = (S.filter M).filter E := by
      ext a; simp only [Finset.mem_filter]; tauto
    have h2 : ((S.filter E).filter fun a => ¬ M a) = (S.filter fun a => ¬ M a).filter E := by
      ext a; simp only [Finset.mem_filter]; tauto
    rw [h1, h2] at h
    exact h
  have hmk : (S.filter M).card + (S.filter fun a => ¬ M a).card = S.card :=
    Finset.card_filter_add_card_filter_not _
  have hA : ((S.filter M).filter E).card ≤ (S.filter M).card := Finset.card_filter_le _ _
  have hB : ((S.filter fun a => ¬ M a).filter E).card ≤ (S.filter fun a => ¬ M a).card :=
    Finset.card_filter_le _ _
  -- real-valued abbreviations
  set A : ℝ := (((S.filter M).filter E).card : ℝ) with hAdef
  set B : ℝ := (((S.filter fun a => ¬ M a).filter E).card : ℝ) with hBdef
  set m : ℝ := ((S.filter M).card : ℝ) with hmdef
  set k : ℝ := ((S.filter fun a => ¬ M a).card : ℝ) with hkdef
  have hAB : ((S.filter E).card : ℝ) = A + B := by rw [hAdef, hBdef]; exact_mod_cast hsplit.symm
  have hn : (S.card : ℝ) = m + k := by rw [hmdef, hkdef]; exact_mod_cast hmk.symm
  have hAm : A ≤ m := by rw [hAdef, hmdef]; exact_mod_cast hA
  have hBk : B ≤ k := by rw [hBdef, hkdef]; exact_mod_cast hB
  have hA0 : 0 ≤ A := by rw [hAdef]; positivity
  have hB0 : 0 ≤ B := by rw [hBdef]; positivity
  have hm0 : 0 ≤ m := by rw [hmdef]; positivity
  have hk0 : 0 ≤ k := by rw [hkdef]; positivity
  rw [hAB, hn] at *
  rcases eq_or_lt_of_le hm0 with hm | hmpos
  · -- the conditioning set is empty: `A = 0` and the second term is `0/0 = 0`
    have hAzero : A = 0 := le_antisymm (hAm.trans hm.symm.le) hA0
    rw [← hm, hAzero]
    simp only [div_zero, sub_zero, zero_add]
    rw [abs_of_nonneg (by positivity)]
    exact div_le_div_of_nonneg_right hBk (by linarith) |>.trans_eq rfl
  · have hmk0 : (0 : ℝ) < m + k := by linarith
    rw [abs_sub_le_iff]
    constructor
    · rw [div_sub_div _ _ hmk0.ne' hmpos.ne', div_le_div_iff₀ (by positivity) hmk0]
      have h1 : (A + B) * m - (m + k) * A ≤ k * m := by
        nlinarith [mul_le_mul_of_nonneg_right hBk hm0, mul_nonneg hk0 hA0]
      calc ((A + B) * m - (m + k) * A) * (m + k) ≤ (k * m) * (m + k) :=
            mul_le_mul_of_nonneg_right h1 hmk0.le
        _ = k * ((m + k) * m) := by ring
    · rw [div_sub_div _ _ hmpos.ne' hmk0.ne', div_le_div_iff₀ (by positivity) hmk0]
      have h1 : A * (m + k) - m * (A + B) ≤ k * m := by
        nlinarith [mul_le_mul_of_nonneg_right hAm hk0, mul_nonneg hm0 hB0]
      calc (A * (m + k) - m * (A + B)) * (m + k) ≤ (k * m) * (m + k) :=
            mul_le_mul_of_nonneg_right h1 hmk0.le
        _ = k * (m * (m + k)) := by ring

/-- `𝒜*_J(ℰ',d,s)` is the saturated part of `𝒜_J(ℰ',d,s)`: the two sample spaces of §4(c) are
related by a `Finset.filter`. -/
theorem satAdviceFinset_eq_filter {t d q s : ℕ} (J : Finset (Fin t)) (Es : Fin t → Finset ι) :
    satAdviceFinset (q := q) d s J Es
      = (adviceFinset (q := q) J Es).filter (fun A => ∀ c ∈ J, IsSaturated d s (A.vec c)) := by
  classical
  ext A
  rw [mem_satAdviceFinset, Finset.mem_filter, mem_adviceFinset]
  exact ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

/-- **The raw-versus-saturated defect of §4(c), at an arbitrary conditioning and an arbitrary
event.** Replacing the sample space `𝒜_J(ℰ',ℓ,s)` by its saturated part `𝒜*_J(ℰ',ℓ,s)` moves any
conditional probability by at most the conditional mass of the saturation-failure event.

It is used by `prob_code_le_bounds` below (Theorem 4.1) and by `tv_condProb_sigmaAdv_le`
(Proposition 6.23, in `Hardness.FourToOne.Inner.LowRankExtension`). The two uses condition on
different events: Proposition 6.23 on a prefix span alone, and Step 3 of §6.4.3 of the paper on a
prefix span and a zoom-out containment (`hagree` in Lemma 6.25). The bound on the failure mass
itself is `condProb_prefixSpan_of_raw`, stated for conditioning on the prefix span. -/
theorem abs_condProb_advice_sub_satAdvice_le {t ℓ q s : ℕ} (J : Finset (Fin t))
    (Es : Fin t → Finset ι) (Cond Ev : MixedAdvice ι t ℓ q → Prop) :
    |condProb (adviceFinset (q := q) J Es) Cond Ev
        - condProb (satAdviceFinset (q := q) ℓ s J Es) Cond Ev|
      ≤ condProb (adviceFinset (q := q) J Es) Cond (fun A => ¬ IsSatAdvice ℓ s J Es A) := by
  classical
  have hfilters : ((adviceFinset (q := q) J Es).filter Cond).filter (IsSatAdvice ℓ s J Es)
      = (satAdviceFinset (q := q) ℓ s J Es).filter Cond := by
    ext A
    simp only [Finset.mem_filter, mem_adviceFinset, mem_satAdviceFinset]
    exact ⟨fun h => ⟨h.2, h.1.2⟩, fun h => ⟨⟨h.1.1, h.2⟩, h.1⟩⟩
  rw [condProb_eq_finsetProb, condProb_eq_finsetProb, condProb_eq_finsetProb, ← hfilters]
  exact abs_finsetProb_sub_filter_le _ _ _

/-- **Theorem 4.1** (the quantitative uniform extension lemma).

For `0 ≤ p < d`, `P ∈ C_J(p)`, and `Z ≤ V` containing `P` of codimension `w`, with `n_c ≥ m_d`
for every critical `c`, `s_d ≥ w` and `ε = ε_{p,d,w} < 1`:

`(1-ε)·2^{-w(d-p)} ≤ P_{K ∈ C_J(d), P ⊆ K}[K ⊆ Z] ≤ (1+ε)·2^{-w(d-p)}`.

The proof has three parts: (a) the raw estimate `prob_raw_sigmaAdv_le_bounds`, (b) passing to the
prefix span by `condProb_prefixSpan_of_raw` (which uses the saturation consequence of §2), and
(c) conditioning on saturation via `prob_not_satAdvice_le` followed by Corollary 3.2
(`condProb_satAdvice_prefixSpan_eq`), dividing the additive error by `2^{-wa}`.

It is stated for a general finite `J`; the one- and two-critical cases used in Section 6 of the
paper differ only in `δ_sat`. -/
theorem prob_code_le_bounds {t p d R w : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJne : J.Nonempty) (hJ : J ≠ Finset.univ) (hEs : ∀ j, (Es j).Nonempty)
    (hpd : p < d) (hdvd : 2 ^ d ∣ R) (hs : 0 < satMult R d) (hsw : w ≤ satMult R d)
    (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card)
    (heps : epsExt J Es R p d w < 1)
    {P Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P)
    (hZ : Z ≤ packetSpace Es) (hPZ : P ≤ Z)
    (hcodim : Module.finrank (ZMod 2) Z + w = Module.finrank (ZMod 2) (packetSpace Es)) :
    (1 - epsExt J Es R p d w) * (1 / 2 : ℝ) ^ (w * (d - p))
        ≤ condProb (codeFinset J Es R d) (fun K => P ≤ K) (fun K => K ≤ Z) ∧
      condProb (codeFinset J Es R d) (fun K => P ≤ K) (fun K => K ≤ Z)
        ≤ (1 + epsExt J Es R p d w) * (1 / 2 : ℝ) ^ (w * (d - p)) := by
  classical
  -- (0) the target is a conditional probability over *saturated* advice (Corollary 3.2)
  have hstep0 : condProb (codeFinset J Es R d) (fun K => P ≤ K) (fun K => K ≤ Z)
      = condProb (satAdviceFinset (q := advLength d (satMult R d)) d (satMult R d) J Es)
          (fun A => Mspan J (satMult R d) A (lowSpace hpd.le) = P)
          (fun A => sigmaAdv J (satMult R d) A ≤ Z) := by
    rw [condProb_satAdvice_prefixSpan_eq hJne hpd.le (by omega) hs hdvd hn hP (fun K => K ≤ Z),
      condProb_eq_finsetProb]
    rfl
  -- (1) the same conditional probability over *all* advice, and the saturation defect
  have hdefect := abs_condProb_advice_sub_satAdvice_le (ℓ := d) (q := advLength d (satMult R d))
    (s := satMult R d) J Es
    (fun A => Mspan J (satMult R d) A (lowSpace hpd.le) = P)
    (fun A => sigmaAdv J (satMult R d) A ≤ Z)
  -- (2) §4(a) lifted to the prefix span by §4(b)
  have hraw := condProb_prefixSpan_of_raw hpd hdvd hP
    (fun A => sigmaAdv J (satMult R d) A ≤ Z)
    (lo := (2 - (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p))
      * (1 / 2 : ℝ) ^ (w * (d - p)))
    (hi := (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) * (1 / 2 : ℝ) ^ (w * (d - p)))
    (fun A' hA'sat hA'P => prob_raw_sigmaAdv_le_bounds hJne hJ hEs hpd hdvd hsw hZ hcodim A'
      hA'sat (hA'P ▸ hPZ))
  -- (3) §4(c) lifted to the prefix span by §4(b)
  have hsatfail := condProb_prefixSpan_of_raw hpd hdvd hP
    (fun A => ¬ IsSatAdvice d (satMult R d) J Es A)
    (lo := 0) (hi := deltaSat J Es (satMass R d))
    (fun A' hA'sat _ => ⟨condProb_nonneg _ _ _,
      prob_not_satAdvice_le hpd hdvd hn A' hA'sat⟩)
  -- (4) the arithmetic of Equation (4.1)
  have hpwpos : (0 : ℝ) < (1 / 2 : ℝ) ^ (w * (d - p)) := by positivity
  have hcancel : ((2 : ℝ) ^ w) ^ (d - p) * (1 / 2 : ℝ) ^ (w * (d - p)) = 1 := by
    rw [← pow_mul, one_div, inv_pow, mul_inv_cancel₀]
    positivity
  have heq : epsExt J Es R p d w
      = (1 + (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d)) ^ (d - p) - 1
        + ((2 : ℝ) ^ w) ^ (d - p) * deltaSat J Es (satMass R d) := rfl
  rw [hstep0]
  obtain ⟨hlo, hhi⟩ := abs_le.1 hdefect
  rw [heq]
  constructor
  · nlinarith [hraw.1, hsatfail.2, hpwpos, hcancel]
  · nlinarith [hraw.2, hsatfail.2, hpwpos, hcancel]

/-- **Theorem 4.1, nonemptiness.**  Since `ε < 1`, the lower bound is positive, so the
conditioning family inside `Z` is nonempty. -/
theorem codeExt_inter_nonempty {t p d R w : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    (hJne : J.Nonempty) (hJ : J ≠ Finset.univ) (hEs : ∀ j, (Es j).Nonempty)
    (hpd : p < d) (hdvd : 2 ^ d ∣ R) (hs : 0 < satMult R d) (hsw : w ≤ satMult R d)
    (hn : ∀ c ∈ J, satMass R d ≤ (Es c).card)
    (heps : epsExt J Es R p d w < 1)
    {P Z : Submodule (ZMod 2) (F2Vec (Fin t × ι × ι))} (hP : CodeAt J Es R p P)
    (hZ : Z ≤ packetSpace Es) (hPZ : P ≤ Z)
    (hcodim : Module.finrank (ZMod 2) Z + w = Module.finrank (ZMod 2) (packetSpace Es)) :
    ∃ K, CodeAt J Es R d K ∧ P ≤ K ∧ K ≤ Z := by
  classical
  have hlow := (prob_code_le_bounds hJne hJ hEs hpd hdvd hs hsw hn heps hP hZ hPZ hcodim).1
  have hpos : 0 < condProb (codeFinset J Es R d) (fun K => P ≤ K) (fun K => K ≤ Z) := by
    refine lt_of_lt_of_le ?_ hlow
    have h1 : 0 < 1 - epsExt J Es R p d w := by linarith
    positivity
  by_contra hcon
  push_neg at hcon
  have hzero : condProb (codeFinset J Es R d) (fun K => P ≤ K) (fun K => K ≤ Z) = 0 := by
    rw [condProb_eq_finsetProb, finsetProb_eq_card_div]
    have hempty : (((codeFinset J Es R d).filter fun K => P ≤ K).filter fun K => K ≤ Z)
        = ∅ := by
      refine Finset.eq_empty_of_forall_notMem fun K hK => ?_
      rw [Finset.mem_filter, Finset.mem_filter, mem_codeFinset] at hK
      exact hcon K hK.1.1 hK.1.2 hK.2
    rw [hempty]
    simp
  rw [hzero] at hpos
  exact lt_irrefl _ hpos

/-! ## §12: the explicit common parameter bounds -/

/-- The binomial bound used in §12, in product form: `(1+e)^a·(1-ae) ≤ 1`, i.e.
`(1+e)^a ≤ 1/(1-ae)`, for `0 ≤ e` and `a·e < 1`.  (The two steps are `(1+e)^a(1-e)^a =
(1-e²)^a ≤ 1` and Bernoulli's `1 - ae ≤ (1-e)^a`.) -/
theorem one_add_pow_mul_one_sub_le {e : ℝ} (he : 0 ≤ e) (a : ℕ) (h : (a : ℝ) * e < 1) :
    (1 + e) ^ a * (1 - (a : ℝ) * e) ≤ 1 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · norm_num
  have hapos : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  have he1 : e < 1 := by nlinarith
  have hbern : 1 - (a : ℝ) * e ≤ (1 - e) ^ a := by
    have h1 := one_add_mul_le_pow (a := -e) (by linarith) a
    have h2 : (1 : ℝ) + (a : ℝ) * (-e) = 1 - (a : ℝ) * e := by ring
    have h3 : (1 : ℝ) + -e = 1 - e := by ring
    rw [h2, h3] at h1
    exact h1
  have hmul : (1 + e) ^ a * (1 - e) ^ a = (1 - e ^ 2) ^ a := by
    rw [← mul_pow]
    congr 1
    ring
  have hle1 : (1 - e ^ 2) ^ a ≤ 1 := pow_le_one₀ (by nlinarith) (by nlinarith)
  calc (1 + e) ^ a * (1 - (a : ℝ) * e)
      ≤ (1 + e) ^ a * (1 - e) ^ a := mul_le_mul_of_nonneg_left hbern (by positivity)
    _ = (1 - e ^ 2) ^ a := hmul
    _ ≤ 1 := hle1

/-- **§12, the parameter conditions (12.1)-(12.2)**, in the form in which they are used:

* (12.1) `A_max · 2^{w_max - s_min} ≤ 1/32`, and
* (12.2) `n_min ≥ R + w_max·A_max + 7`,

give the uniform bound `ε < 1/10` in Theorem 4.1 for all required one- and two-critical
extensions (`|J| ≤ 2`, `w ≤ w_max`, `a = d - p ≤ A_max`, `s_d ≥ s_min`, `n_c ≥ n_min`).

Indeed the first part of (4.1) is at most `1/31`, by the binomial bound
`(1+e)^a ≤ 1/(1-ae)` with `ae ≤ 1/32`, and the saturation part is at most `1/32`, since there are
at most two critical blocks and `m_d ≤ R`. -/
theorem epsExt_lt_tenth {t : ℕ} {J : Finset (Fin t)} {Es : Fin t → Finset ι}
    {R p d w smin nmin Amax wmax : ℕ}
    (hJ : J.card ≤ 2) (hn : ∀ c ∈ J, nmin ≤ (Es c).card)
    (ha : d - p ≤ Amax) (hw : w ≤ wmax) (hsmin : smin ≤ satMult R d)
    (h121 : (Amax : ℝ) * ((2 : ℝ) ^ wmax / (2 : ℝ) ^ smin) ≤ 1 / 32)
    (h122 : R + wmax * Amax + 7 ≤ nmin) :
    epsExt J Es R p d w < 1 / 10 := by
  classical
  set a := d - p with hadef
  set e := (2 : ℝ) ^ w / (2 : ℝ) ^ (satMult R d) with hedef
  have he0 : 0 ≤ e := by positivity
  -- (12.1) bounds `a·e`
  have hemono : e ≤ (2 : ℝ) ^ wmax / (2 : ℝ) ^ smin := by
    rw [hedef]
    exact div_le_div₀ (by positivity) (pow_le_pow_right₀ (by norm_num) hw) (by positivity)
      (pow_le_pow_right₀ (by norm_num) hsmin)
  have hae : (a : ℝ) * e ≤ 1 / 32 := by
    refine le_trans ?_ h121
    refine mul_le_mul ?_ hemono he0 (by positivity)
    exact_mod_cast ha
  have hae1 : (a : ℝ) * e < 1 := by linarith
  -- the first part of (4.1)
  have hfirst : (1 + e) ^ a - 1 ≤ 1 / 31 := by
    have hX := one_add_pow_mul_one_sub_le he0 a hae1
    have hX1 : (1 : ℝ) ≤ (1 + e) ^ a := one_le_pow₀ (by linarith)
    nlinarith [hX, hX1, hae]
  -- the saturation part
  have hdelta : deltaSat J Es (satMass R d) ≤ 4 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin) := by
    have hterm : ∀ c ∈ J, 2 * ((2 : ℝ) ^ (satMass R d) / (2 : ℝ) ^ ((Es c).card))
        ≤ 2 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin) := by
      intro c hc
      have h1 : (2 : ℝ) ^ (satMass R d) ≤ (2 : ℝ) ^ R :=
        pow_le_pow_right₀ (by norm_num) (satMass_le R d)
      have h2 : (2 : ℝ) ^ nmin ≤ (2 : ℝ) ^ ((Es c).card) :=
        pow_le_pow_right₀ (by norm_num) (hn c hc)
      have := div_le_div₀ (by positivity) h1 (by positivity) h2
      linarith
    calc deltaSat J Es (satMass R d)
        ≤ ∑ _c ∈ J, 2 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin) := Finset.sum_le_sum hterm
      _ = (J.card : ℝ) * (2 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (2 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin)) := by
          have : (J.card : ℝ) ≤ 2 := by exact_mod_cast hJ
          nlinarith [div_nonneg (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) R)
            (pow_nonneg (by norm_num : (0:ℝ) ≤ 2) nmin)]
      _ = 4 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin) := by ring
  have hsecond : ((2 : ℝ) ^ w) ^ a * deltaSat J Es (satMass R d) ≤ 1 / 32 := by
    have hpow : ((2 : ℝ) ^ w) ^ a ≤ (2 : ℝ) ^ (wmax * Amax) := by
      rw [← pow_mul]
      exact pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul hw ha)
    have hnm : (2 : ℝ) ^ R / (2 : ℝ) ^ nmin ≤ (2 : ℝ) ^ R / (2 : ℝ) ^ (R + wmax * Amax + 7) := by
      refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
      exact pow_le_pow_right₀ (by norm_num) h122
    have hval : (2 : ℝ) ^ (wmax * Amax) * (4 * ((2 : ℝ) ^ R / (2 : ℝ) ^ (R + wmax * Amax + 7)))
        = 1 / 32 := by
      rw [pow_add, pow_add]
      field_simp
      ring
    calc ((2 : ℝ) ^ w) ^ a * deltaSat J Es (satMass R d)
        ≤ (2 : ℝ) ^ (wmax * Amax) * (4 * ((2 : ℝ) ^ R / (2 : ℝ) ^ nmin)) := by
          exact mul_le_mul hpow hdelta (deltaSat_nonneg _ _ _) (by positivity)
      _ ≤ (2 : ℝ) ^ (wmax * Amax) * (4 * ((2 : ℝ) ^ R / (2 : ℝ) ^ (R + wmax * Amax + 7))) := by
          have : (0 : ℝ) ≤ (2 : ℝ) ^ (wmax * Amax) := by positivity
          nlinarith
      _ = 1 / 32 := hval
  have hfold : epsExt J Es R p d w
      = (1 + e) ^ a - 1 + ((2 : ℝ) ^ w) ^ a * deltaSat J Es (satMass R d) := by
    rw [hedef, hadef]
    rfl
  rw [hfold]
  linarith

end

end Hardness.FourToOne.Inner
