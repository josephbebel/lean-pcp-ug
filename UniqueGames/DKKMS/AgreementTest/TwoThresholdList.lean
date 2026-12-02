import UniqueGames.DKKMS.ListDecoding.MaximalList

/-!
# The list bound with separate occurrence and maximality thresholds

A variant of the list size bound of Dinur–Khot–Kindler–Minzer–Safra (DKKMS), *Towards a proof
of the 2-to-1 Games Conjecture?*, Section 3.4 ("List size bound", `card_mList_le`). The
erasure used for `card_qList_le` preserves occurrence exactly but adds a small amount to the
agreement of a possible strict extension.  The sunflower proof of the list size bound uses these
two facts at different places: occurrence drives the petal estimates, while maximality is used
only in the final contradiction.  `card_twoThresholdFamily_le` is the resulting bound for an
arbitrary finite family of pairs that occur at one threshold vector `τocc` and have no strict
extension occurring at a second vector `τmax`. `tau_add_slack_le_betaOf` shows that
`τmax = τocc + ε` is admissible for small `ε`.
-/

noncomputable section

namespace UniqueGames.DKKMS
open Grassmann

open Boolean Boolean

universe u

variable {V : Type u} [AddCommGroup V] [Module F2 V] [Finite V] [Module.Finite F2 V]
variable {ell : ℕ}

/-! ## The additive endpoint margin -/

/-- The sunflower endpoint has a uniform additive margin: if `τ` is positive, at most `1`, at least
`τ0 ≥ 0` on `0, …, r`, and satisfies `τ j = 10⁻⁹ · τ (j+1)¹²` for `j < r`, then for
`ε ≤ τ0¹² / 10⁹` and `1 ≤ s ≤ i ≤ r` we have `τ (i - s) + ε ≤ betaOf τ i`.  Adding one fixed `ε`
does not undergo the twelfth-power amplification a second recursively generated vector would. -/
theorem tau_add_slack_le_betaOf {τ : ℕ → ℝ} {r : ℕ} {τ0 ε : ℝ}
    (hrec : ∀ j < r, τ j = 10 ^ (-9 : ℤ) * τ (j + 1) ^ 12)
    (hpos : ∀ j, j ≤ r → 0 < τ j) (hle1 : ∀ j, j ≤ r → τ j ≤ 1)
    (hlow : ∀ j, j ≤ r → τ0 ≤ τ j) (hτ0 : 0 ≤ τ0)
    (hε : ε ≤ τ0 ^ 12 / 10 ^ 9) {i s : ℕ} (hs : 1 ≤ s) (hsi : s ≤ i)
    (hir : i ≤ r) :
    τ (i - s) + ε ≤ betaOf τ i := by
  have hτi : 0 < τ i := hpos i hir
  have hdecay := tau_decay hrec hpos hle1 s hs i hsi hir
  have hpow : (4096 : ℝ) ≤ 2 ^ (12 * s) := by
    calc (4096 : ℝ) = 2 ^ (12 * 1) := by norm_num
      _ ≤ 2 ^ (12 * s) := pow_le_pow_right₀ (by norm_num) (by omega)
  have hdec : τ (i - s) ≤ τ i ^ 12 / 629145600 := by
    refine le_trans hdecay ?_
    have hden : (629145600 : ℝ) ≤ 153600 * 2 ^ (12 * s) := by nlinarith
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num) hden
  have hτpow : τ0 ^ 12 ≤ τ i ^ 12 := pow_le_pow_left₀ hτ0 (hlow i hir) 12
  have hε' : ε ≤ τ i ^ 12 / 10 ^ 9 := le_trans hε (by gcongr)
  have hbeta : τ i ^ 12 / 380000000 ≤ betaOf τ i := by
    rw [betaOf, betaVal]
    have hcube : (9 * (99 * τ i ^ 4 / 6400) / 100) ^ 3
        = 707347971 * τ i ^ 12 / 262144000000000000 := by
      have h4 : (τ i ^ 4) ^ 3 = τ i ^ 12 := by rw [← pow_mul]
      field_simp
      nlinarith [h4]
    rw [hcube, div_le_div_iff₀ (by norm_num) (by norm_num)]
    nlinarith [pow_nonneg (le_of_lt hτi) 12]
  have hnum : τ i ^ 12 / 629145600 + τ i ^ 12 / 10 ^ 9
      ≤ τ i ^ 12 / 380000000 := by
    have := pow_nonneg (le_of_lt hτi) 12
    nlinarith
  linarith

/-! ## The endpoint without the pigeonhole prefactor -/

/-- The final arithmetic of the list bound, with the codimension pigeonhole factor `r + 1` absorbed
into the exponent: under `b ≤ 2/τ0`, `M ≤ 2^{2rℓ} + 2`, `(10⁻⁹ τr)^{12^r} ≤ τ0` and `ℓ` large,
`(r + 1) · b · (M · 2^r)^r ≤ 2^{8r²ℓ} / τr^{12^r}`.  This is the form needed by `card_qList_le`,
whose statement has no factor `r + 1`. -/
theorem size_threshold_le_no_prefactor {r ell b M : ℕ} {τr τ0 : ℝ}
    (hr : 1 ≤ r) (hτr : 0 < τr) (hτ0 : 0 < τ0)
    (hτ0ge : (1 / 10 ^ 9 * τr) ^ (12 ^ r) ≤ τ0)
    (hb : (b : ℝ) ≤ 2 / τ0) (hM : (M : ℝ) ≤ 2 ^ (2 * r * ell) + 2)
    (hell : 1 + r ^ 2 + 3 * r + 30 * 12 ^ r ≤ ell) :
    ((r : ℝ) + 1) * ((b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r))
      ≤ 2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r) := by
  have hτrk : (0 : ℝ) < τr ^ (12 ^ r) := by positivity
  have hMr : (((M : ℝ) * 2 ^ r) ^ r) ≤ 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) := by
    have h1 : (M : ℝ) * 2 ^ r ≤ 2 ^ (2 * r * ell + 2 + r) := by
      calc (M : ℝ) * 2 ^ r ≤ (2 ^ (2 * r * ell) + 2) * 2 ^ r :=
            mul_le_mul_of_nonneg_right hM (by positivity)
        _ ≤ 2 ^ (2 * r * ell + 2) * 2 ^ r :=
            mul_le_mul_of_nonneg_right (pow_add_two_le (2 * r * ell)) (by positivity)
        _ = 2 ^ (2 * r * ell + 2 + r) := by rw [← pow_add]
    calc ((M : ℝ) * 2 ^ r) ^ r ≤ ((2 : ℝ) ^ (2 * r * ell + 2 + r)) ^ r :=
          pow_le_pow_left₀ (by positivity) h1 r
      _ = 2 ^ ((2 * r * ell + 2 + r) * r) := by rw [← pow_mul]
      _ = 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r) := by congr 1; ring
  have hb' : (b : ℝ) ≤ 2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) / τr ^ (12 ^ r) :=
    le_trans hb (two_div_tau_zero_le hτr hτ0 hτ0ge)
  have hrpow : (r : ℝ) + 1 ≤ 2 ^ r := by
    have : r + 1 ≤ 2 ^ r := Nat.succ_le_iff.2 Nat.lt_two_pow_self
    exact_mod_cast this
  have hkey : ((r : ℝ) + 1) *
      (2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r))
      ≤ 2 ^ (8 * r ^ 2 * ell) := by
    calc ((r : ℝ) + 1) *
          (2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) * 2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r))
        ≤ 2 ^ r * (2 * 2 ^ (30 * 12 ^ r) *
            2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)) := by
          gcongr
          exact pow_ten_nine_le _
      _ = 2 ^ (r + 1 + 30 * 12 ^ r + (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)) := by ring
      _ ≤ 2 ^ (8 * r ^ 2 * ell) := by
          refine pow_le_pow_right₀ (by norm_num) ?_
          have hr2 : 1 ≤ r ^ 2 := Nat.one_le_pow _ _ hr
          have hle : ell ≤ r ^ 2 * ell := Nat.le_mul_of_pos_left ell hr2
          have hbase : 1 + (r ^ 2 + r) + 2 * r + 30 * 12 ^ r ≤ r ^ 2 * ell := by
            omega
          have hexp := size_exponent_linear hbase
          have hassoc : 8 * r ^ 2 * ell = 8 * (r ^ 2 * ell) := by ring
          rw [hassoc]
          omega
  calc ((r : ℝ) + 1) * ((b : ℝ) * (((M : ℝ) * 2 ^ r) ^ r))
      ≤ ((r : ℝ) + 1) *
          ((2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) / τr ^ (12 ^ r)) *
            2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r)) := by gcongr
    _ = (((r : ℝ) + 1) *
          (2 * ((10 : ℝ) ^ 9) ^ (12 ^ r) *
            2 ^ (2 * (r ^ 2 * ell) + r ^ 2 + 2 * r))) / τr ^ (12 ^ r) := by ring
    _ ≤ 2 ^ (8 * r ^ 2 * ell) / τr ^ (12 ^ r) :=
      div_le_div_of_nonneg_right hkey (le_of_lt hτrk)

open Boolean Grassmann
omit [Module.Finite F2 V] in
open Classical in
/-- A fibre of an occurring family injects into the agreement list of its window table. -/
theorem card_fibre_occurring_family_le (F : Assignment ell V) (τ : ℕ → ℝ)
    (S : Finset (Pair V)) (hocc : ∀ p ∈ S, Occurs F τ p) (U : Submodule F2 V) :
    (S.filter fun p => p.W = U).card
      ≤ agreementListCard (windowRestrict F U) (τ (submoduleCodim U)) := by
  classical
  have hsub : (S.filter fun p => p.W = U)
      ⊆ (Finset.univ.filter fun g : LocalFun U => Occurs F τ ⟨U, g⟩).image
        fun g => (⟨U, g⟩ : Pair V) := by
    intro p hp
    obtain ⟨hpS, hpW⟩ := Finset.mem_filter.1 hp
    have hpocc := hocc p hpS
    obtain ⟨W', g'⟩ := p
    simp only at hpW
    subst hpW
    exact Finset.mem_image.2 ⟨g', Finset.mem_filter.2 ⟨Finset.mem_univ _, hpocc⟩, rfl⟩
  refine le_trans (Finset.card_le_card hsub) (le_trans Finset.card_image_le ?_)
  rw [← card_occurs_fibre_eq F τ U, Nat.card_eq_fintype_card, Fintype.card_subtype]

open Grassmann
open Classical in
/-- The uniform `2 / τ₀` fibre bound depends only on occurrence, not maximality. -/
theorem fibreBound_occurring_family_le {F : Assignment ell V} {τ : ℕ → ℝ} {r : ℕ}
    {τ0 : ℝ} (S : Finset (Pair V)) (hocc : ∀ p ∈ S, Occurs F τ p)
    (hcod : ∀ p ∈ S, submoduleCodim p.W ≤ r) (hτ0 : 0 < τ0)
    (hlow : ∀ j, j ≤ r → τ0 ≤ τ j)
    (hsmall : (2 : ℝ) ^ (-(ell : ℤ)) < τ0 ^ 2 / 2) :
    (fibreBound S : ℝ) ≤ 2 / τ0 := by
  apply fibreBound_le (c := (2 : ℝ) / τ0)
  · exact div_nonneg (by norm_num) (le_of_lt hτ0)
  intro U
  rcases Finset.eq_empty_or_nonempty (S.filter fun p => p.W = U) with he | ⟨p, hp⟩
  · simpa [he] using (div_nonneg (show (0 : ℝ) ≤ 2 by norm_num) (le_of_lt hτ0))
  · obtain ⟨hpS, hpW⟩ := Finset.mem_filter.1 hp
    have hUcod : submoduleCodim U ≤ r := by rw [← hpW]; exact hcod p hpS
    set β := τ (submoduleCodim U) with hβdef
    have hβ : τ0 ≤ β := hlow _ hUcod
    have hβpos : 0 < β := lt_of_lt_of_le hτ0 hβ
    have hsq : τ0 ^ 2 ≤ β ^ 2 := by nlinarith
    have hgap : β ^ 2 / 2 < β ^ 2 - (2 : ℝ) ^ (-(ell : ℤ)) := by nlinarith
    have hgappos : (0 : ℝ) < β ^ 2 - (2 : ℝ) ^ (-(ell : ℤ)) := by nlinarith
    have hext := agreementListCard_le (windowRestrict F U) hβpos (by nlinarith)
    have hfib : (((S.filter fun p => p.W = U).card : ℕ) : ℝ)
        ≤ (agreementListCard (windowRestrict F U) β : ℝ) := by
      exact_mod_cast card_fibre_occurring_family_le F τ S hocc U
    refine le_trans hfib (le_trans hext ?_)
    rw [div_le_div_iff₀ hgappos hτ0]
    nlinarith [hgap, hβ, hτ0, hβpos]

open Grassmann Boolean
open Classical in
/-- At codimension zero, any occurring family is bounded by the ambient agreement list. -/
theorem card_occurring_family_zero_le (F : Assignment ell V) (τ : ℕ → ℝ)
    (S : Finset (Pair V)) (hocc : ∀ p ∈ S, Occurs F τ p)
    (hcod : ∀ p ∈ S, submoduleCodim p.W ≤ 0) :
    S.card ≤ agreementListCard (windowRestrict F (⊤ : Submodule F2 V)) (τ 0) := by
  have hfilter : (S.filter fun p => p.W = (⊤ : Submodule F2 V)) = S :=
    Finset.filter_true_of_mem fun p hp => eq_top_of_codim_zero (hcod p hp)
  have h := card_fibre_occurring_family_le F τ S hocc (⊤ : Submodule F2 V)
  rw [hfilter, submoduleCodim_top] at h
  exact h

open Boolean Grassmann
open Classical in
/-- **Two-threshold list size bound (DKKMS Section 3.4).**  For `r`, `τr ∈ (0, 1]` there are an
exponent `e` and thresholds `ℓ₀`, `n₀` such that, for `ℓ ≥ ℓ₀` and `dim V ≥ n₀`, every finite
family `S` of pairs of codimension at most `r` has `|S| ≤ 2^{8r²ℓ} / τr^{e r}`, provided:

* every member of `S` occurs at `τocc`, where `τocc r = τr` and
  `τocc i = 10⁻⁹ · τocc (i+1)¹²` for `i < r`;
* no strict extension of a member occurs at `τmax`;
* `τmax (i-s) ≤ betaOf τocc i` for `1 ≤ s ≤ i ≤ r`, the only compatibility between the two
  vectors that the paper's final step uses.
-/
theorem card_twoThresholdFamily_le :
    ∀ r : ℕ, ∀ τr : ℝ, 0 < τr → τr ≤ 1 →
      ∃ e : ℕ → ℕ, ∃ ℓ₀ : ℕ, ∀ ell ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (V : Type) [AddCommGroup V] [Module F2 V] [Finite V],
          Module.finrank F2 V = n →
          ∀ τocc : ℕ → ℝ, τocc r = τr →
            (∀ i < r, τocc i = 10 ^ (-9 : ℤ) * τocc (i + 1) ^ 12) →
          ∀ τmax : ℕ → ℝ,
            (∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ i →
              τmax (i - s) ≤ betaOf τocc i) →
          ∀ (F : Assignment ell V) (S : Finset (Pair V)),
            (∀ p ∈ S, submoduleCodim p.W ≤ r) →
            (∀ p ∈ S, Occurs F τocc p) →
            (∀ p ∈ S, ∀ p', StrictlyExtends p p' → ¬ Occurs F τmax p') →
    (S.card : ℝ) ≤ 2 ^ (8 * r ^ 2 * ell) / τr ^ e r := by
  classical
  intro r τr hτr hτr1
  refine ⟨fun r => 12 ^ r, ?_⟩
  have hτ0lbpos : (0 : ℝ) < (1 / 10 ^ 9 * τr) ^ (12 ^ r) := by positivity
  have hβ0pos : 0 < betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) := betaVal_pos hτ0lbpos
  obtain ⟨N₁, hN₁⟩ := exists_ell0_largeness hτ0lbpos hβ0pos
  obtain ⟨N₂, hN₂⟩ := exists_uniform_ell0_moreover_vec r
    (fun i => betaVal (tauSeq τr (r - i))) (fun i _ _ => betaVal_pos (tauSeq_pos hτr _))
  obtain ⟨N₃, hN₃⟩ := exists_ell0_zero_case hτr
  obtain ⟨N₄, hN₄⟩ := exists_pow_ge (2 * (r : ℝ) * 2 ^ r)
  obtain ⟨N₅, hN₅⟩ := exists_pow_neg_lt
    (ε := ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 / 2) (by positivity)
  refine ⟨max (max N₁ N₂)
    (max (max N₃ N₄) (max N₅ (1 + r ^ 2 + 3 * r + 30 * 12 ^ r))), ?_⟩
  intro ell hell
  refine ⟨2 * ell + r, ?_⟩
  intro n hn V _ _ _ hV τocc hτrv hrec τmax hcompat F S hScod hSocc hSmax
  have : Module.Finite F2 V := Module.Finite.of_finite
  have hpos : ∀ j, j ≤ r → 0 < τocc j := fun j hj => tau_pos hτr hτrv hrec hj
  have hle1 : ∀ j, j ≤ r → τocc j ≤ 1 :=
    fun j hj => tau_le_one_of_le hτr hτr1 hτrv hrec hj
  have hτ0ge : (1 / 10 ^ 9 * τr) ^ (12 ^ r) ≤ τocc 0 := by
    have := tau_zero_ge hrec hpos
    rwa [hτrv] at this
  have hτ0mono : ∀ j, j ≤ r → (1 / 10 ^ 9 * τr) ^ (12 ^ r) ≤ τocc j :=
    fun j hj => le_trans hτ0ge (tau_le_tau hτr hτr1 hτrv hrec (Nat.zero_le j) hj)
  rcases Nat.eq_zero_or_pos r with hr0 | hr1
  · subst hr0
    have hτ00 : τocc 0 = τr := hτrv
    obtain ⟨h1, h2⟩ := hN₃ ell (by omega)
    have hzero : (S.card : ℝ) ≤ 1 / τocc 0 := by
      refine nat_le_of_lt_floor_add_one
        (div_nonneg (by norm_num) (le_of_lt (hpos 0 (by omega)))) ?_ (by rwa [← hτ00] at h2)
      refine le_trans ?_ (agreementListCard_le (windowRestrict F (⊤ : Submodule F2 V))
        (by rw [hτ00]; exact hτr) (by rwa [hτ00]))
      exact_mod_cast card_occurring_family_zero_le F τocc S hSocc hScod
    simpa [hτ00] using hzero
  · have hdimV : 2 * ell + r ≤ Module.finrank F2 V := by rw [hV]; omega
    have hSdim : ∀ p ∈ S, ell ≤ Module.finrank F2 p.W := by
      intro p hp
      have hcod := hScod p hp
      have hle : Module.finrank F2 p.W ≤ Module.finrank F2 V := Submodule.finrank_le p.W
      rw [submoduleCodim] at hcod
      omega
    have hsmall0 : (2 : ℝ) ^ (-(ell : ℤ)) < τocc 0 ^ 2 / 2 := by
      have h := hN₅ ell (by omega)
      have hmono : ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 ≤ τocc 0 ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hτ0lbpos) hτ0ge 2
      linarith
    have hfibR : (fibreBound S : ℝ) ≤ 2 / τocc 0 :=
      fibreBound_occurring_family_le S hSocc hScod (hpos 0 (Nat.zero_le r))
        (fun j hj => tau_le_tau hτr hτr1 hτrv hrec (Nat.zero_le j) hj) hsmall0
    have hfib : ∀ U : Submodule F2 V, (S.filter fun p => p.W = U).card ≤ fibreBound S :=
      le_fibreBound S
    have hβeq : ∀ i, i ≤ r → betaVal (tauSeq τr (r - i)) = betaOf τocc i := by
      intro i hi
      rw [betaOf_eq, tau_eq_tauSeq' hτrv hrec hi]
    have hβge : ∀ i, i ≤ r →
        betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ≤ betaVal (tauSeq τr (r - i)) := by
      intro i hi
      rw [hβeq i hi, betaOf_eq]
      exact betaVal_mono (le_of_lt hτ0lbpos) (hτ0mono i hi)
    have hβpos : ∀ i, 1 ≤ i → i ≤ r → 0 < betaVal (tauSeq τr (r - i)) :=
      fun i _ _ => betaVal_pos (tauSeq_pos hτr _)
    obtain ⟨hb800, hbβ, hblist⟩ := hN₁ ell (by omega)
    have hbig800 : ∀ i, 1 ≤ i → i ≤ r → ∀ s, 1 ≤ s → s ≤ r →
        800 ≤ τocc i ^ 2 * 2 ^ (s * (2 * ell - ell / 10)) := by
      intro i _ hir s hs _
      have hmono : ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 ≤ τocc i ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hτ0lbpos) (hτ0mono i hir) 2
      have hpow : (2 : ℝ) ^ (2 * ell - ell / 10) ≤ 2 ^ (s * (2 * ell - ell / 10)) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_mul_of_pos_left _ hs)
      exact hb800.trans (mul_le_mul hmono hpow (by positivity) (by positivity))
    have hbigW : 2 * (r : ℝ) * 2 ^ r ≤ 2 ^ ell := hN₄ ell (by omega)
    have hrell : r ≤ 2 * ell := by omega
    have hsmallW : ∀ (W : Submodule F2 V) (s : ℕ), s ≤ r →
        2 * ell ≤ Module.finrank F2 W →
        2 * (s : ℝ) * ((2 : ℝ) ^ (ell + 1) / 2 ^ (Module.finrank F2 W - s + 1)) ≤ 1 :=
      fun W s hs hW => smallW_of_large hs hW hrell hbigW
    have hβsmall : ∀ i, 1 ≤ i → i ≤ r →
        (2 : ℝ) ^ (-(ell : ℤ)) < betaVal (tauSeq τr (r - i)) ^ 2 / 2 := by
      intro i hi1 hir
      have hmono : betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2
          ≤ betaVal (tauSeq τr (r - i)) ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hβ0pos) (hβge i hir) 2
      linarith
    have hlistsmall : ∀ i, 1 ≤ i → i ≤ r →
        2 / betaVal (tauSeq τr (r - i)) / 2 ^ ell < 2 * τocc i ^ 2 / 325 := by
      intro i hi1 hir
      have h1 : 2 / betaVal (tauSeq τr (r - i))
          ≤ 2 / betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) :=
        div_le_div_of_nonneg_left (by norm_num) hβ0pos (hβge i hir)
      have h2 : ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 ≤ τocc i ^ 2 :=
        pow_le_pow_left₀ (le_of_lt hτ0lbpos) (hτ0mono i hir) 2
      calc 2 / betaVal (tauSeq τr (r - i)) / 2 ^ ell
          ≤ 2 / betaVal ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) / 2 ^ ell := by gcongr
        _ < 2 * ((1 / 10 ^ 9 * τr) ^ (12 ^ r)) ^ 2 / 325 := hblist
        _ ≤ 2 * τocc i ^ 2 / 325 := by linarith
    have hmore := fun i (hi1 : 1 ≤ i) (hir : i ≤ r) => hN₂ i hi1 hir ell (by omega)
    obtain ⟨M, -, hMle, hcontra⟩ := false_of_large_list_sharp
      (τocc := τocc) (τmax := τmax)
      hpos hle1 hβpos
      (fun i hi1 hir => by rw [hβeq i hir]; exact betaOf_eta i (le_of_lt (hpos i hir)))
      (fun i hi1 hir s hs hsi => by rw [hβeq i hir]; exact hcompat i hi1 hir s hs hsi)
      hbig800 hsmallW hβsmall hlistsmall F S hdimV hScod hSocc hSmax hfib hSdim
      (fun i hi1 hir hb2 W hW I Wi g s δ => hmore i hi1 hir hb2 V W hW F I Wi g s δ)
    have hcard : S.card ≤ (r + 1) * (fibreBound S * (M * 2 ^ r) ^ r) :=
      not_lt.1 fun h => hcontra h
    have hcardR : (S.card : ℝ)
        ≤ ((r : ℝ) + 1) * ((fibreBound S : ℝ) * (((M : ℝ) * 2 ^ r) ^ r)) := by
      have := (Nat.cast_le (α := ℝ)).2 hcard
      push_cast at this
      linarith
    have hfinal := size_threshold_le_no_prefactor (b := fibreBound S) (M := M) hr1 hτr
      (hpos 0 (Nat.zero_le r)) hτ0ge hfibR hMle (by omega)
    exact le_trans hcardR hfinal

end UniqueGames.DKKMS
