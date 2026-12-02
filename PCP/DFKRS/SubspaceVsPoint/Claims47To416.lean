import PCP.DFKRS.SubspaceVsPoint.RazSafraBridge
import PCP.DFKRS.SubspaceVsPoint.Claim413
import PCP.DFKRS.Foundations

/-!
# DFKRS subspace-versus-point error bounds

Counting, sampler, and error-assembly lemmas for Claims 4.7–4.16. The Raz–Safra consequences used here are the proved dimension-three bounds. Several assembly lemmas take an explicit plane-point reconstruction bound.
-/

namespace PCP.DFKRS
section
namespace SubspaceVsPoint
namespace Claims

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### Plane assignments and planewise-permissibility -/

/-- A **plane assignment** in Ppcp49 Section 4.2: assigns to every affine plane
in `F^d` an `r`-degree LDF on that plane. -/
abbrev PlaneAssignment (F : Type*) [CommSemiring F] (d r : ℕ) :=
  Plane F d → LDF F 2 r

/-- The set of (plane, point-on-plane) pairs where a plane-assignment agrees
with `f`. -/
def agreeingSet (d r : ℕ) (f : (Fin d → F) → F) (g : PlaneAssignment F d r) :
    Finset ((Plane F d) × F × F) := by
  classical
  exact (Finset.univ : Finset ((Plane F d) × F × F)).filter
    (fun p : (Plane F d) × F × F => planeAgreement f g p.1 p.2.1 p.2.2)

/-- The fraction of (plane, point) pairs where `g` agrees with `f`. -/
def agreementFraction (d r : ℕ) (f : (Fin d → F) → F) (g : PlaneAssignment F d r) : ℝ :=
  ((agreeingSet d r f g).card : ℝ) /
    ((Fintype.card (Plane F d) : ℝ) * (Fintype.card F : ℝ) ^ 2)

/-- A plane-LDF `g` is **ρ-planewise-permissible** w.r.t. `f` if the global
agreement fraction is ≥ ρ. -/
def IsPlanewisePermissible (d r : ℕ) (ρ : ℝ) (f : (Fin d → F) → F)
    (g : PlaneAssignment F d r) : Prop :=
  ρ ≤ agreementFraction d r f g

/-! ### Basic identities and range bounds -/

omit [DecidableEq F] in
/-- `agreementFraction` matches `planeAgreementFraction` (they have the same
underlying filter and denominator). -/
theorem agreementFraction_eq_planeAgreementFraction
    (d r : ℕ) (f : (Fin d → F) → F) (g : PlaneAssignment F d r) :
    agreementFraction d r f g = planeAgreementFraction f g := rfl

omit [DecidableEq F] in
/-- `agreementFraction` is always nonnegative. -/
theorem agreementFraction_nonneg (d r : ℕ) (f : (Fin d → F) → F)
    (g : PlaneAssignment F d r) : 0 ≤ agreementFraction d r f g := by
  rw [agreementFraction_eq_planeAgreementFraction]
  exact planeAgreementFraction_nonneg f g

/-- `agreementFraction` is always at most `1`. -/
theorem agreementFraction_le_one (d r : ℕ) (f : (Fin d → F) → F)
    (g : PlaneAssignment F d r) : agreementFraction d r f g ≤ 1 := by
  rw [agreementFraction_eq_planeAgreementFraction]
  exact planeAgreementFraction_le_one f g

omit [DecidableEq F] in
/-- `IsPlanewisePermissible` is antitone in `ρ`. -/
theorem IsPlanewisePermissible.mono {d r : ℕ} {ρ ρ' : ℝ}
    {f : (Fin d → F) → F} {g : PlaneAssignment F d r}
    (h : ρ' ≤ ρ) (hp : IsPlanewisePermissible d r ρ f g) :
    IsPlanewisePermissible d r ρ' f g :=
  le_trans h hp

/-! ### Claim 4.15 — two distinct LDFs disagree on most plane-restrictions

Claim 4.15. For distinct degree-`r` LDFs `f, g`, the fraction of (plane, point)
samples on which they agree is at most `r/|F|`. A point on a
uniformly random plane is uniformly distributed (the plane's base point is uniform, and
translation is a bijection), so the agreement fraction equals the pointwise agreement
fraction, which is `≤ r/|F|` by Schwartz–Zippel (`LDF.disagree_fraction`). -/

/-- The embedding `(plane, s, t) ↦ base + s·dir1 + t·dir2` is a bijection onto
`(point) × (dir1, dir2, s, t)`: the point is the plane's parametrized value, and the
remaining data is free. Hence a point on a random plane is uniform. -/
def planeEmbedEquiv (F : Type*) [Field F] (d : ℕ) :
    Plane F d × F × F ≃ (Fin d → F) × ((Fin d → F) × (Fin d → F) × F × F) where
  toFun p := (p.1.embed p.2.1 p.2.2, (p.1.dir1, p.1.dir2, p.2.1, p.2.2))
  invFun q :=
    (⟨fun j => q.1 j - (q.2.2.2.1 * q.2.1 j + q.2.2.2.2 * q.2.2.1 j), q.2.1, q.2.2.1⟩,
      q.2.2.2.1, q.2.2.2.2)
  left_inv := by
    rintro ⟨⟨base, d1, d2⟩, s, t⟩
    apply Prod.ext
    · apply Plane.ext
      · funext j; simp only [Plane.embed]; ring
      · rfl
      · rfl
    · rfl
  right_inv := by
    rintro ⟨x, d1, d2, s, t⟩
    apply Prod.ext
    · funext j; simp only [Plane.embed]; ring
    · rfl

omit [DecidableEq F] in
/-- A point sampled on a uniformly random plane is uniformly distributed: the event
probability over `(plane, s, t)` of `Q` at the embedded point equals the probability of
`Q` over a uniform point. -/
theorem embed_eventProb_eq {d : ℕ} (Q : (Fin d → F) → Prop) :
    Probability.eventProb (fun p : Plane F d × F × F => Q (p.1.embed p.2.1 p.2.2)) =
    Probability.eventProb Q := by
  rw [show (fun p : Plane F d × F × F => Q (p.1.embed p.2.1 p.2.2)) =
        (fun p => (fun r => Q r.1) (planeEmbedEquiv F d p)) from rfl,
      DHK.eventProb_comp_equiv (planeEmbedEquiv F d) (fun r => Q r.1)]
  exact DHK.eventProb_fst Q

/-- **Claim 4.15.** For distinct degree-`r` LDFs `f, g`, the fraction of (plane, point)
samples on which they agree is at most `r/|F|`. -/
theorem claim_4_15 {d r : ℕ} {f g : LDF F d r} (hfg : f.poly ≠ g.poly) :
    Probability.eventProb (fun p : Plane F d × F × F =>
        f.eval (p.1.embed p.2.1 p.2.2) = g.eval (p.1.embed p.2.1 p.2.2)) ≤
    (r : ℝ) / (Fintype.card F : ℝ) := by
  rw [embed_eventProb_eq (fun x => f.eval x = g.eval x)]
  exact LDF.disagree_fraction hfg


/-! ### Claim 4.11 — counting planewise-permissible LDFs

Claim 4.11: at most `2/ρ` LDFs are `ρ`-planewise-permissible. This is the
Bonferroni count argument (`DHK.eventProb_count_le`) instantiated with the
plane-agreement events: each `ρ`-planewise-permissible LDF agrees with the
plane-assignment on `≥ ρ` of samples, and two distinct ones agree simultaneously on
`≤ r/|F|` of samples (since their joint agreement forces a plane-restriction agreement,
bounded by Claim 4.15). -/

omit [DecidableEq F] in
/-- The agreement fraction equals the probability (over (plane, point) samples) of the
plane-agreement event. -/
theorem agreementFraction_eq_eventProb {d r : ℕ} (f : (Fin d → F) → F)
    (g : PlaneAssignment F d r) :
    agreementFraction d r f g =
    Probability.eventProb (fun p : Plane F d × F × F => planeAgreement f g p.1 p.2.1 p.2.2) := by
  classical
  rw [DHK.eventProb_eq_card_filter_div, agreementFraction, agreeingSet]
  rw [Fintype.card_prod, Fintype.card_prod]
  congr 1
  push_cast
  ring

/-- **Claim 4.11.** A Finset `fs` of pairwise-distinct `ρ`-planewise-permissible LDFs
satisfies `|fs|·ρ ≤ 2` (i.e. `|fs| ≤ 2/ρ`), under the gap `(|fs|-1)·(r/|F|) ≤ ρ`. -/
theorem claim_4_11 {d r : ℕ} (g : PlaneAssignment F d r) (ρ : ℝ)
    (fs : Finset (LDF F d r))
    (h_distinct : ∀ p ∈ fs, ∀ q ∈ fs, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ fs, ρ ≤ agreementFraction d r p.eval g)
    (hgap : ((fs.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ) :
    (fs.card : ℝ) * ρ ≤ 2 := by
  classical
  have : Nonempty (Plane F d × F × F) := ⟨(⟨0, 0, 0⟩, 0, 0)⟩
  have hcard : Fintype.card ↥fs = fs.card := Fintype.card_coe fs
  have hmain := DHK.eventProb_count_le
    (A := fun p : ↥fs => fun ω : Plane F d × F × F =>
      planeAgreement (p : LDF F d r).eval g ω.1 ω.2.1 ω.2.2)
    (ρ := ρ) (R := (r : ℝ) / (Fintype.card F : ℝ))
    (hlo := by
      intro p
      rw [← agreementFraction_eq_eventProb]
      exact h_perm p.1 p.2)
    (hpair := by
      intro p q hpq
      refine (Probability.eventProb_mono ?_).trans
        (claim_4_15 (f := (p : LDF F d r)) (g := (q : LDF F d r))
          (h_distinct p.1 p.2 q.1 q.2 (fun h => hpq (Subtype.ext h))))
      intro ω hcon
      obtain ⟨hp, hq⟩ := hcon
      unfold planeAgreement at hp hq
      rw [← hp, ← hq])
    (hgap := by rw [hcard]; exact hgap)
  rw [hcard] at hmain
  exact hmain

/-! ### Claims 4.7, 4.8 and 4.12 from a plane-point reconstruction hypothesis

The theorems of this section assume, as the hypothesis `hrecon`, a plane-point reconstruction
theorem: above the Raz–Safra (RS) error scale, a plane prover agreeing with `f` on more than a
`ρ` fraction of (plane, point) samples yields a global LDF agreeing with `f` on at least a
`ρ/C` fraction of points. This is not the paper's Lemma 4.6, which is the plane-vs-plane
statement `razSafra_lemma46_pairError` below; Lemma 4.6 is applied to the `RS97PlaneSet`
plane table in `rs97SpErr1PlanePointTable_eventProb_le_from_lemma46_delta`
(module `PCP.DFKRS.SubspaceVsPoint.Lemma42Concrete`).

Under the reconstruction hypothesis, the contrapositive bounds the plane prover's agreement
when no permissible LDF exists. The threshold is written out as
`C * rs97ErrorScale d r c < ρ` (the predicate `rsThreshold` defined below). -/

omit [DecidableEq F] in
/-- **Claim 4.7 from a plane-point reconstruction hypothesis.** Assume the reconstruction
theorem `hrecon`. If `ρ` is above the RS error scale and no degree-`≤ r` LDF is
`(ρ/C)`-point-permissible for `f` (none agrees with `f` on `≥ ρ/C` of `F^d`), then the plane
prover agrees with `f` on at most a `ρ` fraction of (plane, point) samples. This is the
contrapositive of `hrecon`. -/
theorem claim_4_7
    {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        C * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d r : ℕ} (ρ : ℝ) (hthr : C * RazSafra.rs97ErrorScale (F := F) d r c < ρ)
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    (h_no_perm : ∀ g : LDF F d r, ldfPointAgreementFraction f g < ρ / C) :
    planeAgreementFraction f prv ≤ ρ := by
  by_contra h
  push Not at h
  obtain ⟨g, hg⟩ := hrecon d r f prv ρ hthr h
  exact absurd hg (not_le.mpr (h_no_perm g))

omit [DecidableEq F] in
/-- **Claim 4.8 from a plane-point reconstruction hypothesis (`O(ρ^{1/2})` form).** This is
`claim_4_7` at the level `√ρ`: if `√ρ` is above the RS error scale and no degree-`≤ r` LDF is
`(√ρ/C)`-point-permissible for `f`, then the plane prover agrees with `f` on at most a
`√ρ = ρ^{1/2}` fraction of (plane, point) samples.

The level `√ρ` mirrors the paper's Claim 4.8 step, where the single-plane error is the square
root of the two-plane shared-line agreement. -/
theorem claim_4_8
    {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        C * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d r : ℕ} (ρ : ℝ)
    (hthr : C * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 2))
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction f g < ρ ^ ((1 : ℝ) / 2) / C) :
    planeAgreementFraction f prv ≤ ρ ^ ((1 : ℝ) / 2) :=
  claim_4_7 hrecon (ρ ^ ((1 : ℝ) / 2)) hthr f prv h_no_perm

omit [DecidableEq F] in
/-- **Claim 4.12 from a plane-point reconstruction hypothesis (`O(ρ^{1/3})` form).** This is
`claim_4_8` at the level `ρ^{2/3}`, so that `√(ρ^{2/3}) = ρ^{1/3}`: for `0 < ρ ≤ 1`, if
`ρ^{1/3}` is above the RS error scale and no degree-`≤ r` LDF is
`(ρ^{1/3}/C)`-point-permissible for `f`, then the plane prover agrees with `f` on at most a
`ρ^{1/3}` fraction of (plane, point) samples.

The exponents are those of the paper's Claim 4.12, but the input is the reconstruction
hypothesis rather than the Lemma 4.6 event. -/
theorem claim_4_12
    {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        C * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d r : ℕ} (ρ : ℝ) (hρ_pos : 0 < ρ) (hρ_le_one : ρ ≤ 1)
    (hthr : C * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction f g < ρ ^ ((1 : ℝ) / 3) / C) :
    planeAgreementFraction f prv ≤ ρ ^ ((1 : ℝ) / 3) := by
  -- Invoke Claim 4.8 at the level `s := ρ^{2/3}`, using `√s = ρ^{1/3}`.
  have hρ_nn : 0 ≤ ρ := hρ_pos.le
  set s : ℝ := ρ ^ ((2 : ℝ) / 3) with hs_def
  have hs_pos : 0 < s := Real.rpow_pos_of_pos hρ_pos _
  have hs_le_one : s ≤ 1 := Real.rpow_le_one hρ_nn hρ_le_one (by norm_num)
  have hsqrt_s : s ^ ((1 : ℝ) / 2) = ρ ^ ((1 : ℝ) / 3) := by
    rw [hs_def, ← Real.rpow_mul hρ_nn]
    norm_num
  have h := claim_4_8 (C := C) (c := c) hrecon s
    (by rw [hsqrt_s]; exact hthr) f prv (by rw [hsqrt_s]; exact h_no_perm)
  rwa [hsqrt_s] at h

/-! ### Claim 4.16 — the `Err₂` bound, and the Lemma 4.3 assembly

Claim 4.16 bounds the SP error for a random subspace `U` of the SP construction and a random
point `y ∈ U` by `O(ρ^{1/3})`. The SP error event splits as `Err ⊆ Err₁ ∪ Err₂`:
* `Err₂` — there is no `ρ`-permissible LDF whose restriction to `U` gives `g_U`, yet one
  agrees with `g_U` on the plane `P`. This is contained in the union over the `< 2/ρ`
  permissible LDFs `f` (Claim 4.14) of the events `Err₃(f) = {f|_U ≠ g_U, f|_P = g_U|_P}`,
  each bounded by `r/|F|` (Claim 4.15). Hence `Pr[Err₂] < 2r/(ρ|F|) ≤ ρ` (gap condition).
* `Err₁` — bounded by Claim 4.12 and Claim 4.13 (`O(ρ^{1/3})`). In `lemma_4_3_assembly` and
  `claim_4_16_full_assembly` its bound is a hypothesis; Claim 4.13 (`claim_4_13_transfer` and
  the Claim 4.13 section below) supplies it.

The two combine by a union bound into the `O(ρ^{1/3})` SP error rate of Lemma 4.3. -/

omit [DecidableEq F] in
/-- **Claim 4.16 `Err₂` bound.** A union over the `≤ 2/ρ` permissible LDFs (Claim 4.14),
each contributing `≤ r/|F|` (Claim 4.15), gives `Pr[Err₂] ≤ 2r/(ρ|F|)`. -/
theorem claim_4_16_err2_bound {ι Ω : Type*} [Fintype ι] [Fintype Ω] {r : ℕ}
    (Err3 : ι → Ω → Prop) {ρ : ℝ}
    (hcount : (Fintype.card ι : ℝ) ≤ 2 / ρ)
    (hErr3 : ∀ i, Probability.eventProb (Err3 i) ≤ (r : ℝ) / (Fintype.card F : ℝ)) :
    Probability.eventProb (fun ω => ∃ i, Err3 i ω) ≤ 2 * r / (ρ * Fintype.card F) := by
  refine (DHK.eventProb_exists_le_card_mul Err3 hErr3).trans ?_
  have hr_nn : (0 : ℝ) ≤ (r : ℝ) / (Fintype.card F : ℝ) := by positivity
  calc (Fintype.card ι : ℝ) * ((r : ℝ) / (Fintype.card F : ℝ))
      ≤ (2 / ρ) * ((r : ℝ) / (Fintype.card F : ℝ)) := mul_le_mul_of_nonneg_right hcount hr_nn
    _ = 2 * r / (ρ * Fintype.card F) := by ring

omit [DecidableEq F] in
/-- `2r/(ρ|F|) ≤ ρ` whenever `ρ > 0` and `2r/|F| ≤ ρ²`; this turns the `Err₂` bound of
Claim 4.16 into `Pr[Err₂] ≤ ρ`. -/
theorem err2_le_rho {r : ℕ} {ρ : ℝ} (hρ : 0 < ρ) (hF : 0 < (Fintype.card F : ℝ))
    (hgap : 2 * (r : ℝ) / (Fintype.card F : ℝ) ≤ ρ ^ 2) :
    2 * (r : ℝ) / (ρ * Fintype.card F) ≤ ρ := by
  have h2r : 2 * (r : ℝ) ≤ ρ ^ 2 * (Fintype.card F : ℝ) := by
    rw [div_le_iff₀ hF] at hgap; linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [h2r]

omit [DecidableEq F] in
/-- **Lemma 4.3 assembly (Claim 4.16).** The SP error event `Err ⊆ Err₁ ∪ Err₂`, with
`Pr[Err₁] ≤ C·ρ^{1/3}` and `Pr[Err₂] ≤ ρ`, has `Pr[Err] ≤ (C+1)·ρ^{1/3}` (using
`ρ ≤ ρ^{1/3}` for `ρ ≤ 1`). This is the union-bound assembly of Lemma 4.3 / Claim 4.16. -/
theorem lemma_4_3_assembly {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop} {ρ C : ℝ}
    (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    (h1 : Probability.eventProb Err1 ≤ C * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ (C + 1) * ρ ^ ((1 : ℝ) / 3) := by
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  calc Probability.eventProb Err
      ≤ Probability.eventProb (fun ω => Err1 ω ∨ Err2 ω) := Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 := DHK.eventProb_or_le Err1 Err2
    _ ≤ C * ρ ^ ((1 : ℝ) / 3) + ρ := add_le_add h1 h2
    _ ≤ C * ρ ^ ((1 : ℝ) / 3) + ρ ^ ((1 : ℝ) / 3) := by linarith
    _ = (C + 1) * ρ ^ ((1 : ℝ) / 3) := by ring

/-! ### Claim 4.12 assembly (planewise → permissibility)

Claim 4.12 also splits as `Err ⊆ Err₁' ∪ Err₂'`:
* `Err₁'` — Claim 4.8 applied at `ρ^{2/3}` gives `O(ρ^{1/3})` (planewise-permissibility);
  it rests on Claim 4.7 / Raz–Safra and enters as a hypothesis.
* `Err₂'` — a union over the `< 2/ρ^{2/3}` planewise-permissible LDFs (Claim 4.11), each
  agreeing with the assignment at the random point with probability `≤ ρ` (since each is
  *not* `ρ`-permissible), giving `(2/ρ^{2/3})·ρ = 2·ρ^{1/3}`. -/

/-- `(2/ρ^{2/3})·ρ = 2·ρ^{1/3}` for `ρ > 0`. -/
theorem rho_count_exp {ρ : ℝ} (hρ : 0 < ρ) :
    (2 / ρ ^ ((2 : ℝ) / 3)) * ρ = 2 * ρ ^ ((1 : ℝ) / 3) := by
  rw [div_mul_eq_mul_div, mul_div_assoc]
  congr 1
  rw [show (1 : ℝ) / 3 = 1 - 2 / 3 by norm_num, Real.rpow_sub hρ, Real.rpow_one]

/--
**Claim 4.12, contrapositive form with a free level `delta`, over the RS97 plane sampler.**

There are constants `C > 0`, `c ≥ 2` such that for every plane table of degree `≤ r` over
`RazSafra.RS97PlaneSet F 3` and every `delta > 0` with `r/|F| ≤ delta²/4`: if no degree-`≤ r`
global LDF has point agreement `≥ rho` with the point table, then the plane-point acceptance
probability is at most

`2 * rho / delta + sqrt (C * (3 * alphaPlus^(1/c) + delta) + alphaPlus)`.

No plane-point reconstruction hypothesis is assumed. The statement is over the plane set
`RS97PlaneSet F 3` of Raz–Safra, not over Ppcp49's parameterized planes `Plane F d`; the
comparison with parameterized planes (including degenerate parameterizations) is in
`PCP.DFKRS.SubspaceVsPoint.RazSafraBridge`.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromDelta :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta +
            Real.sqrt
              (C * (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) + delta) +
                RazSafra.alphaPlus (F := F) r) := by
  exact razSafra_geometric_dim3_cubic_acceptanceBoundFromDelta (F := F)

/--
**Cubic-root specialization of the RS97PlaneSet Claim 4.12 contrapositive.**

This is `claim_4_12_rs97PlaneSet_contrapositiveFromDelta` with
`delta = rho^(2/3)`, so the list-size term becomes `2 * rho^(1/3)`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho ^ ((1 : ℝ) / 3) +
            Real.sqrt
              (C *
                  (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                    rho ^ ((2 : ℝ) / 3)) +
                RazSafra.alphaPlus (F := F) r) := by
  classical
  rcases claim_4_12_rs97PlaneSet_contrapositiveFromDelta (F := F) with
    ⟨C, c, hC, hc, hdelta⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho hTdeg hrho_pos hfield hno
  have hdelta_pos : 0 < rho ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hrho_pos _
  have hbound :=
    hdelta Tpoint Tplane r rho (rho ^ ((2 : ℝ) / 3))
      hTdeg hdelta_pos hfield hno
  have hterm :
      2 * rho / rho ^ ((2 : ℝ) / 3) = 2 * rho ^ ((1 : ℝ) / 3) := by
    calc
      2 * rho / rho ^ ((2 : ℝ) / 3)
          = (2 / rho ^ ((2 : ℝ) / 3)) * rho := by ring
      _ = 2 * rho ^ ((1 : ℝ) / 3) := rho_count_exp hrho_pos
  rw [hterm] at hbound
  exact hbound

/--
**Cubic-root Claim 4.12 under a bound on the Raz–Safra error term.**

This is `claim_4_12_rs97PlaneSet_cubicContrapositive` with the hypothesis that the term under the
square root, `C * (3 * alphaPlus^(1/c) + rho^(2/3)) + alphaPlus`, is at most `rho^(2/3)`. Then
the list term is `2 * rho^(1/3)` and the square-root term is at most `rho^(1/3)`, so the
plane-point acceptance probability is at most `3 * rho^(1/3)`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_fieldBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        C *
              (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                rho ^ ((2 : ℝ) / 3)) +
            RazSafra.alphaPlus (F := F) r ≤
          rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          3 * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_cubicContrapositive (F := F) with
    ⟨C, c, hC, hc, hcubic⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho hTdeg hrho_pos hfield herror hno
  have hbound :=
    hcubic Tpoint Tplane r rho hTdeg hrho_pos hfield hno
  have hsqrt_rho :
      Real.sqrt (rho ^ ((2 : ℝ) / 3)) = rho ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt_le :
      Real.sqrt
          (C *
              (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                rho ^ ((2 : ℝ) / 3)) +
            RazSafra.alphaPlus (F := F) r) ≤
        rho ^ ((1 : ℝ) / 3) := by
    exact (Real.sqrt_le_sqrt herror).trans (le_of_eq hsqrt_rho)
  calc
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
        ≤ 2 * rho ^ ((1 : ℝ) / 3) +
            Real.sqrt
              (C *
                  (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                    rho ^ ((2 : ℝ) / 3)) +
                RazSafra.alphaPlus (F := F) r) := hbound
    _ ≤ 2 * rho ^ ((1 : ℝ) / 3) + rho ^ ((1 : ℝ) / 3) :=
      add_le_add_right hsqrt_le _
    _ = 3 * rho ^ ((1 : ℝ) / 3) := by ring

/--
**Cubic-root Claim 4.12 under explicit bounds on `alphaPlus`.**

If `r/|F| ≤ (rho^(2/3))²/4`, the Raz–Safra sampler loss `alphaPlus` and the reconstruction scale
`3 * alphaPlus^(1/c)` are both at most `rho^(2/3)`, and no degree-`≤ r` LDF has point agreement
`≥ rho`, then the plane-point acceptance probability over `RS97PlaneSet F 3` is at most
`C * rho^(1/3)`. The Raz–Safra constant is absorbed into the existential constant `C`
(here `C = 2 + sqrt (2 C₀ + 1)` for the constant `C₀` of
`claim_4_12_rs97PlaneSet_cubicContrapositive`).
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_alphaBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
          rho ^ ((2 : ℝ) / 3) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_cubicContrapositive (F := F) with
    ⟨C, c, hC, hc, hcubic⟩
  refine ⟨2 + Real.sqrt (2 * C + 1), c, ?_, hc, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (2 * C + 1) :=
      Real.sqrt_nonneg _
    linarith
  intro Tpoint Tplane r rho hTdeg hrho_pos hfield hpow halpha hno
  have hbound :=
    hcubic Tpoint Tplane r rho hTdeg hrho_pos hfield hno
  have hsqrt_rho :
      Real.sqrt (rho ^ ((2 : ℝ) / 3)) = rho ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hcoef_nonneg : 0 ≤ 2 * C + 1 := by
    linarith
  have hinside_le :
      C *
            (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
              rho ^ ((2 : ℝ) / 3)) +
          RazSafra.alphaPlus (F := F) r ≤
        (2 * C + 1) * rho ^ ((2 : ℝ) / 3) := by
    have hsum :
        3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
            rho ^ ((2 : ℝ) / 3) ≤
          rho ^ ((2 : ℝ) / 3) + rho ^ ((2 : ℝ) / 3) :=
      add_le_add hpow le_rfl
    have hmul :
        C *
            (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
              rho ^ ((2 : ℝ) / 3)) ≤
          C * (rho ^ ((2 : ℝ) / 3) + rho ^ ((2 : ℝ) / 3)) :=
      mul_le_mul_of_nonneg_left hsum hC.le
    calc
      C *
            (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
              rho ^ ((2 : ℝ) / 3)) +
          RazSafra.alphaPlus (F := F) r
          ≤ C * (rho ^ ((2 : ℝ) / 3) + rho ^ ((2 : ℝ) / 3)) +
              rho ^ ((2 : ℝ) / 3) := add_le_add hmul halpha
      _ = (2 * C + 1) * rho ^ ((2 : ℝ) / 3) := by ring
  have hsqrt_le :
      Real.sqrt
          (C *
              (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                rho ^ ((2 : ℝ) / 3)) +
            RazSafra.alphaPlus (F := F) r) ≤
        Real.sqrt (2 * C + 1) * rho ^ ((1 : ℝ) / 3) := by
    calc
      Real.sqrt
          (C *
              (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                rho ^ ((2 : ℝ) / 3)) +
            RazSafra.alphaPlus (F := F) r)
          ≤ Real.sqrt ((2 * C + 1) * rho ^ ((2 : ℝ) / 3)) :=
            Real.sqrt_le_sqrt hinside_le
      _ = Real.sqrt (2 * C + 1) * rho ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_mul hcoef_nonneg, hsqrt_rho]
  calc
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
        ≤ 2 * rho ^ ((1 : ℝ) / 3) +
            Real.sqrt
              (C *
                  (3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) +
                    rho ^ ((2 : ℝ) / 3)) +
                RazSafra.alphaPlus (F := F) r) := hbound
    _ ≤ 2 * rho ^ ((1 : ℝ) / 3) +
          Real.sqrt (2 * C + 1) * rho ^ ((1 : ℝ) / 3) :=
      add_le_add le_rfl hsqrt_le
    _ = (2 + Real.sqrt (2 * C + 1)) * rho ^ ((1 : ℝ) / 3) := by ring

/--
**Cubic-root Claim 4.12 from a single smallness condition on `alphaPlus`.**

This is `claim_4_12_rs97PlaneSet_cubicContrapositive_alphaBudget` for `0 < rho ≤ 1`, with the
two hypotheses `r/|F| ≤ rho^(4/3)/4` and `alphaPlus ≤ rho^(2/3)` both derived from
`alphaPlus ≤ rho^(4/3)/4`. The remaining hypothesis is the reconstruction-scale bound
`3 * alphaPlus^(1/c) ≤ rho^(2/3)`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_alphaSmall :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
          rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_cubicContrapositive_alphaBudget (F := F) with
    ⟨C, c, hC, hc, halphaBudget⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho hTdeg hrho_pos hrho_le_one halphaSmall hpow hno
  have hfield_pow :
      (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) = rho ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (rho ^ ((2 : ℝ) / 3)) 2]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤
        (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 := by
    have halpha_le :
        RazSafra.alpha (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
      (RazSafra.alpha_le_alphaPlus (F := F) r).trans halphaSmall
    simpa [RazSafra.alpha, hfield_pow] using halpha_le
  have halpha :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) := by
    have hpow_le :
        rho ^ ((4 : ℝ) / 3) ≤ rho ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
    have hdiv_le : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((2 : ℝ) / 3) := by
      have hpow_nonneg : 0 ≤ rho ^ ((4 : ℝ) / 3) :=
        le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
      have hquarter : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((4 : ℝ) / 3) := by
        nlinarith
      exact hquarter.trans hpow_le
    exact halphaSmall.trans hdiv_le
  exact
    halphaBudget Tpoint Tplane r rho hTdeg hrho_pos hfield hpow halpha hno

omit [Field F] [DecidableEq F] in
/--
If `alphaPlus ≤ (rho^(2/3)/3)^c` with `c ≥ 2`, then the RS reconstruction scale
`3 * alphaPlus^(1/c)` is at most `rho^(2/3)`.
-/
theorem alphaPlus_reconstructionScale_le_of_le_rpow {r : ℕ} {rho c : ℝ}
    (hrho_pos : 0 < rho) (hc : 2 ≤ c)
    (hsmall :
      RazSafra.alphaPlus (F := F) r ≤
        Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) c) :
    3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
      rho ^ ((2 : ℝ) / 3) := by
  have hc_pos : 0 < c := by linarith
  have hbase_pos : 0 < rho ^ ((2 : ℝ) / 3) / 3 := by
    positivity
  have hbase_nonneg : 0 ≤ rho ^ ((2 : ℝ) / 3) / 3 :=
    le_of_lt hbase_pos
  have hinv_nonneg : 0 ≤ 1 / c :=
    RazSafra.one_div_nonneg_of_two_le hc
  have hroot_le :
      Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
        Real.rpow (Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) c) (1 / c) :=
    Real.rpow_le_rpow
      (RazSafra.alphaPlus_nonneg (F := F) r) hsmall hinv_nonneg
  have hroot_eq :
      Real.rpow (Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) c) (1 / c) =
        rho ^ ((2 : ℝ) / 3) / 3 := by
    have hmul : c * (1 / c) = 1 := by
      field_simp [ne_of_gt hc_pos]
    calc
      Real.rpow (Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) c) (1 / c)
          = Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) (c * (1 / c)) :=
            (Real.rpow_mul hbase_nonneg c (1 / c)).symm
      _ = rho ^ ((2 : ℝ) / 3) / 3 := by
        rw [hmul]
        simp
  calc
    3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c)
        ≤ 3 * Real.rpow (Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) c) (1 / c) :=
          mul_le_mul_of_nonneg_left hroot_le (by norm_num)
    _ = 3 * (rho ^ ((2 : ℝ) / 3) / 3) := by rw [hroot_eq]
    _ = rho ^ ((2 : ℝ) / 3) := by ring

omit [Field F] [DecidableEq F] in
/--
In dimension `3`, the Lemma 4.6 threshold `C * rs97ErrorScalePlus 3 r c < rho` with `C ≥ 1`
and `c ≥ 2` implies `alphaPlus ≤ (rho/3)^c`.

The other parameter conditions of Claims 4.12 and 4.16 are derived from this estimate.
-/
theorem alphaPlus_le_rpow_div_three_of_dim3_errorScalePlus_lt
    {r : ℕ} {rho C c : ℝ}
    (hC : 1 ≤ C) (hc : 2 ≤ c) (hrho_pos : 0 < rho)
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho) :
    RazSafra.alphaPlus (F := F) r ≤ Real.rpow (rho / 3) c := by
  let a := RazSafra.alphaPlus (F := F) r
  have ha_nonneg : 0 ≤ a := by
    simpa [a] using RazSafra.alphaPlus_nonneg (F := F) r
  have hc_pos : 0 < c := by
    linarith
  have hroot_nonneg : 0 ≤ Real.rpow a (1 / c) :=
    Real.rpow_nonneg ha_nonneg _
  have hscale_nonneg : 0 ≤ 3 * Real.rpow a (1 / c) := by
    nlinarith
  have hthreshold' :
      C * (3 * Real.rpow a (1 / c)) < rho := by
    simpa [RazSafra.rs97ErrorScalePlus, a] using hthreshold
  have hscale_lt : 3 * Real.rpow a (1 / c) < rho := by
    have hle : 3 * Real.rpow a (1 / c) ≤ C * (3 * Real.rpow a (1 / c)) := by
      nlinarith
    exact lt_of_le_of_lt hle hthreshold'
  have hroot_le : Real.rpow a (1 / c) ≤ rho / 3 := by
    nlinarith
  have hbase_pos : 0 < rho / 3 := by
    positivity
  have hroot_pow_eq :
      Real.rpow (Real.rpow a (1 / c)) c = a := by
    have hmul : (1 / c) * c = 1 := by
      field_simp [ne_of_gt hc_pos]
    calc
      Real.rpow (Real.rpow a (1 / c)) c
          = Real.rpow a ((1 / c) * c) :=
            (Real.rpow_mul ha_nonneg (1 / c) c).symm
      _ = Real.rpow a 1 := by rw [hmul]
      _ = a := by simp
  have ha_le_base_pow : a ≤ Real.rpow (rho / 3) c := by
    have hpow_le :
        Real.rpow (Real.rpow a (1 / c)) c ≤ Real.rpow (rho / 3) c :=
      Real.rpow_le_rpow hroot_nonneg hroot_le (le_of_lt hc_pos)
    rwa [hroot_pow_eq] at hpow_le
  exact ha_le_base_pow

omit [Field F] [DecidableEq F] in
/--
For `0 < rho ≤ 1`, the same threshold gives `alphaPlus ≤ rho²/4`, the field-size condition of
the counting in Claims 4.14 and 4.16.
-/
theorem alphaPlus_le_sq_div_four_of_dim3_errorScalePlus_lt
    {r : ℕ} {rho C c : ℝ}
    (hC : 1 ≤ C) (hc : 2 ≤ c) (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho) :
    RazSafra.alphaPlus (F := F) r ≤ rho ^ (2 : ℕ) / 4 := by
  have ha_le_base_pow :
      RazSafra.alphaPlus (F := F) r ≤ Real.rpow (rho / 3) c :=
    alphaPlus_le_rpow_div_three_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := rho) (C := C) (c := c)
      hC hc hrho_pos hthreshold
  have hbase_pos : 0 < rho / 3 := by
    positivity
  have hbase_le_one : rho / 3 ≤ 1 := by
    nlinarith
  have hbase_pow_le_sq :
      Real.rpow (rho / 3) c ≤ Real.rpow (rho / 3) (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one hc
  have hsq_le : Real.rpow (rho / 3) (2 : ℝ) ≤ rho ^ (2 : ℕ) / 4 := by
    have hsq_eq : Real.rpow (rho / 3) (2 : ℝ) = (rho / 3) ^ (2 : ℕ) := by
      exact Real.rpow_natCast (rho / 3) 2
    rw [hsq_eq]
    have hsq_nat : (rho / 3) ^ (2 : ℕ) = rho ^ (2 : ℕ) / 9 := by
      ring
    rw [hsq_nat]
    have hrho_sq_nonneg : 0 ≤ rho ^ (2 : ℕ) := sq_nonneg rho
    have hdiv_four : rho ^ (2 : ℕ) / 9 ≤ rho ^ (2 : ℕ) / 4 := by
      have hcoef : (1 / 9 : ℝ) ≤ 1 / 4 := by
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hcoef hrho_sq_nonneg
      calc
        rho ^ (2 : ℕ) / 9 = rho ^ (2 : ℕ) * (1 / 9) := by ring
        _ ≤ rho ^ (2 : ℕ) * (1 / 4) := hmul
        _ = rho ^ (2 : ℕ) / 4 := by ring
    exact hdiv_four
  exact ha_le_base_pow.trans (hbase_pow_le_sq.trans hsq_le)

omit [Field F] [DecidableEq F] in
/--
In dimension `3`, for `0 < rho ≤ 1`, the Lemma 4.6 threshold with `C ≥ 1` and `c ≥ 2` implies
`alphaPlus ≤ rho^(4/3)/4`, the smallness condition of
`claim_4_12_rs97PlaneSet_cubicContrapositive_alphaSmall`.

This is the paper's parameter choice: above the RS scale, `alphaPlus` is small enough that the
low-degree collision and sampler-loss terms are absorbed into the `rho^(1/3)` error.
-/
theorem alphaPlus_le_four_thirds_div_four_of_dim3_errorScalePlus_lt
    {r : ℕ} {rho C c : ℝ}
    (hC : 1 ≤ C) (hc : 2 ≤ c) (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) 3 r c < rho) :
    RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 := by
  have hsq :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ (2 : ℕ) / 4 :=
    alphaPlus_le_sq_div_four_of_dim3_errorScalePlus_lt
      (F := F) (r := r) (rho := rho) (C := C) (c := c)
      hC hc hrho_pos hrho_le_one hthreshold
  have hsq_le : rho ^ (2 : ℕ) / 4 ≤ rho ^ ((4 : ℝ) / 3) / 4 := by
    have hrho_sq_le :
        rho ^ (2 : ℝ) ≤ rho ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
    have hrho_sq_le_nat : rho ^ (2 : ℕ) ≤ rho ^ ((4 : ℝ) / 3) := by
      simpa [Real.rpow_natCast] using hrho_sq_le
    have hcoef_nonneg : 0 ≤ (1 / 4 : ℝ) := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hrho_sq_le_nat hcoef_nonneg
    calc
      rho ^ (2 : ℕ) / 4 = rho ^ (2 : ℕ) * (1 / 4) := by ring
      _ ≤ rho ^ ((4 : ℝ) / 3) * (1 / 4) := hmul
      _ = rho ^ ((4 : ℝ) / 3) / 4 := by ring
  exact hsq.trans hsq_le

omit [Field F] [DecidableEq F] in
/--
In any ambient dimension `d ≥ 3`, the Lemma 4.6 threshold
`C * rs97ErrorScalePlus d r c < rho` with `C ≥ 1` and `c ≥ 2` implies
`alphaPlus ≤ (rho/3)^c`, as in the dimension-`3` case: the factor `d` in `rs97ErrorScalePlus`
is at least `3`.
-/
theorem alphaPlus_le_rpow_div_three_of_errorScalePlus_lt_of_three_le
    {d r : ℕ} {rho C c : ℝ}
    (hd : 3 ≤ d) (hC : 1 ≤ C) (hc : 2 ≤ c) (hrho_pos : 0 < rho)
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) d r c < rho) :
    RazSafra.alphaPlus (F := F) r ≤ Real.rpow (rho / 3) c := by
  let a := RazSafra.alphaPlus (F := F) r
  have ha_nonneg : 0 ≤ a := by
    simpa [a] using RazSafra.alphaPlus_nonneg (F := F) r
  have hc_pos : 0 < c := by
    linarith
  have hroot_nonneg : 0 ≤ Real.rpow a (1 / c) :=
    Real.rpow_nonneg ha_nonneg _
  have hscale_nonneg : 0 ≤ (d : ℝ) * Real.rpow a (1 / c) :=
    mul_nonneg (Nat.cast_nonneg d) hroot_nonneg
  have hthreshold' :
      C * ((d : ℝ) * Real.rpow a (1 / c)) < rho := by
    simpa [RazSafra.rs97ErrorScalePlus, a] using hthreshold
  have hd_real : (3 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast hd
  have hscale_lt : 3 * Real.rpow a (1 / c) < rho := by
    have hle_dim :
        3 * Real.rpow a (1 / c) ≤ (d : ℝ) * Real.rpow a (1 / c) :=
      mul_le_mul_of_nonneg_right hd_real hroot_nonneg
    have hle_C :
        (d : ℝ) * Real.rpow a (1 / c) ≤
          C * ((d : ℝ) * Real.rpow a (1 / c)) := by
      nlinarith
    exact lt_of_le_of_lt (hle_dim.trans hle_C) hthreshold'
  have hroot_le : Real.rpow a (1 / c) ≤ rho / 3 := by
    nlinarith
  have hbase_pos : 0 < rho / 3 := by
    positivity
  have hroot_pow_eq :
      Real.rpow (Real.rpow a (1 / c)) c = a := by
    have hmul : (1 / c) * c = 1 := by
      field_simp [ne_of_gt hc_pos]
    calc
      Real.rpow (Real.rpow a (1 / c)) c
          = Real.rpow a ((1 / c) * c) :=
            (Real.rpow_mul ha_nonneg (1 / c) c).symm
      _ = Real.rpow a 1 := by rw [hmul]
      _ = a := by simp
  have ha_le_base_pow : a ≤ Real.rpow (rho / 3) c := by
    have hpow_le :
        Real.rpow (Real.rpow a (1 / c)) c ≤ Real.rpow (rho / 3) c :=
      Real.rpow_le_rpow hroot_nonneg hroot_le (le_of_lt hc_pos)
    rwa [hroot_pow_eq] at hpow_le
  exact ha_le_base_pow

omit [Field F] [DecidableEq F] in
/-- For `d ≥ 3` and `0 < rho ≤ 1`, the Lemma 4.6 threshold gives `alphaPlus ≤ rho²/4`, the
field-size condition of the list-counting step of Claim 4.12. -/
theorem alphaPlus_le_sq_div_four_of_errorScalePlus_lt_of_three_le
    {d r : ℕ} {rho C c : ℝ}
    (hd : 3 ≤ d) (hC : 1 ≤ C) (hc : 2 ≤ c)
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) d r c < rho) :
    RazSafra.alphaPlus (F := F) r ≤ rho ^ (2 : ℕ) / 4 := by
  have ha_le_base_pow :
      RazSafra.alphaPlus (F := F) r ≤ Real.rpow (rho / 3) c :=
    alphaPlus_le_rpow_div_three_of_errorScalePlus_lt_of_three_le
      (F := F) (d := d) (r := r) (rho := rho) (C := C) (c := c)
      hd hC hc hrho_pos hthreshold
  have hbase_pos : 0 < rho / 3 := by
    positivity
  have hbase_le_one : rho / 3 ≤ 1 := by
    nlinarith
  have hbase_pow_le_sq :
      Real.rpow (rho / 3) c ≤ Real.rpow (rho / 3) (2 : ℝ) :=
    Real.rpow_le_rpow_of_exponent_ge hbase_pos hbase_le_one hc
  have hsq_le : Real.rpow (rho / 3) (2 : ℝ) ≤ rho ^ (2 : ℕ) / 4 := by
    have hsq_eq : Real.rpow (rho / 3) (2 : ℝ) = (rho / 3) ^ (2 : ℕ) := by
      exact Real.rpow_natCast (rho / 3) 2
    rw [hsq_eq]
    have hsq_nat : (rho / 3) ^ (2 : ℕ) = rho ^ (2 : ℕ) / 9 := by
      ring
    rw [hsq_nat]
    have hrho_sq_nonneg : 0 ≤ rho ^ (2 : ℕ) := sq_nonneg rho
    have hdiv_four : rho ^ (2 : ℕ) / 9 ≤ rho ^ (2 : ℕ) / 4 := by
      have hcoef : (1 / 9 : ℝ) ≤ 1 / 4 := by
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hcoef hrho_sq_nonneg
      calc
        rho ^ (2 : ℕ) / 9 = rho ^ (2 : ℕ) * (1 / 9) := by ring
        _ ≤ rho ^ (2 : ℕ) * (1 / 4) := hmul
        _ = rho ^ (2 : ℕ) / 4 := by ring
    exact hdiv_four
  exact ha_le_base_pow.trans (hbase_pow_le_sq.trans hsq_le)

omit [Field F] [DecidableEq F] in
/-- For `d ≥ 3` and `0 < rho ≤ 1`, the Lemma 4.6 threshold gives
`alphaPlus ≤ rho^(4/3)/4`, the smallness condition of the cubic-root Claim 4.12. -/
theorem alphaPlus_le_four_thirds_div_four_of_errorScalePlus_lt_of_three_le
    {d r : ℕ} {rho C c : ℝ}
    (hd : 3 ≤ d) (hC : 1 ≤ C) (hc : 2 ≤ c)
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hthreshold : C * RazSafra.rs97ErrorScalePlus (F := F) d r c < rho) :
    RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 := by
  have hsq :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ (2 : ℕ) / 4 :=
    alphaPlus_le_sq_div_four_of_errorScalePlus_lt_of_three_le
      (F := F) (d := d) (r := r) (rho := rho) (C := C) (c := c)
      hd hC hc hrho_pos hrho_le_one hthreshold
  have hsq_le : rho ^ (2 : ℕ) / 4 ≤ rho ^ ((4 : ℝ) / 3) / 4 := by
    have hrho_sq_le :
        rho ^ (2 : ℝ) ≤ rho ^ ((4 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
    have hrho_sq_le_nat : rho ^ (2 : ℕ) ≤ rho ^ ((4 : ℝ) / 3) := by
      simpa [Real.rpow_natCast] using hrho_sq_le
    have hcoef_nonneg : 0 ≤ (1 / 4 : ℝ) := by
      norm_num
    have hmul := mul_le_mul_of_nonneg_right hrho_sq_le_nat hcoef_nonneg
    calc
      rho ^ (2 : ℕ) / 4 = rho ^ (2 : ℕ) * (1 / 4) := by ring
      _ ≤ rho ^ ((4 : ℝ) / 3) * (1 / 4) := hmul
      _ = rho ^ ((4 : ℝ) / 3) / 4 := by ring
  exact hsq.trans hsq_le

/--
**Cubic-root Claim 4.12 from two smallness conditions on `alphaPlus`.**

Compared with `claim_4_12_rs97PlaneSet_cubicContrapositive_alphaSmall`, this also derives the
reconstruction-scale hypothesis, from `alphaPlus ≤ (rho^(2/3)/3)^c`. The remaining hypotheses
are inequalities between the field size and `rho`: `alphaPlus ≤ rho^(4/3)/4` controls the
field and sampler loss, and `alphaPlus ≤ (rho^(2/3)/3)^c` controls the RS reconstruction scale.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_alphaTiny :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        RazSafra.alphaPlus (F := F) r ≤
          Real.rpow (rho ^ ((2 : ℝ) / 3) / 3) c →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_cubicContrapositive_alphaSmall (F := F) with
    ⟨C, c, hC, hc, halphaSmall⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho hTdeg hrho_pos hrho_le_one halphaField halphaScale hno
  have hscale :
      3 * Real.rpow (RazSafra.alphaPlus (F := F) r) (1 / c) ≤
        rho ^ ((2 : ℝ) / 3) :=
    alphaPlus_reconstructionScale_le_of_le_rpow
      (F := F) (r := r) (rho := rho) (c := c) hrho_pos hc halphaScale
  exact
    halphaSmall Tpoint Tplane r rho hTdeg hrho_pos hrho_le_one
      halphaField hscale hno

/-- **Claim 4.12 `Err₂'` bound.** A union over the `≤ 2/ρ^{2/3}` planewise-permissible LDFs
(Claim 4.11), each agreeing with the assignment at the random point with probability `≤ ρ`,
gives `Pr[Err₂'] ≤ 2·ρ^{1/3}`. -/
theorem claim_4_12_err2_bound {ι Ω : Type*} [Fintype ι] [Fintype Ω]
    (Err3 : ι → Ω → Prop) {ρ : ℝ} (hρ : 0 < ρ)
    (hcount : (Fintype.card ι : ℝ) ≤ 2 / ρ ^ ((2 : ℝ) / 3))
    (hErr3 : ∀ i, Probability.eventProb (Err3 i) ≤ ρ) :
    Probability.eventProb (fun ω => ∃ i, Err3 i ω) ≤ 2 * ρ ^ ((1 : ℝ) / 3) := by
  refine (DHK.eventProb_exists_le_card_mul Err3 hErr3).trans ?_
  calc (Fintype.card ι : ℝ) * ρ
      ≤ (2 / ρ ^ ((2 : ℝ) / 3)) * ρ := mul_le_mul_of_nonneg_right hcount hρ.le
    _ = 2 * ρ ^ ((1 : ℝ) / 3) := rho_count_exp hρ

/-- **Claim 4.12 assembly.** `Err ⊆ Err₁' ∪ Err₂'` with `Pr[Err₁'] ≤ C·ρ^{1/3}` and
`Pr[Err₂'] ≤ 2·ρ^{1/3}` gives `Pr[Err] ≤ (C+2)·ρ^{1/3}`. -/
theorem claim_4_12_assembly {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop} {ρ C : ℝ}
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    (h1 : Probability.eventProb Err1 ≤ C * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb Err2 ≤ 2 * ρ ^ ((1 : ℝ) / 3)) :
    Probability.eventProb Err ≤ (C + 2) * ρ ^ ((1 : ℝ) / 3) := by
  calc Probability.eventProb Err
      ≤ Probability.eventProb (fun ω => Err1 ω ∨ Err2 ω) := Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 := DHK.eventProb_or_le Err1 Err2
    _ ≤ C * ρ ^ ((1 : ℝ) / 3) + 2 * ρ ^ ((1 : ℝ) / 3) := add_le_add h1 h2
    _ = (C + 2) * ρ ^ ((1 : ℝ) / 3) := by ring

/-! ### Claim 4.7 and Claim 4.8 assemblies

Claim 4.7: `Err ⊆ E_RS ∪ E_line`, where `E_RS` is the Raz–Safra (Lemma 4.6) event and
`E_line` is the event that two line-restrictions differ yet agree at the random point
(`≤ r/|F| ≤ ρ`, Schwartz–Zippel). A union bound gives `Pr[Err] = O(ρ)`.

Claim 4.8: the single-plane error is the square root of the two-plane (shared-line)
agreement (the `√` step), so `Pr[Err] ≤ √(C·ρ) = √C·ρ^{1/2}` when the two-plane event
(Claim 4.7) is `≤ C·ρ`. -/

omit [Field F] [Fintype F] [DecidableEq F] in
/-- **Claim 4.7 assembly.** `Err ⊆ E_RS ∪ E_line` with `Pr[E_RS] ≤ C·ρ` (Lemma 4.6) and
`Pr[E_line] ≤ R ≤ ρ` gives `Pr[Err] ≤ (C+1)·ρ = O(ρ)`. -/
theorem claim_4_7_assembly {Ω : Type*} [Fintype Ω] {Err ERS Eline : Ω → Prop} {C ρ R : ℝ}
    (hsub : ∀ ω, Err ω → ERS ω ∨ Eline ω)
    (hRS : Probability.eventProb ERS ≤ C * ρ)
    (hline : Probability.eventProb Eline ≤ R) (hRρ : R ≤ ρ) :
    Probability.eventProb Err ≤ (C + 1) * ρ := by
  calc Probability.eventProb Err
      ≤ Probability.eventProb (fun ω => ERS ω ∨ Eline ω) := Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb ERS + Probability.eventProb Eline := DHK.eventProb_or_le ERS Eline
    _ ≤ C * ρ + ρ := by have := hline.trans hRρ; linarith
    _ = (C + 1) * ρ := by ring

omit [Field F] [Fintype F] [DecidableEq F] in
/-- **Claim 4.8 (the `√` step).** If the two-plane (shared-line) agreement event has
probability `≤ C·ρ` (Claim 4.7), then the single-plane error is `≤ √C·ρ^{1/2}`. -/
theorem claim_4_8_assembly {L M : Type*} [Fintype L] [Fintype M] [Nonempty L] [Nonempty M]
    (Err : L → M → Prop) {C ρ : ℝ} (hC : 0 ≤ C)
    (h7 : Probability.eventProb (fun p : L × M × M => Err p.1 p.2.1 ∧ Err p.1 p.2.2) ≤ C * ρ) :
    Probability.eventProb (fun lm : L × M => Err lm.1 lm.2) ≤ Real.sqrt C * ρ ^ ((1 : ℝ) / 2) := by
  have hsq : (Probability.eventProb (fun lm : L × M => Err lm.1 lm.2)) ^ 2 ≤ C * ρ :=
    (DHK.eventProb_sq_le_pair Err).trans h7
  have hnn : 0 ≤ Probability.eventProb (fun lm : L × M => Err lm.1 lm.2) := Probability.eventProb_nonneg _
  calc Probability.eventProb (fun lm : L × M => Err lm.1 lm.2)
      = Real.sqrt ((Probability.eventProb (fun lm : L × M => Err lm.1 lm.2)) ^ 2) :=
        (Real.sqrt_sq hnn).symm
    _ ≤ Real.sqrt (C * ρ) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt C * ρ ^ ((1 : ℝ) / 2) := by rw [Real.sqrt_mul hC, Real.sqrt_eq_rpow ρ]

/--
**Claim 4.8 square step for the paper's line-conditioned sampler.**  In ambient
dimension `n + 1 ≥ 3`, the left single-plane bad mass in the shared-line
sampler has square at most the mass that both independently sampled planes
through the selected line are bad.

The base of the Jensen step is the selected line together with its point parameter, and
the fiber is the set of planes containing that line.
-/
theorem claim_4_8_lineConditioned_leftBad_sq_le_doubleBad_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tpoint : (Fin (n + 1) → F) → F)
    (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
    (rho : ℝ) :
    (Probability.eventProb
      (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
        (F := F) (r := r) Tpoint Tplane rho)) ^ (2 : ℕ) ≤
      Probability.eventProb
        (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
          (F := F) (r := r) Tpoint Tplane rho) := by
  classical
  let Base : Type _ := Σ L : RazSafra.RS97LineSet F (n + 1), F
  let Fiber : Base → Type _ :=
    fun base => RazSafra.RS97PlaneSet.ThroughLine (F := F) base.1
  let Err : ∀ base : Base, Fiber base → Prop := fun base P =>
    RazSafra.rs97PlaneSetPlanePointBadAcceptsAt (F := F) (r := r)
      Tpoint Tplane rho
      (((base.1).chart : RazSafra.AffLine F (n + 1)).pointAt base.2)
      ⟨P.1,
        RazSafra.RS97PlaneSet.linePoint_mem_of_containsLine
          (F := F) P.2 base.2⟩
  let : Nonempty Base := by
    rcases RazSafra.RS97LineSet.nonempty_succ (F := F) n with ⟨L₀⟩
    exact ⟨⟨L₀, 0⟩⟩
  let : ∀ base : Base, Nonempty (Fiber base) := fun base => by
    have hcard :
        Fintype.card F ≤ Fintype.card (Fiber base) :=
      RazSafra.RS97PlaneSet.throughLine_card_ge_card_dimGe3
        (F := F) hn base.1
    have hFpos : 0 < Fintype.card F :=
      Fintype.card_pos_iff.mpr ⟨(0 : F)⟩
    exact Fintype.card_pos_iff.mp (lt_of_lt_of_le hFpos hcard)
  let e :=
    RazSafra.RS97PlaneSet.lineConditionedPointBasePairEquiv
      (F := F) (d := n + 1)
  have hleft :
      Probability.eventProb
        (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
          (F := F) (r := r) Tpoint Tplane rho) =
        Probability.eventProb
          (fun sample : Σ base : Base, Fiber base × Fiber base =>
            Err sample.1 sample.2.1) := by
    exact Probability.eventProb_equiv e
      (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
        (F := F) (r := r) Tpoint Tplane rho)
      (fun sample : Σ base : Base, Fiber base × Fiber base =>
        Err sample.1 sample.2.1)
      (by
        intro sample
        rfl)
  have hdouble :
      Probability.eventProb
        (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
          (F := F) (r := r) Tpoint Tplane rho) =
        Probability.eventProb
          (fun sample : Σ base : Base, Fiber base × Fiber base =>
            Err sample.1 sample.2.1 ∧ Err sample.1 sample.2.2) := by
    exact Probability.eventProb_equiv e
      (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
        (F := F) (r := r) Tpoint Tplane rho)
      (fun sample : Σ base : Base, Fiber base × Fiber base =>
        Err sample.1 sample.2.1 ∧ Err sample.1 sample.2.2)
      (by
        intro sample
        rfl)
  rw [hleft, hdouble]
  exact DHK.eventProb_sigma_left_sq_le_dependent_pair (L := Base) (M := Fiber) Err

/-- Square-root form of the line-conditioned Claim 4.8 square step. -/
theorem claim_4_8_lineConditioned_leftBad_le_sqrt_doubleBad_dimGe3
    {n r : ℕ} (hn : 2 ≤ n)
    (Tpoint : (Fin (n + 1) → F) → F)
    (Tplane : RazSafra.RS97PlaneSet F (n + 1) → MvPolynomial (Fin 2) F)
    (rho : ℝ) :
    Probability.eventProb
      (RazSafra.RS97PlaneSet.lineConditionedLeftBadAccepts
        (F := F) (r := r) Tpoint Tplane rho) ≤
      Real.sqrt
        (Probability.eventProb
          (RazSafra.RS97PlaneSet.lineConditionedDoubleBadAccepts
            (F := F) (r := r) Tpoint Tplane rho)) :=
  Real.le_sqrt_of_sq_le
    (claim_4_8_lineConditioned_leftBad_sq_le_doubleBad_dimGe3
      (F := F) hn (r := r) Tpoint Tplane rho)

/-! ### Consequences of a plane-point reconstruction hypothesis

This section derives what would follow from a plane-point reconstruction theorem:
there exist absolute constants `C > 0`, `c ≥ 2` such that for every
field/dimension/degree, every plane prover, every point assignment `f`, and every
agreement level `ρ`,

  `C · rs97ErrorScale d r c < ρ`  and  `ρ < planeAgreementFraction f prv`
    ⟹  `∃ g : LDF, ρ/C ≤ ldfPointAgreementFraction f g`.

This is the plane-point form of the Raz–Safra theorem: the threshold is in terms of the RS
error scale `rs97ErrorScale d r c = d · (r/|F|)^{1/c}` and the reconstructed global LDF agrees
with `f` on a `≥ ρ/C` fraction of points. The theorems below take this statement as a
hypothesis.

A *global* degree-`≤ r` LDF agreeing with `f` on `≥ ρ/C` of points is
exactly a `(ρ/C)`-permissible LDF for the point assignment `f`. So the hypothesis gives the
existence of a permissible LDF, and the theorems below derive the contrapositive forms
(Claim 4.8 → 4.12 → 4.16 permissibility). -/

/-- The RS reconstruction threshold in Raz–Safra's plane-point shape:
`C · rs97ErrorScale d r c < ρ`, where `rs97ErrorScale d r c = d · (r/|F|)^{1/c}`.
It is used only by the conditional lemmas that assume a
plane-point reconstruction theorem; the paper's Lemma 4.6 threshold is `rsLemma46Threshold`. -/
abbrev rsThreshold (d r : ℕ) (C c ρ : ℝ) : Prop :=
  C * RazSafra.rs97ErrorScale (F := F) d r c < ρ

/-- The threshold of Lemma 4.6: `C · rs97ErrorScalePlus d r c < ρ`, where
`rs97ErrorScalePlus d r c = d · alphaPlus^{1/c}` and `alphaPlus = (r + 1)/|F|`. -/
abbrev rsLemma46Threshold (d r : ℕ) (C c ρ : ℝ) : Prop :=
  C * RazSafra.rs97ErrorScalePlus (F := F) d r c < ρ

omit [DecidableEq F] in
/-- **`ldfPointAgreementFraction` is a permissibility fraction.** The Raz–Safra
pointwise-agreement fraction of `f` with a global LDF `g` is the probability over a
uniform point `x ∈ F^d` that `f x = g.eval x`. This is exactly the (point-domain)
matching fraction that defines `(ρ/C)`-permissibility of `g` w.r.t. the assignment
`f`. -/
theorem ldfPointAgreementFraction_eq_eventProb {d r : ℕ}
    (f : (Fin d → F) → F) (g : LDF F d r) :
    ldfPointAgreementFraction f g =
      Probability.eventProb (fun x : Fin d → F => f x = g.eval x) := rfl

/-- **Dimension-`3` pair-error bound.** The pair-error conclusion of
`razSafra_lemma46_pairError`, specialized to the `RS97PlaneSet F 3` sampler; it is
`razSafra_lemma46_planeVsPlane_dim3_strong`. -/
theorem razSafra_lemma46_pairError_dim3_strong :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (r : ℕ) (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) 3 r C c ρ →
        0 ≤ ρ →
        RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane ρ ≤ C * ρ :=
  razSafra_lemma46_planeVsPlane_dim3_strong F

/-- **Dimension-`3` Ppcp49 Lemma 4.6.** The paper's not-both
planewise event in dimension `3`, proved from the strong pair-error
bound. -/
theorem razSafra_lemma46_notBothPlanewise_dim3_strong :
    ∃ C c : ℝ, 0 < C ∧ 2 ≤ c ∧
      ∀ (r : ℕ) (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (ρ : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) 3 r C c ρ →
        0 ≤ ρ →
        rs97PlaneSetNotBothPlanewiseAcceptProb (r := r) Tplane ρ ≤ C * ρ :=
  razSafra_lemma46_planeVsPlane_notBothPlanewise_dim3_strong F

/--
The list-decoding step of Claim 4.12, in contrapositive form. If no degree-`≤ r` global LDF has
point agreement `≥ rho` and `r/|F| ≤ delta²/4`, then the mass of points explained by
`delta`-permissible encodings is at most `2 * rho / delta`.
-/
theorem rs97PlaneSetPointExplainedByPermissibleProb_le_two_rho_div_delta
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hno : ∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho) :
    RazSafra.rs97PlaneSetPointExplainedByPermissibleProb
        (r := r) Tpoint Tplane delta ≤
      2 * rho / delta := by
  classical
  let mass :=
    RazSafra.rs97PlaneSetPointExplainedByPermissibleProb
      (r := r) Tpoint Tplane delta
  obtain ⟨g, hg⟩ :=
    RazSafra.exists_pointAgreementFraction_ge_delta_mul_pointExplainedByPermissibleProb_div_two
      (r := r) Tpoint Tplane hdelta_pos hfield
  let f : LDF F d r := (ldfEquivEncoding F d r).symm g
  have hpoint_lt : RazSafra.pointAgreementFraction Tpoint g < rho := by
    have hf := hno f
    simpa [f, ldfPointAgreementFraction_eq] using hf
  have hmass_lt : delta * mass / 2 < rho :=
    lt_of_le_of_lt hg hpoint_lt
  have hle : mass ≤ 2 * rho / delta := by
    rw [le_div_iff₀ hdelta_pos]
    nlinarith
  exact hle

/--
Claim 4.12 in any dimension, split into a point-explained term and a bad term.

If no degree-`≤ r` LDF has point agreement at least `rho` and `r/|F| ≤ delta²/4`, then the
plane-point acceptance probability is at most the list-decoding term `2*rho/delta` plus the bad
accepting plane-point mass `rs97PlaneSetPlanePointBadAcceptProb`. The theorems below bound the
bad mass using Lemma 4.6 and Claim 4.8.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromDelta_badAcceptTerm
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hno : ∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho) :
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      2 * rho / delta +
        RazSafra.rs97PlaneSetPlanePointBadAcceptProb
          (r := r) Tpoint Tplane delta := by
  have hexplained :
      RazSafra.rs97PlaneSetPointExplainedByPermissibleProb
          (r := r) Tpoint Tplane delta ≤
        2 * rho / delta :=
    rs97PlaneSetPointExplainedByPermissibleProb_le_two_rho_div_delta
      (F := F) Tpoint Tplane hdelta_pos hfield hno
  have hsplit :=
    RazSafra.rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_badAcceptProb
      (r := r) Tpoint Tplane delta
  nlinarith

/--
Claim 4.12 in any dimension, with the bad term replaced by the square root of the same-point
double-bad mass (the square-root step of Claim 4.8, via
`RazSafra.rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_samePointDoubleBadAcceptProb`). The
double-bad mass is bounded geometrically in the theorems below.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromDelta_samePointDoubleBadTerm
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hno : ∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho) :
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      2 * rho / delta +
        Real.sqrt
          (RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
            (r := r) Tpoint Tplane delta) := by
  have hsplit :=
    claim_4_12_rs97PlaneSet_contrapositiveFromDelta_badAcceptTerm
      (F := F) Tpoint Tplane hdelta_pos hfield hno
  have hbad :
      RazSafra.rs97PlaneSetPlanePointBadAcceptProb
          (r := r) Tpoint Tplane delta ≤
        Real.sqrt
          (RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
            (r := r) Tpoint Tplane delta) :=
    RazSafra.rs97PlaneSetPlanePointBadAcceptProb_le_sqrt_samePointDoubleBadAcceptProb
      (r := r) Tpoint Tplane delta
  linarith

/--
**Claim 4.12 with a free level `delta`, from Lemma 4.6, in dimension `3`.**

Over the plane-point sampler of `RS97PlaneSet F 3`: Lemma 4.6 bounds the impermissible
plane-pair mass by `C * delta`, the square-root step of Claim 4.8 turns that into the bad
plane-point term `sqrt (C * delta + alphaPlus)`, and the point-explained term `2 * rho / delta`
is bounded by the contrapositive of the list-decoding step.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho delta : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        rsLemma46Threshold (F := F) 3 r C c delta →
        0 < delta →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4 →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          2 * rho / delta +
            Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) := by
  classical
  rcases razSafra_lemma46_pairError_dim3_strong (F := F) with ⟨C, c, hC, hc, h46⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho delta hTdeg hthreshold hdelta_pos hfield hno
  have hexplained :
      RazSafra.rs97PlaneSetPointExplainedByPermissibleProb
          (r := r) Tpoint Tplane delta ≤
        2 * rho / delta :=
    rs97PlaneSetPointExplainedByPermissibleProb_le_two_rho_div_delta
      (F := F) Tpoint Tplane hdelta_pos hfield hno
  have himpermissible :
      RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta ≤
        C * delta :=
    h46 r Tplane delta hTdeg hthreshold (le_of_lt hdelta_pos)
  have hsqrt :
      Real.sqrt
          (RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
            RazSafra.alphaPlus (F := F) r) ≤
        Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) := by
    exact Real.sqrt_le_sqrt (add_le_add himpermissible le_rfl)
  have hdecomp :=
    RazSafra.rs97PlaneSetPlanePointAcceptProb_le_pointExplainedByPermissible_add_sqrt
      (r := r) Tpoint Tplane delta hTdeg
  calc
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
        ≤ RazSafra.rs97PlaneSetPointExplainedByPermissibleProb
            (r := r) Tpoint Tplane delta +
          Real.sqrt
            (RazSafra.rs97PlaneSetImpermissibleAcceptProb (r := r) Tplane delta +
              RazSafra.alphaPlus (F := F) r) := hdecomp
    _ ≤ 2 * rho / delta + Real.sqrt (C * delta + RazSafra.alphaPlus (F := F) r) :=
      add_le_add hexplained hsqrt

/--
**Cubic-root Claim 4.12 from Lemma 4.6, in dimension `3`.**

This specializes the delta form to `delta = rho^(2/3)`. The Lemma 4.6 threshold is assumed at
that value of `delta`, together with `alphaPlus ≤ rho^(2/3)`; the conclusion is
`C * rho^(1/3)`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        ((r : ℝ) / (Fintype.card F : ℝ)) ≤
          (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 →
        rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_contrapositiveFromLemma46_delta (F := F) with
    ⟨C0, c, hC0, hc, hdelta⟩
  let Cout := C0 + 2 + Real.sqrt (C0 + 1)
  refine ⟨Cout, c, ?_, hc, ?_⟩
  · have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 1) :=
      Real.sqrt_nonneg _
    linarith
  intro Tpoint Tplane r rho hTdeg hrho_pos hfield hthreshold halpha hno
  have hC0_le_Cout : C0 ≤ Cout := by
    have hsqrt_nonneg : 0 ≤ Real.sqrt (C0 + 1) :=
      Real.sqrt_nonneg _
    dsimp [Cout]
    linarith
  have hscale_nonneg :
      0 ≤ RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
    RazSafra.rs97ErrorScalePlus_nonneg (F := F) 3 r c
  have hthreshold0 :
      rsLemma46Threshold (F := F) 3 r C0 c (rho ^ ((2 : ℝ) / 3)) := by
    have hmul :
        C0 * RazSafra.rs97ErrorScalePlus (F := F) 3 r c ≤
          Cout * RazSafra.rs97ErrorScalePlus (F := F) 3 r c :=
      mul_le_mul_of_nonneg_right hC0_le_Cout hscale_nonneg
    exact lt_of_le_of_lt hmul hthreshold
  have hdelta_pos : 0 < rho ^ ((2 : ℝ) / 3) :=
    Real.rpow_pos_of_pos hrho_pos _
  have hbound :=
    hdelta Tpoint Tplane r rho (rho ^ ((2 : ℝ) / 3))
      hTdeg hthreshold0 hdelta_pos hfield hno
  have hterm :
      2 * rho / rho ^ ((2 : ℝ) / 3) = 2 * rho ^ ((1 : ℝ) / 3) := by
    calc
      2 * rho / rho ^ ((2 : ℝ) / 3)
          = (2 / rho ^ ((2 : ℝ) / 3)) * rho := by ring
      _ = 2 * rho ^ ((1 : ℝ) / 3) := rho_count_exp hrho_pos
  rw [hterm] at hbound
  have hinside_le :
      C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r ≤
        (C0 + 1) * rho ^ ((2 : ℝ) / 3) := by
    calc
      C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r
          ≤ C0 * rho ^ ((2 : ℝ) / 3) + rho ^ ((2 : ℝ) / 3) :=
            add_le_add le_rfl halpha
      _ = (C0 + 1) * rho ^ ((2 : ℝ) / 3) := by ring
  have hcoef_nonneg : 0 ≤ C0 + 1 := by
    linarith
  have hsqrt_rho :
      Real.sqrt (rho ^ ((2 : ℝ) / 3)) = rho ^ ((1 : ℝ) / 3) := by
    rw [Real.sqrt_eq_rpow]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hsqrt_le :
      Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r) ≤
        Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) := by
    calc
      Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r)
          ≤ Real.sqrt ((C0 + 1) * rho ^ ((2 : ℝ) / 3)) :=
            Real.sqrt_le_sqrt hinside_le
      _ = Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) := by
        rw [Real.sqrt_mul hcoef_nonneg, hsqrt_rho]
  have hrpow_nonneg : 0 ≤ rho ^ ((1 : ℝ) / 3) :=
    le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
  calc
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane
        ≤ 2 * rho ^ ((1 : ℝ) / 3) +
            Real.sqrt (C0 * rho ^ ((2 : ℝ) / 3) + RazSafra.alphaPlus (F := F) r) :=
          hbound
    _ ≤ 2 * rho ^ ((1 : ℝ) / 3) +
          Real.sqrt (C0 + 1) * rho ^ ((1 : ℝ) / 3) :=
        add_le_add le_rfl hsqrt_le
    _ = (2 + Real.sqrt (C0 + 1)) * rho ^ ((1 : ℝ) / 3) := by ring
    _ ≤ Cout * rho ^ ((1 : ℝ) / 3) := by
      have hcoef :
          2 + Real.sqrt (C0 + 1) ≤ Cout := by
        dsimp [Cout]
        linarith
      exact mul_le_mul_of_nonneg_right hcoef hrpow_nonneg

/--
**Cubic-root Claim 4.12 from Lemma 4.6 and a smallness condition on `alphaPlus`.**

When `0 < rho ≤ 1`, the hypothesis `alphaPlus ≤ rho^(4/3)/4` gives both the Reed–Muller collision
condition `r/|F| ≤ (rho^(2/3))²/4` and `alphaPlus ≤ rho^(2/3)`, the two field-size hypotheses
of `claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget`.
-/
theorem claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaSmall :
    ∃ C c : ℝ,
      0 < C ∧ 2 ≤ c ∧
      ∀ (Tpoint : (Fin 3 → F) → F)
        (Tplane : RazSafra.RS97PlaneSet F 3 → MvPolynomial (Fin 2) F)
        (r : ℕ) (rho : ℝ),
        RazSafra.RS97PlaneSetTableDegreeLE Tplane r →
        0 < rho →
        rho ≤ 1 →
        RazSafra.alphaPlus (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 →
        rsLemma46Threshold (F := F) 3 r C c (rho ^ ((2 : ℝ) / 3)) →
        (∀ g : LDF F 3 r, ldfPointAgreementFraction Tpoint g < rho) →
        RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
          C * rho ^ ((1 : ℝ) / 3) := by
  classical
  rcases claim_4_12_rs97PlaneSet_cubicContrapositive_fromLemma46_alphaBudget (F := F) with
    ⟨C, c, hC, hc, hclaim⟩
  refine ⟨C, c, hC, hc, ?_⟩
  intro Tpoint Tplane r rho hTdeg hrho_pos hrho_le_one halphaSmall hthreshold hno
  have hfield_pow :
      (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) = rho ^ ((4 : ℝ) / 3) := by
    rw [← Real.rpow_natCast (rho ^ ((2 : ℝ) / 3)) 2]
    rw [← Real.rpow_mul (le_of_lt hrho_pos)]
    norm_num
  have hfield :
      ((r : ℝ) / (Fintype.card F : ℝ)) ≤
        (rho ^ ((2 : ℝ) / 3)) ^ (2 : ℕ) / 4 := by
    have halpha_le :
        RazSafra.alpha (F := F) r ≤ rho ^ ((4 : ℝ) / 3) / 4 :=
      (RazSafra.alpha_le_alphaPlus (F := F) r).trans halphaSmall
    simpa [RazSafra.alpha, hfield_pow] using halpha_le
  have halpha :
      RazSafra.alphaPlus (F := F) r ≤ rho ^ ((2 : ℝ) / 3) := by
    have hpow_le :
        rho ^ ((4 : ℝ) / 3) ≤ rho ^ ((2 : ℝ) / 3) :=
      Real.rpow_le_rpow_of_exponent_ge hrho_pos hrho_le_one (by norm_num)
    have hdiv_le : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((2 : ℝ) / 3) := by
      have hpow_nonneg : 0 ≤ rho ^ ((4 : ℝ) / 3) :=
        le_of_lt (Real.rpow_pos_of_pos hrho_pos _)
      have hquarter : rho ^ ((4 : ℝ) / 3) / 4 ≤ rho ^ ((4 : ℝ) / 3) := by
        nlinarith
      exact hquarter.trans hpow_le
    exact halphaSmall.trans hdiv_le
  exact
    hclaim Tpoint Tplane r rho hTdeg hrho_pos hfield hthreshold halpha hno

/--
Claim 4.12 with a free level `delta`, in any dimension, given a bound `B` on the same-point
double-bad mass. If `delta > 0`, `r/|F| ≤ delta²/4`, no degree-`≤ r` LDF has point agreement
`≥ rho`, and the same-point double-bad mass at level `delta` is at most `B` (hypothesis `hbad`),
then the plane-point acceptance probability is at most `2 * rho / delta + sqrt B`.

In dimension `3` a bound of this kind is
`RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb_le_impermissible_add_alphaPlus`; for general
`d` it is left as the hypothesis `hbad`.
-/
theorem claim_4_12_rs97PlaneSet_contrapositiveFromDelta_of_samePointDoubleBad_le
    {d r : ℕ} [Nonempty (RazSafra.RS97PlaneSet F d)]
    (Tpoint : (Fin d → F) → F)
    (Tplane : RazSafra.RS97PlaneSet F d → MvPolynomial (Fin 2) F)
    {rho delta B : ℝ}
    (hdelta_pos : 0 < delta)
    (hfield : ((r : ℝ) / (Fintype.card F : ℝ)) ≤ delta ^ (2 : ℕ) / 4)
    (hno : ∀ g : LDF F d r, ldfPointAgreementFraction Tpoint g < rho)
    (hbad : RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
        (r := r) Tpoint Tplane delta ≤ B) :
    RazSafra.rs97PlaneSetPlanePointAcceptProb Tpoint Tplane ≤
      2 * rho / delta + Real.sqrt B := by
  have hsplit :=
    claim_4_12_rs97PlaneSet_contrapositiveFromDelta_samePointDoubleBadTerm
      (F := F) Tpoint Tplane hdelta_pos hfield hno
  have hsqrt :
      Real.sqrt
          (RazSafra.rs97PlaneSetSamePointDoubleBadAcceptProb
            (r := r) Tpoint Tplane delta) ≤ Real.sqrt B :=
    Real.sqrt_le_sqrt hbad
  linarith

omit [DecidableEq F] in
/-- **Claims 4.8 and 4.12 from a reconstruction hypothesis.** Assume the plane-point
reconstruction theorem `hrecon`. If `rsThreshold d r C c ρ` holds and there is no global
`(ρ/C)`-permissible LDF for `f` (no degree-`≤ r` LDF agrees with `f` on `≥ ρ/C` of points),
then the plane prover's agreement fraction with `f` is at most `ρ`. This is the contrapositive
of `hrecon` (the statement of `claim_4_7`, with the threshold written as `rsThreshold`); it is
the form in which the reconstruction enters Claims 4.12 and 4.16. -/
theorem claim_4_12_reconstruction
    {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        rsThreshold (F := F) d r C c ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d r : ℕ} (ρ : ℝ) (hthr : rsThreshold (F := F) d r C c ρ)
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    (h_no_perm : ∀ g : LDF F d r, ldfPointAgreementFraction f g < ρ / C) :
    planeAgreementFraction f prv ≤ ρ := by
  by_contra h
  push Not at h
  obtain ⟨g, hg⟩ := hrecon d r f prv ρ hthr h
  exact absurd hg (not_le.mpr (h_no_perm g))

omit [DecidableEq F] in
/-- **Claim 4.16 (reconstruction form, contrapositive).** Above the RS error scale, if
the plane prover agrees with `f` on more than `ρ`, the reconstructed global LDF `g`
witnesses that *some* degree-`≤ r` LDF is `(ρ/C)`-permissible w.r.t. the point
assignment `f`. This is the existence half used in Claim 4.16: the reconstructed
`g` is a global LDF whose (point) matching fraction is `≥ ρ/C`, so the SP error event
"`g^U` agrees with `f` at `y` yet `g^U` is no permissible LDF's restriction" cannot
occur for the reconstructed witness. -/
theorem claim_4_16_reconstruction
    {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        rsThreshold (F := F) d r C c ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d r : ℕ} (ρ : ℝ) (hthr : rsThreshold (F := F) d r C c ρ)
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    (haccept : ρ < planeAgreementFraction f prv) :
    ∃ g : LDF F d r,
      ρ / C ≤ Probability.eventProb (fun x : Fin d → F => f x = g.eval x) := by
  obtain ⟨g, hg⟩ := hrecon d r f prv ρ hthr haccept
  exact ⟨g, by rwa [ldfPointAgreementFraction_eq_eventProb] at hg⟩

/-- **Claim 4.16 assembly (full SP error bound).** For `0 < ρ ≤ 1`, if `Err ⊆ Err₁ ∪ Err₂`,
`Pr[Err₁] ≤ C₁·ρ^{1/3}` and `Pr[Err₂] ≤ ρ`, then `Pr[Err] ≤ (C₁+1)·ρ^{1/3}`.

In the paper, `Err₁` is the event that the plane prover agrees with `f` at the random point
although no global permissible LDF restricts to it, bounded by Claim 4.12 (`claim_4_12`); and
`Err₂` is the union over the `≤ 2/ρ` permissible LDFs (Claims 4.14 and 4.15,
`claim_4_16_err2_bound` and `err2_le_rho`). The statement is `lemma_4_3_assembly`. -/
theorem claim_4_16_full_assembly {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop}
    {ρ C₁ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    (h1 : Probability.eventProb Err1 ≤ C₁ * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ (C₁ + 1) * ρ ^ ((1 : ℝ) / 3) :=
  lemma_4_3_assembly hρ_pos hρ_le hsub h1 h2

omit [DecidableEq F] in
/-- `ldfPointAgreementFraction f g`, defined with the event `f x = g.eval x` used by the
Raz–Safra reconstruction, is the probability of the event `g.eval x = f x` used by Claim 4.14
(`ldf_permissible_count_le`). -/
theorem ldfPointAgreementFraction_eq_eventProb_symm {d r : ℕ}
    (f : (Fin d → F) → F) (g : LDF F d r) :
    ldfPointAgreementFraction f g =
      Probability.eventProb (fun x : Fin d → F => g.eval x = f x) := by
  rw [ldfPointAgreementFraction_eq_eventProb]
  congr 1
  funext x
  exact propext eq_comm

/-- **Claim 4.14 applied to a reconstruction hypothesis (`≤ 2C/ρ` permissible witnesses).**
A Finset `fs` of pairwise-distinct degree-`r` LDFs, each `(ρ/C)`-permissible w.r.t. the
*point* assignment `f` (in the form `ρ/C ≤ ldfPointAgreementFraction f g` that the
reconstruction hypothesis gives), satisfies `|fs|·(ρ/C) ≤ 2`, i.e. `|fs| ≤ 2C/ρ`, under the gap
`(|fs|-1)·(r/|F|) ≤ ρ/C`.

This is `PCP.DFKRS.ldf_permissible_count_le` (Claim 4.14) after
`ldfPointAgreementFraction_eq_eventProb_symm`. The reconstructed global LDFs therefore lie in a
list of at most `2C/ρ` permissible LDFs, the list used in the Claim 4.16 `Err₂` union bound. -/
theorem reconstruction_permissible_count_le {d r : ℕ}
    (f : (Fin d → F) → F) {C ρ : ℝ}
    (fs : Finset (LDF F d r))
    (h_distinct : ∀ p ∈ fs, ∀ q ∈ fs, p ≠ q → p.poly ≠ q.poly)
    (h_perm : ∀ p ∈ fs, ρ / C ≤ ldfPointAgreementFraction f p)
    (h_gap : ((fs.card : ℝ) - 1) * ((r : ℝ) / (Fintype.card F : ℝ)) ≤ ρ / C) :
    (fs.card : ℝ) * (ρ / C) ≤ 2 := by
  refine PCP.DFKRS.ldf_permissible_count_le f (ρ / C) fs h_distinct ?_ h_gap
  intro p hp
  rw [← ldfPointAgreementFraction_eq_eventProb_symm]
  exact h_perm p hp

/-! ### Claim 4.13 — the subspace→plane coupling (almost-uniform distribution)

Claim 4.13 (paper §4.2): when a subspace `U ∈ SubSp(R)` is chosen, then a random plane
`P ⊆ U`, then a point `y ∈ P`, the pair `(P, y)` is *almost uniform*: its statistical
distance to the uniform `(plane, point)` distribution is `O(|F|⁻¹)`. This is the
geometric step of the chain (it rests on incidence counting for affine subspaces in
`SubSp(R)`), and the only input that does not reduce to the reconstruction argument,
Schwartz–Zippel and Bonferroni counting above.

It is used as follows: the probability of the SP error event `Err₁` under the subspace
distribution is at most its probability under the uniform plane distribution plus the
`O(|F|⁻¹)` coupling slack. `claim_4_16` uses this to transfer the plane-level Claim 4.12
bound to subspaces. -/

omit [DecidableEq F] in
/-- **Claim 4.13 coupling (abstract transfer form).** If the subspace-distribution error
probability `pSub` exceeds the uniform-plane-distribution error probability `pPlane` by at
most the coupling slack `δ` (the `O(|F|⁻¹)` statistical distance of Claim 4.13), then a
plane-level bound `pPlane ≤ B` transfers to `pSub ≤ B + δ`. This is how
Claim 4.13 is used: it converts the plane-level Claim 4.12 bound into the
subspace-level Claim 4.16 bound, up to `δ`. -/
theorem claim_4_13_transfer {pSub pPlane δ B : ℝ}
    (hcouple : pSub ≤ pPlane + δ) (hplane : pPlane ≤ B) :
    pSub ≤ B + δ := by
  linarith

/-! #### Deriving the coupling from Claim 4.13's statistical-distance bound

The hypothesis `hcouple : Pr[Err₁] ≤ planeAgreementFraction f prv + δ` of
`claim_4_16_from_4_12` is derived here from `SubspaceVsPoint.statDistPlane_le`
(Claim 4.13's first inequality) via the event-transfer principle
`SubspaceVsPoint.abs_event_sub_le_statDist`. The slack `δ` is the explicit Claim 4.13
plane constant `claim413PlaneSlack F = (2|F|⁻³ + 2|F|⁻² + 2|F|⁻¹) + |F|⁻¹ = O(|F|⁻¹)`.

The transfer (one-sided, for a plane-event `E : Plane F d → Prop`):
  `(SP-plane-law mass of E)  ≤  (uniform-plane-law mass of E)  +  statDist  ≤  (…) + δ`.
The uniform-plane-law mass of a plane-event then connects to the (plane, point) agreement
fraction by the uniformity of a point on a uniform plane
(`embed_eventProb_eq`). -/

/-- **Generic one-sided event transfer from a statistical-distance bound.** If two mass
functions `p, q` on a finite type are within statistical distance `δ`, then for any event
`E`, the `p`-mass of `E` is at most the `q`-mass of `E` plus `δ`. This is the
one-sided form in which Claim 4.13's statistical-distance bound is used below. -/
theorem eventMass_le_of_statDist_le {α : Type*} [Fintype α] [DecidableEq α]
    (p q : α → ℝ) (E : α → Prop) [DecidablePred E] {δ : ℝ}
    (hsd : SubspaceVsPoint.statDist p q ≤ δ) :
    ∑ x ∈ Finset.univ.filter E, p x ≤ (∑ x ∈ Finset.univ.filter E, q x) + δ := by
  have h := SubspaceVsPoint.abs_event_sub_le_statDist p q E
  have h2 : ∑ x ∈ Finset.univ.filter E, p x - ∑ x ∈ Finset.univ.filter E, q x ≤ δ :=
    le_trans (le_abs_self _) (le_trans h hsd)
  linarith

/-- **Generic one-sided bounded-observable transfer from a statistical-distance bound.**
If two finite mass functions are within statistical distance `δ`, then the expectation of
any observable `w : α → [0,1]` under `p` is at most its expectation under `q` plus `δ`.
This is the observable-valued form of `eventMass_le_of_statDist_le`, used when Claim 4.13
is applied to per-plane fiber error rates rather than to a Boolean plane event. -/
theorem weightedMass_le_of_statDist_le {α : Type*} [Fintype α]
    (p q : α → ℝ) (w : α → ℝ)
    (hw_nonneg : ∀ x, 0 ≤ w x) (hw_le_one : ∀ x, w x ≤ 1) {δ : ℝ}
    (hsd : SubspaceVsPoint.statDist p q ≤ δ) :
    ∑ x, p x * w x ≤ (∑ x, q x * w x) + δ := by
  have hdiff :
      (∑ x, p x * w x) - (∑ x, q x * w x) =
        ∑ x, (p x - q x) * w x := by
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro x _hx
    ring
  have habs :
      |∑ x, (p x - q x) * w x| ≤ SubspaceVsPoint.statDist p q := by
    calc
      |∑ x, (p x - q x) * w x|
          ≤ ∑ x, |(p x - q x) * w x| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ x, |p x - q x| * w x := by
          apply Finset.sum_congr rfl
          intro x _hx
          rw [abs_mul, abs_of_nonneg (hw_nonneg x)]
      _ ≤ ∑ x, |p x - q x| := by
          apply Finset.sum_le_sum
          intro x _hx
          exact mul_le_of_le_one_right (abs_nonneg _) (hw_le_one x)
      _ = SubspaceVsPoint.statDist p q := rfl
  have hle :
      (∑ x, p x * w x) - (∑ x, q x * w x) ≤ δ := by
    rw [hdiff]
    exact (le_abs_self _).trans (habs.trans hsd)
  linarith

/-- The explicit Claim 4.13 plane-marginal statistical-distance constant, for the
single-`U` coupling: `δ_plane = (2|F|⁻³ + 2|F|⁻² + 2|F|⁻¹) + |F|⁻¹ = O(|F|⁻¹)`, the slack
in the Claim-4.16 coupling. The first three terms are the single-`U` three-point
telescoping bound (`threePoints_statDist_le`, each step `2|F|⁻⁽³⁻ⁱ⁾` since `statDist = 2·TV`),
the last is the affine-span slack (`affineSpan_statDist_le`). -/
def claim413PlaneSlack (F : Type*) [Fintype F] : ℝ :=
  (2 * (Fintype.card F : ℝ)⁻¹ ^ 3 + 2 * (Fintype.card F : ℝ)⁻¹ ^ 2 +
      2 * (Fintype.card F : ℝ)⁻¹) + (Fintype.card F : ℝ)⁻¹

omit [Field F] [DecidableEq F] in
theorem claim413PlaneSlack_nonneg : (0 : ℝ) ≤ claim413PlaneSlack F := by
  unfold claim413PlaneSlack; positivity

omit [DecidableEq F] in
/-- The explicit Claim 4.13 slack is bounded by `7 / |F|`, so the coupling loss is
`O(|F|⁻¹)`. -/
theorem claim413PlaneSlack_le_seven_inv_card :
    claim413PlaneSlack F ≤ 7 * (Fintype.card F : ℝ)⁻¹ := by
  let q : ℝ := Fintype.card F
  let x : ℝ := q⁻¹
  have hq_pos : 0 < q := by
    dsimp [q]
    exact_mod_cast Fintype.card_pos
  have hq_ge_one : 1 ≤ q := by
    dsimp [q]
    exact_mod_cast (Nat.succ_le_of_lt Fintype.card_pos : 1 ≤ Fintype.card F)
  have hx_nonneg : 0 ≤ x := by
    dsimp [x]
    positivity
  have hx_mul_q : x * q = 1 := by
    dsimp [x]
    field_simp [ne_of_gt hq_pos]
  have hx_le_one : x ≤ 1 := by
    have hmul : x * 1 ≤ x * q :=
      mul_le_mul_of_nonneg_left hq_ge_one hx_nonneg
    nlinarith
  have hx_sq_le : x ^ (2 : ℕ) ≤ x := by
    calc
      x ^ (2 : ℕ) = x * x := by ring
      _ ≤ x * 1 := mul_le_mul_of_nonneg_left hx_le_one hx_nonneg
      _ = x := by ring
  have hx_cube_le : x ^ (3 : ℕ) ≤ x := by
    have hx_sq_nonneg : 0 ≤ x ^ (2 : ℕ) := by positivity
    calc
      x ^ (3 : ℕ) = x ^ (2 : ℕ) * x := by ring
      _ ≤ x ^ (2 : ℕ) * 1 := mul_le_mul_of_nonneg_left hx_le_one hx_sq_nonneg
      _ = x ^ (2 : ℕ) := by ring
      _ ≤ x := hx_sq_le
  change
    (2 * x ^ (3 : ℕ) + 2 * x ^ (2 : ℕ) + 2 * x) + x ≤ 7 * x
  nlinarith

/-- **Claim 4.13 plane-event coupling (single-`U` model).** For any plane-event
`E : Plane F d → Prop`, the probability that the single-`U` SP-sampler plane
(`planeOfThree` of three points in one subspace `U`, via `subSpThreePt`) satisfies `E` is at
most the probability that a uniform plane satisfies `E`, plus the explicit Claim 4.13 plane
slack `δ_plane = O(|F|⁻¹)`. This is `statDistPlane_le` (Claim 4.13, first inequality, over
the single-`U` `SubSpThree` model) combined with the one-sided event-transfer principle. -/
theorem claim_4_13_plane_event_coupling {d m : ℕ} (C : SubspaceVsPoint.CommonFlat F d m)
    (E : Plane F d → Prop) [DecidablePred E] :
    Probability.eventProb
        (fun ω : SubspaceVsPoint.SubSpThree F d m =>
          E (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
              (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2))) ≤
      Probability.eventProb (fun P₀ : Plane F d => E P₀) + claim413PlaneSlack F := by
  classical
  -- Abbreviate the two mass functions appearing in `statDistPlane_le`.
  set p : Plane F d → ℝ := SubspaceVsPoint.subSpPlaneLaw C with hp_def
  set q : Plane F d → ℝ := fun _P₀ => (Fintype.card (Plane F d) : ℝ)⁻¹ with hq_def
  -- Claim 4.13's first inequality is exactly `statDist p q ≤ δ_plane`.
  have hsd : SubspaceVsPoint.statDist p q ≤ claim413PlaneSlack F :=
    SubspaceVsPoint.statDistPlane_le C
  -- Event transfer for the plane-event `E`.
  have htr := eventMass_le_of_statDist_le p q E hsd
  -- `∑_{P₀ ∈ E} p P₀ = Pr_SP[E]` (the SP-plane-law mass of `E` is the SP-sampler event prob).
  have hpEvent :
      ∑ P₀ ∈ Finset.univ.filter E, p P₀ =
        Probability.eventProb
          (fun ω : SubspaceVsPoint.SubSpThree F d m =>
            E (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
                (SubspaceVsPoint.subSpThreePt C ω 1)
                (SubspaceVsPoint.subSpThreePt C ω 2))) := by
    rw [hp_def]
    unfold SubspaceVsPoint.subSpPlaneLaw
    rw [DHK.eventProb_eq_card_filter_div
        (fun ω : SubspaceVsPoint.SubSpThree F d m =>
          E (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
              (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2)))]
    -- Sum the SP-plane-law mass over `P₀ ∈ E`: regroup by the value `planeOfThree … = P₀`.
    simp only [DHK.eventProb_eq_card_filter_div]
    rw [← Finset.sum_div]
    congr 1
    -- ∑_{P₀ ∈ E} |{ω : planeOfThree ω = P₀}| = |{ω : E (planeOfThree ω)}|.
    rw [← Nat.cast_sum]
    congr 1
    have hdisj : ∀ P₁ ∈ Finset.univ.filter E, ∀ P₂ ∈ Finset.univ.filter E, P₁ ≠ P₂ →
        Disjoint
          (Finset.univ.filter (fun ω : SubspaceVsPoint.SubSpThree F d m =>
            SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
              (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2) = P₁))
          (Finset.univ.filter (fun ω =>
            SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
              (SubspaceVsPoint.subSpThreePt C ω 1)
              (SubspaceVsPoint.subSpThreePt C ω 2) = P₂)) := by
      intro P₁ _ P₂ _ hne
      rw [Finset.disjoint_left]
      intro ω h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact hne (h1 ▸ h2)
    rw [← Finset.card_biUnion hdisj]
    congr 1
    ext ω
    simp only [Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · rintro ⟨P₀, hE, heq⟩; rw [heq]; exact hE
    · intro hE
      exact ⟨_, hE, rfl⟩
  -- `∑_{P₀ ∈ E} q P₀ = Pr_uniform[E]` (the uniform-plane-law mass of `E`).
  have hqEvent :
      ∑ P₀ ∈ Finset.univ.filter E, q P₀ = Probability.eventProb (fun P₀ : Plane F d => E P₀) := by
    rw [hq_def, DHK.eventProb_eq_card_filter_div (fun P₀ : Plane F d => E P₀)]
    rw [Finset.sum_const, nsmul_eq_mul]
    ring
  rw [hpEvent, hqEvent] at htr
  exact htr

/--
**Claim 4.13 with an independent outer seed.** The paper applies Claim 4.12 after
conditioning on an outer random choice `ξ` of the plane assignment. For a plane event `E ξ`
depending on a seed `ξ` drawn independently of the SP sample, the probability over
`(ξ, SP sample)` is at most the probability over `(ξ, uniform plane)` plus the same slack
`claim413PlaneSlack F`: Claim 4.13 applies for each fixed `ξ`, and averaging over `ξ` preserves
the bound.
-/
theorem claim_4_13_seeded_plane_event_coupling
    {Ξ : Type*} [Fintype Ξ] [Nonempty Ξ]
    {d m : ℕ} (C : SubspaceVsPoint.CommonFlat F d m)
    (E : Ξ → Plane F d → Prop) :
    Probability.eventProb
        (fun sample : Ξ × SubspaceVsPoint.SubSpThree F d m =>
          E sample.1
            (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C sample.2 0)
              (SubspaceVsPoint.subSpThreePt C sample.2 1)
              (SubspaceVsPoint.subSpThreePt C sample.2 2))) ≤
      Probability.eventProb (fun sample : Ξ × Plane F d => E sample.1 sample.2) +
        claim413PlaneSlack F := by
  classical
  rw [Probability.eventProb_prod_eq_avg_right
      (fun sample : Ξ × SubspaceVsPoint.SubSpThree F d m =>
        E sample.1
          (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C sample.2 0)
            (SubspaceVsPoint.subSpThreePt C sample.2 1)
            (SubspaceVsPoint.subSpThreePt C sample.2 2)))]
  rw [Probability.eventProb_prod_eq_avg_right
      (fun sample : Ξ × Plane F d => E sample.1 sample.2)]
  have hfiber :
      ∀ ξ : Ξ,
        Probability.eventProb
            (fun ω : SubspaceVsPoint.SubSpThree F d m =>
              E ξ (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
                (SubspaceVsPoint.subSpThreePt C ω 1)
                (SubspaceVsPoint.subSpThreePt C ω 2))) ≤
          Probability.eventProb (fun P₀ : Plane F d => E ξ P₀) + claim413PlaneSlack F := by
    intro ξ
    exact claim_4_13_plane_event_coupling C (E ξ)
  calc
    Probability.avg
        (fun ξ : Ξ =>
          Probability.eventProb
            (fun ω : SubspaceVsPoint.SubSpThree F d m =>
              E ξ (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
                (SubspaceVsPoint.subSpThreePt C ω 1)
                (SubspaceVsPoint.subSpThreePt C ω 2))))
        ≤ Probability.avg
            (fun ξ : Ξ =>
              Probability.eventProb (fun P₀ : Plane F d => E ξ P₀) + claim413PlaneSlack F) :=
          Probability.avg_le_avg' hfiber
    _ = Probability.avg (fun ξ : Ξ => Probability.eventProb (fun P₀ : Plane F d => E ξ P₀)) +
          claim413PlaneSlack F := by
        rw [Probability.avg_add_const]

/-! ### Claim 4.16 — the subspace SP-error bound (generic reconstruction input)

We now assemble the subspace bound. The SP error event `Err` splits as
`Err ⊆ Err₁ ∪ Err₂` (paper §4.2, proof of Claim 4.16):

* `Err₂` — no `ρ`-permissible LDF restricts to `g^U` yet one agrees with `g^U` on the
  fixed subspace `V`. Bounded by the union over the `≤ 2/ρ` permissible LDFs (Claim 4.14)
  of events each `≤ r/|F|` (Claim 4.15): `Pr[Err₂] ≤ 2r/(ρ|F|) ≤ ρ` (gap), proved by
  `claim_4_16_err2_bound` + `err2_le_rho`.
* `Err₁` — `g^U(y) = A(y)` yet no `ρ`-permissible LDF restricts to `g^U`. Transferred from
  the uniform-plane distribution by Claim 4.13 (`claim_4_13_transfer`), where the
  plane-level bound is a Claim 4.12-style input (`≤ ρ^{1/3}`).

The union bound (`lemma_4_3_assembly`) combines them into `O(ρ^{1/3})`. -/

/-- **Claim 4.16 (union-bound form of the SP error bound).** If the SP error event over a
finite sample space `Ω` satisfies `Err ⊆ Err₁ ∪ Err₂`, with

* `Pr[Err₁] ≤ ρ^{1/3} + δ` (the plane-level Claim 4.12 bound `ρ^{1/3}` transferred to
  subspaces by Claim 4.13's coupling, `claim_4_13_transfer`, with slack `δ`), and
* `Pr[Err₂] ≤ ρ` (the permissible-LDF union, `claim_4_16_err2_bound` + `err2_le_rho`),

and `0 < ρ ≤ 1`, then `Pr[Err] ≤ 2·ρ^{1/3} + δ`. In the paper's regime
`δ = O(|F|⁻¹) ≤ ρ^{1/3}`, so the total is `O(ρ^{1/3})`.

This is the last claim of the chain, used for the SP reader (Lemma 4.3). -/
theorem claim_4_16 {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop}
    {ρ δ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    -- Claim 4.13 coupling: the subspace `Err₁` is within `δ` of the plane-level
    -- Claim 4.12 bound `ρ^{1/3}`.
    (h13 : Probability.eventProb Err1 ≤ ρ ^ ((1 : ℝ) / 3) + δ)
    -- Claim 4.16 `Err₂` union bound.
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + δ := by
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  calc Probability.eventProb Err
      ≤ Probability.eventProb (fun ω => Err1 ω ∨ Err2 ω) := Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 := DHK.eventProb_or_le Err1 Err2
    _ ≤ (ρ ^ ((1 : ℝ) / 3) + δ) + ρ := add_le_add h13 h2
    _ ≤ 2 * ρ ^ ((1 : ℝ) / 3) + δ := by linarith

omit [DecidableEq F] in
/-- **Claim 4.16 from Claim 4.12.** This makes the
dependence on the plane-level Claim 4.12 bound explicit in the types: given

* the **plane-level Claim 4.12 bound** `hplane : planeAgreementFraction f prv ≤ ρ^{1/3}`,
* the **Claim 4.13 coupling** `hcouple : Pr[Err₁] ≤ planeAgreementFraction f prv + δ`
  (the subspace `Err₁` is within `δ` of its plane value), and
* the **Err₂ union bound** `h2 : Pr[Err₂] ≤ ρ`,

and `0 < ρ ≤ 1`, the SP error is `Pr[Err] ≤ 2·ρ^{1/3} + δ`: `claim_4_13_transfer` combines
`hplane` and `hcouple`, and `claim_4_16` finishes. This is the `Claim 4.12 ⟹ Claim 4.16` step. -/
theorem claim_4_16_from_4_12 {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop}
    {d r : ℕ} (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    {ρ δ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    (hplane : planeAgreementFraction f prv ≤ ρ ^ ((1 : ℝ) / 3))
    (hcouple : Probability.eventProb Err1 ≤ planeAgreementFraction f prv + δ)
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + δ :=
  claim_4_16 hρ_pos hρ_le hsub
    (claim_4_13_transfer hcouple hplane) h2

omit [DecidableEq F] in
/-- **End-to-end Claim 4.16 from a plane-point reconstruction hypothesis.** This is a
conditional `Claim 4.7 ⟹ Claim 4.8 ⟹ Claim 4.12 ⟹ Claim 4.16` composition in a
single statement, using the supplied reconstruction hypothesis.

Hypotheses:
* `hrecon` — the assumed plane-point reconstruction conclusion (threshold
  `C·rs97ErrorScale d r c`, output `ρ/C ≤ ldfPointAgreementFraction f g`);
* `hthr` — `ρ` is above the RS error scale at the level `ρ^{1/3}` used by Claim 4.12;
* `h_no_perm` — no degree-`≤ r` LDF is `(ρ^{1/3}/C)`-point-permissible for `f` (the
  contrapositive hypothesis of the chain: this is exactly "`g^P`/`g^U` is no permissible
  LDF's restriction" at the point level);
* `hcouple` — Claim 4.13's `O(|F|⁻¹)` coupling (`Err₁` within `δ` of its plane value);
* `h2` — the `Err₂` union bound (`≤ ρ`, from `claim_4_16_err2_bound` + `err2_le_rho`).

Conclusion: the SP error is `Pr[Err] ≤ 2·ρ^{1/3} + δ = O(ρ^{1/3})`. The plane bound
`planeAgreementFraction f prv ≤ ρ^{1/3}` is not a hypothesis; `claim_4_12` derives it from
`hrecon`. -/
theorem claim_4_16_endToEnd {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop}
    {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        C * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d r : ℕ} (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    {ρ δ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hthr : C * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction f g < ρ ^ ((1 : ℝ) / 3) / C)
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    (hcouple : Probability.eventProb Err1 ≤ planeAgreementFraction f prv + δ)
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + δ := by
  -- Plane-level Claim 4.12, from the conditional reconstruction hypothesis.
  have hplane : planeAgreementFraction f prv ≤ ρ ^ ((1 : ℝ) / 3) :=
    claim_4_12 (C := C) (c := c) hrecon ρ hρ_pos hρ_le hthr f prv h_no_perm
  exact claim_4_16_from_4_12 f prv hρ_pos hρ_le hsub hplane hcouple h2

/-- **Claim 4.16 over the SP sampler, with the coupling from Claim 4.13.**
Let `C` be the SP common-flat. The SP sample space is `Ω = SubSpY³`; the SP plane is
`P = planeOfThree` of the three SP points; the subspace `Err₁` is the lift of a plane-event
`Err1plane` along `planeOfThree`. Given:

* `hsub` — the SP error splits `Err ⊆ Err₁ ∪ Err₂`;
* `hplane` — the plane-level Claim 4.12 bound on the uniform-plane mass of
  `Err1plane`: `Pr_unif-plane[Err1plane] ≤ ρ^{1/3}`;
* `h2` — the `Err₂` union bound `Pr[Err₂] ≤ ρ` (`claim_4_16_err2_bound` + `err2_le_rho`),

the SP error is `Pr[Err] ≤ 2·ρ^{1/3} + δ_plane` with `δ_plane = claim413PlaneSlack F =
O(|F|⁻¹)`. -/
theorem claim_4_16_sampler {d m : ℕ} (C : SubspaceVsPoint.CommonFlat F d m)
    {Err Err2 : SubspaceVsPoint.SubSpThree F d m → Prop}
    (Err1plane : Plane F d → Prop) [DecidablePred Err1plane]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω →
      Err1plane (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
        (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2)) ∨ Err2 ω)
    (hplane : Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) ≤ ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F := by
  -- The subspace `Err₁` event is the lift of the plane-event along `planeOfThree`.
  set Err1 : SubspaceVsPoint.SubSpThree F d m → Prop :=
    fun ω => Err1plane (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
      (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2)) with hErr1_def
  -- Claim 4.13 (first inequality): the SP-plane mass of `Err1plane` is
  -- within `δ_plane = O(|F|⁻¹)` of its uniform-plane mass.
  have hcouple : Probability.eventProb Err1 ≤
      Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) + claim413PlaneSlack F :=
    claim_4_13_plane_event_coupling C Err1plane
  -- Transfer the plane-level Claim 4.12 bound through the Claim 4.13 coupling.
  have h13 : Probability.eventProb Err1 ≤ ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F :=
    claim_4_13_transfer hcouple hplane
  -- Union bound (`lemma_4_3_assembly` / `claim_4_16`).
  exact claim_4_16 hρ_pos hρ_le hsub h13 h2

/-- **Claim 4.16 over the SP sampler, end-to-end from a plane-point hypothesis.**
This is `claim_4_16_sampler` with the plane-level bound obtained from `claim_4_12`
(hence from the supplied reconstruction hypothesis) and the coupling from Claim 4.13
(`claim_4_13_plane_event_coupling`). The remaining hypotheses are the error split
`hsub`, the plane-event comparison `hplane_eq` (the uniform-plane mass of the
plane-event `Err1plane` is at most the plane prover's agreement fraction — the paper's
"`Err₁plane` ⊆ {prover agrees at the random point}"), the RS threshold/no-permissible
hypotheses, and the `Err₂` bound. -/
theorem claim_4_16_sampler_endToEnd {C c : ℝ}
    (hrecon : ∀ (d r : ℕ) (f : (Fin d → F) → F) (prv : PlaneProver F d r) (ρ : ℝ),
        C * RazSafra.rs97ErrorScale (F := F) d r c < ρ →
        ρ < planeAgreementFraction f prv →
        ∃ g : LDF F d r, ρ / C ≤ ldfPointAgreementFraction f g)
    {d m r : ℕ} (Cflat : SubspaceVsPoint.CommonFlat F d m)
    (f : (Fin d → F) → F) (prv : PlaneProver F d r)
    {Err Err2 : SubspaceVsPoint.SubSpThree F d m → Prop}
    (Err1plane : Plane F d → Prop) [DecidablePred Err1plane]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hthr : C * RazSafra.rs97ErrorScale (F := F) d r c < ρ ^ ((1 : ℝ) / 3))
    (h_no_perm : ∀ g : LDF F d r,
      ldfPointAgreementFraction f g < ρ ^ ((1 : ℝ) / 3) / C)
    (hsub : ∀ ω, Err ω →
      Err1plane (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt Cflat ω 0)
        (SubspaceVsPoint.subSpThreePt Cflat ω 1)
        (SubspaceVsPoint.subSpThreePt Cflat ω 2)) ∨ Err2 ω)
    -- The paper's `Err₁plane ⊆ {prover agrees with f at the random point}`: the
    -- uniform-plane mass of the plane-event is at most the plane prover's agreement
    -- fraction (the Claim 4.12 quantity).
    (hplane_eq : Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) ≤
      planeAgreementFraction f prv)
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F := by
  -- Plane-level Claim 4.12 under the supplied reconstruction hypothesis.
  have h12 : planeAgreementFraction f prv ≤ ρ ^ ((1 : ℝ) / 3) :=
    claim_4_12 (C := C) (c := c) hrecon ρ hρ_pos hρ_le hthr f prv h_no_perm
  -- Compose: uniform-plane mass of the plane-event ≤ ρ^{1/3}.
  have hplane : Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) ≤ ρ ^ ((1 : ℝ) / 3) :=
    le_trans hplane_eq h12
  exact claim_4_16_sampler Cflat Err1plane hρ_pos hρ_le hsub hplane h2

/-- **Claim 4.16 over the SP sampler with an explicit plane-level
constant.** This is the same Claim-4.13 coupling and `Err₁ ∪ Err₂` union bound
as `claim_4_16_sampler`, but it keeps the constant of the
plane-level Claim 4.12 input:

`Pr_plane[Err₁] ≤ A · ρ^(1/3)` implies
`Pr_SP[Err] ≤ (A + 1) · ρ^(1/3) + claim413PlaneSlack F`.

This is the form needed when the plane-level Claim 4.12 theorem comes with an
unspecified Raz–Safra/Ppcp49 constant rather than the normalized coefficient
`1`. -/
theorem claim_4_16_sampler_const {d m : ℕ} (C : SubspaceVsPoint.CommonFlat F d m)
    {Err Err2 : SubspaceVsPoint.SubSpThree F d m → Prop}
    (Err1plane : Plane F d → Prop) [DecidablePred Err1plane]
    {ρ A : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω →
      Err1plane (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
        (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2)) ∨
          Err2 ω)
    (hplane : Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) ≤
      A * ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ (A + 1) * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F := by
  set Err1 : SubspaceVsPoint.SubSpThree F d m → Prop :=
    fun ω => Err1plane (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
      (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2)) with hErr1_def
  have hcouple : Probability.eventProb Err1 ≤
      Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) + claim413PlaneSlack F :=
    claim_4_13_plane_event_coupling C Err1plane
  have h13 : Probability.eventProb Err1 ≤ A * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F :=
    claim_4_13_transfer hcouple hplane
  have hρ_le_cube : ρ ≤ ρ ^ ((1 : ℝ) / 3) := by
    calc ρ = ρ ^ (1 : ℝ) := (Real.rpow_one ρ).symm
      _ ≤ ρ ^ ((1 : ℝ) / 3) :=
          Real.rpow_le_rpow_of_exponent_ge hρ_pos hρ_le (by norm_num)
  calc
    Probability.eventProb Err
        ≤ Probability.eventProb (fun ω => Err1 ω ∨ Err2 ω) := Probability.eventProb_mono hsub
    _ ≤ Probability.eventProb Err1 + Probability.eventProb Err2 := DHK.eventProb_or_le Err1 Err2
    _ ≤ (A * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F) + ρ :=
        add_le_add h13 h2
    _ ≤ (A + 1) * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F := by
      linarith

/-! ### Lemma 4.3 — the SP-reader error bound -/

/-- **Lemma 4.3.** A restatement of Claim 4.16 (`claim_4_16`): if `Err ⊆ Err₁ ∪ Err₂` with
`Pr[Err₁] ≤ ρ^{1/3} + δ` and `Pr[Err₂] ≤ ρ`, where `0 < ρ ≤ 1`, then the SP reader's
erroneous-randomness fraction is `Pr[Err] ≤ 2·ρ^{1/3} + δ`, where `δ` is the `O(|F|⁻¹)`
Claim 4.13 coupling slack. -/
theorem lemma_4_3 {Ω : Type*} [Fintype Ω] {Err Err1 Err2 : Ω → Prop}
    {ρ δ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω → Err1 ω ∨ Err2 ω)
    (h13 : Probability.eventProb Err1 ≤ ρ ^ ((1 : ℝ) / 3) + δ)
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + δ :=
  claim_4_16 hρ_pos hρ_le hsub h13 h2

/-- **Lemma 4.3 over the SP sampler.**
The SP-reader's erroneous-randomness fraction over the SP sampler `SubSpY³`, with
the subspace→plane coupling given by Claim 4.13 (`claim_4_13_plane_event_coupling`),
is bounded by `2·ρ^{1/3} + δ_plane = O(ρ^{1/3})` (with `δ_plane = claim413PlaneSlack F =
O(|F|⁻¹)`). -/
theorem lemma_4_3_sampler {d m : ℕ} (C : SubspaceVsPoint.CommonFlat F d m)
    {Err Err2 : SubspaceVsPoint.SubSpThree F d m → Prop}
    (Err1plane : Plane F d → Prop) [DecidablePred Err1plane]
    {ρ : ℝ} (hρ_pos : 0 < ρ) (hρ_le : ρ ≤ 1)
    (hsub : ∀ ω, Err ω →
      Err1plane (SubspaceVsPoint.planeOfThree (SubspaceVsPoint.subSpThreePt C ω 0)
        (SubspaceVsPoint.subSpThreePt C ω 1) (SubspaceVsPoint.subSpThreePt C ω 2)) ∨ Err2 ω)
    (hplane : Probability.eventProb (fun P₀ : Plane F d => Err1plane P₀) ≤ ρ ^ ((1 : ℝ) / 3))
    (h2 : Probability.eventProb Err2 ≤ ρ) :
    Probability.eventProb Err ≤ 2 * ρ ^ ((1 : ℝ) / 3) + claim413PlaneSlack F :=
  claim_4_16_sampler C Err1plane hρ_pos hρ_le hsub hplane h2

end

end Claims
end SubspaceVsPoint
end
end PCP.DFKRS
