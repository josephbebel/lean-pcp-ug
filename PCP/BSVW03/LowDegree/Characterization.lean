import PCP.BSVW03.LowDegree.PlaneBivariate
import PCP.BGHSV04.Claim85.CharacterSurvival
import PCP.RazSafra.Lemma4.LowDegreeReconstruction
import PCP.MRLowDegree.Degree.LinearSubstitution

/-!
# Derandomized characterizations of low-degree polynomials

This file proves two facts that Theorem 4.1 of Ben-Sasson–Sudan–Vadhan–Wigderson (BSVW03) needs but
that the paper never states: the *existence* of a closest-polynomial lines oracle, and the
derandomized characterization of low-degree polynomials.

The characterization is not from BSVW03.  It is Theorem A.9 of

> Guruswami, Lin, Ren, Sun, Wu (GLRSW), *Almost Optimal Time Lower Bound for Approximating
> Parameterized Clique, CSP, and More, under ETH*, ECCC TR24-075,

which extends the characterization of Rubinfeld–Sudan [RS96] (*Robust characterizations of
polynomials with applications to program testing*) to the derandomized setting.  Verbatim
(App. A.4, also stated in App. A.2):

> **Theorem A.9.** Let `S ⊆ 𝔽^m` be a `λ`-biased set and `T ⊆ S` of size
> `|T| > (1+λ)/2 · |S|`.  Then `f : 𝔽^m → 𝔽^t` is parallel degree-`md` if `f|_{ℓ_{x,y}}` is
> parallel degree-`d` for every `x ∈ 𝔽^m`, `y ∈ T`.

As everywhere in this component we take `t = 1`; GLRSW's own proof opens
(App. A.4) with "Assume without loss of generality that `t = 1`, since we can
apply the analysis individually for each single-output component".

The proof (App. A.4) has two halves, kept here as separate lemmas:

* **(A)** `T` has full rank `m`.  If not, some `z ≠ 0` annihilates every `direction y`, `y ∈ T`;
  the character `χ_z` is then identically `1` on `T`, and splitting the average over `S` into
  `T` and its complement gives `‖𝔼_{y∼S} χ_z(y)‖ ≥ |T|/|S| − (|S|−|T|)/|S| > λ`, contradicting
  `λ`-bias.  This is `eq_zero_of_forall_dot_eq_zero` / `directions_span_of_smallBias` below.
* **(B)** Interpolation (`exists_totalDegree_le_of_lowDegree_on_basis`).  Extract a basis from the
  spanning family of part (A), change coordinates so it becomes `e_1, …, e_m`, interpolate from the
  axis-parallel restrictions, and pull back along the inverse linear map.  The interpolation step —
  GLRSW's "[RS96, Lemma 28]" — is `PCP.RazSafra.reconstructFromLines_spec`, whose tensor-Lagrange
  interpolant carries exactly the `dim · deg` total-degree bound; the linear change of coordinates
  uses `PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one`.

## Why `exists_closestPolynomialOracle` is needed

The proof of Theorem 4.1 iterates, replacing `f` by a corrected table `f'` each round, and
`IsClosestPolynomialOracle L g f d` does not transfer from `f` to `f'`: a polynomial closest
to `f` on a line need not be closest to `f'` on that line.  The iteration must therefore
re-choose the oracle every round.  GLRSW handle this silently by always writing `f_𝕃`, which is
notation for "the restriction of the *current* `f` on each line to its closest degree-`d`
polynomial" (App. A.1).  `exists_closestPolynomialOracle` justifies this notation: for every
`f` there is such an oracle, so the iteration can choose a new one at each round.
-/

namespace PCP.BSVW03
section

open DHK

open scoped BigOperators
open Probability

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## Existence of a closest-polynomial lines oracle

The argument is a finite argmin; the work is the finiteness of the set of candidate polynomials.  We
realize the polynomials of `natDegree ≤ d` as the image of the finite type `Fin (d+1) → F` under
`c ↦ ∑ i, C (c i) * X ^ i`, which is surjective onto them. -/

/-- The (finite) set of polynomials over a finite field of `natDegree ≤ d`, realized as the image
of the coefficient tuples `Fin (d+1) → F`. -/
def degreeLEFinset (F : Type*) [Field F] [Fintype F] [DecidableEq F] (d : ℕ) :
    Finset (Polynomial F) := by
  classical
  exact Finset.image
    (fun c : Fin (d + 1) → F => ∑ i : Fin (d + 1), Polynomial.C (c i) * Polynomial.X ^ (i : ℕ))
    Finset.univ

/-- Every member of `degreeLEFinset F d` has `natDegree ≤ d`. -/
theorem natDegree_le_of_mem_degreeLEFinset {d : ℕ} {p : Polynomial F}
    (hp : p ∈ degreeLEFinset F d) : p.natDegree ≤ d := by
  classical
  simp only [degreeLEFinset, Finset.mem_image, Finset.mem_univ, true_and] at hp
  obtain ⟨c, hc⟩ := hp
  subst hc
  refine Polynomial.natDegree_sum_le_of_forall_le _ _ (fun i _ => ?_)
  calc (Polynomial.C (c i) * Polynomial.X ^ (i : ℕ)).natDegree
      ≤ (Polynomial.C (c i)).natDegree + (Polynomial.X ^ (i : ℕ)).natDegree :=
        Polynomial.natDegree_mul_le
    _ ≤ d := by
        simp only [Polynomial.natDegree_C, Polynomial.natDegree_X_pow, zero_add]
        exact Nat.lt_succ_iff.mp i.isLt

/-- Every polynomial of `natDegree ≤ d` lies in `degreeLEFinset F d`. -/
theorem mem_degreeLEFinset {d : ℕ} {p : Polynomial F} (hp : p.natDegree ≤ d) :
    p ∈ degreeLEFinset F d := by
  classical
  simp only [degreeLEFinset, Finset.mem_image, Finset.mem_univ, true_and]
  refine ⟨fun i : Fin (d + 1) => p.coeff (i : ℕ), ?_⟩
  rw [Fin.sum_univ_eq_sum_range
    (fun i => Polynomial.C (p.coeff i) * Polynomial.X ^ i) (d + 1)]
  exact (p.as_sum_range_C_mul_X_pow' (Nat.lt_succ_of_le hp)).symm

/-- `degreeLEFinset F d` is nonempty (it contains `0`). -/
theorem degreeLEFinset_nonempty (d : ℕ) : (degreeLEFinset F d).Nonempty :=
  ⟨0, mem_degreeLEFinset (by simp)⟩

variable {m : ℕ} {Y : Type*} [Fintype Y] {direction : Y → (Fin m → F)}

omit [Fintype Y] in
/-- **A closest-polynomial lines oracle always exists.**

For any line system `L`, any table `f` and any degree bound `d` there is an oracle `g` assigning
to each line a polynomial of `natDegree ≤ d` that minimizes disagreement with `f` along that
line, i.e. `IsClosestPolynomialOracle L g f d`.

This is a finite argmin: on each line one minimizes
`eventProb (fun t => p.eval t ≠ f (L.point ℓ t))` over the finite set `degreeLEFinset F d`.

The lemma is what licenses GLRSW's notation `f_𝕃` (App. A.1: "we use `f_𝕃`
to denote the restriction of `f` on each line to its closest parallel degree-`d` polynomial").
`IsClosestPolynomialOracle L g f d` is a property of the *pair* `(g, f)` and does not transfer
along the Theorem 4.1 iteration's replacement of `f` by a corrected table `f'`; the iteration must
re-choose the oracle each round, and this existence statement says it always can. -/
theorem exists_closestPolynomialOracle (L : LineSystem direction)
    (f : (Fin m → F) → F) (d : ℕ) :
    ∃ g : L.Line → Polynomial F,
      (∀ ℓ : L.Line, (g ℓ).natDegree ≤ d) ∧ IsClosestPolynomialOracle L g f d := by
  classical
  have hmin : ∀ ℓ : L.Line, ∃ p ∈ degreeLEFinset F d, ∀ q ∈ degreeLEFinset F d,
      eventProb (fun t : F => p.eval t ≠ f (L.point ℓ t)) ≤
        eventProb (fun t : F => q.eval t ≠ f (L.point ℓ t)) := fun ℓ =>
    Finset.exists_min_image (degreeLEFinset F d)
      (fun p => eventProb (fun t : F => p.eval t ≠ f (L.point ℓ t)))
      (degreeLEFinset_nonempty d)
  choose g hgmem hgmin using hmin
  exact ⟨g, fun ℓ => natDegree_le_of_mem_degreeLEFinset (hgmem ℓ),
    fun ℓ p hp => hgmin ℓ p (mem_degreeLEFinset hp)⟩

/-! ## Theorem A.9, part (A): `T` has full rank

App. A.4.  If `T` did not span, some `z ≠ 0` would satisfy `zᵀy = 0`
for every `y ∈ T`, so the character `χ(x) = ξ(xᵀz)` would be identically `1` on `T`; splitting
the average over `S` into `T` and its complement then forces `‖𝔼_{y∼S} χ(y)‖ > λ`. -/

/-- **Splitting a unit-modulus average over a set and its complement.**  If `χ` has modulus `1`
everywhere and is identically `1` on `T`, then `‖∑_y χ(y)‖ ≥ |T| − (|Y| − |T|)`
(App. A.4). -/
theorem sub_le_norm_sum_of_eq_one_on {Z : Type*} [Fintype Z] (χ : Z → ℂ)
    (hnorm : ∀ y, ‖χ y‖ = 1) (T : Finset Z) (hT : ∀ y ∈ T, χ y = 1) :
    (T.card : ℝ) - ((Fintype.card Z : ℝ) - T.card) ≤ ‖∑ y : Z, χ y‖ := by
  classical
  have hsplit : (T.card : ℂ) = (∑ y : Z, χ y) - ∑ y ∈ Tᶜ, χ y := by
    rw [← Finset.sum_add_sum_compl T (fun y => χ y), Finset.sum_congr rfl hT]
    simp
  have hcompl : ‖∑ y ∈ Tᶜ, χ y‖ ≤ (Fintype.card Z : ℝ) - T.card := by
    have hle : T.card ≤ Fintype.card Z := by
      simpa using Finset.card_le_card (Finset.subset_univ T)
    calc ‖∑ y ∈ Tᶜ, χ y‖ ≤ ∑ y ∈ Tᶜ, ‖χ y‖ := norm_sum_le _ _
      _ = (Tᶜ.card : ℝ) := by simp [hnorm]
      _ = (Fintype.card Z : ℝ) - T.card := by
          rw [Finset.card_compl]
          push_cast [Nat.cast_sub hle]
          ring
  have hcard : ((T.card : ℝ)) ≤ ‖∑ y : Z, χ y‖ + ‖∑ y ∈ Tᶜ, χ y‖ := by
    have := norm_sub_le (∑ y : Z, χ y) (∑ y ∈ Tᶜ, χ y)
    rw [← hsplit] at this
    simpa using this
  linarith

variable [Nonempty Y]

open PCP.MRLowDegree in
omit [DecidableEq F] [Fintype Y] [Nonempty Y] in
/-- The linear character attached to `z` is `1` at any `v` orthogonal to `z`
(App. A.4). -/
theorem finiteFieldLinearAddChar_eq_one_of_dot_eq_zero (z v : Fin m → F)
    (h : ∑ i : Fin m, z i * v i = 0) :
    PCP.MRLowDegree.finiteFieldLinearAddChar (F := F) z v = 1 := by
  have hdot : PCP.MRLowDegree.finiteFieldDotAddMonoidHom (F := F) z v = 0 := h
  show (AddChar.FiniteField.primitiveChar_to_Complex F)
      (PCP.MRLowDegree.finiteFieldDotAddMonoidHom z v) = 1
  rw [hdot]
  exact AddChar.map_zero_eq_one _

/-- The character average is the plain sum divided by `|Y|`, in norm. -/
theorem norm_complexAvg_eq {Z : Type*} [Fintype Z] [Nonempty Z] (χ : Z → ℂ) :
    ‖PCP.complexAvg χ‖ = ‖∑ y : Z, χ y‖ / (Fintype.card Z : ℝ) := by
  rw [PCP.complexAvg, norm_div]
  simp

/-- **Theorem A.9, part (A)** (App. A.4).  If `S = direction '' Y` is
`λ`-biased and `T` has more than `(1+λ)/2 · |S|` elements, then no nonzero vector is orthogonal
to every `direction y`, `y ∈ T`; i.e. `T` has full rank `m`. -/
theorem eq_zero_of_forall_dot_eq_zero {lambda : ℝ}
    (hS : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    {T : Finset Y} (hT : (1 + lambda) / 2 * (Fintype.card Y : ℝ) < T.card)
    {z : Fin m → F} (hz : ∀ y ∈ T, ∑ i : Fin m, z i * direction y i = 0) : z = 0 := by
  by_contra hz0
  set χ : Y → ℂ := fun y => PCP.MRLowDegree.finiteFieldLinearAddChar (F := F) z (direction y) with hχ
  have hN : (0 : ℝ) < (Fintype.card Y : ℝ) := by
    exact_mod_cast Fintype.card_pos
  have hbias : ‖∑ y : Y, χ y‖ ≤ lambda * (Fintype.card Y : ℝ) := by
    have := hS z hz0
    rw [norm_complexAvg_eq] at this
    rw [div_le_iff₀ hN] at this
    exact this
  have hlow : (T.card : ℝ) - ((Fintype.card Y : ℝ) - T.card) ≤ ‖∑ y : Y, χ y‖ :=
    sub_le_norm_sum_of_eq_one_on χ
      (fun y => AddChar.norm_apply _ _) T
      (fun y hy => finiteFieldLinearAddChar_eq_one_of_dot_eq_zero z (direction y) (hz y hy))
  linarith

omit [DecidableEq F] [Fintype F] [Fintype Y] [Nonempty Y] in
/-- A linear functional on `F^m` is dotting against its vector of values on the standard basis. -/
theorem dual_eq_dot (φ : Module.Dual F (Fin m → F)) (x : Fin m → F) :
    ∑ i : Fin m, φ (fun j => if i = j then (1 : F) else 0) * x i = φ x := by
  rw [LinearMap.pi_apply_eq_sum_univ φ x]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

/-- **Theorem A.9, part (A), as a spanning statement.**  Under the hypotheses of Theorem A.9 the
directions indexed by `T` span all of `F^m` (App. A.4, "`T` has the full
rank `m`"). -/
theorem directions_span_of_smallBias {lambda : ℝ}
    (hS : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    {T : Finset Y} (hT : (1 + lambda) / 2 * (Fintype.card Y : ℝ) < T.card) :
    Submodule.span F (direction '' (T : Set Y)) = ⊤ := by
  by_contra hne
  obtain ⟨φ, hφ0, hφ⟩ :=
    Submodule.exists_dual_map_eq_bot_of_lt_top (lt_top_iff_ne_top.mpr hne) inferInstance
  have hker : ∀ v ∈ Submodule.span F (direction '' (T : Set Y)), φ v = 0 := by
    intro v hv
    have hmem : φ v ∈ Submodule.map φ (Submodule.span F (direction '' (T : Set Y))) :=
      Submodule.mem_map_of_mem hv
    rw [hφ] at hmem
    simpa using hmem
  have hz : ∀ y ∈ T, ∑ i : Fin m,
      φ (fun j => if i = j then (1 : F) else 0) * direction y i = 0 := by
    intro y hy
    rw [dual_eq_dot]
    exact hker _ (Submodule.subset_span ⟨y, hy, rfl⟩)
  have hzero := eq_zero_of_forall_dot_eq_zero hS hT hz
  refine hφ0 (LinearMap.ext fun x => ?_)
  rw [← dual_eq_dot φ x]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [show φ (fun j => if i = j then (1 : F) else 0) = (0 : Fin m → F) i from
    congrFun hzero i]
  simp

/-! ## Theorem A.9, part (B): interpolation from `m` independent directions

App. A.4.  "Now we fix a set of `m` linearly independent directions
`y_1, …, y_m ∈ T` … we apply the invertible linear transform on `𝔽^m` such that `y_1, …, y_m` map
to axis parallel directions `e_1, …, e_m`.  Let `f'` be the polynomial after this transform, which
shares the same degree with `f` since the transform is invertible and linear.  Since
`f|_{ℓ_{x,y_1}}, …, f|_{ℓ_{x,y_m}}` are all degree-`d`, we know that `f'` is degree-`d` along the
axis parallel lines.  Then by polynomial interpolation (see e.g., [RS96, Lemma 28]), `f'` has
degree at most `md`."

The axis-parallel interpolation step ("[RS96, Lemma 28]") is
`PCP.RazSafra.reconstructFromLines_spec`, which builds the tensor-Lagrange interpolant and gives
exactly the `dim · deg` total-degree bound.  What is added here is the invertible linear change of
coordinates and the extraction of a basis from the spanning family of part (A). -/

section LinearSubstitution

variable {m : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- The `j`-th coordinate of the linear substitution `x ↦ M · x`, as a multivariate polynomial. -/
def linearSubstCoord (M : Fin m → Fin m → F) (j : Fin m) : MvPolynomial (Fin m) F :=
  ∑ i : Fin m, MvPolynomial.C (M j i) * MvPolynomial.X i

omit [Fintype F] [DecidableEq F] in
theorem linearSubstCoord_totalDegree_le_one (M : Fin m → Fin m → F) (j : Fin m) :
    (linearSubstCoord M j).totalDegree ≤ 1 := by
  refine MvPolynomial.totalDegree_finsetSum_le (fun i _ => ?_)
  calc (MvPolynomial.C (M j i) * MvPolynomial.X i).totalDegree
      ≤ (MvPolynomial.C (M j i) : MvPolynomial (Fin m) F).totalDegree +
          (MvPolynomial.X i : MvPolynomial (Fin m) F).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ 1 := by simp [MvPolynomial.totalDegree_X]

omit [Fintype F] [DecidableEq F] in
@[simp] theorem eval_linearSubstCoord (M : Fin m → Fin m → F) (j : Fin m) (x : Fin m → F) :
    MvPolynomial.eval x (linearSubstCoord M j) = ∑ i : Fin m, M j i * x i := by
  simp [linearSubstCoord]

omit [Fintype F] [DecidableEq F] in
/-- Precomposing a polynomial with the linear map `x ↦ M · x`. -/
def linearSubst (M : Fin m → Fin m → F) (g : MvPolynomial (Fin m) F) :
    MvPolynomial (Fin m) F := MvPolynomial.aeval (linearSubstCoord M) g

omit [Fintype F] [DecidableEq F] in
/-- A linear change of variables does not raise total degree. -/
theorem linearSubst_totalDegree_le (M : Fin m → Fin m → F) (g : MvPolynomial (Fin m) F) :
    (linearSubst M g).totalDegree ≤ g.totalDegree := by
  classical
  exact PCP.MRLowDegree.totalDegree_aeval_le_of_totalDegree_le_one _
    (linearSubstCoord_totalDegree_le_one M) g

omit [Fintype F] [DecidableEq F] in
theorem eval_linearSubst (M : Fin m → Fin m → F) (g : MvPolynomial (Fin m) F) (x : Fin m → F) :
    MvPolynomial.eval x (linearSubst M g) =
      MvPolynomial.eval (fun j => ∑ i : Fin m, M j i * x i) g := by
  change MvPolynomial.aeval x (MvPolynomial.aeval (linearSubstCoord M) g) =
    MvPolynomial.aeval (fun j => ∑ i : Fin m, M j i * x i) g
  rw [MvPolynomial.comp_aeval_apply]
  exact congrArg (fun point : Fin m → F => MvPolynomial.aeval point g)
    (funext fun j => eval_linearSubstCoord M j x)

end LinearSubstitution

section BasisChange

variable {m : ℕ}

omit [Fintype F] [DecidableEq F] in
/-- The standard-basis decomposition of a vector of `F^m`. -/
theorem eq_sum_smul_single (x : Fin m → F) :
    x = ∑ i, x i • (Pi.single i (1 : F) : Fin m → F) := by
  funext l
  simp [Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq]

omit [Fintype F] [DecidableEq F] in
/-- Each basis coordinate of `x` is a fixed linear form in the standard coordinates of `x`. -/
theorem repr_eq_dot (B : Module.Basis (Fin m) F (Fin m → F)) (x : Fin m → F) (j : Fin m) :
    B.repr x j = ∑ i, B.repr (Pi.single i (1 : F)) j * x i := by
  conv_lhs => rw [eq_sum_smul_single x]
  simp [map_sum, mul_comm]

omit [Fintype F] [DecidableEq F] in
theorem equivFun_symm_single (B : Module.Basis (Fin m) F (Fin m → F)) (i : Fin m) :
    B.equivFun.symm (Pi.single i (1 : F)) = B i := by
  simp [Module.Basis.equivFun_symm_apply, Pi.single_apply]

omit [Fintype F] [DecidableEq F] in
/-- The Raz–Safra axis-parallel line is the affine line in the standard direction `e_i`. -/
theorem axisLine_pointAt_eq (x : Fin m → F) (i : Fin m) (t : F) :
    (PCP.RazSafra.axisLine x i).pointAt t = x + t • (Pi.single i (1 : F) : Fin m → F) := by
  funext j
  rw [PCP.RazSafra.axisLine_pointAt_apply]
  by_cases h : j = i
  · subst h; simp
  · simp [h]

omit [Fintype F] [DecidableEq F] in
/-- **Extracting a basis from a finite spanning family.** -/
theorem exists_basis_subset_of_span_eq_top {s : Set (Fin m → F)} (hfin : s.Finite)
    (hs : Submodule.span F s = ⊤) :
    ∃ B : Module.Basis (Fin m) F (Fin m → F), ∀ j, B j ∈ s := by
  classical
  obtain ⟨b, hbs, hspan, hli⟩ := exists_linearIndependent F s
  have hsp : ⊤ ≤ Submodule.span F (Set.range ((↑) : b → (Fin m → F))) := by
    rw [Subtype.range_coe, hspan, hs]
  let Bb : Module.Basis b F (Fin m → F) := Module.Basis.mk hli hsp
  let _ : Fintype b := (hfin.subset hbs).fintype
  have hcard : Fintype.card b = m := by
    have hfr := Module.finrank_eq_card_basis Bb
    simpa using hfr.symm
  let e : Fin m ≃ b := (Fintype.equivFinOfCardEq hcard).symm
  refine ⟨Bb.reindex e.symm, fun j => ?_⟩
  have hval : (Bb.reindex e.symm) j = ((e j : Fin m → F)) := by
    simp [Module.Basis.reindex_apply, Bb, Module.Basis.mk_apply]
  rw [hval]
  exact hbs (e j).2

/-- **Theorem A.9, part (B)** (App. A.4).  If the restriction of `f` to every
line in each of `m` basis directions is a degree-`≤ d` univariate polynomial, then `f` is the
evaluation of a polynomial of total degree `≤ m·d`.

The proof changes coordinates so the basis becomes `e_1, …, e_m`, applies the axis-parallel
interpolation `PCP.RazSafra.reconstructFromLines_spec` ("[RS96, Lemma 28]"), and pulls the result
back along the inverse linear map, which does not raise total degree. -/
theorem exists_totalDegree_le_of_lowDegree_on_basis
    (f : (Fin m → F) → F) (d : ℕ) (B : Module.Basis (Fin m) F (Fin m → F))
    (hf : ∀ (x : Fin m → F) (j : Fin m), ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ t : F, f (x + t • B j) = p.eval t) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ m * d ∧
      ∀ x, f x = MvPolynomial.eval x P := by
  classical
  set h : (Fin m → F) → F := fun c => f (B.equivFun.symm c) with hh
  have hlow : PCP.RazSafra.LowDegreeOnLines h d := by
    intro x i
    obtain ⟨p, hpd, hp⟩ := hf (B.equivFun.symm x) i
    refine ⟨p, hpd, fun t => ?_⟩
    have hpt : B.equivFun.symm ((PCP.RazSafra.axisLine x i).pointAt t)
        = B.equivFun.symm x + t • B i := by
      rw [axisLine_pointAt_eq, map_add, map_smul, equivFun_symm_single]
    simp only [hh, hpt]
    exact hp t
  obtain ⟨g, hgdeg, hgeval⟩ := PCP.RazSafra.reconstructFromLines_spec h d hlow
  refine ⟨linearSubst (fun j i => B.repr (Pi.single i (1 : F)) j) g, ?_, fun x => ?_⟩
  · exact (linearSubst_totalDegree_le _ g).trans hgdeg
  · rw [eval_linearSubst]
    have hcoord : (fun j => ∑ i, B.repr (Pi.single i (1 : F)) j * x i) = B.equivFun x := by
      funext j; rw [← repr_eq_dot]; rfl
    rw [hcoord, hgeval]
    simp [hh]

end BasisChange

/-! ## Theorem A.9 -/

/-- **Theorem A.9** (App. A.4, also stated in App. A.2), at `t = 1`:

> Let `S ⊆ 𝔽^m` be a `λ`-biased set and `T ⊆ S` of size `|T| > (1+λ)/2 · |S|`.  Then
> `f : 𝔽^m → 𝔽` is degree-`md` if `f|_{ℓ_{x,y}}` is degree-`d` for every `x ∈ 𝔽^m`, `y ∈ T`.

This is GLRSW's derandomization of the [RS96] characterization; BSVW03 itself never states it. -/
theorem exists_totalDegree_le_of_lines_lowDegree {lambda : ℝ}
    (hS : PCP.BGHSV04.finiteFieldSmallBias direction lambda)
    {T : Finset Y} (hT : (1 + lambda) / 2 * (Fintype.card Y : ℝ) < T.card)
    (f : (Fin m → F) → F) (d : ℕ)
    (hf : ∀ (x : Fin m → F) (y : Y), y ∈ T → ∃ p : Polynomial F, p.natDegree ≤ d ∧
      ∀ t : F, f (linePoint x (direction y) t) = p.eval t) :
    ∃ P : MvPolynomial (Fin m) F, P.totalDegree ≤ m * d ∧
      ∀ x, f x = MvPolynomial.eval x P := by
  classical
  obtain ⟨B, hB⟩ := exists_basis_subset_of_span_eq_top
    (T.finite_toSet.image direction) (directions_span_of_smallBias hS hT)
  refine exists_totalDegree_le_of_lowDegree_on_basis f d B (fun x j => ?_)
  obtain ⟨y, hy, hyB⟩ := hB j
  obtain ⟨p, hpd, hp⟩ := hf x y hy
  refine ⟨p, hpd, fun t => ?_⟩
  rw [← hyB]
  exact hp t

end

end
end PCP.BSVW03
