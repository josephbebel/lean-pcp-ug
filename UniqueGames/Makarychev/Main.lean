import UniqueGames.Makarychev.Normalization
import UniqueGames.Makarychev.Sampling
import UniqueGames.AKKSTV.Section2.Lemma21

/-!
# The main theorem of Makarychev–Makarychev

Reference: arXiv:0903.0367, Theorem 2.10 (the main theorem, at the end of §2 "Algorithm").

Given a `(1 − ε)`-satisfiable unique game on an expander with `ε/λ_G ≤ c`, there is a labeling of
value `1 − C·ε/h` (`main_theorem`), with `h` in the ordered-edge convention. The source defines
the gap using the second Laplacian eigenvalue. The Lean gap predicate also accepts singleton graphs,
so the statement makes the source domain explicit with `Nontrivial V` (E17 in `ERRATA.md`).

## What is and is not modelled

* **Existence, not polynomial time.** As in `UniqueGames.AKKSTV`, the library has no complexity
  layer able to express "polynomial-time algorithm" for this construction, so the conclusion is
  stated as the existence of a labeling. The paper's derandomization (enumerate the random
  choices, keep the best) is what makes existence and algorithm equivalent there.
* **The CMM normalization** (Lemma 2.1, a result of Chlamtac, Makarychev and Makarychev from a
  different paper) is proved here as `exists_normalization`, from the explicit construction in
  `UniqueGames.Makarychev.Normalization`. Its hypotheses are exactly the paper's, and both are
  necessary; see `Counterexample` below.
* **The discretization of the two continuous random choices.** The rounding's threshold `t` and
  radius `r` are drawn from finite grids rather than from `[0, ‖uᵢ‖²]` and `[R, 2R]`; this is a
  deviation from the paper's argument, it costs an `O(|Lab|/M)` error in every estimate, and the
  error is removed here by letting the grid refine (there are finitely many labelings). See the
  module docstring of `UniqueGames.Makarychev.Sampling`.
* **Cheeger's inequality** `h²/8 ≤ λ ≤ h` relates the two papers' parameters. The library has a
  finite Cheeger inequality for reversible Markov kernels in `Expanders.Cheeger.Finite`, but it is
  not connected to the unique-game constraint graph, so the comparison is recorded as a
  hypothesis-free arithmetic statement (`bound_improves_on_spectral`) instead of being derived.
-/

namespace UniqueGames.Makarychev

open SDP AKKSTV
open scoped BigOperators InnerProductSpace
open Probability

noncomputable section

universe u v w

variable {V Lab H : Type*}
variable [Fintype V] [Fintype Lab] [NormedAddCommGroup H] [InnerProductSpace ℝ H]
variable [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] [Nonempty V]

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] [Nonempty V] in
/-- **The CMM normalization** (Lemma 2.1 of the paper), from Chlamtac–Makarychev–Makarychev.

**Every** vector labeling feasible for the two extra `ℓ₂²` constraints of the
Makarychev–Makarychev SDP (no non-vanishing assumption) admits a normalized companion:
unit vectors where the original did not vanish, orthogonal within a vertex, satisfying `ℓ₂²`
triangle inequalities, and faithful to the original inner products and distances.

The construction is `UniqueGames.Makarychev.cmmVec`, `ũᵢ = ‖uᵢ‖⁻² · 1_{(0,‖uᵢ‖²]} · uᵢ ∈ L²(ℝ; H)`;
see `UniqueGames.Makarychev.Normalization`. A vanishing `uᵢ` gives a step of width `0`, so `ũᵢ = 0`.

**The hypothesis `hfeas` is necessary.** `UniqueGames.SDP.VectorLabeling` carries only the SDP
constraints (1), (2) and (4); the normalization also needs constraints (3) and (5), which the
Makarychev–Makarychev SDP does impose. Without them the conclusion is false; see
`Counterexample.no_normalization_Ltri`.

Two other things about the shape of the statement:

* the normalized vectors live in `CMMSpace H = L²(ℝ; H)` rather than in `H`, which the same
  counterexample forces;
* `NormalizedLabeling.unit` is the paper's property 3, "for all **non-zero** vectors `uᵢ`,
  `‖ũᵢ‖² = 1`", recorded as a dichotomy. Strengthening it to "every `ũᵢ` is a unit vector"
  would make the theorem false at every solution with a zero vector, that is, at essentially
  every solution of interest, the intended integral one included. See
  `not_forall_norm_eq_one_of_zero_vec` and `Counterexample.no_unit_normalization_Lzero`. -/
theorem exists_normalization (L : VectorLabeling V Lab H) (hfeas : SDPFeasible L) :
    ∃ N : NormalizedLabeling V Lab (CMMSpace H), IsNormalizationOf N L :=
  ⟨cmmLabeling L hfeas, cmmLabeling_isNormalizationOf L hfeas⟩

/-! ## Why `exists_normalization` has the shape it has

The following stronger normalization statement is false:

`∀ L : VectorLabeling V Lab H, ∃ N : NormalizedLabeling V Lab H, IsNormalizationOf N L`,

with no hypothesis on `L`, with `N` living in `H`, and with `NormalizedLabeling.unit` demanding
that **every** normalized vector be a unit vector. The two refutations below
explain the feasibility hypothesis, the target space, and the restriction of
unit norm to nonzero vectors in `exists_normalization`.

The first refutation is what forces property 3 to be restricted to the non-zero vectors, as the
paper states it.  It is *not* a reason to assume the solution has no zero vectors: that
assumption would exclude the intended integral solution, and `exists_normalization` does not make
it. -/

namespace Counterexample

/-- A vector labeling with a zero vector: one vertex, two labels, `H = ℝ`, `u₀ = 1`, `u₁ = 0`.
This is what the *intended integral solution* of a unique game looks like at a vertex. -/
def Lzero : VectorLabeling (Fin 1) (Fin 2) ℝ where
  vec := fun _ i => if i = 0 then (1 : ℝ) else 0
  unit := by intro v; simp
  orthogonal := by
    intro v i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  nonneg := by
    intro u v i j
    fin_cases i <;> fin_cases j <;> norm_num [Real.inner_apply]

/-- **No normalization of `Lzero` can have all of its vectors unit**, in any Hilbert space.
Property 2 at `(u, 1, u, 1)` gives `⟪ũ₁, ũ₁⟫ = ‖u₁‖²/‖u₁‖² = 0/0 = 0`, so `ũ₁ = 0`.

This is why `NormalizedLabeling.unit` is the dichotomy `‖ũᵢ‖ = 1 ∨ ũᵢ = 0` and not the equation
`‖ũᵢ‖ = 1`: the equation is the *unrestricted* form of Lemma 2.1(3), and the paper does not
claim it. `Lzero` is exactly the intended integral solution at a vertex, so this is the typical
case, not a corner one.

A normalization of `Lzero` does exist: `exists_normalization` applies to it as soon as
`SDPFeasible Lzero`, with no non-vanishing hypothesis. -/
theorem no_unit_normalization_Lzero {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    {N : NormalizedLabeling (Fin 1) (Fin 2) K} (hN : IsNormalizationOf N Lzero) :
    ¬ ∀ u i, ‖N.vec u i‖ = 1 :=
  not_forall_norm_eq_one_of_zero_vec (u := 0) (i := 1) (by simp [Lzero]) hN

/-- `Lzero` is feasible for the Makarychev–Makarychev SDP: with all vectors in `{0, 1} ⊂ ℝ`
both extra constraints are immediate. -/
theorem Lzero_feasible : SDPFeasible Lzero where
  triangle := by
    intro u v w i j l
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num [Lzero]
  normSq_le := by
    intro u v i j
    fin_cases i <;> fin_cases j <;> norm_num [Lzero]

/-- **`exists_normalization` applies to the intended integral solution.**

This is the point of restricting property 3 rather than assuming the vectors are non-zero: a
hypothesis `∀ u i, L.vec u i ≠ 0` would exclude `Lzero` (which is what a unique game's
integral solution looks like at a vertex), and so would make Lemma 2.1 unusable exactly
where the rounding needs it. -/
theorem Lzero_hasNormalization :
    ∃ N : NormalizedLabeling (Fin 1) (Fin 2) (CMMSpace ℝ), IsNormalizationOf N Lzero :=
  exists_normalization Lzero Lzero_feasible

/-- Three unit vectors of the plane with nonnegative pairwise inner products whose squared
distances violate the triangle inequality: `‖f₀ − f₂‖² = 2` but
`‖f₀ − f₁‖² + ‖f₁ − f₂‖² = 4 − 2(3/5) − 2(4/5) = 2/5`. -/
def f : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![!₂[1, 0], !₂[3/5, 4/5], !₂[0, 1]]

theorem f_norm (u : Fin 3) : ‖f u‖ = 1 := by
  fin_cases u
  all_goals simp [f, EuclideanSpace.norm_eq, Fin.sum_univ_two]
  all_goals norm_num

theorem f_normSq (u : Fin 3) : ‖f u‖ ^ 2 = 1 := by rw [f_norm]; norm_num

/-- A vector labeling with **no** zero vector which still has no normalization: three vertices,
one label, `H = ℝ²`. With a single label every `‖uᵢ‖` is forced to `1`, so property 2 forces
`⟪ũ, ṽ⟫ = ⟪u, v⟫` and property 1 then demands an `ℓ₂²` triangle inequality that `f` violates.

This labeling satisfies every constraint of `UniqueGames.SDP.VectorLabeling`; what it violates is
the SDP constraint (3), which `SDPFeasible` supplies. -/
def Ltri : VectorLabeling (Fin 3) (Fin 1) (EuclideanSpace ℝ (Fin 2)) where
  vec := fun u _ => f u
  unit := by intro v; simp [f_normSq]
  orthogonal := by intro v i j hij; exact absurd (Subsingleton.elim i j) hij
  nonneg := by
    intro u v i j
    fin_cases u <;> fin_cases v <;>
      simp [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply] <;> norm_num

/-- **`Ltri` has no normalization, in any Hilbert space**, even though all of its vectors are
non-zero, so restricting property 3 to the non-zero pairs does not help here. The SDP
triangle inequalities are needed: this is the counterexample that `SDPFeasible` answers. -/
theorem no_normalization_Ltri {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℝ K]
    (N : NormalizedLabeling (Fin 3) (Fin 1) K) : ¬ IsNormalizationOf N Ltri := by
  intro hN
  have key : ∀ a b : Fin 3, ⟪N.vec a 0, N.vec b 0⟫_ℝ = ⟪f a, f b⟫_ℝ := by
    intro a b
    rw [hN.inner_eq a b 0 0]
    show ⟪f a, f b⟫_ℝ / max (‖f a‖ ^ 2) (‖f b‖ ^ 2) = _
    rw [f_normSq, f_normSq, max_self]
    norm_num
  -- every `f a` is a unit vector, so every `N.vec a 0` is one too
  have hunit : ∀ a : Fin 3, ‖N.vec a 0‖ = 1 := by
    intro a
    refine hN.norm_eq_one ?_
    show f a ≠ 0
    exact norm_ne_zero_iff.mp (by rw [f_norm]; norm_num)
  have htri := N.triangle 0 1 2 0 0 0
  rw [norm_sub_sq_eq, norm_sub_sq_eq, norm_sub_sq_eq] at htri
  simp only [hunit] at htri
  rw [key, key, key] at htri
  have h01 : ⟪f 0, f 1⟫_ℝ = 3 / 5 := by
    simp [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have h12 : ⟪f 1, f 2⟫_ℝ = 4 / 5 := by
    simp [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  have h02 : ⟪f 0, f 2⟫_ℝ = 0 := by
    simp [f, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]
  rw [h01, h12, h02] at htri
  norm_num at htri

/-! ### The one-vertex instance: why `main_theorem` needs `Nontrivial V`

`HasEdgeExpansion U h` says `h · min(|S|, |Sᶜ|)/|V| ≤ cutMass U S`.  On a **one-vertex** instance
every `S` has `min(|S|, |Sᶜ|) = 0`, so the hypothesis is vacuous and holds for *every* `h`, however
large.  `HasSpectralGap` is vacuous there too.  So a one-vertex instance whose single self-loop
carries a fixed-point-free permutation has `ε = 1`, value `0` for every labeling, and satisfies all
of `main_theorem`'s hypotheses with `h` arbitrarily large — which refutes the conclusion
`1 − C·ε/h ≤ val(Λ)` as soon as `h > C`.

The refutation below includes `SDPFeasible L` and `HasUniformVertexMarginals U` among the
hypotheses, so it also shows that **neither of those two hypotheses repairs the statement**: the
missing one is nontriviality of the vertex set.  With `1 < |V|` the situation is completely
different — `HasEdgeExpansion` then forces `h ≤ 1` (`UniqueGames.Makarychev.HasEdgeExpansion.le_one`), which
is exactly the fact the paper uses implicitly when it converts its bound
`100ε/(h_G R) + 64ε` into the stated `C·ε/h_G`. -/

/-- The two orthogonal vectors of the degenerate instance: squared norms `9/25` and `16/25`. -/
def g : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![!₂[3/5, 0], !₂[0, 4/5]]

theorem norm_g (i : Fin 2) : ‖g i‖ = if i = 0 then 3/5 else 4/5 := by
  fin_cases i <;> simp [g, EuclideanSpace.norm_eq, Fin.sum_univ_two] <;> norm_num

theorem normSq_g (i : Fin 2) : ‖g i‖ ^ 2 = if i = 0 then 9/25 else 16/25 := by
  rw [norm_g]
  fin_cases i <;> norm_num

theorem inner_g (i j : Fin 2) :
    ⟪g i, g j⟫_ℝ = if i = j then (if i = 0 then 9/25 else 16/25) else 0 := by
  rcases eq_or_ne i j with rfl | hij
  · rw [real_inner_self_eq_norm_sq, normSq_g]
    simp
  · fin_cases i <;> fin_cases j <;>
      simp_all [g, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply]

/-- **The one-vertex unique game with a fixed-point-free constraint.**  One vertex, two labels, a
single self-loop carrying `swap 0 1`.  No labeling satisfies it. -/
def Uone : UGInstance (Fin 1) (Fin 2) where
  edges := FDist.pure (0, 0)
  perm := fun _ _ => Equiv.swap 0 1

/-- Its SDP solution: the two orthogonal vectors `g`. -/
def Lone : VectorLabeling (Fin 1) (Fin 2) (EuclideanSpace ℝ (Fin 2)) where
  vec := fun _ i => g i
  unit := by intro v; rw [Fin.sum_univ_two, normSq_g, normSq_g]; norm_num
  orthogonal := by intro v i j hij; rw [inner_g]; simp [hij]
  nonneg := by
    intro u v i j
    rw [inner_g]
    fin_cases i <;> fin_cases j <;> norm_num

theorem Lone_feasible : SDPFeasible Lone where
  triangle := by
    intro u v w i j l
    simp only [Lone, norm_sub_sq_eq, inner_g, normSq_g]
    fin_cases i <;> fin_cases j <;> fin_cases l <;> norm_num
  normSq_le := by
    intro u v i j
    simp only [Lone, norm_sub_sq_eq, inner_g, normSq_g]
    fin_cases i <;> fin_cases j <;> norm_num

/-- A one-vertex instance is trivially regular: both endpoint marginals are the point mass. -/
theorem Uone_regular : AKKSTV.HasUniformVertexMarginals Uone where
  left := by intro f; simp [Uone, FDist.pure, Fintype.sum_prod_type]
  right := by intro f; simp [Uone, FDist.pure, Fintype.sum_prod_type]

/-- Every labeling fails the single constraint: `swap 0 1` has no fixed point. -/
theorem Uone_value (Λ : Fin 1 → Fin 2) : Uone.value Λ = 0 := by
  classical
  have hne : ∀ x : Fin 2, ¬ (Equiv.swap (0 : Fin 2) 1 x = x) := by
    intro x
    fin_cases x <;> simp
  simp only [UGInstance.value, FDist.prob, FDist.probNNReal, Uone, FDist.pure,
    Fintype.sum_prod_type]
  simp [hne (Λ 0)]

/-- The defect of `Lone` is `1`: the constraint permutation moves every label to an orthogonal
one, so the correlation vanishes. -/
theorem Uone_sdpDefect : Uone.sdpDefect Lone = 1 := by
  have hcorr : Lone.corr (0 : Fin 1) (0 : Fin 1) (Equiv.swap (0 : Fin 2) 1) = 0 := by
    unfold SDP.VectorLabeling.corr
    rw [Fin.sum_univ_two]
    show ⟪g 0, g (Equiv.swap (0 : Fin 2) 1 0)⟫_ℝ + ⟪g 1, g (Equiv.swap (0 : Fin 2) 1 1)⟫_ℝ = 0
    rw [Equiv.swap_apply_left, Equiv.swap_apply_right, inner_g, inner_g]
    norm_num
  simp [UGInstance.sdpDefect, UGInstance.edgeDefect, Fintype.sum_prod_type,
    Uone, FDist.pure, hcorr]

/-- On one vertex every cut is empty **and** weightless, so `HasEdgeExpansion` holds for every
`h` — this is the whole content of the refutation below. -/
theorem Uone_expansion (h : ℝ) : HasEdgeExpansion Uone h := by
  intro S
  have hzero : min (S.card : ℝ) ((Sᶜ).card : ℝ) = 0 := by
    have hsum : S.card + (Sᶜ).card = 1 := by
      rw [Finset.card_add_card_compl]
      simp
    rcases Nat.eq_zero_or_pos S.card with h0 | h0
    · rw [h0]; simp [Nat.cast_nonneg]
    · have : (Sᶜ).card = 0 := by omega
      rw [this]
      simp [Nat.cast_nonneg]
  rw [hzero]
  simpa using cutMass_nonneg Uone S

/-- On one vertex the spectral-gap hypothesis is vacuous: every profile is constant. -/
theorem Uone_gap (lam : ℝ) : AKKSTV.HasSpectralGap (H := EuclideanSpace ℝ (Fin 2)) Uone lam := by
  intro z
  have hz : ∀ u v : Fin 1, ‖z u - z v‖ ^ 2 = 0 := by
    intro u v
    rw [Subsingleton.elim u v]
    simp
  simp [hz]

/-- The rounding conclusion fails for the Lean predicates on a singleton vertex set, even
with `SDPFeasible L` and `HasUniformVertexMarginals U`.

Given any candidate absolute constants `c, C > 0`, instantiate at `Uone`/`Lone` with
`lam := max 1 (1/c)` and `h := C + 1`.  All hypotheses hold, `ε = 1`, and the conclusion demands a
labeling of value at least `1 − C/(C+1) > 0`, while every labeling of `Uone` has value `0`.

The source defines the spectral gap by the second eigenvalue, which excludes this example. -/
theorem main_theorem_false_without_nontrivial :
    ¬ ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {V : Type} {Lab : Type} {H : Type} [Fintype V] [Fintype Lab]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] [Nonempty V]
        (U : UGInstance V Lab) (L : VectorLabeling V Lab H) {h lam : ℝ},
        SDPFeasible L → AKKSTV.HasUniformVertexMarginals U →
        0 < h → 0 < lam → HasEdgeExpansion U h → HasSpectralGap (H := H) U lam →
          U.sdpDefect L / lam ≤ c →
            ∃ Λ : V → Lab, 1 - C * U.sdpDefect L / h ≤ U.value Λ := by
  rintro ⟨c, C, hc, hC, hmain⟩
  set lam : ℝ := max 1 (1 / c) with hlamdef
  have hlam : 0 < lam := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hdiv : Uone.sdpDefect Lone / lam ≤ c := by
    rw [Uone_sdpDefect, div_le_iff₀ hlam]
    have h1 : 1 / c ≤ lam := le_max_right _ _
    rw [div_le_iff₀ hc] at h1
    linarith
  obtain ⟨Λ, hΛ⟩ :=
    hmain Uone Lone (h := C + 1) (lam := lam) Lone_feasible Uone_regular (by linarith) hlam
      (Uone_expansion _) (Uone_gap _) hdiv
  rw [Uone_value, Uone_sdpDefect, mul_one] at hΛ
  have hCpos : (0 : ℝ) < C + 1 := by linarith
  have hfrac : C / (C + 1) < 1 := by rw [div_lt_one hCpos]; linarith
  linarith

end Counterexample

/-- If a bound holds up to every positive slack, it holds. -/
theorem le_of_forall_sub_le {b S : ℝ} (h : ∀ δ : ℝ, 0 < δ → b - δ ≤ S) : b ≤ S := by
  by_contra hc
  push Not at hc
  have hhalf := h ((b - S) / 2) (by linarith)
  linarith

omit [Nonempty V] in
/-- The value is maximized by some labeling: there are finitely many of them.  This is what lets
the discretization error be removed at the end of `main_theorem`. -/
theorem exists_max_value (U : UGInstance V Lab) :
    ∃ Λ₀ : V → Lab, ∀ Λ : V → Lab, U.value Λ ≤ U.value Λ₀ := by
  classical
  obtain ⟨Λ₀, _, hΛ₀⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (V → Lab)) U.value Finset.univ_nonempty
  exact ⟨Λ₀, fun Λ => hΛ₀ Λ (Finset.mem_univ Λ)⟩

omit [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] in
/-- Any vector labeling exhibits a unit vector of `H`: the SDP normalization `∑ᵢ‖uᵢ‖² = 1`
forbids `H` from being trivial. This is what lets the `H`-valued spectral gap hypothesis be
converted into the scalar one that `UniqueGames.AKKSTV.corollary_2_3` assumes. -/
theorem exists_unit_vector (L : VectorLabeling V Lab H) : ∃ e : H, ‖e‖ = 1 := by
  classical
  obtain ⟨v⟩ := ‹Nonempty V›
  have h1 : ∑ i, ‖L.vec v i‖ ^ 2 = 1 := L.unit v
  have hex : ∃ i, L.vec v i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    have hzero : ∀ i : Lab, ‖L.vec v i‖ ^ 2 = 0 := by
      intro i
      rw [hcon i]
      simp
    rw [Finset.sum_congr rfl (fun i (_ : i ∈ Finset.univ) => hzero i)] at h1
    simp at h1
  obtain ⟨i, hi⟩ := hex
  exact ⟨‖L.vec v i‖⁻¹ • L.vec v i, norm_smul_inv_norm hi⟩

/-- **The main theorem** (Theorem 2.10 of arXiv:0903.0367, with the domain explained in
`ERRATA.md` E17).

On a unique game whose constraint graph has edge expansion `h` and whose vector relaxation has
defect `ε`, once `ε` is small relative to the spectral gap there is a labeling of value at least
`1 − C·ε/h`.

Stated as existence; see the module docstring for why polynomial time is not modelled.

**On the shape of the statement.** `c` and `C` are absolute constants: they do not depend on
the instance, the labeling, the expansion, or the spectral gap. So both are bound by an `∃`
standing *outside* everything else, with the types bound inside it. Binding them after `U` and
`L` would make the statement nearly vacuous: for any instance with
`sdpDefect L > 0`, choosing `C := h / sdpDefect L` makes the conclusion `0 ≤ U.value Λ`, which
holds for every labeling.

**Hypotheses that express the source's setting.**

* `hfeas : SDPFeasible L`: the two extra `ℓ₂²` constraints (3) and (5) of the
  Makarychev–Makarychev SDP. Without them the CMM normalization is unavailable and false
  (`Counterexample.no_normalization_Ltri`). They hold in the intended integral solution, so the
  program is still a relaxation.
* `hreg : HasUniformVertexMarginals U`: the paper's standing assumption that `G` is `d`-regular.
  It is used twice: to turn the expected cut into a bound on `E min(|X|,|V∖X|)`, and to bound the
  fraction of edges meeting `V∖X` by `|V∖X|/|V|`. (It is the same hypothesis `AKKSTV`'s
  `theorem_2_4` carries.)
* `[Nontrivial V]`: the graph has at least two vertices, as required to define the source's second
  Laplacian eigenvalue. With `1 < |V|`, regularity gives `h ≤ 1` in the ordered-edge convention
  (`HasEdgeExpansion.le_one`). The corresponding bound in the source's undirected convention
  is `h_G ≤ 2`. Either bound absorbs the additive `64ε` term into the approximation constant.

The proof of the rounding bound is in `UniqueGames.Makarychev.Sampling`: `Rounder.rounding_bound`
is the paper's final estimate for a single run of the rounding. The two remaining steps here are
the choice of the Arora et al. parameters (`UniqueGames.AKKSTV.corollary_2_3` supplies
`E[Δ] ≤ R/4`, equation (6) of the paper) and the removal of the discretization error by letting
the grid refine. -/
theorem main_theorem :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧
      ∀ {V : Type u} {Lab : Type v} {H : Type w} [Fintype V] [Fintype Lab]
        [NormedAddCommGroup H] [InnerProductSpace ℝ H]
        [DecidableEq V] [DecidableEq Lab] [Nonempty Lab] [Nonempty V] [Nontrivial V]
        (U : UGInstance V Lab) (L : VectorLabeling V Lab H) {h lam : ℝ},
        SDPFeasible L → AKKSTV.HasUniformVertexMarginals U →
        0 < h → 0 < lam → HasEdgeExpansion U h → HasSpectralGap (H := H) U lam →
          U.sdpDefect L / lam ≤ c →
            ∃ Λ : V → Lab, 1 - C * U.sdpDefect L / h ≤ U.value Λ := by
  classical
  -- Arora et al.: local correlation implies global correlation
  obtain ⟨C₀, hC₀, hcor⟩ := AKKSTV.corollary_2_3
  -- choose the tensor power so that the second term of `corollary_2_3` is at most `1/128`
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < 1 / (128 * (C₀ + 1)) :=
    exists_pow_lt_of_lt_one (by positivity) (by norm_num)
  set t : ℕ := 2 * (n + 1) with ht
  have htpos : 0 < t := by omega
  have hteven : Even t := ⟨n + 1, by omega⟩
  have htcast : (0 : ℝ) < (t : ℝ) := by exact_mod_cast htpos
  refine ⟨1 / (256 * t), 6464, by positivity, by norm_num, ?_⟩
  intro V Lab H _ _ _ _ _ _ _ _ _ U L h lam hfeas hreg hh hlam hexp hgap hdefect
  -- the CMM normalization
  obtain ⟨N, hN⟩ := exists_normalization L hfeas
  -- `E[ρ] ≤ 1/64`, which is equation (6) of the paper for `R = 1/8`
  obtain ⟨e, he⟩ := exists_unit_vector L
  have hscalar : AKKSTV.HasScalarSpectralGap U lam := hgap.scalar he
  have hrho : globalRho L ≤ 1 / 64 := by
    have hb := hcor U L hlam hscalar t htpos hteven
    have hexp2 : (2 : ℝ) ^ (-(t : ℝ) / 2) = (1 / 2 : ℝ) ^ (n + 1) := by
      have h1 : (-(t : ℝ) / 2) = -(((n + 1 : ℕ) : ℝ)) := by
        rw [ht]; push_cast; ring
      rw [h1, Real.rpow_neg (by norm_num), Real.rpow_natCast, one_div, inv_pow]
    rw [hexp2] at hb
    have hsmall : C₀ * (1 / 2 : ℝ) ^ (n + 1) ≤ 1 / 128 := by
      have hmono : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
        rw [pow_succ]
        nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) n]
      have hlt : (1 / 2 : ℝ) ^ (n + 1) < 1 / (128 * (C₀ + 1)) := lt_of_le_of_lt hmono hn
      have hpos : (0 : ℝ) < 128 * (C₀ + 1) := by linarith
      rw [lt_div_iff₀ hpos] at hlt
      nlinarith [pow_nonneg (by norm_num : (0:ℝ) ≤ 1/2) (n + 1), hC₀]
    have hfirst : 2 * (t : ℝ) * U.sdpDefect L / lam ≤ 1 / 128 := by
      have hstep : 2 * (t : ℝ) * U.sdpDefect L / lam = 2 * (t : ℝ) * (U.sdpDefect L / lam) := by
        ring
      rw [hstep]
      have : U.sdpDefect L / lam ≤ 1 / (256 * t) := hdefect
      have h2t : (0 : ℝ) ≤ 2 * (t : ℝ) := by positivity
      calc 2 * (t : ℝ) * (U.sdpDefect L / lam) ≤ 2 * (t : ℝ) * (1 / (256 * t)) :=
            mul_le_mul_of_nonneg_left this h2t
        _ = 1 / 128 := by field_simp; ring
    linarith
  -- the edge expansion of a regular graph on at least two vertices is at most `1`
  have hh1 : h ≤ 1 :=
    HasEdgeExpansion.le_one hreg (Fintype.one_lt_card) hexp
  -- a labeling of value `1 − Cε/h − δ` for every positive slack `δ`
  have key : ∀ δ : ℝ, 0 < δ →
      ∃ Λ : V → Lab, 1 - 6464 * U.sdpDefect L / h - δ ≤ U.value Λ := by
    intro δ hδ
    have hkpos : (0 : ℝ) < (Fintype.card Lab : ℝ) := by exact_mod_cast Fintype.card_pos
    obtain ⟨M, hM⟩ := exists_nat_gt (max (400 * (Fintype.card Lab : ℝ))
      (800 * (Fintype.card Lab : ℝ) / (h * δ)))
    have hMpos : 0 < M := by
      have h1 : (0 : ℝ) < (M : ℝ) :=
        lt_of_le_of_lt (le_max_of_le_left (by positivity)) hM
      exact_mod_cast h1
    have hMcast : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
    set A : Rounder V Lab H (CMMSpace H) :=
      { L := L, N := N, isNorm := hN, feasible := hfeas, R := 1 / 8, Rpos := by norm_num,
        Rle := le_rfl, M := M, Mpos := hMpos } with hA
    have hAerr : A.err = (Fintype.card Lab : ℝ) / M := rfl
    have herr : A.err ≤ 1 / 400 := by
      rw [hAerr, div_le_div_iff₀ hMcast (by norm_num)]
      have := lt_of_le_of_lt (le_max_left (400 * (Fintype.card Lab : ℝ))
        (800 * (Fintype.card Lab : ℝ) / (h * δ))) hM
      linarith
    have hslack : 800 * A.err / h ≤ δ := by
      rw [hAerr, div_le_iff₀ hh]
      have hbig := lt_of_le_of_lt (le_max_right (400 * (Fintype.card Lab : ℝ))
        (800 * (Fintype.card Lab : ℝ) / (h * δ))) hM
      rw [div_lt_iff₀ (by positivity)] at hbig
      have hgoal : 800 * ((Fintype.card Lab : ℝ) / M) = (800 * (Fintype.card Lab : ℝ)) / M := by
        ring
      rw [hgoal, div_le_iff₀ hMcast]
      nlinarith [hbig]
    have hAL : A.L = L := rfl
    have hAR : A.R = 1 / 8 := rfl
    have hArho : globalRho A.L ≤ A.R / 8 := by
      rw [hAL, hAR]
      linarith [hrho]
    obtain ⟨Λ, hΛ⟩ := A.rounding_bound U hreg hh hh1 hexp hArho herr
    refine ⟨Λ, ?_⟩
    rw [hAL, hAR] at hΛ
    have hC : (800 / (1 / 8 : ℝ) + 64) = 6464 := by norm_num
    rw [hC] at hΛ
    linarith
  -- finitely many labelings, so the slack can be removed
  obtain ⟨Λ₀, hΛ₀⟩ := exists_max_value U
  refine ⟨Λ₀, ?_⟩
  refine le_of_forall_sub_le fun δ hδ => ?_
  obtain ⟨Λ, hΛ⟩ := key δ hδ
  exact le_trans hΛ (hΛ₀ Λ)


/-- **Why the new bound is an improvement.** Since Cheeger gives `λ_G ≤ h_G`, the Makarychev
bound `1 − C·ε/h` is never below the AKKSTV bound `1 − C·ε/λ`, and it carries no
`log(λ/ε)` factor.

This is the arithmetic half of the comparison; the input `lam ≤ h` is Cheeger's easy direction,
which the library has for reversible kernels in `Expanders.Cheeger.Finite` but not for
unique-game constraint graphs. -/
theorem bound_improves_on_spectral {ε C lam h : ℝ}
    (hε : 0 ≤ ε) (hC : 0 ≤ C) (hlam : 0 < lam) (hle : lam ≤ h) :
    1 - C * ε / lam ≤ 1 - C * ε / h := by
  have hh : 0 < h := lt_of_lt_of_le hlam hle
  have hmono : C * ε / h ≤ C * ε / lam := by
    apply div_le_div_of_nonneg_left (by positivity) hlam hle
  linarith

end

end UniqueGames.Makarychev
