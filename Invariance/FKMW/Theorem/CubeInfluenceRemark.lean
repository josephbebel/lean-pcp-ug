import Invariance.FKMW.Theorem.Tex
import Invariance.FKMW.Influence.CubeSumBound
import Invariance.FKMW.SliceToCube.InfluenceTransfer
import Boolean.Cube.Parseval

/-!
# Invariance with cube influences: the remark after Theorem 5.8

The invariance theorem (Theorem 5.8) of Filmus–Kindler–Mossel–Wimmer, *Invariance principle on the
slice* (CCC 2016), ends with the remark

> The condition `Inf^s_i[f] ≤ τ` for all `i ∈ [n]` can be replaced by the condition
> `Inf^c_i[f]_{μ_p} ≤ τ` for all `i ∈ [n]`.

Here `Inf^c_i[f]_{μ_p} = ‖∂f/∂x_i‖²_{μ_p} = (p(1-p))⁻¹ ∑_{S ∋ i} f̂(S)²` is the cube influence of the
harmonic multilinear polynomial `f` under `μ_p` (§3.2 of the paper, "Functions on the Boolean
cube"); in Lean this is `MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i`, with
the same normalisation (`cubeL2Sq_discreteDerivativeBool_eq_cubeInfluenceBool`).

The paper does not spell out a proof. Its proof of Theorem 5.8 uses slice influences only through
Lemma 5.4 (slice influences bound cube influences), so the natural argument starts one step later.
The Lean proof of `thm_invariance` is not organised that way, so we go the other direction and
compare: for a harmonic `f` of degree `d` with `n ≥ 8d²/(p(1-p))`,

* `Inf^s_{ij}[f]_{ν} ≤ 2 ‖f - f^{(ij)}‖²_{μ_p}` (L² invariance, Lemma 5.2, applied to the
  harmonic degree-`d` function `f - f^{(ij)}`);
* `‖f - f^{(ij)}‖²_{μ_p} ≤ 4 p(1-p) (Inf^c_i[f] + Inf^c_j[f])` (Fourier expansion, swap of `i,j`);
* averaging over `j` and the cube Poincaré bound `∑_j Inf^c_j[f] ≤ 10 d/(p(1-p))`:
  `Inf^s_i[f] ≤ 8p(1-p) Inf^c_i[f] + 80 d / n`.

Then `thm_invariance` applies with `τ' = 2τ + 80d/n`, after enlarging `I_p` to
`IpCube p = 160 · IpPaper p` (the exponent `K = 120` is unchanged). The constant `Cp` is the one
of `thm_invariance`, quantified before `n`, `f`, `d`, `ψ`, `C`, `τ`, `δ`.
-/

namespace Invariance.FKMW

attribute [local irreducible] IpPaper
open Boolean Slice Probability

open scoped BigOperators
open Real MeasureTheory ProbabilityTheory Slice.Fourier
open Boolean.MultilinearPoly

noncomputable section

/-! ### Cube side: the swap difference is controlled by two cube influences -/

/-- `‖F - F^{(ij)}‖²_{μ_p} ≤ 4 p(1-p) (Inf^c_i[F] + Inf^c_j[F])` on the `p`-biased cube. -/
lemma cubeSwapInfluenceBool_le_four_mul_cubeInfluenceBool_add
    (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (F : (Fin n → Bool) → ℝ) (i j : Fin n) :
    MultilinearPoly.cubeSwapInfluenceBool n p F i j ≤
      4 * (p * (1 - p)) *
        (MultilinearPoly.cubeInfluenceBool n p F i + MultilinearPoly.cubeInfluenceBool n p F j) := by
  classical
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let hat : Finset (Fin n) → ℝ := cubeFourierCoeff n p F
  let g : Finset (Fin n) → ℝ := fun S =>
    2 * ((if i ∈ S then hat S ^ 2 else 0) + (if j ∈ S then hat S ^ 2 else 0))
  -- Parseval for the swap difference.
  have hpars :
      MultilinearPoly.cubeSwapInfluenceBool n p F i j =
        ∑ S : Finset (Fin n), (hat S - hat (S.image σ)) ^ 2 := by
    unfold MultilinearPoly.cubeSwapInfluenceBool
    rw [cubeL2Sq_eq_sum_cubeFourierCoeff_sq n p hp_pos hp_lt_one]
    refine Finset.sum_congr rfl ?_
    intro S _
    rw [cubeFourierCoeff_sub, cubeFourierCoeff_swap]
  -- Pointwise bound.
  have hpoint : ∀ S : Finset (Fin n),
      (hat S - hat (S.image σ)) ^ 2 ≤ g S + g (S.image σ) := by
    intro S
    by_cases hS : i ∈ S ∨ j ∈ S
    · have hσS : i ∈ S.image σ ∨ j ∈ S.image σ := by
        rcases hS with h | h
        · right
          exact Finset.mem_image.mpr ⟨i, h, by simp [σ]⟩
        · left
          exact Finset.mem_image.mpr ⟨j, h, by simp [σ]⟩
      have h1 : 2 * hat S ^ 2 ≤ g S := by
        rcases hS with h | h
        · have : 0 ≤ (if j ∈ S then hat S ^ 2 else 0) := by split_ifs <;> positivity
          simp only [g, h, ite_true]; nlinarith
        · have : 0 ≤ (if i ∈ S then hat S ^ 2 else 0) := by split_ifs <;> positivity
          simp only [g, h, ite_true]; nlinarith
      have h2 : 2 * hat (S.image σ) ^ 2 ≤ g (S.image σ) := by
        rcases hσS with h | h
        · have : 0 ≤ (if j ∈ S.image σ then hat (S.image σ) ^ 2 else 0) := by
            split_ifs <;> positivity
          simp only [g, h, ite_true]; nlinarith
        · have : 0 ≤ (if i ∈ S.image σ then hat (S.image σ) ^ 2 else 0) := by
            split_ifs <;> positivity
          simp only [g, h, ite_true]; nlinarith
      nlinarith [sq_nonneg (hat S + hat (S.image σ))]
    · rw [not_or] at hS
      have hfix : S.image σ = S := by
        ext x
        constructor
        · intro hx
          rcases Finset.mem_image.mp hx with ⟨y, hy, rfl⟩
          have hyi : y ≠ i := fun h => hS.1 (h ▸ hy)
          have hyj : y ≠ j := fun h => hS.2 (h ▸ hy)
          simpa [σ, Equiv.swap_apply_of_ne_of_ne hyi hyj] using hy
        · intro hx
          have hxi : x ≠ i := fun h => hS.1 (h ▸ hx)
          have hxj : x ≠ j := fun h => hS.2 (h ▸ hx)
          exact Finset.mem_image.mpr ⟨x, hx, by simp [σ, Equiv.swap_apply_of_ne_of_ne hxi hxj]⟩
      have hg0 : g S = 0 := by simp [g, hS.1, hS.2]
      rw [hfix, hg0]
      simp
  -- Reindex the second sum along `S ↦ σ '' S`.
  have hreindex :
      ∑ S : Finset (Fin n), g (S.image σ) = ∑ S : Finset (Fin n), g S := by
    refine Fintype.sum_equiv (Equiv.finsetCongr σ) _ _ ?_
    intro S
    simp [Equiv.finsetCongr_apply, Finset.map_eq_image]
  -- Identify `∑ g` with the two cube influences.
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hinf : ∀ k : Fin n,
      ∑ S : Finset (Fin n), (if k ∈ S then hat S ^ 2 else 0) =
        p * (1 - p) * MultilinearPoly.cubeInfluenceBool n p F k := by
    intro k
    unfold MultilinearPoly.cubeInfluenceBool
    rw [← mul_assoc, mul_one_div_cancel hpq_pos.ne', one_mul]
  have hsumg :
      ∑ S : Finset (Fin n), g S =
        2 * (p * (1 - p)) *
          (MultilinearPoly.cubeInfluenceBool n p F i +
            MultilinearPoly.cubeInfluenceBool n p F j) := by
    simp only [g, ← Finset.mul_sum, Finset.sum_add_distrib, hinf]
    ring
  calc
    MultilinearPoly.cubeSwapInfluenceBool n p F i j
        = ∑ S : Finset (Fin n), (hat S - hat (S.image σ)) ^ 2 := hpars
    _ ≤ ∑ S : Finset (Fin n), (g S + g (S.image σ)) := Finset.sum_le_sum fun S _ => hpoint S
    _ = 2 * ∑ S : Finset (Fin n), g S := by
        rw [Finset.sum_add_distrib, hreindex]; ring
    _ = _ := by rw [hsumg]; ring

/-! ### Slice side: reverse L² transfer for a swap difference -/

/-- Reverse L² transfer for one transposition: for a slice function of degree `d` with
`n ≥ 8d²/(p(1-p))`, `Inf^s_{ij}[f]_ν ≤ 2 ‖f̃ - f̃^{(ij)}‖²_{μ_p}` (`f̃ = harmonicExtensionBool f`).
Same construction as `cubeSwapInfluenceBool_harmonicExtensionBool_le_mul_pairwiseSliceInfluence`,
using the other side of `harmonicExtension_norm_cube_comparable`. -/
lemma pairwiseSliceInfluence_le_two_mul_cubeSwapInfluenceBool_harmonicExtensionBool
    {n r : ℕ} [DecidableEq (Fin n)]
    (hrn : r ≤ n) (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = r / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large8 : 8 * (d : ℝ) ^ 2 / (p * (1 - p)) ≤ n)
    (i j : Fin n) :
    pairwiseSliceInfluence (n := n) (r := r) f i j ≤
      2 * MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j := by
  classical
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hn_large : n ≥ d ^ 2 / (p * (1 - p)) := by
    have : (d : ℝ) ^ 2 / (p * (1 - p)) ≤ 8 * (d : ℝ) ^ 2 / (p * (1 - p)) := by
      apply div_le_div_of_nonneg_right _ hpq_pos.le
      nlinarith [sq_nonneg (d : ℝ)]
    exact le_trans this hn_large8
  -- Normalize `DecidableEq` to match `degreeProj` rewriting across `permAct`.
  have hinst : (inferInstance : DecidableEq (Fin n)) = instDecidableEqFin n := by
    exact Subsingleton.elim _ _
  subst hinst
  have : Nonempty (Slice n r) :=
    (Fintype.card_pos_iff.1 (card_slice_pos (n := n) (m := r) hrn))
  let σ : Equiv.Perm (Fin n) := Equiv.swap i j
  let g : Slice n r → ℝ := f + (-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f

  have hdeg_g : ∀ s : ℕ, d < s → degreeProj s g = 0 := by
    intro s hs
    -- linearity of `degreeProj`, and equivariance under `permAct`
    have hperm :
        degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f) =
          _root_.Slice.permAct (m := n) (k := r) σ (degreeProj s f) := by
      simpa using (degreeProj_permAct (m := n) (k := r) (σ := σ) s f)
    have hproj_perm : degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f) = 0 := by
      -- `degreeProj s f = 0` by hypothesis, and `permAct` preserves it.
      calc
        degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f)
            = _root_.Slice.permAct (m := n) (k := r) σ (degreeProj s f) := hperm
        _ = _root_.Slice.permAct (m := n) (k := r) σ 0 := by simp [hdeg s hs]
        _ = 0 := by
            funext S
            simp [_root_.Slice.permAct]
    have hproj_perm_smul :
        degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) = 0 := by
      calc
        degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f)
            = (-1 : ℝ) • degreeProj s (_root_.Slice.permAct (m := n) (k := r) σ f) := by
                simpa using
                  (degreeProj_map_smul (n := n) (r := r) (d := s) (-1 : ℝ)
                    (_root_.Slice.permAct (m := n) (k := r) σ f))
        _ = (-1 : ℝ) • 0 := by simp [hproj_perm]
        _ = 0 := by simp
    -- `g = f + (-1) • permAct σ f`.
    have hproj_add :
        degreeProj s g =
          degreeProj s f +
            degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := by
      simpa [g] using (degreeProj_map_add (n := n) (r := r) (d := s) f
        ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f))
    calc
      degreeProj s g
          = degreeProj s f +
              degreeProj s ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := hproj_add
      _ = 0 := by
          rw [hdeg s hs, hproj_perm_smul]
          simp

  -- On the cube, `harmonicExtensionBool g` is the swap difference of `harmonicExtensionBool f`.
  have hcube_fun :
      harmonicExtensionBool (n := n) (r := r) g =
        fun x : Fin n → Bool =>
          harmonicExtensionBool (n := n) (r := r) f x -
            harmonicExtensionBool (n := n) (r := r) f (fun t => x (σ t)) := by
    -- Use linearity and `harmonicExtension_permAct`.
    have hhrn : r ≤ n := hrn
    funext x
    have hhe_add :
        harmonicExtension (n := n) (r := r) g =
          harmonicExtension (n := n) (r := r) f +
            harmonicExtension (n := n) (r := r) ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := by
      simpa [g] using
        (harmonicExtension_add (n := n) (r := r) hhrn f
          ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f))
    have hhe_smul :
        harmonicExtension (n := n) (r := r) ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) =
          (-1 : ℝ) • harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) := by
      simpa using
        (harmonicExtension_smul (n := n) (r := r) hhrn (-1 : ℝ)
          (_root_.Slice.permAct (m := n) (k := r) σ f))
    -- Push permutation through the harmonic extension.
    have hperm :
        harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) =
          fun y => harmonicExtension (n := n) (r := r) f (fun t => y (σ t)) := by
      simpa using harmonicExtension_permAct (n := n) (r := r) hhrn σ f
    have :
        harmonicExtension (n := n) (r := r) g (boolToReal x) =
          harmonicExtension (n := n) (r := r) f (boolToReal x) +
            (-1 : ℝ) *
              harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) (boolToReal x) := by
      have hhe_lin :
          harmonicExtension (n := n) (r := r) g =
            harmonicExtension (n := n) (r := r) f +
              (-1 : ℝ) • harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) := by
        calc
          harmonicExtension (n := n) (r := r) g
              =
            harmonicExtension (n := n) (r := r) f +
              harmonicExtension (n := n) (r := r) ((-1 : ℝ) • _root_.Slice.permAct (m := n) (k := r) σ f) := hhe_add
          _ =
            harmonicExtension (n := n) (r := r) f +
              (-1 : ℝ) • harmonicExtension (n := n) (r := r) (_root_.Slice.permAct (m := n) (k := r) σ f) := by
                rw [hhe_smul]
      have hval := congrArg (fun F => F (boolToReal x)) hhe_lin
      simpa [Pi.add_apply, Pi.smul_apply, smul_eq_mul] using hval
    simp [harmonicExtensionBool, this, hperm, boolToReal_comp_perm, sub_eq_add_neg]

  -- Use L2 comparability on `g`.
  have hd_g : d ≤ harmonicExtensionDegree g := by
    simpa [harmonicExtensionDegree] using hd
  have hcomp :=
    harmonicExtension_norm_cube_comparable (n := n) (r := r) (f := g) (d := d)
      hd_g hdeg_g (p := p) hp (BernoulliPData.of_pos_lt_one hp_pos hp_lt_one) hn_large

  -- Turn the absolute bound into an upper bound on the cube L2 quantity.
  -- `cubeSwapInfluenceBool` is exactly the cube L2 square of the swap-difference.
  have hcube_id :
      MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j =
        cubeL2Sq n p (harmonicExtensionBool (n := n) (r := r) g) := by
    classical
    unfold MultilinearPoly.cubeSwapInfluenceBool MultilinearPoly.swapFn
    have hfun :
        (fun x : Fin n → Bool =>
            harmonicExtensionBool (n := n) (r := r) f x -
              harmonicExtensionBool (n := n) (r := r) f (MultilinearPoly.swapBool (n := n) i j x))
          =
        harmonicExtensionBool (n := n) (r := r) g := by
      funext x
      -- `swapFn f i j x = f (x ∘ σ)` by unfolding `swapBool`/`permuteBool`.
      simp [MultilinearPoly.swapBool, MultilinearPoly.permuteBool, hcube_fun, σ,
        sub_eq_add_neg]
    rw [hfun]

  have hslice_id :
      avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) = pairwiseSliceInfluence (n := n) (r := r) f i j := by
    -- `g S = f S - f (σ • S)` by definition (`σ⁻¹ = σ` for a swap).
    have hg : ∀ S : Slice n r, g S = f S - f (σ • S) := by
      intro S
      simp [g, _root_.Slice.permAct, σ, sub_eq_add_neg]
    have h1 :
        avg (fun S : Slice n r => (g S) ^ (2 : ℕ)) =
          avg (fun S : Slice n r => (f S - f (σ • S)) ^ (2 : ℕ)) := by
      congr 1
      funext S
      simp [hg S]
    -- Pairwise influence is exactly this average for the transposition `σ`.
    simpa [h1] using
      (pairwiseSliceInfluence_eq_avg_sub_permOnSlice_swap_sq (n := n) (r := r) f i j).symm

  have hslice_nonneg : 0 ≤ avg (fun S : Slice n r => g S * g S) :=
    avg_nonneg (fun S => mul_self_nonneg (g S))
  let δ : ℝ := 4 * ((d : ℝ) * (d : ℝ) / (p * (1 - p) * n))
  have habs :
      |avg (fun S : Slice n r => g S * g S) -
          cubeL2Sq n p (fun x => harmonicExtension g (fun i => if x i then 1 else 0))|
        ≤ δ * avg (fun S : Slice n r => g S * g S) := by
    simpa [δ, pow_two] using hcomp
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hδ_le : δ ≤ 1 / 2 := by
    have h8 : 8 * (d : ℝ) ^ 2 ≤ n * (p * (1 - p)) := (div_le_iff₀ hpq_pos).mp hn_large8
    have hden : 0 < p * (1 - p) * n := mul_pos hpq_pos hn_posR
    have : (d : ℝ) * (d : ℝ) / (p * (1 - p) * n) ≤ 1 / 8 := by
      rw [div_le_iff₀ hden]; nlinarith
    simp only [δ]; linarith
  have hineq := (abs_sub_le_iff.mp habs).1
  have hδ_nonneg : 0 ≤ δ := by
    simp only [δ]; positivity
  have hmain :
      avg (fun S : Slice n r => g S * g S) ≤
        2 * cubeL2Sq n p (fun x => harmonicExtension g (fun i => if x i then 1 else 0)) := by
    nlinarith [mul_le_mul_of_nonneg_right hδ_le hslice_nonneg]
  have hcube_eq :
      cubeL2Sq n p (fun x => harmonicExtension g (fun i => if x i then 1 else 0)) =
        MultilinearPoly.cubeSwapInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i j := by
    rw [hcube_id]; rfl
  have hslice_eq :
      avg (fun S : Slice n r => g S * g S) = pairwiseSliceInfluence (n := n) (r := r) f i j := by
    rw [← hslice_id]; simp only [pow_two]
  rw [← hcube_eq, ← hslice_eq]
  exact hmain

/-! ### Slice influence from cube influences -/

lemma cubeInfluenceBool_nonneg_of_mem_Ioo (n : ℕ) (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (F : (Fin n → Bool) → ℝ) (i : Fin n) :
    0 ≤ MultilinearPoly.cubeInfluenceBool n p F i := by
  unfold MultilinearPoly.cubeInfluenceBool
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun S _ => ?_)
  split_ifs <;> positivity

/-- Slice influence of a degree-`d` slice function is bounded by the cube influence of its
harmonic extension, up to the factor `8p(1-p)` and an additive `O(d/n)` term. -/
lemma sliceInfluence_le_cubeInfluenceBool_harmonicExtensionBool
    {n r : ℕ} (hrn : r ≤ n) (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0)
    (p : ℝ) (hp : p = (r : ℝ) / n) (hp_pos : 0 < p) (hp_lt_one : p < 1)
    (hn_large8 : 8 * (d : ℝ) ^ 2 / (p * (1 - p)) ≤ n)
    (hVar : avg (fun S : Slice n r => f S ^ 2) - (avg f) ^ 2 ≤ 1)
    (i : Fin n) :
    sliceInfluence (n := n) (r := r) f i ≤
      8 * (p * (1 - p)) * MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i +
        80 * (d : ℝ) / n := by
  classical
  set F := harmonicExtensionBool (n := n) (r := r) f
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hn_pos : 0 < n := Nat.pos_of_ne_zero (by rintro rfl; exact Fin.elim0 i)
  have hn_posR : (0 : ℝ) < n := by exact_mod_cast hn_pos
  have hn_large : (n : ℝ) ≥ (d ^ 2 : ℝ) / (p * (1 - p)) := by
    have : (d : ℝ) ^ 2 / (p * (1 - p)) ≤ 8 * (d : ℝ) ^ 2 / (p * (1 - p)) := by
      apply div_le_div_of_nonneg_right _ hpq_pos.le
      nlinarith [sq_nonneg (d : ℝ)]
    exact le_trans this hn_large8
  have hsum :=
    Invariance.FKMW.sum_cubeInfluenceBool_harmonicExtensionBool_le
      (n := n) (r := r) f d hd hdeg p hp hp_pos hp_lt_one hn_large hVar
  have hpair : ∀ j : Fin n,
      pairwiseSliceInfluence (n := n) (r := r) f i j ≤
        8 * (p * (1 - p)) *
          (MultilinearPoly.cubeInfluenceBool n p F i + MultilinearPoly.cubeInfluenceBool n p F j) := by
    intro j
    have h1 :=
      pairwiseSliceInfluence_le_two_mul_cubeSwapInfluenceBool_harmonicExtensionBool
        (n := n) (r := r) hrn f d hd hdeg p hp hp_pos hp_lt_one hn_large8 i j
    have h2 := cubeSwapInfluenceBool_le_four_mul_cubeInfluenceBool_add n p hp_pos hp_lt_one F i j
    linarith
  have hsumj :
      ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j ≤
        ∑ j : Fin n, 8 * (p * (1 - p)) *
          (MultilinearPoly.cubeInfluenceBool n p F i + MultilinearPoly.cubeInfluenceBool n p F j) :=
    Finset.sum_le_sum fun j _ => hpair j
  have hrhs :
      ∑ j : Fin n, 8 * (p * (1 - p)) *
          (MultilinearPoly.cubeInfluenceBool n p F i + MultilinearPoly.cubeInfluenceBool n p F j) =
        8 * (p * (1 - p)) *
          ((n : ℝ) * MultilinearPoly.cubeInfluenceBool n p F i +
            ∑ j : Fin n, MultilinearPoly.cubeInfluenceBool n p F j) := by
    rw [← Finset.mul_sum, Finset.sum_add_distrib]
    simp
  have htot :
      8 * (p * (1 - p)) * ∑ j : Fin n, MultilinearPoly.cubeInfluenceBool n p F j ≤
        80 * (d : ℝ) := by
    have := mul_le_mul_of_nonneg_left hsum (by positivity : (0 : ℝ) ≤ 8 * (p * (1 - p)))
    calc _ ≤ 8 * (p * (1 - p)) * ((d : ℝ) / (p * (1 - p)) * 10) := this
      _ = 80 * (d : ℝ) := by
          rw [div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ hpq_pos.ne']
          ring
  unfold sliceInfluence
  rw [hrhs] at hsumj
  have hmul := mul_le_mul_of_nonneg_left hsumj (by positivity : (0 : ℝ) ≤ 1 / (n : ℝ))
  calc (1 / (n : ℝ)) * ∑ j : Fin n, pairwiseSliceInfluence (n := n) (r := r) f i j
      ≤ (1 / (n : ℝ)) * (8 * (p * (1 - p)) *
          ((n : ℝ) * MultilinearPoly.cubeInfluenceBool n p F i +
            ∑ j : Fin n, MultilinearPoly.cubeInfluenceBool n p F j)) := hmul
    _ = 8 * (p * (1 - p)) * MultilinearPoly.cubeInfluenceBool n p F i +
          (8 * (p * (1 - p)) * ∑ j : Fin n, MultilinearPoly.cubeInfluenceBool n p F j) / n := by
        field_simp
    _ ≤ 8 * (p * (1 - p)) * MultilinearPoly.cubeInfluenceBool n p F i + 80 * (d : ℝ) / n := by
        gcongr

/-! ### The remark -/

section

section

/-- The influence-threshold constant `160 · IpPaper p` for the cube-influence form of
Theorem 5.8. -/
noncomputable def IpCube (p : ℝ) : ℝ := 160 * IpPaper p

lemma nat_pow_bounds_160 (d : ℕ) (hd : 1 ≤ d) :
    160 * d ≤ 160 ^ d ∧ 2 * d ^ 2 ≤ 160 ^ d := by
  induction d, hd using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
    have h1 : 160 ≤ 160 ^ d := by
      calc 160 = 160 ^ 1 := by norm_num
        _ ≤ 160 ^ d := Nat.pow_le_pow_right (by norm_num) hd
    rw [pow_succ]
    constructor <;> nlinarith [ih.1, ih.2]

/-- Arithmetic of the parameter change: from the cube-regime hypotheses (with `IpCube p`) to the
slice-regime hypotheses of `thm_invariance` (with `IpPaper p` and `τ' = 2τ + 80d/n`). -/
lemma cubeRegime_to_sliceRegime
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) (n d : ℕ) (hd : 1 ≤ d)
    (τ δ : ℝ) (hδ_pos : 0 < δ) (hδ_le_one : δ ≤ 1)
    (hτ : τ ≤ (IpCube p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ))
    (hn : (IpCube p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ)) :
    2 * τ + 80 * (d : ℝ) / n ≤ (IpPaper p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) ∧
      (IpPaper p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) ∧
      8 * (d : ℝ) ^ 2 / (p * (1 - p)) ≤ n := by
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  set I := IpPaper p with hI
  have hI1 : 1 ≤ I := one_le_IpPaper p
  have hI4 : 4 / (p * (1 - p)) ≤ I := le_IpPaper_of_le_div p
  set D := δ ^ (120 : ℝ) with hD
  have hD_pos : 0 < D := Real.rpow_pos_of_pos hδ_pos _
  have hD_le : D ≤ 1 := Real.rpow_le_one hδ_pos.le hδ_le_one (by norm_num)
  set A : ℝ := I ^ d with hA
  set M : ℝ := (160 : ℝ) ^ d with hM
  have hA1 : 1 ≤ A := one_le_pow₀ hI1
  have hAI : I ≤ A := by
    calc I = I ^ 1 := (pow_one I).symm
      _ ≤ I ^ d := pow_le_pow_right₀ hI1 hd
  obtain ⟨hM1, hM2⟩ := nat_pow_bounds_160 d hd
  have hM1' : 160 * (d : ℝ) ≤ M := by rw [hM]; exact_mod_cast hM1
  have hM2' : 2 * (d : ℝ) ^ 2 ≤ M := by rw [hM]; exact_mod_cast hM2
  have hd1 : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have hM4 : 4 ≤ M := by linarith only [hM1', hd1]
  have hIc : (IpCube p) ^ (d : ℝ) = M * A := by
    rw [Real.rpow_natCast, IpCube, mul_pow]
  have hIcneg : (IpCube p) ^ (-(d : ℝ)) = (M * A)⁻¹ := by
    rw [Real.rpow_neg (by unfold IpCube; positivity), hIc]
  have hIneg : I ^ (-(d : ℝ)) = A⁻¹ := by
    rw [Real.rpow_neg (by positivity), Real.rpow_natCast]
  have hIpos : I ^ (d : ℝ) = A := Real.rpow_natCast I d
  rw [hIc] at hn
  rw [hIcneg] at hτ
  rw [hIneg, hIpos]
  have hApos : 0 < A := by linarith only [hA1]
  have hMA : 0 < M * A := by positivity
  have hn' : M * A ≤ n * D := (div_le_iff₀ hD_pos).mp hn
  have hn_pos : (0 : ℝ) < n := by
    have : 0 < n * D := lt_of_lt_of_le hMA hn'
    by_contra h
    have h' : (n : ℝ) ≤ 0 := not_lt.mp h
    exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg h' hD_pos.le)) this
  refine ⟨?_, ?_, ?_⟩
  · -- `2τ ≤ D/(2A)` and `80d/n ≤ D/(2A)`.
    have h1 : 2 * τ ≤ D / (2 * A) := by
      have : 2 * τ ≤ 2 * ((M * A)⁻¹ * D) := by linarith only [hτ]
      refine le_trans this ?_
      rw [show 2 * ((M * A)⁻¹ * D) = 2 * D / (M * A) by field_simp]
      rw [div_le_div_iff₀ hMA (by positivity)]
      nlinarith only [mul_le_mul_of_nonneg_right hM4 (le_of_lt (mul_pos hD_pos hApos))]
    have h2 : 80 * (d : ℝ) / n ≤ D / (2 * A) := by
      rw [div_le_div_iff₀ hn_pos (by positivity)]
      have hMA_d := mul_le_mul_of_nonneg_right hM1' hApos.le
      linarith only [hMA_d, hn']
    calc 2 * τ + 80 * (d : ℝ) / n ≤ D / (2 * A) + D / (2 * A) := add_le_add h1 h2
      _ = A⁻¹ * D := by field_simp; ring
  · rw [div_le_iff₀ hD_pos]
    exact (le_mul_of_one_le_left hApos.le (by linarith only [hM4] : 1 ≤ M)).trans hn'
  · rw [div_le_iff₀ hpq_pos]
    have hI4' : 4 ≤ I * (p * (1 - p)) := (div_le_iff₀ hpq_pos).mp hI4
    have hnMA : M * A ≤ n :=
      hn'.trans (mul_le_of_le_one_right hn_pos.le hD_le)
    have : 8 * (d : ℝ) ^ 2 ≤ M * (A * (p * (1 - p))) := by
      have hApq : 4 ≤ A * (p * (1 - p)) :=
        hI4'.trans (mul_le_mul_of_nonneg_right hAI hpq_pos.le)
      nlinarith only [mul_le_mul hApq hM2' (by positivity) (mul_nonneg hApos.le hpq_pos.le)]
    exact this.trans (by simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hnMA hpq_pos.le)

/-- **Cube-influence form of Theorem 5.8** (the remark after Theorem 5.8 of FKMW): the
slice-influence hypothesis `Inf^s_i[f] ≤ τ` may be replaced by the cube-influence hypothesis
`Inf^c_i[f]_{μ_p} ≤ τ`, where `f` is identified with its harmonic multilinear extension. The
exponent `K = 120` is that of `thm_invariance`; the threshold constant is
`IpCube p = 160 · IpPaper p`. The constant `Cp` depends only on `p` and is quantified before `n`,
`f`, `d`, `ψ`, `C`, `τ`, `δ`. -/
theorem thm_invariance_cubeInfluence
    (p : ℝ) (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    ∃ Cp : ℝ, 0 ≤ Cp ∧
      ∀ {n r : ℕ}, r ≤ n → 0 < n →
        ∀ (f : Slice n r → ℝ) (d : ℕ), d ≤ harmonicExtensionDegree f →
        (∀ s : ℕ, d < s → degreeProj s f = 0) →
        p = (r : ℝ) / n →
        ∀ (ψ : ℝ → ℝ) (C : ℝ) (hC_nonneg : 0 ≤ C), LipschitzWith ⟨C, hC_nonneg⟩ ψ →
        avg (fun S : Slice n r => f S ^ 2) - (avg f)^2 ≤ 1 →
        ∀ (τ : ℝ),
        (∀ i : Fin n,
          MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool (n := n) (r := r) f) i ≤ τ) →
        ∀ (δ : ℝ), 0 < δ → δ ≤ 1 →
        τ ≤ (IpCube p) ^ (-(d : ℝ)) * δ ^ (120 : ℝ) →
        (IpCube p) ^ (d : ℝ) / δ ^ (120 : ℝ) ≤ (n : ℝ) →
        ∀ ep : Endpoint,
          |endpointMean (n := n) (r := r) ep p f ψ - avg (fun S : Slice n r => ψ (f S))| ≤
            Cp * C * δ := by
  obtain ⟨Cp, hCp_nonneg, hCp⟩ := thm_invariance p hp_pos hp_lt_one
  refine ⟨Cp, hCp_nonneg, ?_⟩
  intro n r hrn hn_pos f d hd hdeg hp ψ C hC_nonneg hψ hVar τ hτc δ hδ_pos hδ_le_one hτ hn ep
  have hpq_pos : 0 < p * (1 - p) := mul_pos hp_pos (sub_pos.mpr hp_lt_one)
  have hpq_le : p * (1 - p) ≤ 1 / 4 := by nlinarith [sq_nonneg (p - 1 / 2)]
  rcases Nat.eq_zero_or_pos d with hd0 | hd1
  · -- `d = 0`: all cube influences vanish (cube Poincaré), hence so do the slice influences.
    subst hd0
    have hn8 : 8 * ((0 : ℕ) : ℝ) ^ 2 / (p * (1 - p)) ≤ n := by simp
    have hn_large : (n : ℝ) ≥ (((0 : ℕ) : ℝ) ^ 2 : ℝ) / (p * (1 - p)) := by simp
    have hsum :=
      sum_cubeInfluenceBool_harmonicExtensionBool_le
        (n := n) (r := r) f 0 hd hdeg p hp hp_pos hp_lt_one hn_large hVar
    have hslice : ∀ i : Fin n, sliceInfluence (n := n) (r := r) f i ≤ 0 := by
      intro i
      have h := sliceInfluence_le_cubeInfluenceBool_harmonicExtensionBool
        (n := n) (r := r) hrn f 0 hd hdeg p hp hp_pos hp_lt_one hn8 hVar i
      have hi : MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ 0 := by
        have hle : MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤
            ∑ j : Fin n, MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) j :=
          Finset.single_le_sum (fun j _ => cubeInfluenceBool_nonneg_of_mem_Ioo n p hp_pos hp_lt_one _ j)
            (Finset.mem_univ i)
        simp at hsum
        linarith
      have : 0 ≤ 8 * (p * (1 - p)) := by positivity
      simp at h
      nlinarith
    have hD_pos : 0 < δ ^ (120 : ℝ) := Real.rpow_pos_of_pos hδ_pos _
    refine hCp hrn hn_pos f 0 hd hdeg hp ψ C hC_nonneg hψ hVar 0 hslice δ hδ_pos hδ_le_one
      ?_ ?_ ep
    · simp only [CharP.cast_eq_zero, neg_zero, Real.rpow_zero, one_mul]
      exact hD_pos.le
    · have hIc : (IpCube p) ^ ((0 : ℕ) : ℝ) = 1 := by simp
      have hI : (IpPaper p) ^ ((0 : ℕ) : ℝ) = 1 := by simp
      rw [hI]; rw [hIc] at hn; exact hn
  · obtain ⟨hτ', hn', hn8⟩ :=
      cubeRegime_to_sliceRegime p hp_pos hp_lt_one n d hd1 τ δ hδ_pos hδ_le_one hτ hn
    have hslice : ∀ i : Fin n,
        sliceInfluence (n := n) (r := r) f i ≤ 2 * τ + 80 * (d : ℝ) / n := by
      intro i
      have h := sliceInfluence_le_cubeInfluenceBool_harmonicExtensionBool
        (n := n) (r := r) hrn f d hd hdeg p hp hp_pos hp_lt_one hn8 hVar i
      have hc := hτc i
      have hc0 := cubeInfluenceBool_nonneg_of_mem_Ioo n p hp_pos hp_lt_one
        (harmonicExtensionBool (n := n) (r := r) f) i
      have : 8 * (p * (1 - p)) *
          MultilinearPoly.cubeInfluenceBool n p (harmonicExtensionBool f) i ≤ 2 * τ := by
        nlinarith
      linarith
    exact hCp hrn hn_pos f d hd hdeg hp ψ C hC_nonneg hψ hVar _ hslice δ hδ_pos hδ_le_one
      hτ' hn' ep

end

end

end

end Invariance.FKMW
