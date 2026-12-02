import PCP.HastadWigderson.ZpGraphTest
import PCP.HastadWigderson.GraphTest

/-!
# Håstad–Wigderson Section 3.3 (Z_p version): improved linearity-test bounds

This file carries the induced-matching analysis of `PCP.HastadWigderson.GraphTest` over to
`Z_p`-valued functions, giving the improved `Z_p` linearity-test bounds that exploit
induced-matching structure in the graph:

* **Z_p Lemma 3.4** (`zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_matching`) —
  for an edge set `E` containing an *induced matching* `M` on which the coefficient vector is
  nonzero, the multi-edge integrand expectation has norm at most `d^|M|`.  The Boolean
  analog is `abs_kCubeAvg_blr_prod_with_matching_le`.
* **Z_p Lemma 3.6, abstract form** (`zpGraphTestAcceptance_le_when_all_matching_rich`) —
  if every nonzero coefficient vector satisfies the matching bound `d^m`, the graph-test
  acceptance is at most `(1/p)^|E| + d^m`.  The paper's `exp(-tr/8) + d^{r/4}` form, which
  needs a count of matching-poor coefficient vectors, is not formalized.
* **Z_p Theorem 3.8, basic form** (`zpGraphTestAcceptance_le_basic`) — the Z_p Theorem 3.2
  bound `(1/p)^|E| + d`.

The Z_p Lemma 3.4 proof follows the Boolean induction on matching size,
using `zp_norm_zpKCubeAvg_le_of_factor_with_cK` (the Z_p three-function-with-K
bound) at each inductive step. -/

namespace PCP.HastadWigderson
section
namespace ZpImprovedAnalysis

open PCP.HastadWigderson.ZpGraphTest
open PCP.HastadWigderson.GraphTest

open scoped BigOperators

noncomputable section

variable {p : ℕ} [Fact (Nat.Prime p)]

/-! ### `zpBlrThreeF`: Z_p analog of `blrThreeF`

For an edge `(p, q)` (typically a matching edge) with coefficient `a`,
the `zpBlrThreeF` function captures the inner `(u, v)`-expectation of the
factorized integrand at the `(p, q)`-split:
```
zpBlrThreeF E f aVec e₀ a y :=
  (1/N²) · ∑_u ∑_v ψ(-a · f(u+v)) · zpBlrG y u · zpBlrH y v.
```

Pointwise `‖zpBlrThreeF y‖ ≤ d` by the Z_p three-function bound
(`zp_three_function_bound`).  This is the Z_p analog of `blrThreeF_abs_le`. -/

/-- `zpBlrThreeF`:  the inner `(u, v)`-expectation appearing in the BLR
factorization at edge `e₀`.  Mirrors Boolean `blrThreeF`. -/
noncomputable def zpBlrThreeF {k n : ℕ}
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) (e₀ : ↥E) (a : ZMod p)
    (y : Fin k → ZpCube p n) : ℂ :=
  zpCubeAvg (fun u : ZpCube p n =>
    zpCubeAvg (fun v : ZpCube p n =>
      psi p (-a * f (fun i => u i + v i)) *
        zpBlrG E f aVec e₀ a y u *
        zpBlrH E f aVec e₀ a y v))

/-- **Z_p analog of `blrThreeF_abs_le`.**  For `a ≠ 0` (so `-a ≠ 0`) with
`RespectsExp f`, `‖zpBlrThreeF y‖ ≤ d` via `zp_three_function_bound`. -/
theorem norm_zpBlrThreeF_le {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ}
    (hd_nn : 0 ≤ d) (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d)
    (aVec : ↥E → ZMod p) (e₀ : ↥E) {a : ZMod p} (ha : a ≠ 0)
    (y : Fin k → ZpCube p n) :
    ‖zpBlrThreeF E f aVec e₀ a y‖ ≤ d := by
  unfold zpBlrThreeF zpCubeAvg
  -- Write the double average as `(1/N²) ∑_u ∑_v ψ(-a f(u+v)) G(u) H(v)`, the form of
  -- `zp_three_function_bound`.
  rw [show (fun u : ZpCube p n =>
        1 / (Fintype.card (ZpCube p n) : ℂ) *
          ∑ v : ZpCube p n,
            psi p (-a * f (fun i => u i + v i)) *
              zpBlrG E f aVec e₀ a y u *
              zpBlrH E f aVec e₀ a y v) =
      (fun u =>
        1 / (Fintype.card (ZpCube p n) : ℂ) *
          ∑ v : ZpCube p n,
            psi p (-a * f (fun i => u i + v i)) *
              zpBlrG E f aVec e₀ a y u *
              zpBlrH E f aVec e₀ a y v) from rfl]
  rw [show 1 / (Fintype.card (ZpCube p n) : ℂ) *
        ∑ u : ZpCube p n,
          1 / (Fintype.card (ZpCube p n) : ℂ) *
            ∑ v : ZpCube p n,
              psi p (-a * f (fun i => u i + v i)) *
                zpBlrG E f aVec e₀ a y u *
                zpBlrH E f aVec e₀ a y v =
      (1 / (Fintype.card (ZpCube p n) : ℂ))^2 *
        ∑ u : ZpCube p n, ∑ v : ZpCube p n,
          psi p (-a * f (fun i => u i + v i)) *
            zpBlrG E f aVec e₀ a y u *
            zpBlrH E f aVec e₀ a y v from by
    rw [show (∑ u : ZpCube p n,
            1 / (Fintype.card (ZpCube p n) : ℂ) *
              ∑ v : ZpCube p n,
                psi p (-a * f (fun i => u i + v i)) *
                  zpBlrG E f aVec e₀ a y u *
                  zpBlrH E f aVec e₀ a y v) =
          1 / (Fintype.card (ZpCube p n) : ℂ) *
            ∑ u : ZpCube p n, ∑ v : ZpCube p n,
              psi p (-a * f (fun i => u i + v i)) *
                zpBlrG E f aVec e₀ a y u *
                zpBlrH E f aVec e₀ a y v from by
      rw [Finset.mul_sum]]
    ring]
  exact zp_three_function_bound hf (neg_ne_zero.mpr ha) hd_nn hf_dist
    (zpBlrG E f aVec e₀ a y) (zpBlrH E f aVec e₀ a y)
    (norm_zpBlrG_le_one E f aVec e₀ a y)
    (norm_zpBlrH_le_one E f aVec e₀ a y)

/-! ### Generalized factor bound with K-modulus parameter

Generalization of `zp_norm_zpKCubeAvg_le_of_factor` to allow `‖K‖ ≤ c_K`
(instead of `‖K‖ ≤ 1`).  Conclusion is then `‖zpKCubeAvg T‖ ≤ d · c_K`.

This drives the induction proof of Lemma 3.4: at each step,
the inductive hypothesis gives a `K` with bound `d^{m-1}`, and applying
this generalized factor lemma yields the d^m bound. -/

/-- **Generalized Z_p factored bound** with K-modulus parameter `c_K`. -/
theorem zp_norm_zpKCubeAvg_le_of_factor_with_cK {k n : ℕ} [NeZero p]
    {i₀ j₀ : Fin k} (hij : i₀ ≠ j₀)
    {f : ZpCube p n → ZMod p} (hf : RespectsExp f)
    {d : ℝ} (hd_nn : 0 ≤ d) (hd : ∀ α, ‖linFhat f α‖ ≤ d)
    {c : ZMod p} (hc : c ≠ 0)
    (g h : (Fin k → ZpCube p n) → ZpCube p n → ℂ)
    (K : (Fin k → ZpCube p n) → ℂ)
    (T : (Fin k → ZpCube p n) → ℂ)
    {c_K : ℝ} (hcK_nn : 0 ≤ c_K)
    (hg : ∀ y u, ‖g y u‖ ≤ 1)
    (hh : ∀ y v, ‖h y v‖ ≤ 1)
    (hK : ∀ y, ‖K y‖ ≤ c_K)
    (h_factor : ∀ y u v,
      T (Function.update (Function.update y i₀ u) j₀ v) =
        psi p (c * f (fun i => u i + v i)) * g y u * h y v * K y) :
    ‖zpKCubeAvg T‖ ≤ d * c_K := by
  classical
  have : NeZero p := ‹_›
  -- Average over the coordinates `i₀, j₀` innermost and factor the integrand there.
  rw [← zpKCubeAvg_split_at_two_indices hij T]
  rw [show
    (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun y : Fin k → ZpCube p n =>
          T (Function.update (Function.update y i₀ u) j₀ v)))) =
    (fun u =>
      zpCubeAvg (fun v =>
        zpKCubeAvg (fun y =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))) from by
    funext u
    apply congrArg
    funext v
    apply congrArg
    funext y
    exact h_factor y u v]
  -- Move the `y`-average outside.
  rw [show
    (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun y : Fin k → ZpCube p n =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))) =
    (fun u =>
      zpKCubeAvg (fun y =>
        zpCubeAvg (fun v =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))) from by
    funext u
    rw [zpCubeAvg_zpKCubeAvg_comm
      (fun v y => psi p (c * f (fun i => u i + v i)) *
        g y u * h y v * K y)]]
  rw [zpCubeAvg_zpKCubeAvg_comm
    (fun u y => zpCubeAvg (fun v =>
      psi p (c * f (fun i => u i + v i)) *
        g y u * h y v * K y))]
  unfold zpKCubeAvg
  rw [norm_mul]
  have hcard_pos : 0 < Fintype.card (Fin k → ZpCube p n) := Fintype.card_pos
  have hcard_real_pos : (0 : ℝ) < (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
    exact_mod_cast hcard_pos
  have h_norm_inv :
      ‖(1 / (Fintype.card (Fin k → ZpCube p n) : ℂ))‖ =
        1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) := by
    rw [norm_div, norm_one, Complex.norm_natCast]
  rw [h_norm_inv]
  -- Inner bound: ‖inner(y)‖ ≤ d · c_K.
  have h_inner_le : ∀ y : Fin k → ZpCube p n,
      ‖zpCubeAvg (fun u : ZpCube p n =>
        zpCubeAvg (fun v : ZpCube p n =>
          psi p (c * f (fun i => u i + v i)) *
            g y u * h y v * K y))‖ ≤ d * c_K := by
    intro y
    rw [show (fun u : ZpCube p n =>
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v * K y)) =
        (fun u =>
          K y *
            zpCubeAvg (fun v =>
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v)) from by
      funext u
      rw [show (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v * K y) =
          (fun v => K y *
            (psi p (c * f (fun i => u i + v i)) *
              g y u * h y v)) from by
        funext v; ring]
      rw [zpCubeAvg_const_mul]]
    rw [zpCubeAvg_const_mul]
    rw [norm_mul]
    have h_K_y : ‖K y‖ ≤ c_K := hK y
    have h_inner :
        ‖zpCubeAvg (fun u : ZpCube p n =>
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v))‖ ≤ d := by
      unfold zpCubeAvg
      rw [show (1 / (Fintype.card (ZpCube p n) : ℂ)) *
            ∑ u : ZpCube p n,
              (1 / (Fintype.card (ZpCube p n) : ℂ)) *
                ∑ v : ZpCube p n,
                  psi p (c * f (fun i => u i + v i)) *
                    g y u * h y v =
          (1 / (Fintype.card (ZpCube p n) : ℂ))^2 *
            ∑ u : ZpCube p n, ∑ v : ZpCube p n,
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v from by
        rw [show (∑ u : ZpCube p n,
              (1 / (Fintype.card (ZpCube p n) : ℂ)) *
                ∑ v : ZpCube p n,
                  psi p (c * f (fun i => u i + v i)) *
                    g y u * h y v) =
            (1 / (Fintype.card (ZpCube p n) : ℂ)) *
              ∑ u : ZpCube p n, ∑ v : ZpCube p n,
                psi p (c * f (fun i => u i + v i)) *
                  g y u * h y v from by
          rw [Finset.mul_sum]]
        ring]
      exact zp_three_function_bound hf hc hd_nn hd
        (g y) (h y) (hg y) (hh y)
    have h_d_nn : 0 ≤ d := hd_nn
    calc ‖K y‖ * ‖zpCubeAvg _‖
        ≤ c_K * d := mul_le_mul h_K_y h_inner (norm_nonneg _) hcK_nn
      _ = d * c_K := by ring
  -- Triangle inequality for the outer `y`-sum.
  have h_sum_le :
      ‖∑ y : Fin k → ZpCube p n,
        zpCubeAvg (fun u : ZpCube p n =>
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (c * f (fun i => u i + v i)) *
              g y u * h y v * K y))‖ ≤
        ((Fintype.card (Fin k → ZpCube p n) : ℝ)) * (d * c_K) := by
    refine (norm_sum_le _ _).trans ?_
    calc
      ∑ y : Fin k → ZpCube p n,
          ‖zpCubeAvg (fun u : ZpCube p n =>
            zpCubeAvg (fun v : ZpCube p n =>
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v * K y))‖
          ≤ ∑ _y : Fin k → ZpCube p n, d * c_K :=
            Finset.sum_le_sum (fun y _ => h_inner_le y)
      _ = (Fintype.card (Fin k → ZpCube p n) : ℝ) * (d * c_K) := by
          rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have h_outer :
      1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) *
        ‖∑ y : Fin k → ZpCube p n,
          zpCubeAvg (fun u : ZpCube p n =>
            zpCubeAvg (fun v : ZpCube p n =>
              psi p (c * f (fun i => u i + v i)) *
                g y u * h y v * K y))‖ ≤
      1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) *
        ((Fintype.card (Fin k → ZpCube p n) : ℝ) * (d * c_K)) :=
    mul_le_mul_of_nonneg_left h_sum_le (by positivity)
  have h_simp :
      1 / (Fintype.card (Fin k → ZpCube p n) : ℝ) *
        ((Fintype.card (Fin k → ZpCube p n) : ℝ) * (d * c_K)) = d * c_K := by
    field_simp
  linarith

/-! ### Combinatorial helper: matching vertex disjointness

For `M` induced in `E` and `e₀ ∈ M`, the other matching edges in
`M.erase e₀` have endpoints disjoint from `e₀`'s endpoints. -/

/-- For `e₀ ∈ M` with `M` induced in `E` and `e ∈ M.erase e₀.val`,
the endpoints of `e` are different from the endpoints of `e₀.val`. -/
lemma zp_matching_erase_vertex_disjoint {k : ℕ}
    {E M : Finset (Fin k × Fin k)} (h_mat : InducedMatching E M)
    {e₀_pair : Fin k × Fin k} (he₀_in_M : e₀_pair ∈ M)
    {e_pair : Fin k × Fin k} (he_pair_in_erase : e_pair ∈ M.erase e₀_pair) :
    e_pair.1 ≠ e₀_pair.1 ∧ e_pair.1 ≠ e₀_pair.2 ∧
    e_pair.2 ≠ e₀_pair.1 ∧ e_pair.2 ≠ e₀_pair.2 := by
  rw [Finset.mem_erase] at he_pair_in_erase
  obtain ⟨he_ne, he_in_M⟩ := he_pair_in_erase
  have h_vd := h_mat.vertex_disjoint e_pair he_in_M e₀_pair he₀_in_M he_ne
  exact h_vd

/-- **Z_p analog of `touchesPQ_endpoints_disjoint_from_M_erased_vertices`.**
For `e ∈ E.erase (p, q)` touching `(p, q)`, and any `l` that is an
endpoint of some matching edge in `M.erase (p, q)`, the endpoints of `e`
are different from `l`.

This is the combinatorial fact (as in the Boolean case) used in the `zpBlrG/H/K`
independence proofs. -/
lemma zp_touchesPQ_endpoints_disjoint_from_M_erased_vertices {k : ℕ}
    {E M : Finset (Fin k × Fin k)} {p q : Fin k}
    (h_mat : InducedMatching E M) (h_pq_in_M : (p, q) ∈ M)
    {e : Fin k × Fin k} (he_in_erase : e ∈ E.erase (p, q))
    (he_touch_pq : e.1 = p ∨ e.2 = p ∨ e.1 = q ∨ e.2 = q)
    {l : Fin k}
    (hl_in_M_erased : ∃ e' ∈ M.erase (p, q), l = e'.1 ∨ l = e'.2) :
    l ≠ e.1 ∧ l ≠ e.2 := by
  classical
  rw [Finset.mem_erase] at he_in_erase
  obtain ⟨he_ne_pq, he_in_E⟩ := he_in_erase
  obtain ⟨e'', he''_in_erase_M, hl_eq⟩ := hl_in_M_erased
  rw [Finset.mem_erase] at he''_in_erase_M
  obtain ⟨he''_ne_pq, he''_in_M⟩ := he''_in_erase_M
  have h_vd_l := h_mat.vertex_disjoint e'' he''_in_M (p, q) h_pq_in_M he''_ne_pq
  have hl_ne_p : l ≠ p := by
    rcases hl_eq with hL | hL
    · intro h; exact h_vd_l.1 (hL.symm.trans h)
    · intro h; exact h_vd_l.2.2.1 (hL.symm.trans h)
  have hl_ne_q : l ≠ q := by
    rcases hl_eq with hL | hL
    · intro h; exact h_vd_l.2.1 (hL.symm.trans h)
    · intro h; exact h_vd_l.2.2.2 (hL.symm.trans h)
  have hl_in_VM : ∃ e' ∈ M, l = e'.1 ∨ l = e'.2 := ⟨e'', he''_in_M, hl_eq⟩
  by_cases he_in_M : e ∈ M
  · have h_vd_e := h_mat.vertex_disjoint e he_in_M (p, q) h_pq_in_M he_ne_pq
    exfalso
    rcases he_touch_pq with h1 | h2 | h3 | h4
    · exact h_vd_e.1 h1
    · exact h_vd_e.2.2.1 h2
    · exact h_vd_e.2.1 h3
    · exact h_vd_e.2.2.2 h4
  · have h_induced := h_mat.induced e he_in_E he_in_M
    have hp_in_VM : ∃ e' ∈ M, p = e'.1 ∨ p = e'.2 := ⟨(p, q), h_pq_in_M, Or.inl rfl⟩
    have hq_in_VM : ∃ e' ∈ M, q = e'.1 ∨ q = e'.2 := ⟨(p, q), h_pq_in_M, Or.inr rfl⟩
    rcases he_touch_pq with h1 | h2 | h3 | h4
    · have he1_in_VM : ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 := h1 ▸ hp_in_VM
      have he2_not_in_VM : ¬ ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 :=
        fun h => h_induced ⟨he1_in_VM, h⟩
      exact ⟨h1.symm ▸ hl_ne_p, fun h => he2_not_in_VM (h ▸ hl_in_VM)⟩
    · have he2_in_VM : ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 := h2 ▸ hp_in_VM
      have he1_not_in_VM : ¬ ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 :=
        fun h => h_induced ⟨h, he2_in_VM⟩
      exact ⟨fun h => he1_not_in_VM (h ▸ hl_in_VM), h2.symm ▸ hl_ne_p⟩
    · have he1_in_VM : ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 := h3 ▸ hq_in_VM
      have he2_not_in_VM : ¬ ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 :=
        fun h => h_induced ⟨he1_in_VM, h⟩
      exact ⟨h3.symm ▸ hl_ne_q, fun h => he2_not_in_VM (h ▸ hl_in_VM)⟩
    · have he2_in_VM : ∃ e' ∈ M, e.2 = e'.1 ∨ e.2 = e'.2 := h4 ▸ hq_in_VM
      have he1_not_in_VM : ¬ ∃ e' ∈ M, e.1 = e'.1 ∨ e.1 = e'.2 :=
        fun h => h_induced ⟨h, he2_in_VM⟩
      exact ⟨fun h => he1_not_in_VM (h ▸ hl_in_VM), h4.symm ▸ hl_ne_q⟩

/-- `l ≠ e₀.val.1` and `l ≠ e₀.val.2` for `l ∈ V_{M.erase e₀.val}` and
`e₀.val ∈ M`. -/
lemma zp_l_ne_e₀ {k : ℕ} {E M : Finset (Fin k × Fin k)}
    (h_mat : InducedMatching E M) {e₀_pair : Fin k × Fin k}
    (he₀_in_M : e₀_pair ∈ M) {l : Fin k}
    (hl_in_M_erased : ∃ e' ∈ M.erase e₀_pair, l = e'.1 ∨ l = e'.2) :
    l ≠ e₀_pair.1 ∧ l ≠ e₀_pair.2 := by
  obtain ⟨e'', he''_in_erase_M, hl_eq⟩ := hl_in_M_erased
  rw [Finset.mem_erase] at he''_in_erase_M
  obtain ⟨he''_ne_pq, he''_in_M⟩ := he''_in_erase_M
  have h_vd := h_mat.vertex_disjoint e'' he''_in_M e₀_pair he₀_in_M he''_ne_pq
  refine ⟨?_, ?_⟩
  · rcases hl_eq with hL | hL
    · intro h; exact h_vd.1 (hL.symm.trans h)
    · intro h; exact h_vd.2.2.1 (hL.symm.trans h)
  · rcases hl_eq with hL | hL
    · intro h; exact h_vd.2.1 (hL.symm.trans h)
    · intro h; exact h_vd.2.2.2 (hL.symm.trans h)

/-! ### zpBlrG/H/K invariance under updates at M-erase vertices

For an induced matching `M ∋ e₀.val` and `l` a vertex of some other
matching edge in `M.erase e₀.val`, updating `y` at `l` doesn't change
`zpBlrG`, `zpBlrH`, or `zpBlrK`.  This is the Z_p analog of the Boolean
`blrG/H/K_independent_of_y_at_M_erased`. -/

/-- **Z_p `zpBlrG` independence at `M.erase e₀.val`-vertices.** -/
lemma zpBlrG_independent_of_y_at_M_erased {k n : ℕ}
    {E : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    (h_mat : InducedMatching E M)
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (h_e₀_in_M : e₀.val ∈ M) (a : ZMod p)
    {l : Fin k}
    (hl_in_M_erased : ∃ e' ∈ M.erase e₀.val, l = e'.1 ∨ l = e'.2)
    (y : Fin k → ZpCube p n) (u u' : ZpCube p n) :
    zpBlrG E f aVec e₀ a (Function.update y l u') u =
      zpBlrG E f aVec e₀ a y u := by
  classical
  unfold zpBlrG
  congr 1
  apply Finset.prod_congr rfl
  intro e he_in_filter
  rw [Finset.mem_filter] at he_in_filter
  obtain ⟨he_in_erase, he_touchI⟩ := he_in_filter
  have he_val_in_E_erase : e.val ∈ E.erase e₀.val := by
    rw [Finset.mem_erase]
    refine ⟨?_, e.property⟩
    intro h_eq
    rw [Finset.mem_erase] at he_in_erase
    exact he_in_erase.1 (Subtype.ext h_eq)
  have he_touch_pq : e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
      e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2 := by
    rcases he_touchI with h | h
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
  have ⟨hl_ne_e1, hl_ne_e2⟩ :=
    zp_touchesPQ_endpoints_disjoint_from_M_erased_vertices
      h_mat h_e₀_in_M he_val_in_E_erase he_touch_pq hl_in_M_erased
  -- l ≠ i₀ = e₀.val.1.
  have ⟨hl_ne_i₀, _⟩ := zp_l_ne_e₀ h_mat h_e₀_in_M hl_in_M_erased
  -- Away from `l`, the update at `l` is invisible.
  have h_update_eq : ∀ x : Fin k, l ≠ x →
      (Function.update (Function.update y l u') e₀.val.1 u) x =
        (Function.update y e₀.val.1 u) x := by
    intro x hx_ne_l
    by_cases hxi₀ : x = e₀.val.1
    · subst hxi₀
      simp [Function.update_self]
    · rw [Function.update_of_ne hxi₀, Function.update_of_ne hxi₀,
          Function.update_of_ne (Ne.symm hx_ne_l)]
  rw [h_update_eq e.val.1 hl_ne_e1, h_update_eq e.val.2 hl_ne_e2]

/-- **Z_p `zpBlrH` independence at `M.erase e₀.val`-vertices.** -/
lemma zpBlrH_independent_of_y_at_M_erased {k n : ℕ}
    {E : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    (h_mat : InducedMatching E M)
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (h_e₀_in_M : e₀.val ∈ M) (a : ZMod p)
    {l : Fin k}
    (hl_in_M_erased : ∃ e' ∈ M.erase e₀.val, l = e'.1 ∨ l = e'.2)
    (y : Fin k → ZpCube p n) (u v' : ZpCube p n) :
    zpBlrH E f aVec e₀ a (Function.update y l u) v' =
      zpBlrH E f aVec e₀ a y v' := by
  classical
  unfold zpBlrH
  congr 1
  apply Finset.prod_congr rfl
  intro e he_in_filter
  rw [Finset.mem_filter] at he_in_filter
  obtain ⟨he_in_erase, ⟨_, he_touchJ⟩⟩ := he_in_filter
  have he_val_in_E_erase : e.val ∈ E.erase e₀.val := by
    rw [Finset.mem_erase]
    refine ⟨?_, e.property⟩
    intro h_eq
    rw [Finset.mem_erase] at he_in_erase
    exact he_in_erase.1 (Subtype.ext h_eq)
  have he_touch_pq : e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
      e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2 := by
    rcases he_touchJ with h | h
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  have ⟨hl_ne_e1, hl_ne_e2⟩ :=
    zp_touchesPQ_endpoints_disjoint_from_M_erased_vertices
      h_mat h_e₀_in_M he_val_in_E_erase he_touch_pq hl_in_M_erased
  have h_update_eq : ∀ x : Fin k, l ≠ x →
      (Function.update (Function.update y l u) e₀.val.2 v') x =
        (Function.update y e₀.val.2 v') x := by
    intro x hx_ne_l
    by_cases hxj₀ : x = e₀.val.2
    · subst hxj₀
      simp [Function.update_self]
    · rw [Function.update_of_ne hxj₀, Function.update_of_ne hxj₀,
          Function.update_of_ne (Ne.symm hx_ne_l)]
  rw [h_update_eq e.val.1 hl_ne_e1, h_update_eq e.val.2 hl_ne_e2]

/- `zpBlrK` has no invariance lemma analogous to those for `zpBlrG` and `zpBlrH`: an edge `e` in
the touches-neither filter avoids `e₀.val`, but it may be another matching edge of
`M.erase e₀.val` containing `l`, and then updating `y` at `l` changes `zpBlrK`. -/
example : True := trivial

/-- **Z_p `zpBlrThreeF` independence at `M.erase e₀.val`-vertices.**

Combines `zpBlrG/H` independence to show `zpBlrThreeF` is invariant
under updates at non-`e₀.val` matching-vertices. -/
lemma zpBlrThreeF_independent_of_y_at_M_erased {k n : ℕ} [NeZero p]
    {E : Finset (Fin k × Fin k)} {M : Finset (Fin k × Fin k)}
    (h_mat : InducedMatching E M)
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p)
    (e₀ : ↥E) (h_e₀_in_M : e₀.val ∈ M) (a : ZMod p)
    {l : Fin k}
    (hl_in_M_erased : ∃ e' ∈ M.erase e₀.val, l = e'.1 ∨ l = e'.2)
    (y : Fin k → ZpCube p n) (u : ZpCube p n) :
    zpBlrThreeF E f aVec e₀ a (Function.update y l u) =
      zpBlrThreeF E f aVec e₀ a y := by
  unfold zpBlrThreeF
  apply congrArg (zpCubeAvg (p := p) (n := n))
  funext u'
  apply congrArg (zpCubeAvg (p := p) (n := n))
  funext v'
  rw [zpBlrG_independent_of_y_at_M_erased h_mat f aVec e₀ h_e₀_in_M a
      hl_in_M_erased y u' u,
      zpBlrH_independent_of_y_at_M_erased h_mat f aVec e₀ h_e₀_in_M a
      hl_in_M_erased y u v']

/-! ### Inner-avg factorization

Averaging the integrand·P at the (i₀, j₀)-split position gives
`zpBlrK · P · zpBlrThreeF` (when P is invariant under (i₀, j₀)-updates). -/

/-- **Z_p inner-avg factorization.**  The (u, v)-avg of
`zpAVecIntegrand((update update y i₀ u j₀ v)) · P y` (with P invariant
under (i₀, j₀)-updates) equals `zpBlrK(y) · P y · zpBlrThreeF(y)`. -/
lemma zp_inner_avg_factor_eq {k n : ℕ} [NeZero p]
    {E : Finset (Fin k × Fin k)}
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) (e₀ : ↥E)
    (P : (Fin k → ZpCube p n) → ℂ)
    (y : Fin k → ZpCube p n) :
    zpCubeAvg (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpAVecIntegrand E f aVec
          (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) * P y)) =
    zpBlrK E f aVec e₀ y * P y *
      zpBlrThreeF E f aVec e₀ (aVec e₀) y := by
  classical
  -- Factor the integrand at the edge `e₀` (`zp_blr_prod_factorize`).
  have h_fact : ∀ u v : ZpCube p n,
      zpAVecIntegrand E f aVec
          (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) =
        zpBlrG E f aVec e₀ (aVec e₀) y u *
          zpBlrH E f aVec e₀ (aVec e₀) y v *
          zpBlrK E f aVec e₀ y *
          psi p (-aVec e₀ * f (fun i => u i + v i)) := fun u v =>
    zp_blr_prod_factorize hE_no_self_loop hE_antisymm f aVec e₀ y u v
  rw [show (fun u : ZpCube p n =>
        zpCubeAvg (fun v : ZpCube p n =>
          zpAVecIntegrand E f aVec
              (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) *
            P y)) =
      (fun u : ZpCube p n =>
        zpCubeAvg (fun v : ZpCube p n =>
          (zpBlrG E f aVec e₀ (aVec e₀) y u *
            zpBlrH E f aVec e₀ (aVec e₀) y v *
            zpBlrK E f aVec e₀ y *
            psi p (-aVec e₀ * f (fun i => u i + v i))) * P y)) from by
    funext u
    apply congrArg
    funext v
    rw [h_fact u v]]
  -- Pull `zpBlrK(y) · P(y)` out of the inner `v`-average (it does not depend on `u, v`).
  rw [show (fun u : ZpCube p n =>
        zpCubeAvg (fun v : ZpCube p n =>
          (zpBlrG E f aVec e₀ (aVec e₀) y u *
            zpBlrH E f aVec e₀ (aVec e₀) y v *
            zpBlrK E f aVec e₀ y *
            psi p (-aVec e₀ * f (fun i => u i + v i))) * P y)) =
      (fun u : ZpCube p n =>
        zpBlrK E f aVec e₀ y * P y *
          zpCubeAvg (fun v : ZpCube p n =>
            psi p (-aVec e₀ * f (fun i => u i + v i)) *
              zpBlrG E f aVec e₀ (aVec e₀) y u *
              zpBlrH E f aVec e₀ (aVec e₀) y v)) from by
    funext u
    rw [show (fun v : ZpCube p n =>
          (zpBlrG E f aVec e₀ (aVec e₀) y u *
            zpBlrH E f aVec e₀ (aVec e₀) y v *
            zpBlrK E f aVec e₀ y *
            psi p (-aVec e₀ * f (fun i => u i + v i))) * P y) =
        (fun v => (zpBlrK E f aVec e₀ y * P y) *
          (psi p (-aVec e₀ * f (fun i => u i + v i)) *
            zpBlrG E f aVec e₀ (aVec e₀) y u *
            zpBlrH E f aVec e₀ (aVec e₀) y v)) from by
      funext v; ring]
    rw [zpCubeAvg_const_mul]]
  -- ... and out of the outer `u`-average.
  rw [zpCubeAvg_const_mul]
  -- The remaining double average is `zpBlrThreeF` by definition.
  rfl

/-- **Z_p `zpKCubeAvg_blr_factor_reduce`.**  Reduces the `(integrand · P)`
expectation to `(zpBlrK · P · zpBlrThreeF)`, where `P` is invariant under
updates at `e₀.val.1` and `e₀.val.2`. -/
lemma zpKCubeAvg_blr_factor_reduce {k n : ℕ} [NeZero p]
    {E : Finset (Fin k × Fin k)}
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p) (aVec : ↥E → ZMod p) (e₀ : ↥E)
    (P : (Fin k → ZpCube p n) → ℂ)
    (hP_indep_i₀ : ∀ y u, P (Function.update y e₀.val.1 u) = P y)
    (hP_indep_j₀ : ∀ y v, P (Function.update y e₀.val.2 v) = P y) :
    zpKCubeAvg (fun y => zpAVecIntegrand E f aVec y * P y) =
    zpKCubeAvg (fun y =>
      zpBlrK E f aVec e₀ y * P y *
        zpBlrThreeF E f aVec e₀ (aVec e₀) y) := by
  classical
  have hij : e₀.val.1 ≠ e₀.val.2 := hE_no_self_loop e₀.val e₀.property
  -- Average over the coordinates `e₀.val.1, e₀.val.2` innermost.
  rw [← zpKCubeAvg_split_at_two_indices hij (fun y =>
      zpAVecIntegrand E f aVec y * P y)]
  -- `P` does not depend on those two coordinates.
  rw [show
    (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun y : Fin k → ZpCube p n =>
          (fun z => zpAVecIntegrand E f aVec z * P z)
            (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v)))) =
    (fun u =>
      zpCubeAvg (fun v =>
        zpKCubeAvg (fun y =>
          zpAVecIntegrand E f aVec
              (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) *
            P y))) from by
    funext u
    apply congrArg
    funext v
    apply congrArg
    funext y
    show zpAVecIntegrand E f aVec _ *
          P (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) =
        zpAVecIntegrand E f aVec _ * P y
    rw [hP_indep_j₀ (Function.update y e₀.val.1 u) v]
    rw [hP_indep_i₀ y u]]
  -- Move the `y`-average outside (twice).
  rw [show
    (fun u : ZpCube p n =>
      zpCubeAvg (fun v : ZpCube p n =>
        zpKCubeAvg (fun y : Fin k → ZpCube p n =>
          zpAVecIntegrand E f aVec
              (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) *
            P y))) =
    (fun u =>
      zpKCubeAvg (fun y =>
        zpCubeAvg (fun v =>
          zpAVecIntegrand E f aVec
              (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) *
            P y))) from by
    funext u
    rw [zpCubeAvg_zpKCubeAvg_comm
      (fun v y =>
        zpAVecIntegrand E f aVec
            (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) *
          P y)]]
  rw [zpCubeAvg_zpKCubeAvg_comm
    (fun u y =>
      zpCubeAvg (fun v =>
        zpAVecIntegrand E f aVec
            (Function.update (Function.update y e₀.val.1 u) e₀.val.2 v) *
          P y))]
  -- Factor the inner double average pointwise in `y`.
  apply congrArg
  funext y
  exact zp_inner_avg_factor_eq hE_no_self_loop hE_antisymm f aVec e₀ P y

/-! ### Modified coefficient vector + zpBlrK identification

For the induction, we identify `zpBlrK E f aVec e₀ y` with
`zpAVecIntegrand E f (aVecMod aVec e₀) y` for a modified coefficient
vector that zeroes out edges touching `e₀`'s endpoints.  This lets the
inductive step on a smaller matching apply directly. -/

/-- `aVecMod aVec e₀` zeros out edges in `↥E` that touch `e₀.val.1` or
`e₀.val.2`.  This includes `e₀` itself (since `e₀` touches both). -/
noncomputable def aVecMod {k : ℕ} {E : Finset (Fin k × Fin k)}
    (aVec : ↥E → ZMod p) (e₀ : ↥E) : ↥E → ZMod p :=
  fun e =>
    if e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
        e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2
    then 0
    else aVec e

/-- `aVecMod` is `aVec` on non-touching edges and 0 on touching edges. -/
lemma aVecMod_apply {k : ℕ} {E : Finset (Fin k × Fin k)}
    (aVec : ↥E → ZMod p) (e₀ : ↥E) (e : ↥E) :
    aVecMod aVec e₀ e =
      if e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
          e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2
      then 0
      else aVec e := rfl

/-- `aVecMod` is nonzero on `M.erase e₀.val` if `aVec` was nonzero on `M`
and `M` is an induced matching. -/
lemma aVecMod_nonzero_on_M_erase {k : ℕ} {E M : Finset (Fin k × Fin k)}
    (h_mat : InducedMatching E M) (aVec : ↥E → ZMod p) (e₀ : ↥E)
    (h_e₀_in_M : e₀.val ∈ M)
    (h_aVec_M : ∀ e : ↥E, e.val ∈ M → aVec e ≠ 0)
    (e : ↥E) (h_e_in_M_erase : e.val ∈ M.erase e₀.val) :
    aVecMod aVec e₀ e ≠ 0 := by
  rw [aVecMod_apply]
  have h_disjoint := zp_matching_erase_vertex_disjoint h_mat h_e₀_in_M
    h_e_in_M_erase
  -- `e` shares no endpoint with `e₀`.
  have h_no_touch : ¬(e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
      e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2) := by
    push Not
    exact ⟨h_disjoint.1, h_disjoint.2.2.1,
           h_disjoint.2.1, h_disjoint.2.2.2⟩
  rw [ite_eq_right h_no_touch]
  rw [Finset.mem_erase] at h_e_in_M_erase
  exact h_aVec_M e h_e_in_M_erase.2

/-- **Identification: `zpBlrK = zpAVecIntegrand` for the modified
coefficient vector.**

The Z_p BLR product factor `zpBlrK E f aVec e₀ y` (product over edges
in `E.attach.erase e₀` touching neither `e₀.val.1` nor `e₀.val.2`)
equals `zpAVecIntegrand E f (aVecMod aVec e₀) y`. -/
lemma zpBlrK_eq_zpAVecIntegrand_aVecMod {k n : ℕ}
    (E : Finset (Fin k × Fin k)) (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) (e₀ : ↥E) (y : Fin k → ZpCube p n) :
    zpBlrK E f aVec e₀ y = zpAVecIntegrand E f (aVecMod aVec e₀) y := by
  classical
  unfold zpBlrK zpAVecIntegrand
  -- Split `E.attach` into `{e₀}`, the other edges touching `e₀`, and the rest (the index set
  -- of `zpBlrK`). `aVecMod` vanishes on the first two parts, so their factors are 1.
  have h_e₀_factor :
      psi p (aVecMod aVec e₀ e₀ *
        (f (y e₀.val.1) + f (y e₀.val.2) -
          f (fun i => y e₀.val.1 i + y e₀.val.2 i))) = 1 := by
    rw [aVecMod_apply]
    have h_or : e₀.val.1 = e₀.val.1 ∨ e₀.val.2 = e₀.val.1 ∨
        e₀.val.1 = e₀.val.2 ∨ e₀.val.2 = e₀.val.2 := Or.inl rfl
    rw [ite_eq_left h_or, zero_mul, AddChar.map_zero_eq_one]
  rw [← Finset.mul_prod_erase E.attach _ (Finset.mem_attach E e₀)]
  rw [h_e₀_factor, one_mul]
  rw [← Finset.prod_filter_mul_prod_filter_not (E.attach.erase e₀)
    (fun e => e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
              e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2)]
  -- Touching edges: every factor is 1.
  rw [show (∏ e ∈ (E.attach.erase e₀).filter
        (fun e => e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
                  e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2),
      psi p (aVecMod aVec e₀ e *
        (f (y e.val.1) + f (y e.val.2) -
          f (fun i => y e.val.1 i + y e.val.2 i)))) = 1 from by
    refine Finset.prod_eq_one ?_
    intro e he_in
    rw [Finset.mem_filter] at he_in
    rw [aVecMod_apply, ite_eq_left he_in.2, zero_mul, AddChar.map_zero_eq_one]]
  rw [one_mul]
  -- Non-touching edges: the factors are those of `zpBlrK`.
  rw [show (E.attach.erase e₀).filter
        (fun e => ¬ (e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
                     e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2)) =
      (E.attach.erase e₀).filter
        (fun e => ¬ (e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1) ∧
                  ¬ (e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2)) from by
    apply Finset.filter_congr
    intro e _
    constructor
    · intro h
      push Not at h
      refine ⟨?_, ?_⟩
      · push Not; exact ⟨h.1, h.2.1⟩
      · push Not; exact ⟨h.2.2.1, h.2.2.2⟩
    · intro ⟨h1, h2⟩
      push Not at h1 h2
      push Not
      exact ⟨h1.1, h1.2, h2.1, h2.2⟩]
  refine Finset.prod_congr rfl ?_
  intro e he_in
  rw [Finset.mem_filter] at he_in
  have h_no_touch : ¬(e.val.1 = e₀.val.1 ∨ e.val.2 = e₀.val.1 ∨
      e.val.1 = e₀.val.2 ∨ e.val.2 = e₀.val.2) := by
    push Not
    push Not at he_in
    refine ⟨he_in.2.1.1, he_in.2.1.2, he_in.2.2.1, he_in.2.2.2⟩
  rw [aVecMod_apply, ite_eq_right h_no_touch]

/-! ### Z_p auxiliary-multiplier induction (Lemma 3.4 helper)

The induction with auxiliary multiplier `P`.  This is the Z_p analog of
the Boolean `abs_kCubeAvg_blr_prod_with_matching_aux_le_helper`. -/

/-- **Z_p Lemma 3.4 with auxiliary multiplier** (induction lemma).

For any matching size `nM`, induced matching `M ⊆ E` of size `nM`,
coefficient vector `aVec` nonzero on `M`, and auxiliary multiplier `P`
bounded by `c` and invariant under updates at `M`-vertices,
```
‖zpKCubeAvg [zpAVecIntegrand E f aVec · P]‖ ≤ d^nM · c.
```
-/
theorem zp_norm_zpKCubeAvg_aux_le_helper
    {k n_dim : ℕ} [NeZero p]
    (f : ZpCube p n_dim → ZMod p) (hf : RespectsExp f) {d : ℝ}
    (hd_nn : 0 ≤ d) (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d)
    (nM : ℕ) :
    ∀ (E : Finset (Fin k × Fin k))
      (_hE_nsl : ∀ e ∈ E, e.1 ≠ e.2)
      (_hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
      (M : Finset (Fin k × Fin k))
      (_h_mat : InducedMatching E M) (_h_card : M.card = nM)
      (aVec : ↥E → ZMod p)
      (_h_aVec_M : ∀ e : ↥E, e.val ∈ M → aVec e ≠ 0)
      (P : (Fin k → ZpCube p n_dim) → ℂ) (c : ℝ) (_hc_nn : 0 ≤ c)
      (_hP_bound : ∀ y, ‖P y‖ ≤ c)
      (_hP_indep_M : ∀ y u l, (∃ e ∈ M, l = e.1 ∨ l = e.2) →
          P (Function.update y l u) = P y),
    ‖zpKCubeAvg (fun y => zpAVecIntegrand E f aVec y * P y)‖ ≤ d ^ nM * c := by
  classical
  induction nM with
  | zero =>
    intro E hE_nsl hE_antisymm M h_mat h_card aVec h_aVec_M P c hc_nn hP_bound _
    -- Base case `M = ∅`.
    rw [pow_zero, one_mul]
    -- ‖zpKCubeAvg [F · P]‖ ≤ (1/N^k) · ∑_y ‖F y‖ · ‖P y‖ ≤ (1/N^k) · N^k · 1 · c = c.
    unfold zpKCubeAvg
    rw [norm_mul]
    have hcard_pos : 0 < Fintype.card (Fin k → ZpCube p n_dim) := Fintype.card_pos
    have hcard_real_pos :
        (0 : ℝ) < (Fintype.card (Fin k → ZpCube p n_dim) : ℝ) := by
      exact_mod_cast hcard_pos
    have h_norm_inv :
        ‖(1 / (Fintype.card (Fin k → ZpCube p n_dim) : ℂ))‖ =
          1 / (Fintype.card (Fin k → ZpCube p n_dim) : ℝ) := by
      rw [norm_div, norm_one, Complex.norm_natCast]
    rw [h_norm_inv]
    have h_term_bound : ∀ y : Fin k → ZpCube p n_dim,
        ‖zpAVecIntegrand E f aVec y * P y‖ ≤ c := by
      intro y
      rw [norm_mul]
      calc ‖zpAVecIntegrand E f aVec y‖ * ‖P y‖
          ≤ 1 * ‖P y‖ :=
            mul_le_mul_of_nonneg_right
              (norm_zpAVecIntegrand_le_one E f aVec y) (norm_nonneg _)
        _ ≤ 1 * c := mul_le_mul_of_nonneg_left (hP_bound y) zero_le_one
        _ = c := one_mul c
    have h_sum_bound :
        ‖∑ y : Fin k → ZpCube p n_dim,
          zpAVecIntegrand E f aVec y * P y‖ ≤
          ((Fintype.card (Fin k → ZpCube p n_dim) : ℝ)) * c := by
      refine (norm_sum_le _ _).trans ?_
      calc
        ∑ y : Fin k → ZpCube p n_dim,
            ‖zpAVecIntegrand E f aVec y * P y‖
            ≤ ∑ _y : Fin k → ZpCube p n_dim, c :=
              Finset.sum_le_sum (fun y _ => h_term_bound y)
        _ = (Fintype.card (Fin k → ZpCube p n_dim) : ℝ) * c := by
            rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    have h_outer :
        1 / (Fintype.card (Fin k → ZpCube p n_dim) : ℝ) *
          ‖∑ y : Fin k → ZpCube p n_dim,
            zpAVecIntegrand E f aVec y * P y‖ ≤
        1 / (Fintype.card (Fin k → ZpCube p n_dim) : ℝ) *
          ((Fintype.card (Fin k → ZpCube p n_dim) : ℝ) * c) :=
      mul_le_mul_of_nonneg_left h_sum_bound (by positivity)
    have h_simp :
        1 / (Fintype.card (Fin k → ZpCube p n_dim) : ℝ) *
          ((Fintype.card (Fin k → ZpCube p n_dim) : ℝ) * c) = c := by
      field_simp
    linarith
  | succ nM' ih =>
    intro E hE_nsl hE_antisymm M h_mat h_card aVec h_aVec_M P c hc_nn hP_bound
      hP_indep_M
    -- Inductive step: pick `e₀ ∈ M`.
    have hM_pos : 0 < M.card := by rw [h_card]; exact Nat.succ_pos _
    obtain ⟨e₀_pair, h_e₀_pair_mem⟩ := Finset.card_pos.mp hM_pos
    have h_e₀_in_E : e₀_pair ∈ E := h_mat.subset h_e₀_pair_mem
    let e₀ : ↥E := ⟨e₀_pair, h_e₀_in_E⟩
    have h_e₀_val_in_M : e₀.val ∈ M := h_e₀_pair_mem
    -- P invariant at e₀.val.1 and e₀.val.2.
    have hP_indep_i₀ : ∀ y u, P (Function.update y e₀.val.1 u) = P y :=
      fun y u => hP_indep_M y u e₀.val.1
        ⟨e₀.val, h_e₀_val_in_M, Or.inl rfl⟩
    have hP_indep_j₀ : ∀ y v, P (Function.update y e₀.val.2 v) = P y :=
      fun y v => hP_indep_M y v e₀.val.2
        ⟨e₀.val, h_e₀_val_in_M, Or.inr rfl⟩
    rw [zpKCubeAvg_blr_factor_reduce hE_nsl hE_antisymm f aVec e₀
      P hP_indep_i₀ hP_indep_j₀]
    -- `zpBlrK` is the integrand for the modified coefficients `aVecMod aVec e₀`.
    rw [show (fun y : Fin k → ZpCube p n_dim =>
          zpBlrK E f aVec e₀ y * P y *
            zpBlrThreeF E f aVec e₀ (aVec e₀) y) =
        (fun y =>
          zpAVecIntegrand E f (aVecMod aVec e₀) y *
            (P y * zpBlrThreeF E f aVec e₀ (aVec e₀) y)) from by
      funext y
      rw [zpBlrK_eq_zpAVecIntegrand_aVecMod]
      ring]
    -- `M' = M.erase e₀.val` has size `nM'`.
    set M' : Finset (Fin k × Fin k) := M.erase e₀.val with hM'_def
    have hM'_card : M'.card = nM' := by
      rw [hM'_def, Finset.card_erase_of_mem h_e₀_val_in_M, h_card]
      omega
    -- `M'` is an induced matching of `E`.
    have hM_eq_insert : M = insert e₀.val M' := by
      rw [hM'_def]
      exact (Finset.insert_erase h_e₀_val_in_M).symm
    have h_e₀_not_in_M' : e₀.val ∉ M' := Finset.notMem_erase _ _
    have h_mat_E_M' : InducedMatching E M' := by
      have hM_step_input : InducedMatching E (insert e₀.val M') := by
        rwa [← hM_eq_insert]
      refine ⟨?_, ?_, ?_⟩
      · intro e he_in_M'
        exact h_mat.subset (Finset.mem_of_mem_erase (hM'_def ▸ he_in_M'))
      · intro e he_in_M' e' he'_in_M' he_ne_e'
        exact h_mat.vertex_disjoint e
          (Finset.mem_of_mem_erase (hM'_def ▸ he_in_M')) e'
          (Finset.mem_of_mem_erase (hM'_def ▸ he'_in_M')) he_ne_e'
      · intro e he_in_E he_not_in_M'
        -- Induced condition for `M'`: an edge `e ∉ M'` cannot have both endpoints in
        -- `V_{M'}`.  If `e ∈ M` then `e = e₀.val`, excluded by vertex-disjointness of `M`;
        -- if `e ∉ M`, inducedness of `M` applies since `V_{M'} ⊆ V_M`.
        by_cases he_in_M : e ∈ M
        · -- `e ∈ M`: then `e = e₀.val`.
          have he_eq_e₀ : e = e₀.val := by
            by_contra h_ne
            apply he_not_in_M'
            rw [hM'_def, Finset.mem_erase]
            exact ⟨h_ne, he_in_M⟩
          intro ⟨⟨e1', he1'_in_M', he1_eq⟩, ⟨e2', he2'_in_M', he2_eq⟩⟩
          -- An endpoint of `e₀.val` would lie on an edge of `M'`, contradicting vertex-disjointness
          -- of `M`.
          have h_e1'_in_M : e1' ∈ M :=
            Finset.mem_of_mem_erase (hM'_def ▸ he1'_in_M')
          have h_e1'_ne_e₀ : e1' ≠ e₀.val :=
            (Finset.mem_erase.mp (hM'_def ▸ he1'_in_M')).1
          have h_vd1 := h_mat.vertex_disjoint e1' h_e1'_in_M e₀.val
            h_e₀_val_in_M h_e1'_ne_e₀
          rw [he_eq_e₀] at he1_eq
          rcases he1_eq with h | h
          · exact h_vd1.1 h.symm
          · exact h_vd1.2.2.1 h.symm
        · -- `e ∉ M`: inducedness of `M`, since `V_{M'} ⊆ V_M`.
          intro ⟨⟨e1', he1'_in_M', he1_eq⟩, ⟨e2', he2'_in_M', he2_eq⟩⟩
          exact h_mat.induced e he_in_E he_in_M
            ⟨⟨e1', Finset.mem_of_mem_erase (hM'_def ▸ he1'_in_M'), he1_eq⟩,
             ⟨e2', Finset.mem_of_mem_erase (hM'_def ▸ he2'_in_M'), he2_eq⟩⟩
    -- aVecMod is nonzero on M'.
    have h_aVecMod_M' : ∀ e : ↥E, e.val ∈ M' →
        aVecMod aVec e₀ e ≠ 0 := fun e h =>
      aVecMod_nonzero_on_M_erase h_mat aVec e₀ h_e₀_val_in_M h_aVec_M e
        (hM'_def ▸ h)
    -- New multiplier `P' = P · zpBlrThreeF`.
    set P_new : (Fin k → ZpCube p n_dim) → ℂ :=
      fun y => P y * zpBlrThreeF E f aVec e₀ (aVec e₀) y with hP_new_def
    have h_a_ne : aVec e₀ ≠ 0 := h_aVec_M e₀ h_e₀_val_in_M
    have hP_new_bound : ∀ y, ‖P_new y‖ ≤ c * d := by
      intro y
      rw [hP_new_def, norm_mul]
      exact mul_le_mul (hP_bound y)
        (norm_zpBlrThreeF_le E f hf hd_nn hf_dist aVec e₀ h_a_ne y)
        (norm_nonneg _) hc_nn
    -- P_new is invariant under updates at M'-vertices.
    have hP_new_indep_M' : ∀ y u l,
        (∃ e ∈ M', l = e.1 ∨ l = e.2) →
        P_new (Function.update y l u) = P_new y := by
      intro y u l hl_M'
      show P (Function.update y l u) *
          zpBlrThreeF E f aVec e₀ (aVec e₀) (Function.update y l u) =
        P y * zpBlrThreeF E f aVec e₀ (aVec e₀) y
      have h_P : P (Function.update y l u) = P y := by
        apply hP_indep_M y u l
        obtain ⟨e, he_in_M', he_eq⟩ := hl_M'
        have he_in_M : e ∈ M :=
          Finset.mem_of_mem_erase (hM'_def ▸ he_in_M')
        exact ⟨e, he_in_M, he_eq⟩
      have h_TF : zpBlrThreeF E f aVec e₀ (aVec e₀) (Function.update y l u) =
          zpBlrThreeF E f aVec e₀ (aVec e₀) y :=
        zpBlrThreeF_independent_of_y_at_M_erased h_mat f aVec e₀
          h_e₀_val_in_M (aVec e₀) (hM'_def ▸ hl_M') y u
      rw [h_P, h_TF]
    -- Induction hypothesis for `(M', aVecMod aVec e₀, P', c · d)`.
    have hcd_nn : 0 ≤ c * d := mul_nonneg hc_nn hd_nn
    have ih_bound := ih E hE_nsl hE_antisymm M' h_mat_E_M' hM'_card
      (aVecMod aVec e₀) h_aVecMod_M' P_new (c * d) hcd_nn
      hP_new_bound hP_new_indep_M'
    -- `d^{nM'} · (c · d) = d^{nM'+1} · c`.
    show ‖zpKCubeAvg (fun y =>
            zpAVecIntegrand E f (aVecMod aVec e₀) y * P_new y)‖ ≤
        d ^ (nM' + 1) * c
    have h_arith : d ^ nM' * (c * d) = d ^ (nM' + 1) * c := by ring
    linarith [ih_bound]

/-! ### Z_p Lemma 3.4 — induced matching bound

The Boolean Lemma 3.4 gives `|kCubeAvg [∏ S t_e]| ≤ d^|M|` when `S`
contains an induced matching `M`.  The Z_p analog gives
`‖zpKCubeAvg [∏ S ψ(aVec e · h_e)]‖ ≤ d^|M|`.

The proof is by strong induction on `|M|` using
`zp_norm_zpKCubeAvg_le_of_factor` at each step, with an auxiliary
multiplier `P` for the inductive structure (mirrors the Boolean
`abs_kCubeAvg_blr_prod_with_matching_aux_le_helper`).

The auxiliary-multiplier induction is proved above; the theorem below
specializes it to `P = 1`, under the stated matching, coefficient, and
`RespectsExp` hypotheses. -/

/-- **Z_p Lemma 3.4 (size-0 base case).**  Trivial bound `d^0 = 1` from
pointwise unit-modulus. -/
theorem zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_matching_zero
    {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p)
    (aVec : ↥E → ZMod p) :
    ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ (1 : ℝ) :=
  norm_zpKCubeAvg_zpAVecIntegrand_le_one E f aVec

/-- **Z_p Lemma 3.4 (size-1 case).**  When `M` has a single edge with
non-zero coefficient, the bound `d^1 = d` follows from Z_p Lemma 3.1
(the multi-edge integrand bound for a non-zero `aVec`). -/
theorem zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_matching_one
    {k n : ℕ} [NeZero p]
    {E : Finset (Fin k × Fin k)}
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ}
    (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d)
    (aVec : ↥E → ZMod p) (hNeZero : aVec ≠ 0) :
    ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d :=
  zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_respectsExp
    E hE_no_self_loop hE_antisymm f hf hf_dist aVec hNeZero

/-- **Z_p Lemma 3.4.**  Multi-variable bound for an induced matching of
size `|M|`.  The bound `d^|M|` strictly improves the Z_p Theorem 3.2
bound `d` when `|M| ≥ 1`.

Mirrors the Boolean `abs_kCubeAvg_blr_prod_with_matching_le`.  Proven
by `zp_norm_zpKCubeAvg_aux_le_helper` (the auxiliary-multiplier
induction) specialized to `P = 1`. -/
theorem zp_norm_zpKCubeAvg_zpAVecIntegrand_le_of_matching
    {k n : ℕ} [NeZero p]
    {E : Finset (Fin k × Fin k)}
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (M : Finset (Fin k × Fin k))
    (h_mat : InducedMatching E M)
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ}
    (hd_nn : 0 ≤ d) (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d)
    (aVec : ↥E → ZMod p)
    (h_aVec_M : ∀ e : ↥E, e.val ∈ M → aVec e ≠ 0) :
    ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d ^ M.card := by
  -- The helper with `P ≡ 1` and `c = 1`.
  have h_helper := zp_norm_zpKCubeAvg_aux_le_helper f hf hd_nn hf_dist
    M.card E hE_no_self_loop hE_antisymm M h_mat rfl aVec h_aVec_M
    (fun _ => (1 : ℂ)) 1 zero_le_one
    (fun _ => by rw [norm_one])
    (fun _ _ _ _ => rfl)
  have h_eq : (fun y : Fin k → ZpCube p n =>
      zpAVecIntegrand E f aVec y * (1 : ℂ)) =
      zpAVecIntegrand E f aVec := by
    funext y; ring
  rw [h_eq] at h_helper
  linarith

/-! ### Z_p Lemma 3.6 — abstract form

The Boolean union-of-matchings bound has the form
`exp(-tr/8) + d^{r/4}` and is derived via Chernoff-style counting of
matching-poor subsets.  For Z_p, the analogous combinatorics is more
delicate because each subset `S` corresponds to `(p-1)^|S|` non-zero
coefficient vectors `aVec`.

We give an *abstract* form: provided every non-zero coefficient
vector satisfies the matching bound (i.e., is "matching-rich"), the
graph-test acceptance is bounded by `(1/p)^|E| + d^m`.  This is the
natural Z_p generalization of the trivial Boolean bound.

A Chernoff-style refinement (with `d^m + count(matching-poor)·(1/p)^|E|`)
would need a Z_p analog of `chernoff_subset_count_le` and is not formalized here.
-/

/-- **Z_p Lemma 3.6 (abstract form).**  If every non-zero
coefficient vector is "matching-rich" (i.e., satisfies the matching
bound `‖kCubeAvg‖ ≤ d^m`), then `‖zpGraphTestAcceptance E f‖ ≤
(1/p)^|E| + d^m`.

No counting of matching-poor coefficient vectors is involved: the per-`aVec` matching bound
is a hypothesis. -/
theorem zpGraphTestAcceptance_le_when_all_matching_rich
    {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (f : ZpCube p n → ZMod p) {d : ℝ}
    (hd_nn : 0 ≤ d) (hd_le_one : d ≤ 1)
    (m : ℕ)
    (h_matching_rich : ∀ aVec : ↥E → ZMod p, aVec ≠ 0 →
      ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d ^ m) :
    ‖zpGraphTestAcceptance E f‖ ≤ (1 / (p : ℝ)) ^ E.card + d ^ m := by
  classical
  have hp_pos : 0 < p := Nat.pos_of_neZero p
  have hp_real_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp_pos
  have hp_ne : ((p : ℂ)) ≠ 0 := by exact_mod_cast hp_pos.ne'
  -- Step 1: expand the acceptance probability as a sum over coefficient vectors.
  rw [zpGraphTestAcceptance_eq_aVec_sum E f]
  -- Step 2: separate the `aVec = 0` term.
  have h_zero_mem : (0 : ↥E → ZMod p) ∈ (Finset.univ : Finset (↥E → ZMod p)) :=
    Finset.mem_univ _
  rw [← Finset.add_sum_erase (Finset.univ : Finset (↥E → ZMod p))
      (fun aVec => zpKCubeAvg (zpAVecIntegrand E f aVec)) h_zero_mem]
  rw [← Finset.sdiff_singleton_eq_erase]
  rw [zpKCubeAvg_zpAVecIntegrand_zero E f]
  rw [norm_mul]
  have h_norm_pow :
      ‖((1 : ℂ) / (Fintype.card (ZMod p) : ℂ)) ^ E.card‖ =
        (1 / (p : ℝ)) ^ E.card := by
    rw [norm_pow, norm_div, norm_one, Complex.norm_natCast, ZMod.card]
  rw [h_norm_pow]
  -- Step 3: triangle inequality; each nonzero `aVec` contributes at most `d^m`.
  have h_d_pow_nn : 0 ≤ d ^ m := pow_nonneg hd_nn m
  have h_d_pow_le_one : d ^ m ≤ 1 := pow_le_one₀ hd_nn hd_le_one
  -- There are `p^|E| - 1` nonzero coefficient vectors.
  have h_card_sdiff_real :
      (((Finset.univ : Finset (↥E → ZMod p)) \
        {(0 : ↥E → ZMod p)}).card : ℝ) =
        ((p : ℝ) ^ E.card - 1) := by
    have h_card_univ :
        (Finset.univ : Finset (↥E → ZMod p)).card = p ^ E.card := by
      rw [Finset.card_univ, Fintype.card_fun, ZMod.card, Fintype.card_coe]
    have h_card_sdiff_nat :
        ((Finset.univ : Finset (↥E → ZMod p)) \ {(0 : ↥E → ZMod p)}).card =
          (Finset.univ : Finset (↥E → ZMod p)).card - 1 := by
      rw [Finset.card_univ_sdiff, Finset.card_singleton, Finset.card_univ]
    have hp_pow_pos : 1 ≤ p ^ E.card := Nat.one_le_iff_ne_zero.mpr
      (pow_ne_zero _ hp_pos.ne')
    rw [h_card_sdiff_nat, h_card_univ, Nat.cast_sub hp_pow_pos]
    push_cast
    ring
  have h_sum_norm :
      ‖∑ aVec ∈ ((Finset.univ : Finset (↥E → ZMod p)) \
          {(0 : ↥E → ZMod p)}),
          zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤
        ((p : ℝ) ^ E.card - 1) * d ^ m := by
    refine (norm_sum_le _ _).trans ?_
    have h_bound : ∀ aVec ∈
        ((Finset.univ : Finset (↥E → ZMod p)) \ {(0 : ↥E → ZMod p)}),
        ‖zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤ d ^ m := by
      intro aVec hMem
      rw [Finset.mem_sdiff, Finset.mem_singleton] at hMem
      exact h_matching_rich aVec hMem.2
    refine (Finset.sum_le_sum h_bound).trans_eq ?_
    rw [Finset.sum_const, nsmul_eq_mul, h_card_sdiff_real]
  have h_one_plus_sum :
      ‖(1 : ℂ) +
          ∑ aVec ∈ ((Finset.univ : Finset (↥E → ZMod p)) \
            {(0 : ↥E → ZMod p)}),
            zpKCubeAvg (zpAVecIntegrand E f aVec)‖ ≤
        1 + ((p : ℝ) ^ E.card - 1) * d ^ m := by
    have h_tri := norm_add_le (1 : ℂ)
      (∑ aVec ∈ ((Finset.univ : Finset (↥E → ZMod p)) \
        {(0 : ↥E → ZMod p)}),
        zpKCubeAvg (zpAVecIntegrand E f aVec))
    rw [norm_one] at h_tri
    linarith
  refine (mul_le_mul_of_nonneg_left h_one_plus_sum (by positivity)).trans ?_
  -- Final algebra: (1/p)^|E| · (1 + (p^|E| - 1) · d^m) ≤ (1/p)^|E| + d^m.
  have h_pow_le_one : (1 / (p : ℝ)) ^ E.card ≤ 1 := by
    apply pow_le_one₀ (by positivity)
    rw [div_le_one hp_real_pos]
    have : (1 : ℝ) ≤ (p : ℝ) := by
      have := Nat.Prime.one_lt (Fact.out : Nat.Prime p); exact_mod_cast this.le
    linarith
  have h_pow_inv :
      (1 / (p : ℝ)) ^ E.card * ((p : ℝ) ^ E.card - 1) =
        1 - (1 / (p : ℝ)) ^ E.card := by
    have h_mul_pow :
        (1 / (p : ℝ)) ^ E.card * ((p : ℝ)) ^ E.card = 1 := by
      rw [← mul_pow]
      rw [show (1 / (p : ℝ)) * ((p : ℝ)) = 1 from by field_simp]
      rw [one_pow]
    linarith [h_mul_pow]
  calc
    (1 / (p : ℝ)) ^ E.card * (1 + ((p : ℝ) ^ E.card - 1) * d ^ m)
        = (1 / (p : ℝ)) ^ E.card +
            (1 / (p : ℝ)) ^ E.card * (((p : ℝ) ^ E.card - 1) * d ^ m) := by ring
    _ = (1 / (p : ℝ)) ^ E.card +
            (1 - (1 / (p : ℝ)) ^ E.card) * d ^ m := by
          rw [← mul_assoc, h_pow_inv]
    _ ≤ (1 / (p : ℝ)) ^ E.card + 1 * d ^ m := by
          have h_factor_nn : 0 ≤ (1 - (1 / (p : ℝ)) ^ E.card) := by linarith
          nlinarith
    _ = (1 / (p : ℝ)) ^ E.card + d ^ m := by ring

/-! ### Z_p Theorem 3.8 — basic form

The paper's Theorem 3.8 combines the Z_p Theorem 3.2 bound `(1/p)^|E| + d` with the
matching-improved bound `exp(-tr/8) + d^{r/4}` of Lemma 3.6 on the complete graph `K_k`, with
`r = k^{1-o(1)}` and `t = k/3` coming from Ruzsa–Szemerédi (Theorem 3.7).  Only the basic
bound is stated here. -/

/-- **Z_p Theorem 3.8** (basic form via Theorem 3.2 Z_p).

For an antisymmetric, self-loop-free graph `E` and `f` respecting exponentiation with
`‖linFhat f α‖ ≤ d` for all `α`, the graph-test acceptance norm is bounded by the basic Z_p
Theorem 3.2 bound `(1/p)^|E| + d`. -/
theorem zpGraphTestAcceptance_le_basic
    {k n : ℕ} [NeZero p]
    (E : Finset (Fin k × Fin k))
    (hE_no_self_loop : ∀ e ∈ E, e.1 ≠ e.2)
    (hE_antisymm : ∀ e ∈ E, (e.2, e.1) ∉ E)
    (f : ZpCube p n → ZMod p)
    (hf : RespectsExp f) {d : ℝ} (hd_nn : 0 ≤ d)
    (hf_dist : ∀ α, ‖linFhat f α‖ ≤ d) :
    ‖zpGraphTestAcceptance E f‖ ≤ (1 / (p : ℝ)) ^ E.card + d :=
  zpGraphTestAcceptance_le E hE_no_self_loop hE_antisymm f hf hd_nn hf_dist

end

end ZpImprovedAnalysis
end
end PCP.HastadWigderson
