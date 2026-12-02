import Slice.Harmonic.Extension.DegreeBound

/-!
# Uniqueness of multilinear interpolation

Two multilinear functions on `ℝ^n` that agree on `{0,1}^n` agree everywhere
(`multilinear_eq_of_agree_on_bool`). Consequences for the harmonic extension `harmonicExtension`:
its interpolating polynomial is harmonic, has degree at most `d` when `f` has no spectral
component above `d`, and depends injectively on `f`.
-/

open Slice.MultilinearPoly
open Finset

namespace Slice

open scoped BigOperators

noncomputable section

/-! ### `Fin.snoc` and `Function.update` -/

/-- `Fin.snoc` commutes with `Function.update` at `castSucc` coordinates. -/
lemma snoc_update_castSucc {m : ℕ} (y : Fin m → ℝ) (c : ℝ) (i : Fin m) (v : ℝ) :
    Fin.snoc (Function.update y i v) c =
    Function.update (Fin.snoc y c : Fin (m + 1) → ℝ) (Fin.castSucc i) v := by
  ext j
  by_cases hj : j = Fin.castSucc i
  · -- Case: j = castSucc i
    subst hj
    simp only [Function.update_self, Fin.snoc_castSucc]
  · -- Case: j ≠ castSucc i
    rw [Function.update_of_ne hj]
    by_cases hjlt : j.val < m
    · -- j.val < m, so j = castSucc (castLT j _)
      have hjeq : j = Fin.castSucc (Fin.castLT j hjlt) := (Fin.castSucc_castLT j hjlt).symm
      rw [hjeq, Fin.snoc_castSucc, Fin.snoc_castSucc]
      have hne : Fin.castLT j hjlt ≠ i := by
        intro heq
        apply hj
        rw [hjeq, heq]
      rw [Function.update_of_ne hne]
    · -- j.val ≥ m, so j = last m
      have hjlast : j = Fin.last m := by
        ext
        simp only [Fin.val_last]
        have hlt : j.val < m + 1 := j.isLt
        omega
      rw [hjlast, Fin.snoc_last, Fin.snoc_last]

/-- Fixing the last coordinate of a multilinear function to `c` gives a multilinear function of the
first `m` coordinates. -/
lemma IsMultilinearFn_comp_snoc {m : ℕ} (F : (Fin (m + 1) → ℝ) → ℝ)
    (hF : IsMultilinearFn F) (c : ℝ) :
    IsMultilinearFn (fun y : Fin m → ℝ => F (Fin.snoc y c)) := by
  intro i y t
  simp only [snoc_update_castSucc]
  exact hF (Fin.castSucc i) (Fin.snoc y c) t

/-- `Function.update` at the last coordinate equals `Fin.snoc` of `Fin.init`. -/
lemma update_last_eq_snoc_init {m : ℕ} (x : Fin (m + 1) → ℝ) (c : ℝ) :
    Function.update x (Fin.last m) c = Fin.snoc (Fin.init x) c := by
  funext j
  by_cases hj : j = Fin.last m
  · subst hj
    rw [Function.update_self, Fin.snoc_last]
  · rw [Function.update_of_ne hj]
    have hlt : j.val < m := Fin.lt_last_iff_ne_last.mpr hj
    rw [show j = Fin.castSucc (j.castLT hlt) from (Fin.castSucc_castLT j hlt).symm]
    rw [Fin.snoc_castSucc, Fin.init]

/-- Two multilinear functions that agree on `{0,1}^n` agree everywhere.

The proof is by induction on `n`:
- `n = 0`: there is only one input.
- `n + 1`: by multilinearity, `G(x) = (1-x_n) G(x[n:=0]) + x_n G(x[n:=1])`. The restrictions to
  `x_n = 0` and `x_n = 1` are multilinear in `n` variables and agree on Boolean vectors, so by
  the induction hypothesis they agree everywhere. -/
lemma multilinear_eq_of_agree_on_bool : ∀ (n : ℕ) (F G : (Fin n → ℝ) → ℝ),
    IsMultilinearFn F → IsMultilinearFn G →
    (∀ x : Fin n → Bool, F (fun i => if x i then 1 else 0) = G (fun i => if x i then 1 else 0)) →
    ∀ x : Fin n → ℝ, F x = G x := by
  intro n
  induction n with
  | zero =>
    intro F G _ _ hagree x
    -- For n = 0, there's only one input: the empty function.
    have hFG : F = G := by
      ext y
      have heq : y = fun i => if (fun _ : Fin 0 => true) i then (1 : ℝ) else 0 := by
        ext i; exact Fin.elim0 i
      rw [heq]; exact hagree (fun _ => true)
    exact congrFun hFG x
  | succ m ih =>
    intro F G hF hG hagree x
    -- Use multilinearity at the last coordinate
    let lastCoord := Fin.last m
    have hF_decomp := hF lastCoord x (x lastCoord)
    have hG_decomp := hG lastCoord x (x lastCoord)
    have hx_last : Function.update x lastCoord (x lastCoord) = x := Function.update_eq_self _ _
    have hF' : F x = (1 - x lastCoord) * F (Function.update x lastCoord 0) +
                     x lastCoord * F (Function.update x lastCoord 1) := by
      simpa [hx_last] using hF_decomp
    have hG' : G x = (1 - x lastCoord) * G (Function.update x lastCoord 0) +
                     x lastCoord * G (Function.update x lastCoord 1) := by
      simpa [hx_last] using hG_decomp
    -- Restrictions to `x_n = 0` and `x_n = 1`
    let F₀ : (Fin m → ℝ) → ℝ := fun y => F (Fin.snoc y 0)
    let G₀ : (Fin m → ℝ) → ℝ := fun y => G (Fin.snoc y 0)
    let F₁ : (Fin m → ℝ) → ℝ := fun y => F (Fin.snoc y 1)
    let G₁ : (Fin m → ℝ) → ℝ := fun y => G (Fin.snoc y 1)
    -- The restrictions are multilinear
    have hF₀_multi : IsMultilinearFn F₀ := IsMultilinearFn_comp_snoc F hF 0
    have hG₀_multi : IsMultilinearFn G₀ := IsMultilinearFn_comp_snoc G hG 0
    have hF₁_multi : IsMultilinearFn F₁ := IsMultilinearFn_comp_snoc F hF 1
    have hG₁_multi : IsMultilinearFn G₁ := IsMultilinearFn_comp_snoc G hG 1
    -- They agree on Boolean vectors
    have hagree₀ : ∀ y : Fin m → Bool, F₀ (fun i => if y i then 1 else 0) =
                                        G₀ (fun i => if y i then 1 else 0) := by
      intro y
      let yext : Fin (m + 1) → Bool := Fin.snoc y false
      have heq : (fun j : Fin (m + 1) => if yext j then (1 : ℝ) else 0) =
                 Fin.snoc (fun i => if y i then (1 : ℝ) else 0) 0 := by
        funext j
        by_cases hjlast : j = Fin.last m
        · subst hjlast; simp only [yext, Fin.snoc_last, Bool.false_eq_true, ↓reduceIte]
        · have hlt : j.val < m := Fin.lt_last_iff_ne_last.mpr hjlast
          rw [show j = Fin.castSucc (j.castLT hlt) from (Fin.castSucc_castLT j hlt).symm]
          simp only [yext, Fin.snoc_castSucc]
      simp only [F₀, G₀, ← heq]
      exact hagree yext
    have hagree₁ : ∀ y : Fin m → Bool, F₁ (fun i => if y i then 1 else 0) =
                                        G₁ (fun i => if y i then 1 else 0) := by
      intro y
      let yext : Fin (m + 1) → Bool := Fin.snoc y true
      have heq : (fun j : Fin (m + 1) => if yext j then (1 : ℝ) else 0) =
                 Fin.snoc (fun i => if y i then (1 : ℝ) else 0) 1 := by
        funext j
        by_cases hjlast : j = Fin.last m
        · subst hjlast; simp only [yext, Fin.snoc_last, ↓reduceIte]
        · have hlt : j.val < m := Fin.lt_last_iff_ne_last.mpr hjlast
          rw [show j = Fin.castSucc (j.castLT hlt) from (Fin.castSucc_castLT j hlt).symm]
          simp only [yext, Fin.snoc_castSucc]
      simp only [F₁, G₁, ← heq]
      exact hagree yext
    -- Apply IH
    have h0 : F (Function.update x lastCoord 0) = G (Function.update x lastCoord 0) := by
      rw [update_last_eq_snoc_init]
      exact ih F₀ G₀ hF₀_multi hG₀_multi hagree₀ (Fin.init x)
    have h1 : F (Function.update x lastCoord 1) = G (Function.update x lastCoord 1) := by
      rw [update_last_eq_snoc_init]
      exact ih F₁ G₁ hF₁_multi hG₁_multi hagree₁ (Fin.init x)
    calc F x = (1 - x lastCoord) * F (Function.update x lastCoord 0) +
              x lastCoord * F (Function.update x lastCoord 1) := hF'
    _ = (1 - x lastCoord) * G (Function.update x lastCoord 0) +
        x lastCoord * G (Function.update x lastCoord 1) := by rw [h0, h1]
    _ = G x := hG'.symm

/-- For a multilinear function `F`, `(toMultilinearPoly F).eval` agrees with `F` everywhere, by
`multilinear_eq_of_agree_on_bool`. -/
lemma toMultilinearPoly_eval_eq_of_multilinear {F : (Fin n → ℝ) → ℝ}
    (hF : IsMultilinearFn F) (x : Fin n → ℝ) :
    (toMultilinearPoly F).eval x = F x := by
  apply multilinear_eq_of_agree_on_bool n
  · exact fun i y t => MultilinearPoly.eval_update (toMultilinearPoly F) y i t
  · exact hF
  · intro b
    exact toMultilinearPoly_eval_bool F b

/-- For `0 < r < n`, the map `f ↦ toMultilinearPoly (harmonicExtension f)` on functions on the slice
`Slice n r` is injective: the polynomial evaluates to the harmonic extension everywhere, and
`harmonicExtension` is injective (`harmonicExtension_injective`). -/
lemma toMultilinearPoly_harmonicExtension_injective (hr : 0 < r) (hrn : r < n) :
    Function.Injective (fun f : Slice n r → ℝ => toMultilinearPoly (harmonicExtension f)) := by
  intro f g h
  have hf_multi : IsMultilinearFn (harmonicExtension f) :=
    fun i x t => (harmonicExtension_spec f).multilinear i x t
  have hg_multi : IsMultilinearFn (harmonicExtension g) :=
    fun i x t => (harmonicExtension_spec g).multilinear i x t
  have hf_eval : ∀ x, (toMultilinearPoly (harmonicExtension f)).eval x = harmonicExtension f x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear hf_multi x
  have hg_eval : ∀ x, (toMultilinearPoly (harmonicExtension g)).eval x = harmonicExtension g x :=
    fun x => toMultilinearPoly_eval_eq_of_multilinear hg_multi x
  have h_poly_eq : ∀ x, (toMultilinearPoly (harmonicExtension f)).eval x =
                        (toMultilinearPoly (harmonicExtension g)).eval x := by
    intro x
    simp only [h]
  have h_harm_eq : harmonicExtension f = harmonicExtension g := by
    funext x
    rw [← hf_eval x, ← hg_eval x]
    exact h_poly_eq x
  exact harmonicExtension_injective hr hrn h_harm_eq

/-- The interpolating polynomial of the harmonic extension of `f` lies in the harmonic
submodule. -/
lemma harmonicExtension_mem_harmonicSubmodule [DecidableEq (Fin n)]
    (f : Slice n r → ℝ) :
    toMultilinearPoly (harmonicExtension f) ∈ harmonicSubmodule n := by
  set F := harmonicExtension f with hF_def
  set p := toMultilinearPoly F with hp_def
  -- F is multilinear and harmonic
  have hF_multi : IsMultilinearFn F := fun i x t => (harmonicExtension_spec f).multilinear i x t
  have hF_harm : IsHarmonicFn F := fun x => (harmonicExtension_spec f).harmonic x
  simp only [harmonicSubmodule, LinearMap.mem_ker]
  -- It suffices to check that `(harmonicOp p).eval` vanishes on indicator vectors.
  apply MultilinearPoly.eq_zero_of_eval_indicatorVec_zero
  intro S
  rw [harmonicOp_eval]
  have hp_eq : ∀ x, p.eval x = F x := fun x => toMultilinearPoly_eval_eq_of_multilinear hF_multi x
  simp only [hp_eq]
  -- Harmonicity of `F` at `1_S`
  exact hF_harm (indicatorVec S)

/-- If `f` has no spectral component above degree `d` (and `d ≤ harmonicExtensionDegree f`),
the interpolating polynomial of its harmonic extension lies in
`harmonicSubmodule n ⊓ degreeLeSubmodule n d`. -/
lemma harmonicExtension_mem_intersection
    (f : Slice n r → ℝ)
    (d : ℕ) (hd : d ≤ harmonicExtensionDegree f)
    (hdeg : ∀ s : ℕ, d < s → degreeProj s f = 0) :
    toMultilinearPoly (harmonicExtension f) ∈
      harmonicSubmodule n ⊓ degreeLeSubmodule n d := by
  refine Submodule.mem_inf.mpr ⟨harmonicExtension_mem_harmonicSubmodule f, ?_⟩
  exact harmonicExtension_hasDegreeAtMost f d hd hdeg

end
end Slice
