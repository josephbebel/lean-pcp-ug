import Expanders.ZigZag.Product
import Expanders.ZigZag.TensorSpectral

/-!
# The tensor (categorical) product of rotation graphs (RVW §2.3)

This file defines the tensor product of rotation graphs used in the expander recursion of
Reingold, Vadhan and Wigderson (RVW, "Entropy waves, the zig-zag graph product, and new
constant-degree expanders") and bounds its second eigenvalue.

Given a `Dg`-regular graph `G` on `V` and a `Dh`-regular graph `H` on `W`, their
**tensor product** `G ⊗ H` is the `(Dg·Dh)`-regular graph on `V × W` whose random
walk takes one step in *both* coordinates independently.  In rotation-map form,
`Rot_{G⊗H}((v,w),(i,j)) = ((v',w'),(i',j'))` where `(v',i') = Rot_G(v,i)` and
`(w',j') = Rot_H(w,j)`.

## Main results

* `tensorGraph G H` : the tensor-product `RotationGraph (V × W) (Dg * Dh)`;
* `normalizedOp_tensorGraph` : the operator identity
  `(M_{G⊗H} f)(v,w) = (1/Dg) ∑_i (1/Dh) ∑_j f((Rot_G(v,i)).1, (Rot_H(w,j)).1)`;
* `lambda2_tensorGraph_le` : the second-eigenvalue bound
  `λ(G ⊗ H) ≤ max (λ G) (λ H)` (RVW §2.3; their proof shows equality).

The eigenvalue bound does not use the spectrum of `M_G ⊗ M_H`.  The operator factors as
`cloudOp G ∘ liftB (M_H)` (`M_G` in the first coordinate after `M_H` in the second).  For
`x ⟂ 𝟙`, the part of `M x` parallel to the `W`-fibers is `cloudOp G` applied to the parallel
part of `x`, contracted by `λ(G)`; the perpendicular part is contracted by `λ(H)`, since
`liftB (M_H)` contracts it and `cloudOp G` is a contraction.  Pythagoras then gives
`‖M x‖ ≤ max (λ G) (λ H) · ‖x‖`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

variable {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]

/-! ### The tensor-product rotation graph -/

/-- The tensor-product rotation map in pair coordinates, on vertices `V × W` with edge
labels `Fin Dg × Fin Dh`.  `((v,w),(i,j)) ↦ ((v',w'),(i',j'))` where
`(v',i') = Rot_G(v,i)` and `(w',j') = Rot_H(w,j)`: one independent step in each
coordinate. -/
noncomputable def tensorRotPair {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) :
    (V × W) × (Fin Dg × Fin Dh) → (V × W) × (Fin Dg × Fin Dh) :=
  fun p =>
    let v := p.1.1
    let w := p.1.2
    let i := p.2.1
    let j := p.2.2
    let r := G.rot (v, i)
    let s := H.rot (w, j)
    ((r.1, s.1), (r.2, s.2))

/-- The tensor-product rotation map is an involution (componentwise from the
involutivity of `Rot_G` and `Rot_H`). -/
lemma tensorRotPair_involutive {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) :
    Function.Involutive (tensorRotPair G H) := by
  intro p
  obtain ⟨⟨v, w⟩, i, j⟩ := p
  obtain ⟨v', i', e1⟩ : ∃ v' i', G.rot (v, i) = (v', i') := ⟨_, _, rfl⟩
  obtain ⟨w', j', e2⟩ : ∃ w' j', H.rot (w, j) = (w', j') := ⟨_, _, rfl⟩
  have inv1 : G.rot (v', i') = (v, i) := by
    have := G.rot_involutive (v, i); rwa [e1] at this
  have inv2 : H.rot (w', j') = (w, j) := by
    have := H.rot_involutive (w, j); rwa [e2] at this
  simp only [tensorRotPair, e1, e2, inv1, inv2]

/-- **The tensor product `G ⊗ H`** (RVW §2.3): a `(Dg·Dh)`-regular `RotationGraph` on
`V × W`, obtained by transporting `tensorRotPair` along `finProdFinEquiv`. -/
noncomputable def tensorGraph {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) :
    RotationGraph (V × W) (Dg * Dh) where
  rot := fun p =>
    let e := (Equiv.refl (V × W)).prodCongr finProdFinEquiv
    e (tensorRotPair G H (e.symm p))
  rot_involutive :=
    involutive_conj ((Equiv.refl (V × W)).prodCongr finProdFinEquiv)
      (tensorRotPair_involutive G H)

omit [DecidableEq V] [DecidableEq W] in
/-- The number of vertices of the tensor product is `|V| · |W|`; the degree `Dg·Dh`
is recorded in the type. -/
lemma tensorGraph_card :
    Fintype.card (V × W) = Fintype.card V * Fintype.card W := by
  simp [Fintype.card_prod]

/-- The first (vertex) component of the tensor rotation, expressed in terms of `G, H`. -/
lemma tensorGraph_rot_fst {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) (v : V) (w : W) (m : Fin (Dg * Dh)) :
    ((tensorGraph G H).rot ((v, w), m)).1
      = ((G.rot (v, (finProdFinEquiv.symm m).1)).1,
         (H.rot (w, (finProdFinEquiv.symm m).2)).1) := by
  rfl

/-! ### The operator identity

`M_{G⊗H}` acts coordinatewise:
`(M_{G⊗H} f)(v,w) = (1/Dg) ∑_i (1/Dh) ∑_j f((Rot_G(v,i)).1, (Rot_H(w,j)).1)`. -/

/-- **Operator identity for the tensor product.** The normalized adjacency operator of
`G ⊗ H` applies `M_G` in the first coordinate and `M_H` in the second:
`(M_{G⊗H} f)(v,w) = (1/Dg) ∑_i (1/Dh) ∑_j f((Rot_G(v,i)).1, (Rot_H(w,j)).1)`. -/
lemma normalizedOp_tensorGraph {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    (f : EuclideanSpace ℝ (V × W)) (v : V) (w : W) :
    normalizedOp (tensorGraph G H) f (v, w)
      = (1 / (Dg : ℝ)) * ∑ i, (1 / (Dh : ℝ)) * ∑ j,
          f ((G.rot (v, i)).1, (H.rot (w, j)).1) := by
  rw [normalizedOp_apply]
  -- reindex the single sum over `Fin (Dg*Dh)` through `finProdFinEquiv`
  rw [← Equiv.sum_comp finProdFinEquiv
      (fun m => f (((tensorGraph G H).rot ((v, w), m)).1))]
  rw [Fintype.sum_prod_type]
  -- rewrite each inner vertex argument using `tensorGraph_rot_fst`
  have hbody : ∀ i j, f (((tensorGraph G H).rot ((v, w), finProdFinEquiv (i, j))).1)
      = f ((G.rot (v, i)).1, (H.rot (w, j)).1) := by
    intro i j
    rw [tensorGraph_rot_fst]
    simp only [Equiv.symm_apply_apply]
  simp only [hbody]
  -- now distribute all constants and match termwise (using 1/(Dg*Dh) = (1/Dg)*(1/Dh))
  simp only [Finset.mul_sum, Nat.cast_mul]
  refine Finset.sum_congr rfl (fun i _ => Finset.sum_congr rfl (fun j _ => ?_))
  ring

/-! ### The second-eigenvalue bound `λ(G ⊗ H) ≤ max (λ G) (λ H)`

The operator `M_{G⊗H}` factors as the Kronecker product
`(M_G ⊗ I_W) ∘ (I_V ⊗ M_H)`.  Here `I_V ⊗ M_H = liftB (M_H)` is defined in
`Expanders.ZigZag.TensorSpectral`; the first-coordinate operator `M_G ⊗ I_W` is `cloudOp G`.

The bound is proved by splitting `x ⟂ 𝟙` into its parts parallel and perpendicular to the
`W`-fibers (`parPart`, `perpPart`): both factors commute with this splitting, `cloudOp G`
contracts the parallel part by `λ(G)`, and `liftB (M_H)` contracts the perpendicular part by
`λ(H)`. -/

/-- The first-coordinate lift `M_G ⊗ I_W`: it applies the normalized adjacency operator of
`G` across the clouds, at each fixed `W`-coordinate:
`(cloudOp G x)(v,w) = (M_G (fun v' => x (v', w))) v`, as a linear map. -/
noncomputable def cloudOp {Dg : ℕ} (G : RotationGraph V Dg) :
    EuclideanSpace ℝ (V × W) →ₗ[ℝ] EuclideanSpace ℝ (V × W) where
  toFun x := ofFun (fun p => normalizedOp G (ofFun (fun v' => x (v', p.2))) p.1)
  map_add' x y := by
    ext p
    have hf : (ofFun (fun v' => (x + y) (v', p.2)) : EuclideanSpace ℝ V)
        = ofFun (fun v' => x (v', p.2)) + ofFun (fun v' => y (v', p.2)) := by
      ext v'; simp
    show normalizedOp G (ofFun (fun v' => (x + y) (v', p.2))) p.1
      = normalizedOp G (ofFun (fun v' => x (v', p.2))) p.1
        + normalizedOp G (ofFun (fun v' => y (v', p.2))) p.1
    rw [hf, map_add]; rfl
  map_smul' c x := by
    ext p
    have hf : (ofFun (fun v' => (c • x) (v', p.2)) : EuclideanSpace ℝ V)
        = c • ofFun (fun v' => x (v', p.2)) := by
      ext v'; simp
    show normalizedOp G (ofFun (fun v' => (c • x) (v', p.2))) p.1
      = c • normalizedOp G (ofFun (fun v' => x (v', p.2))) p.1
    rw [hf, map_smul]; rfl

omit [Fintype W] [DecidableEq W] in
@[simp] theorem cloudOp_apply {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) (p : V × W) :
    cloudOp (W := W) G x p
      = normalizedOp G (ofFun (fun v' => x (v', p.2))) p.1 := rfl

omit [Fintype W] [DecidableEq W] in
/-- Pointwise form of `cloudOp`: `(cloudOp G x)(v,w) = (1/Dg) ∑_i x ((Rot_G (v,i)).1, w)`. -/
theorem cloudOp_apply' {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) (v : V) (w : W) :
    cloudOp (W := W) G x (v, w)
      = (1 / (Dg : ℝ)) * ∑ i, x ((G.rot (v, i)).1, w) := by
  rw [cloudOp_apply, normalizedOp_apply]
  simp

/-- **The Kronecker factorization** `M_{G⊗H} = (M_G ⊗ I_W) ∘ (I_V ⊗ M_H)`:
`normalizedOp (tensorGraph G H) = cloudOp G ∘ₗ liftB (normalizedOp H)`. -/
theorem normalizedOp_tensorGraph_factor {Dg Dh : ℕ}
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) :
    normalizedOp (tensorGraph G H)
      = cloudOp (W := W) G ∘ₗ liftB (V := V) (normalizedOp H) := by
  ext f p
  obtain ⟨v, w⟩ := p
  rw [normalizedOp_tensorGraph]
  rw [LinearMap.comp_apply, cloudOp_apply']
  congr 1

/-! #### Contraction properties of `cloudOp`

`cloudOp G` is `M_G ⊗ I_W`; it acts column-by-column (one column per `w : W`), and
each column is acted on by `M_G`.  Since `M_G` is a contraction, so is `cloudOp G`. -/

/-- The `w`-column of `x ∈ ℝ^{V×W}`: the vector `(fun v => x (v, w)) ∈ ℝ^V`. -/
noncomputable def column (x : EuclideanSpace ℝ (V × W)) (w : W) : EuclideanSpace ℝ V :=
  ofFun (fun v => x (v, w))

omit [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W] in
@[simp] theorem column_apply (x : EuclideanSpace ℝ (V × W)) (w : W) (v : V) :
    column x w v = x (v, w) := rfl

/-- The global squared norm splits as a sum of per-column squared norms. -/
theorem norm_sq_eq_sum_column (x : EuclideanSpace ℝ (V × W)) :
    ‖x‖ ^ 2 = ∑ w, ‖column x w‖ ^ 2 := by
  rw [norm_sq_eq_sum]
  rw [show (∑ p : V × W, x p ^ 2) = ∑ p : V × W, (fun q : V × W => x q ^ 2) p from rfl]
  rw [Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [norm_sq_eq_sum]
  simp

omit [Fintype W] [DecidableEq W] in
/-- The `w`-column of `cloudOp G x` is `M_G` applied to the `w`-column of `x`. -/
theorem column_cloudOp {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) (w : W) :
    column (cloudOp (W := W) G x) w = normalizedOp G (column x w) := by
  ext v
  rw [column_apply, cloudOp_apply]
  rfl

/-- **`cloudOp G` is a contraction**: `‖cloudOp G x‖ ≤ ‖x‖` (each column is contracted
by `M_G`, and `‖M_G‖ ≤ 1`). -/
theorem cloudOp_norm_le {Dg : ℕ} (hD : 0 < Dg) (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) :
    ‖cloudOp (W := W) G x‖ ≤ ‖x‖ := by
  rw [← Real.sqrt_sq (norm_nonneg (cloudOp (W := W) G x)), ← Real.sqrt_sq (norm_nonneg x)]
  apply Real.sqrt_le_sqrt
  rw [norm_sq_eq_sum_column, norm_sq_eq_sum_column]
  refine Finset.sum_le_sum ?_
  intro w _
  rw [column_cloudOp]
  exact normalizedOp_norm_sq_le hD G (column x w)

/-- `cloudOp G` is self-adjoint (column by column, from the self-adjointness of `M_G`). -/
theorem cloudOp_isSymmetric {Dg : ℕ} (G : RotationGraph V Dg) :
    (cloudOp (W := W) G).IsSymmetric := by
  intro x y
  rw [inner_eq_sum, inner_eq_sum]
  rw [Fintype.sum_prod_type_right, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl ?_
  intro w _
  have hx : ∀ v, cloudOp (W := W) G x (v, w) = normalizedOp G (column x w) v := by
    intro v; rw [cloudOp_apply]; rfl
  have hy : ∀ v, cloudOp (W := W) G y (v, w) = normalizedOp G (column y w) v := by
    intro v; rw [cloudOp_apply]; rfl
  simp only [hx, hy]
  have hsym := normalizedOp_selfAdjoint G (column x w) (column y w)
  rw [inner_eq_sum, inner_eq_sum] at hsym
  simpa [column_apply] using hsym

/-! #### `cloudOp` commutes with the W-fiber parallel/perp decomposition

`cloudOp G` acts in the `V`-coordinate, so it commutes with the `W`-fiber projections
`parPart`/`perpPart`.  This lets us analyse the parallel and perpendicular parts of
`Mx` separately. -/

omit [DecidableEq W] in
/-- `cloudOp G (parPart x)(v,w) = M_G (Clouds x) v / |W|` (independent of `w`). -/
theorem cloudOp_parPart_apply {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) (v : V) (w : W) :
    cloudOp (W := W) G (parPart x) (v, w)
      = normalizedOp G (Clouds x) v / (Fintype.card W) := by
  rw [cloudOp_apply', normalizedOp_apply]
  simp only [parPart_apply, ← Clouds_apply]
  rw [mul_div_assoc, ← Finset.sum_div]

/-- **`cloudOp` commutes with `parPart`** (the `W`-fiber parallel projection). -/
theorem cloudOp_parPart {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) :
    cloudOp (W := W) G (parPart x) = parPart (cloudOp (W := W) G x) := by
  ext p
  obtain ⟨v, w⟩ := p
  rw [cloudOp_parPart_apply, parPart_apply]
  congr 1
  simp only [cloudOp_apply', normalizedOp_apply, Clouds_apply]
  rw [← Finset.mul_sum]
  refine congrArg _ ?_
  rw [Finset.sum_comm]

/-- **`cloudOp` commutes with `perpPart`** (the `W`-fiber perpendicular projection). -/
theorem cloudOp_perpPart {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) :
    cloudOp (W := W) G (perpPart x) = perpPart (cloudOp (W := W) G x) := by
  rw [perpPart, perpPart, map_sub, cloudOp_parPart]

/-! #### `liftB B` commutes with the W-fiber parallel/perp decomposition

If `B` is self-adjoint and fixes `𝟙_W`, then the `W`-average of each fiber of
`liftB B x` equals the `W`-average of the corresponding fiber of `x`, so `liftB B`
commutes with `parPart` (and hence `perpPart`). -/

omit [DecidableEq W] in
/-- `∑_w y w = fiberAvg y · |W|`. -/
theorem sum_eq_fiberAvg_mul [Nonempty W] (y : EuclideanSpace ℝ W) :
    (∑ w, y w) = fiberAvg y * (Fintype.card W) := by
  have hW : (Fintype.card W : ℝ) ≠ 0 := by
    have : 0 < Fintype.card W := Fintype.card_pos
    positivity
  rw [fiberAvg, div_mul_cancel₀ _ hW]

/-- The `W`-average of `B y` equals that of `y`, when `B` is self-adjoint with
`B 𝟙_W = 𝟙_W`. -/
theorem fiberAvg_apply_eq (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (hsym : B.IsSymmetric) (hone : B fiberOnes = fiberOnes) (y : EuclideanSpace ℝ W) :
    fiberAvg (B y) = fiberAvg y := by
  have h1 : (∑ w, B y w) = (inner ℝ (fiberOnes : EuclideanSpace ℝ W) (B y) : ℝ) := by
    rw [inner_eq_sum]; simp
  have h2 : (∑ w, y w) = (inner ℝ (fiberOnes : EuclideanSpace ℝ W) y : ℝ) := by
    rw [inner_eq_sum]; simp
  rw [fiberAvg, fiberAvg, h1, h2]
  congr 1
  rw [← hsym (fiberOnes : EuclideanSpace ℝ W) y, hone]

/-- **`liftB B` commutes with `parPart`** when `B` is self-adjoint and fixes `𝟙_W`. -/
theorem liftB_parPart_comm [Nonempty W] (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (hsym : B.IsSymmetric) (hone : B fiberOnes = fiberOnes)
    (x : EuclideanSpace ℝ (V × W)) :
    parPart (liftB (V := V) B x) = parPart x := by
  ext p
  obtain ⟨v, w⟩ := p
  rw [parPart_apply, parPart_apply]
  congr 1
  -- ∑_w' (liftB B x)(v,w') = ∑_w' B (fiber x v) w' = ∑_w' (fiber x v) w' = ∑_w' x(v,w')
  have hL : (∑ w', (liftB (V := V) B x) (v, w')) = ∑ w', (B (fiber x v)) w' := by
    refine Finset.sum_congr rfl (fun w' _ => ?_)
    rw [liftB_apply]
  rw [hL]
  have key : (∑ w', (B (fiber x v)) w') = ∑ w', (fiber x v) w' := by
    rw [sum_eq_fiberAvg_mul, sum_eq_fiberAvg_mul, fiberAvg_apply_eq B hsym hone]
  rw [key]
  refine Finset.sum_congr rfl (fun w' _ => ?_)
  rw [fiber_apply]

/-- **`liftB B` commutes with `perpPart`**: when `B`
is self-adjoint and fixes `𝟙_W`, `perpPart (liftB B x) = liftB B (perpPart x)`. -/
theorem liftB_perpPart_comm [Nonempty W] (B : EuclideanSpace ℝ W →ₗ[ℝ] EuclideanSpace ℝ W)
    (hsym : B.IsSymmetric) (hone : B fiberOnes = fiberOnes)
    (x : EuclideanSpace ℝ (V × W)) :
    perpPart (liftB (V := V) B x) = liftB (V := V) B (perpPart x) := by
  rw [perpPart, perpPart, map_sub, liftB_parPart B hone x, liftB_parPart_comm B hsym hone x]

/-! #### Norm of the parallel part and of `cloudOp` on it

For a "parallel" vector `(a ⊗ 𝟙_W)/|W|`, the squared norm is `‖a‖²/|W|`.  Applied to
`a = Clouds x`, this gives `‖parPart x‖² = ‖Clouds x‖²/|W|`; and since
`cloudOp G (parPart x)` is the parallel vector for `a = M_G (Clouds x)`, its squared
norm is `‖M_G (Clouds x)‖²/|W|`. -/

/-- `‖parPart x‖² = ‖Clouds x‖² / |W|`. -/
theorem norm_parPart_sq [Nonempty W] (x : EuclideanSpace ℝ (V × W)) :
    ‖parPart x‖ ^ 2 = ‖Clouds x‖ ^ 2 / (Fintype.card W) := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  rw [show (∑ p : V × W, parPart x p ^ 2)
      = ∑ p : V × W, (fun q : V × W => parPart x q ^ 2) p from rfl]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  simp only [parPart_apply, Clouds_apply]
  rw [Finset.sum_const, Finset.card_univ]
  have hW : (Fintype.card W : ℝ) ≠ 0 := by
    have : 0 < Fintype.card W := Fintype.card_pos
    positivity
  rw [nsmul_eq_mul, div_pow]
  field_simp

/-- `‖cloudOp G (parPart x)‖² = ‖M_G (Clouds x)‖² / |W|`. -/
theorem norm_cloudOp_parPart_sq [Nonempty W] {Dg : ℕ} (G : RotationGraph V Dg)
    (x : EuclideanSpace ℝ (V × W)) :
    ‖cloudOp (W := W) G (parPart x)‖ ^ 2
      = ‖normalizedOp G (Clouds x)‖ ^ 2 / (Fintype.card W) := by
  rw [norm_sq_eq_sum, norm_sq_eq_sum]
  rw [show (∑ p : V × W, cloudOp (W := W) G (parPart x) p ^ 2)
      = ∑ p : V × W, (fun q : V × W => cloudOp (W := W) G (parPart x) q ^ 2) p from rfl]
  rw [Fintype.sum_prod_type, Finset.sum_div]
  refine Finset.sum_congr rfl (fun v _ => ?_)
  have hcol : ∀ w, cloudOp (W := W) G (parPart x) (v, w)
      = normalizedOp G (Clouds x) v / (Fintype.card W) := fun w =>
    cloudOp_parPart_apply G x v w
  simp only [hcol]
  rw [Finset.sum_const, Finset.card_univ]
  have hW : (Fintype.card W : ℝ) ≠ 0 := by
    have : 0 < Fintype.card W := Fintype.card_pos
    positivity
  rw [nsmul_eq_mul, div_pow]
  field_simp

/-- **`cloudOp G` contracts the parallel part by `lg`** when `M_G` contracts
`Clouds x` by `lg`: `‖cloudOp G (parPart x)‖ ≤ lg · ‖parPart x‖`.  (In the application
`Clouds x ⊥ 𝟙_V`, which holds when `x ⊥ 𝟙_{V×W}`.) -/
theorem norm_cloudOp_parPart_le [Nonempty W] {Dg : ℕ} (G : RotationGraph V Dg)
    {lg : ℝ} (hlg : 0 ≤ lg) (x : EuclideanSpace ℝ (V × W))
    (hG : ‖normalizedOp G (Clouds x)‖ ≤ lg * ‖Clouds x‖) :
    ‖cloudOp (W := W) G (parPart x)‖ ≤ lg * ‖parPart x‖ := by
  have hWpos : (0:ℝ) < Fintype.card W := by
    have : 0 < Fintype.card W := Fintype.card_pos
    exact_mod_cast this
  have hGsq : ‖normalizedOp G (Clouds x)‖ ^ 2 ≤ lg ^ 2 * ‖Clouds x‖ ^ 2 := by
    have h0 : (0:ℝ) ≤ ‖normalizedOp G (Clouds x)‖ := norm_nonneg _
    nlinarith [hG, mul_nonneg hlg (norm_nonneg (Clouds x))]
  have hsq : ‖cloudOp (W := W) G (parPart x)‖ ^ 2 ≤ (lg * ‖parPart x‖) ^ 2 := by
    rw [norm_cloudOp_parPart_sq, mul_pow, norm_parPart_sq, mul_div_assoc']
    exact div_le_div_of_nonneg_right hGsq hWpos.le
  have h0 : (0:ℝ) ≤ lg * ‖parPart x‖ := mul_nonneg hlg (norm_nonneg _)
  nlinarith [hsq, norm_nonneg (cloudOp (W := W) G (parPart x)), h0]

/-! #### The norm bound on the orthocomplement

The `liftB` commutation lemmas need `𝟙_W = fiberOnes` and `M_H 𝟙_W = 𝟙_W`. -/

omit [DecidableEq W] in
/-- `fiberOnes` and the `allOnes` vector of `Expanders.ZigZag.Basic` coincide. -/
theorem fiberOnes_eq_allOnes : (fiberOnes : EuclideanSpace ℝ W) = allOnes W := by
  ext w; simp [fiberOnes, allOnes]

/-- `M_H` fixes `fiberOnes` (the all-ones vector). -/
theorem normalizedOp_fiberOnes_gen {Dh : ℕ} (hDh : 0 < Dh) (H : RotationGraph W Dh) :
    normalizedOp H (fiberOnes : EuclideanSpace ℝ W) = fiberOnes := by
  rw [fiberOnes_eq_allOnes]; exact normalizedOp_allOnes hDh H

/-- **The norm bound on the orthocomplement**, the main step of `λ(G⊗H) ≤ max(λg,λh)`:
for any `x ⊥ 𝟙_{V×W}`, `‖M_{G⊗H} x‖ ≤ max lg lh · ‖x‖`, given `0 ≤ lg`, `0 ≤ lh` and

* `hGbridge` : `M_G` contracts `𝟙_V`-orthogonal vectors by `lg`;
* `hHbridge` : `M_H` contracts `𝟙_W`-orthogonal vectors by `lh`.

`lambda2_tensorGraph_le` supplies both hypotheses, with `lg = λ(G)` and `lh = λ(H)`, from
`normalizedOp_norm_le_of_lambda2_le`. -/
theorem norm_tensorGraph_perp_le [Nonempty W] {Dg Dh : ℕ}
    (hDg : 0 < Dg) (hDh : 0 < Dh)
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    {lg lh : ℝ} (hlg : 0 ≤ lg) (hlh : 0 ≤ lh)
    (hGbridge : ∀ z : EuclideanSpace ℝ V,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ V) z : ℝ) = 0 → ‖normalizedOp G z‖ ≤ lg * ‖z‖)
    (hHbridge : ∀ y : EuclideanSpace ℝ W,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ W) y : ℝ) = 0 → ‖normalizedOp H y‖ ≤ lh * ‖y‖)
    (x : EuclideanSpace ℝ (V × W))
    (hx : (inner ℝ (fiberOnes : EuclideanSpace ℝ (V × W)) x : ℝ) = 0) :
    ‖normalizedOp (tensorGraph G H) x‖ ≤ max lg lh * ‖x‖ := by
  set B := normalizedOp H with hB
  have hBsym : B.IsSymmetric := normalizedOp_isSymmetric H
  have hBone : B fiberOnes = fiberOnes := normalizedOp_fiberOnes_gen hDh H
  set M := normalizedOp (tensorGraph G H) with hM
  -- M x = cloudOp G (liftB B x)
  have hMx : M x = cloudOp (W := W) G (liftB (V := V) B x) := by
    rw [hM, normalizedOp_tensorGraph_factor]; rfl
  -- `liftB B x = parPart x + liftB B (perpPart x)`, and `cloudOp`, `liftB` commute with the
  -- splitting, so `parPart (M x) = cloudOp G (parPart x)` and
  -- `perpPart (M x) = cloudOp G (liftB B (perpPart x)) =: Q`.
  have hPpar : parPart (M x) = cloudOp (W := W) G (parPart x) := by
    rw [hMx, ← cloudOp_parPart, liftB_parPart_comm B hBsym hBone x]
  have hQperp : perpPart (M x)
      = cloudOp (W := W) G (liftB (V := V) B (perpPart x)) := by
    rw [hMx, ← cloudOp_perpPart, liftB_perpPart_comm B hBsym hBone x]
  -- bound on the parallel part `P`
  have hCloudsperp : (inner ℝ (fiberOnes : EuclideanSpace ℝ V) (Clouds x) : ℝ) = 0 :=
    inner_fiberOnes_clouds x hx
  have hPbound : ‖parPart (M x)‖ ≤ lg * ‖parPart x‖ := by
    rw [hPpar]
    exact norm_cloudOp_parPart_le G hlg x (hGbridge (Clouds x) hCloudsperp)
  -- bound on the perpendicular part `Q`
  have hQbound : ‖perpPart (M x)‖ ≤ lh * ‖perpPart x‖ := by
    rw [hQperp]
    calc ‖cloudOp (W := W) G (liftB (V := V) B (perpPart x))‖
        ≤ ‖liftB (V := V) B (perpPart x)‖ := cloudOp_norm_le hDg G _
      _ ≤ lh * ‖perpPart x‖ :=
          liftB_perpPart_norm_le B hlh
            (fun y hy => hHbridge y hy) x
  -- combine via Pythagoras
  have hpyth : ‖M x‖ ^ 2 = ‖parPart (M x)‖ ^ 2 + ‖perpPart (M x)‖ ^ 2 :=
    norm_sq_decomp (M x)
  have hxpyth : ‖x‖ ^ 2 = ‖parPart x‖ ^ 2 + ‖perpPart x‖ ^ 2 := norm_sq_decomp x
  have hmlg : lg ≤ max lg lh := le_max_left _ _
  have hmlh : lh ≤ max lg lh := le_max_right _ _
  have hmax0 : (0:ℝ) ≤ max lg lh := le_trans hlg hmlg
  have hPsq : ‖parPart (M x)‖ ^ 2 ≤ (max lg lh) ^ 2 * ‖parPart x‖ ^ 2 := by
    have hp0 : (0:ℝ) ≤ ‖parPart (M x)‖ := norm_nonneg _
    nlinarith [hPbound, mul_le_mul_of_nonneg_right hmlg (norm_nonneg (parPart x)),
      mul_nonneg hlg (norm_nonneg (parPart x)), norm_nonneg (parPart x)]
  have hQsq : ‖perpPart (M x)‖ ^ 2 ≤ (max lg lh) ^ 2 * ‖perpPart x‖ ^ 2 := by
    have hq0 : (0:ℝ) ≤ ‖perpPart (M x)‖ := norm_nonneg _
    nlinarith [hQbound, mul_le_mul_of_nonneg_right hmlh (norm_nonneg (perpPart x)),
      mul_nonneg hlh (norm_nonneg (perpPart x)), norm_nonneg (perpPart x)]
  have hMxsq : ‖M x‖ ^ 2 ≤ (max lg lh * ‖x‖) ^ 2 := by
    rw [mul_pow, hxpyth, hpyth]; nlinarith [hPsq, hQsq]
  have hr0 : (0:ℝ) ≤ max lg lh * ‖x‖ := mul_nonneg hmax0 (norm_nonneg _)
  nlinarith [hMxsq, norm_nonneg (M x), hr0]

/-- The Rayleigh quotient of `M_{G⊗H}` at a `𝟙`-orthogonal vector is `≤ max lg lh`,
given the two contraction hypotheses of `norm_tensorGraph_perp_le`. -/
theorem rayleigh_tensorGraph_le [Nonempty W] {Dg Dh : ℕ}
    (hDg : 0 < Dg) (hDh : 0 < Dh)
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    {lg lh : ℝ} (hlg : 0 ≤ lg) (hlh : 0 ≤ lh)
    (hGbridge : ∀ z : EuclideanSpace ℝ V,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ V) z : ℝ) = 0 → ‖normalizedOp G z‖ ≤ lg * ‖z‖)
    (hHbridge : ∀ y : EuclideanSpace ℝ W,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ W) y : ℝ) = 0 → ‖normalizedOp H y‖ ≤ lh * ‖y‖)
    (x : EuclideanSpace ℝ (V × W))
    (hx : (inner ℝ (fiberOnes : EuclideanSpace ℝ (V × W)) x : ℝ) = 0) :
    rayleigh (tensorGraph G H) x ≤ max lg lh := by
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    have hmax0 : (0:ℝ) ≤ max lg lh := le_trans hlg (le_max_left _ _)
    simpa [rayleigh] using hmax0
  · have hxnorm : (0:ℝ) < ‖x‖ ^ 2 := by positivity
    have hnb := norm_tensorGraph_perp_le hDg hDh G H hlg hlh hGbridge hHbridge x hx
    unfold rayleigh
    rw [div_le_iff₀ hxnorm]
    calc |(inner ℝ x (normalizedOp (tensorGraph G H) x) : ℝ)|
        ≤ ‖x‖ * ‖normalizedOp (tensorGraph G H) x‖ :=
          abs_real_inner_le_norm x (normalizedOp (tensorGraph G H) x)
      _ ≤ ‖x‖ * (max lg lh * ‖x‖) := by
          apply mul_le_mul_of_nonneg_left hnb (norm_nonneg _)
      _ = max lg lh * ‖x‖ ^ 2 := by ring

/-- **Tensor-product second-eigenvalue bound, conditional form** (RVW §2.3):
`λ(G ⊗ H) ≤ max lg lh`, given `lg, lh ≥ 0` and the two contraction hypotheses `hGbridge`,
`hHbridge` (`M_G`, resp. `M_H`, contracts `𝟙`-orthogonal vectors by `lg`, resp. `lh`).
`lambda2_tensorGraph_le` supplies them with `lg = λ(G)`, `lh = λ(H)`. -/
theorem lambda2_tensorGraph_le_of_bridges [Nonempty W] {Dg Dh : ℕ}
    (hDg : 0 < Dg) (hDh : 0 < Dh)
    (G : RotationGraph V Dg) (H : RotationGraph W Dh)
    {lg lh : ℝ} (hlg : 0 ≤ lg) (hlh : 0 ≤ lh)
    (hGbridge : ∀ z : EuclideanSpace ℝ V,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ V) z : ℝ) = 0 → ‖normalizedOp G z‖ ≤ lg * ‖z‖)
    (hHbridge : ∀ y : EuclideanSpace ℝ W,
      (inner ℝ (fiberOnes : EuclideanSpace ℝ W) y : ℝ) = 0 → ‖normalizedOp H y‖ ≤ lh * ‖y‖) :
    lambda2 (tensorGraph G H) ≤ max lg lh := by
  apply Real.sSup_le _ (le_trans hlg (le_max_left _ _))
  rintro r ⟨x, _, hxperp, rfl⟩
  -- convert the `allOnes`-orthogonality of `lambda2` to `fiberOnes`-orthogonality
  have hx : (inner ℝ (fiberOnes : EuclideanSpace ℝ (V × W)) x : ℝ) = 0 := by
    rw [fiberOnes_eq_allOnes, real_inner_comm]; exact hxperp
  exact rayleigh_tensorGraph_le hDg hDh G H hlg hlh hGbridge hHbridge x hx

/-- **The operator-norm bound with slack**:
if `lambda2 G ≤ lam`, every `𝟙`-orthogonal vector `z` satisfies `‖M_G z‖ ≤ lam · ‖z‖`.

This is `normalizedOp_norm_le_lambda2` (in `Expanders.ZigZag.Basic`) stated with `fiberOnes`
and followed by `lambda2 G ≤ lam`. -/
theorem normalizedOp_norm_le_of_lambda2_le {Dg : ℕ} (hDg : 0 < Dg) (G : RotationGraph V Dg)
    {lam : ℝ} (hlam : lambda2 G ≤ lam) (z : EuclideanSpace ℝ V)
    (hz : (inner ℝ (fiberOnes : EuclideanSpace ℝ V) z : ℝ) = 0) :
    ‖normalizedOp G z‖ ≤ lam * ‖z‖ := by
  have hz' : (inner ℝ z (allOnes V) : ℝ) = 0 := by
    rw [allOnes_eq_fiberOnes, real_inner_comm]; exact hz
  calc ‖normalizedOp G z‖ ≤ lambda2 G * ‖z‖ := normalizedOp_norm_le_lambda2 hDg G z hz'
    _ ≤ lam * ‖z‖ := mul_le_mul_of_nonneg_right hlam (norm_nonneg _)

/-- **Tensor-product second-eigenvalue bound** (RVW §2.3):
`λ(G ⊗ H) ≤ max (lambda2 G) (lambda2 H)` (the proof in RVW shows equality).

This is `lambda2_tensorGraph_le_of_bridges` with the two contraction hypotheses supplied
by `normalizedOp_norm_le_of_lambda2_le`, i.e. by the operator-norm bound
`normalizedOp_norm_le_lambda2` of `Expanders.ZigZag.Basic`. -/
theorem lambda2_tensorGraph_le [Nonempty W] {Dg Dh : ℕ}
    (hDg : 0 < Dg) (hDh : 0 < Dh)
    (G : RotationGraph V Dg) (H : RotationGraph W Dh) :
    lambda2 (tensorGraph G H) ≤ max (lambda2 G) (lambda2 H) := by
  have hlg : 0 ≤ lambda2 G := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨z, _, _, rfl⟩; exact rayleigh_nonneg G z
  have hlh : 0 ≤ lambda2 H := by
    refine Real.sSup_nonneg ?_
    rintro r ⟨y, _, _, rfl⟩; exact rayleigh_nonneg H y
  exact lambda2_tensorGraph_le_of_bridges hDg hDh G H hlg hlh
    (fun z hz => normalizedOp_norm_le_of_lambda2_le hDg G le_rfl z hz)
    (fun y hy => normalizedOp_norm_le_of_lambda2_le hDh H le_rfl y hy)

end Expanders.ZigZag
