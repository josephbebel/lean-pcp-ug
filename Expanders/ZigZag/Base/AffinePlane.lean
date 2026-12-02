import Expanders.ZigZag.Product

/-!
# The affine-plane expander `AP_q` and its spectral gap

This file formalizes the affine-plane graph `AP_q` of Reingold, Vadhan and Wigderson (RVW,
"Entropy waves, the zig-zag graph product, and new constant-degree expanders", §5.1) and proves
its spectral bound `λ(AP_q) ≤ 1/√q` (`lambda2_affinePlane_le`).  This is the explicit base
expander of the construction; its spectral bound is the input of the zig-zag recursion.

## The construction

For a finite field `F` with `q = |F|` elements, `AP_q` has vertex set `F × F` and
degree `q`.  Its rotation map (RVW §5.1) on a vertex `(a,b)` with label
`t ∈ F` is
```
Rot((a,b), t) = ((t/a, t-b), t)   if a ≠ 0 and t ≠ 0,
                ((t, -b),  a)     if a = 0 or t = 0.
```
The neighbor of `(a,b)` via label `t` lies on the line `L_{a,b} = {(x,y) : y = a x - b}`,
i.e. its neighbour `(c,d)` satisfies `a·c = b + d`.

## The spectral bound (via `‖M x‖²`, without diagonalizing)

Writing `M = normalizedOp (affinePlane F)` and `R c = ∑_b x(c,b)`, we prove the identity
```
q²·‖M x‖² = q·‖x‖² + (∑_c R c)² − ∑_c (R c)²
```
via the common-neighbour count `c((a,b),(a',b')) = |L_{a,b} ∩ L_{a',b'}|`
(`= q` if equal, `1` if `a ≠ a'`, `0` if `a = a', b ≠ b'`).  For `x ⟂ 𝟙` the middle term
vanishes, and dropping the nonnegative subtracted term gives `‖M x‖² ≤ (1/q)‖x‖²`, hence
`‖M x‖ ≤ (1/√q)‖x‖`.  By Cauchy–Schwarz the Rayleigh quotient is at most `1/√q`, so
`lambda2 (affinePlane F) ≤ 1/√q`.
-/

open scoped BigOperators

namespace Expanders.ZigZag

section AffinePlane

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- The number of field elements `q = |F|`, which is also the degree of `AP_q`. -/
local notation "q" => Fintype.card F

/-! ### The rotation map and its involutivity -/

/-- The affine-plane rotation map in field coordinates (RVW §5.1):
`Rot((a,b),t) = ((t/a, t−b), t)` if `a ≠ 0 ∧ t ≠ 0`, else `((t,−b), a)`. -/
def apRotPair (p : (F × F) × F) : (F × F) × F :=
  let a := p.1.1
  let b := p.1.2
  let t := p.2
  if a ≠ 0 ∧ t ≠ 0 then ((t / a, t - b), t) else ((t, -b), a)

omit [Fintype F] in
@[simp] lemma apRotPair_pos {a b t : F} (ha : a ≠ 0) (ht : t ≠ 0) :
    apRotPair ((a, b), t) = ((t / a, t - b), t) := by
  simp [apRotPair, ha, ht]

omit [Fintype F] in
@[simp] lemma apRotPair_deg {a b t : F} (h : a = 0 ∨ t = 0) :
    apRotPair ((a, b), t) = ((t, -b), a) := by
  rcases h with h | h <;> simp [apRotPair, h]

omit [Fintype F] in
/-- **The affine-plane rotation map is an involution.**  Field-algebra case analysis:
the nondegenerate case `a ≠ 0, t ≠ 0` maps to a vertex whose first coordinate `t/a` is
nonzero and whose label `t` is nonzero, and applying again recovers `(a,b)`; the
degenerate case `a = 0 ∨ t = 0` swaps the label and the first coordinate and is
visibly self-inverse. -/
lemma apRotPair_involutive : Function.Involutive (apRotPair (F := F)) := by
  intro p
  obtain ⟨⟨a, b⟩, t⟩ := p
  by_cases h : a ≠ 0 ∧ t ≠ 0
  · obtain ⟨ha, ht⟩ := h
    rw [apRotPair_pos ha ht]
    -- second application: first coord `t/a ≠ 0`, label `t ≠ 0`
    have hta : t / a ≠ 0 := div_ne_zero ht ha
    rw [apRotPair_pos hta ht]
    -- `((t / (t/a), t - (t-b)), t) = ((a,b), t)`
    have h1 : t / (t / a) = a := by field_simp
    have h2 : t - (t - b) = b := by ring
    rw [h1, h2]
  · rw [not_and_or, not_not, not_not] at h
    -- degenerate case: `apRotPair ((a,b),t) = ((t,-b), a)`
    rw [apRotPair_deg h]
    by_cases ha : a = 0
    · -- image `((t, -b), 0)`; label is `0`, so degenerate again
      rw [apRotPair_deg (Or.inr ha)]
      -- `((0, -(-b)), t) = ((a, b), t)` since `a = 0`
      subst ha; simp
    · -- `a ≠ 0`, so `t = 0` by `h`
      have ht : t = 0 := h.resolve_left ha
      subst ht
      -- image `((0, -b), a)`; first coord `0`, so degenerate again
      rw [apRotPair_deg (Or.inl rfl)]
      simp

/-- The equivalence transporting `F`-labelled rotation maps to `Fin q`-labelled ones:
`(F × F) × F ≃ (F × F) × Fin q` via `Fintype.equivFin F` on the label. -/
noncomputable def apLabelEquiv : ((F × F) × F) ≃ ((F × F) × Fin q) :=
  (Equiv.refl (F × F)).prodCongr (Fintype.equivFin F)

/-- **The affine-plane graph `AP_q`** (RVW §5.1): the `q`-regular `RotationGraph` on
`F × F` obtained by transporting `apRotPair` along `apLabelEquiv`. -/
noncomputable def affinePlane : RotationGraph (F × F) q where
  rot := fun p => apLabelEquiv (apRotPair (apLabelEquiv.symm p))
  rot_involutive :=
    involutive_conj apLabelEquiv (apRotPair_involutive (F := F))

/-- The first (vertex) component of the affine-plane rotation, in field coordinates:
`((affinePlane F).rot ((a,b), i)).1 = (apRotPair ((a,b), label i)).1`, where
`label i = (Fintype.equivFin F).symm i`. -/
lemma affinePlane_rot_fst (a b : F) (i : Fin q) :
    ((affinePlane (F := F)).rot ((a, b), i)).1
      = (apRotPair ((a, b), (Fintype.equivFin F).symm i)).1 := by
  show (apLabelEquiv (apRotPair (apLabelEquiv.symm ((a, b), i)))).1 = _
  rfl

/-! ### The neighbour formula `M x (a,b) = (1/q) ∑_c x(c, a·c − b)`

The neighbour of `(a,b)` via label `t` is `(apRotPair ((a,b),t)).1`.  We show this is
`(cmap a t, a·(cmap a t) − b)` where `cmap a` is a *bijection* of `F` (multiplication
by `a⁻¹` when `a ≠ 0`, identity when `a = 0`).  Reindexing the label-sum through this
bijection turns the `M`-action into a sum over the line `L_{a,b}`. -/

/-- The first-coordinate map `t ↦ (apRotPair ((a,b),t)).1.1`, identified as a bijection
of `F`: `cmap a t = t / a` if `a ≠ 0` (note `0/a = 0`), and `cmap a t = t` if `a = 0`. -/
def cmap (a t : F) : F := if a = 0 then t else t / a

omit [Fintype F] in
/-- `cmap a` is a bijection of `F` (multiplication by `a⁻¹`, or the identity). -/
noncomputable def cmapEquiv (a : F) : F ≃ F :=
  if ha : a = 0 then Equiv.refl F
  else (Equiv.mulRight₀ a⁻¹ (inv_ne_zero ha))

omit [Fintype F] in
@[simp] lemma cmapEquiv_apply (a t : F) : cmapEquiv a t = cmap a t := by
  unfold cmapEquiv cmap
  by_cases ha : a = 0 <;> simp [ha, div_eq_mul_inv]

omit [Fintype F] in
/-- **The neighbour is on the line `L_{a,b}`.**  `(apRotPair ((a,b),t)).1 =
(cmap a t, a·(cmap a t) − b)`: the first coordinate is `cmap a t` and the second is
`a·(first) − b`, so `a·c = b + d` holds. -/
lemma apRotPair_fst_eq (a b t : F) :
    (apRotPair ((a, b), t)).1 = (cmap a t, a * cmap a t - b) := by
  unfold cmap
  by_cases ha : a = 0
  · subst ha; rw [apRotPair_deg (Or.inl rfl)]; simp
  · by_cases ht : t = 0
    · subst ht; rw [apRotPair_deg (Or.inr rfl)]; simp [ha]
    · rw [apRotPair_pos ha ht]
      simp only [ha, ite_false]
      refine Prod.ext rfl ?_
      field_simp

omit [Fintype F] in
/-- **Edge check** (RVW §5.1): the neighbour `(c,d)` of `(a,b)` via any label `t`
satisfies `a·c = b + d`, i.e. it lies on the line `L_{a,b} = {(x,y) : y = a·x − b}`.
This is the defining adjacency `{((a,b),(c,d)) : a·c = b + d}` of `AP_q`. -/
lemma apRotPair_mem_line (a b t : F) :
    a * (apRotPair ((a, b), t)).1.1 = b + (apRotPair ((a, b), t)).1.2 := by
  rw [apRotPair_fst_eq]; ring

/-- **The `M`-action of `AP_q` as a line average**: for any
`x ∈ ℝ^{F×F}`, `M x (a,b) = (1/q) ∑_{c} x (c, a·c − b)`. -/
lemma normalizedOp_affinePlane_apply (x : EuclideanSpace ℝ (F × F)) (a b : F) :
    normalizedOp (affinePlane (F := F)) x (a, b)
      = (1 / (q : ℝ)) * ∑ c, x (c, a * c - b) := by
  rw [normalizedOp_apply]
  congr 1
  -- reindex the label-sum `∑_i` over `Fin q` to a sum `∑_t` over `F`
  rw [← Equiv.sum_comp (Fintype.equivFin F)
      (fun i => x (((affinePlane (F := F)).rot ((a, b), i)).1))]
  -- now turn each `rot`-neighbour into the line point `(cmap a t, a·(cmap a t) − b)`
  have hbody : ∀ t : F,
      x (((affinePlane (F := F)).rot ((a, b), Fintype.equivFin F t)).1)
        = x (cmap a t, a * cmap a t - b) := by
    intro t
    rw [affinePlane_rot_fst, Equiv.symm_apply_apply, apRotPair_fst_eq]
  simp only [hbody]
  -- reindex `∑_t x(cmap a t, …)` via the bijection `cmapEquiv a` to `∑_c x(c, a·c − b)`
  rw [← Equiv.sum_comp (cmapEquiv a) (fun c => x (c, a * c - b))]
  apply Finset.sum_congr rfl
  intro t _
  rw [cmapEquiv_apply]

/-! ### The `‖M x‖²` identity

We prove
`q² · ‖M x‖² = q·‖x‖² + (∑_c R c)² − ∑_c (R c)²`,
where `R c = ∑_b x(c,b)` is the marginal over the second coordinate.  The proof
expands `‖M x‖²`, reindexes the inner second-coordinate sum, and evaluates the
inner first-coordinate sum via the line-intersection dichotomy. -/

/-- The marginal `R c = ∑_b x(c,b)` (the row sum over the second coordinate). -/
def rowSum (x : EuclideanSpace ℝ (F × F)) (c : F) : ℝ := ∑ b, x (c, b)

/-- **Inner-`a` evaluation** (line-intersection dichotomy).  For fixed `c, c', d`,
`∑_a x(c', a·(c'−c) + d)` equals `q·x(c,d)` when `c = c'` (the two lines coincide), and
`R c'` (the full marginal of column `c'`) when `c ≠ c'` (the lines meet in one point and
`a ↦ a·(c'−c)+d` is a bijection of `F`). -/
lemma sum_a_eval (x : EuclideanSpace ℝ (F × F)) (c c' d : F) :
    (∑ a, x (c', a * (c' - c) + d))
      = if c = c' then (q : ℝ) * x (c, d) else rowSum x c' := by
  by_cases hcc : c = c'
  · subst hcc
    simp only [ite_true, sub_self, mul_zero, zero_add]
    rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  · rw [ite_eq_right hcc]
    -- `a ↦ a·(c'−c)+d` is a bijection of `F` (mul by nonzero then shift)
    have hne : c' - c ≠ 0 := sub_ne_zero.mpr (Ne.symm hcc)
    let e : F ≃ F := (Equiv.mulRight₀ (c' - c) hne).trans (Equiv.addRight d)
    have he : ∀ a, e a = a * (c' - c) + d := fun a => rfl
    rw [rowSum, ← Equiv.sum_comp e (fun u => x (c', u))]
    apply Finset.sum_congr rfl
    intro a _
    rw [he]

omit [Field F] in
/-- The diagonal-extraction identity:
`∑_{c'} (if c = c' then A else g c') = (∑_{c'} g c') + A − g c`. -/
lemma sum_ite_diag_extract (g : F → ℝ) (c : F) (A : ℝ) :
    (∑ c', if c = c' then A else g c') = (∑ c', g c') + A - g c := by
  have hsplit : ∀ c', (if c = c' then A else g c')
      = g c' + (if c = c' then (A - g c) else 0) := by
    intro c'
    by_cases h : c = c'
    · subst h; simp
    · simp [h]
  simp only [hsplit]
  rw [Finset.sum_add_distrib]
  rw [Finset.sum_ite_eq (Finset.univ) c (fun _ => A - g c)]
  simp only [Finset.mem_univ, ite_true]
  ring

omit [DecidableEq F] in
/-- The quadruple-sum reordering at the heart of the `‖M x‖²` expansion: moving the
inner second-coordinate sum to the outside and reindexing it (`b ↦ d := a·c − b`, an
`Equiv`), under which `a·c' − b = a·(c'−c) + d`. -/
lemma quad_reorder (x : EuclideanSpace ℝ (F × F)) :
    (∑ a, ∑ b, ∑ c, ∑ c', x (c, a * c - b) * x (c', a * c' - b))
      = ∑ c, ∑ c', ∑ d, ∑ a, x (c, d) * x (c', a * (c' - c) + d) := by
  -- Step 1: move `∑_b` inward past `∑_c, ∑_{c'}` to obtain `∑_a ∑_c ∑_{c'} ∑_b`.
  have h1 : (∑ a, ∑ b, ∑ c, ∑ c', x (c, a * c - b) * x (c', a * c' - b))
      = ∑ a, ∑ c, ∑ c', ∑ b, x (c, a * c - b) * x (c', a * c' - b) := by
    refine Finset.sum_congr rfl (fun a _ => ?_)
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun c _ => ?_)
    rw [Finset.sum_comm]
  rw [h1]
  -- Step 2: reindex `∑_b` by `b ↦ d := a·c − b`, giving `∑_a ∑_c ∑_{c'} ∑_d`.
  have h2 : ∀ a c c' : F,
      (∑ b, x (c, a * c - b) * x (c', a * c' - b))
        = ∑ d, x (c, d) * x (c', a * (c' - c) + d) := by
    intro a c c'
    rw [← Equiv.sum_comp (Equiv.subLeft (a * c))
        (fun d => x (c, d) * x (c', a * (c' - c) + d))]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    simp only [Equiv.subLeft_apply]
    have harg : a * (c' - c) + (a * c - b) = a * c' - b := by ring
    rw [harg]
  simp only [h2]
  -- Step 3: move `∑_a` to the inside: `∑_a ∑_c ∑_{c'} ∑_d → ∑_c ∑_{c'} ∑_d ∑_a`.
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun c' _ => ?_)
  rw [Finset.sum_comm]

/-- **The expansion of `q² · ‖M x‖²` as the quadruple sum** over `(c, c', d, a)`:
`q²‖M x‖² = ∑_c ∑_{c'} ∑_d x(c,d) · (∑_a x(c', a·(c'−c)+d))`. -/
lemma sq_q_norm_sq_eq_quad (x : EuclideanSpace ℝ (F × F)) :
    (q : ℝ) ^ 2 * ‖normalizedOp (affinePlane (F := F)) x‖ ^ 2
      = ∑ c, ∑ c', ∑ d, x (c, d) * (∑ a, x (c', a * (c' - c) + d)) := by
  have hMx : ∀ a b, (q : ℝ) ^ 2 * (normalizedOp (affinePlane (F := F)) x (a, b)) ^ 2
      = (∑ c, x (c, a * c - b)) ^ 2 := by
    intro a b
    rw [normalizedOp_affinePlane_apply, mul_pow, div_pow, one_pow]
    rcases eq_or_ne (q : ℝ) 0 with hq | hq
    · -- `q = 0` ⟹ `F` empty ⟹ the inner sum is empty/`0`
      have hempty : IsEmpty F := by
        rw [← Fintype.card_eq_zero_iff]; exact_mod_cast hq
      simp [Finset.univ_eq_empty]
    · field_simp
  -- LHS becomes `∑_a ∑_b (∑_c x(c, a·c − b))²`
  have hstep : (q : ℝ) ^ 2 * ‖normalizedOp (affinePlane (F := F)) x‖ ^ 2
      = ∑ a, ∑ b, (∑ c, x (c, a * c - b)) ^ 2 := by
    rw [norm_sq_eq_sum, Fintype.sum_prod_type, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl; intro b _
    exact hMx a b
  rw [hstep]
  -- expand the square: `(∑_c …)² = ∑_c ∑_{c'} …`
  have hsq : ∀ a b, (∑ c, x (c, a * c - b)) ^ 2
      = ∑ c, ∑ c', x (c, a * c - b) * x (c', a * c' - b) := by
    intro a b
    rw [pow_two, Finset.sum_mul_sum]
  simp only [hsq]
  -- RHS: push the `∑_a` through the product so both sides are 4-fold sums over
  -- `(c, c', d, a)`.
  rw [show (∑ c, ∑ c', ∑ d, x (c, d) * (∑ a, x (c', a * (c' - c) + d)))
      = ∑ c, ∑ c', ∑ d, ∑ a, x (c, d) * x (c', a * (c' - c) + d) from by
    refine Finset.sum_congr rfl (fun c _ => Finset.sum_congr rfl (fun c' _ =>
      Finset.sum_congr rfl (fun d _ => ?_)))
    rw [Finset.mul_sum]]
  exact quad_reorder x

omit [Field F] in
/-- `‖x‖² = ∑_c ∑_d x(c,d)²` (splitting the squared norm by the two coordinates). -/
lemma norm_sq_eq_sum_prod (x : EuclideanSpace ℝ (F × F)) :
    ‖x‖ ^ 2 = ∑ c, ∑ d, x (c, d) ^ 2 := by
  rw [norm_sq_eq_sum, Fintype.sum_prod_type]

/-- **The `‖M x‖²` identity** (RVW §5.1):
`q²·‖M x‖² = q·‖x‖² + (∑_c R c)² − ∑_c (R c)²`, where `R c = ∑_b x(c,b)`.

This is the affine-plane analogue of `M² = (I⊗qI + (J−I)⊗J)/q²`: the diagonal
(`c = c'`) line-coincidences contribute `q·‖x‖²`, and the off-diagonal single-point
intersections contribute the marginal cross term `(∑_c R c)² − ∑_c (R c)²`. -/
lemma sq_q_norm_sq_identity (x : EuclideanSpace ℝ (F × F)) :
    (q : ℝ) ^ 2 * ‖normalizedOp (affinePlane (F := F)) x‖ ^ 2
      = (q : ℝ) * ‖x‖ ^ 2 + (∑ c, rowSum x c) ^ 2 - ∑ c, (rowSum x c) ^ 2 := by
  rw [sq_q_norm_sq_eq_quad]
  -- evaluate the inner `∑_a` via the line-intersection dichotomy
  have hinner : ∀ c c' d : F,
      x (c, d) * (∑ a, x (c', a * (c' - c) + d))
        = x (c, d) * (if c = c' then (q : ℝ) * x (c, d) else rowSum x c') := by
    intro c c' d; rw [sum_a_eval]
  simp only [hinner]
  -- reorder `∑_{c'} ∑_d → ∑_d ∑_{c'}` so the `∑_{c'}` is innermost
  rw [show (∑ c, ∑ c', ∑ d, x (c, d) * (if c = c' then (q : ℝ) * x (c, d) else rowSum x c'))
      = ∑ c, ∑ d, ∑ c', x (c, d) * (if c = c' then (q : ℝ) * x (c, d) else rowSum x c')
      from by
        refine Finset.sum_congr rfl (fun c _ => ?_)
        rw [Finset.sum_comm]]
  -- collapse the `∑_{c'}` via diagonal extraction
  set S : ℝ := ∑ c, rowSum x c with hS
  have hc' : ∀ c d : F,
      (∑ c', x (c, d) * (if c = c' then (q : ℝ) * x (c, d) else rowSum x c'))
        = x (c, d) * (S + (q : ℝ) * x (c, d) - rowSum x c) := by
    intro c d
    rw [← Finset.mul_sum, sum_ite_diag_extract (rowSum x) c ((q : ℝ) * x (c, d))]
  simp only [hc']
  -- collapse the `∑_d`
  have hd : ∀ c : F,
      (∑ d, x (c, d) * (S + (q : ℝ) * x (c, d) - rowSum x c))
        = rowSum x c * (S - rowSum x c) + (q : ℝ) * ∑ d, x (c, d) ^ 2 := by
    intro c
    have hexp : ∀ d, x (c, d) * (S + (q : ℝ) * x (c, d) - rowSum x c)
        = x (c, d) * (S - rowSum x c) + (q : ℝ) * x (c, d) ^ 2 := by
      intro d; ring
    simp only [hexp]
    rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    rw [rowSum]
  simp only [hd]
  -- collapse the `∑_c`
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← norm_sq_eq_sum_prod]
  have hcc : (∑ c, rowSum x c * (S - rowSum x c))
      = S ^ 2 - ∑ c, (rowSum x c) ^ 2 := by
    have hexp : ∀ c, rowSum x c * (S - rowSum x c)
        = S * rowSum x c - (rowSum x c) ^ 2 := by intro c; ring
    simp only [hexp]
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum, ← hS]
    ring
  rw [hcc, hS]
  ring

/-! ### `‖M x‖ ≤ (1/√q) ‖x‖` on `𝟙^⊥` -/

omit [Field F] in
/-- `∑_c R c = ⟪x, 𝟙⟫`: the total marginal mass is the inner product with all-ones. -/
lemma sum_rowSum_eq_inner_allOnes (x : EuclideanSpace ℝ (F × F)) :
    (∑ c, rowSum x c) = (inner ℝ x (allOnes (F × F)) : ℝ) := by
  rw [inner_eq_sum, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl (fun c _ => ?_)
  rw [rowSum]
  refine Finset.sum_congr rfl (fun b _ => ?_)
  simp

/-- For `x ⟂ 𝟙`, `q²·‖M x‖² ≤ q·‖x‖²`: drop the nonnegative subtracted marginal term in
`sq_q_norm_sq_identity`. -/
lemma sq_q_norm_sq_le (x : EuclideanSpace ℝ (F × F))
    (hx : (inner ℝ x (allOnes (F × F)) : ℝ) = 0) :
    (q : ℝ) ^ 2 * ‖normalizedOp (affinePlane (F := F)) x‖ ^ 2 ≤ (q : ℝ) * ‖x‖ ^ 2 := by
  rw [sq_q_norm_sq_identity]
  have hsum0 : (∑ c, rowSum x c) = 0 := by rw [sum_rowSum_eq_inner_allOnes, hx]
  rw [hsum0]
  have hnn : (0:ℝ) ≤ ∑ c, (rowSum x c) ^ 2 := Finset.sum_nonneg (fun c _ => sq_nonneg _)
  nlinarith [hnn]

/-- For `x ⟂ 𝟙` and `0 < q`, `‖M x‖ ≤ (1/√q)·‖x‖`. -/
lemma norm_le_inv_sqrt (x : EuclideanSpace ℝ (F × F)) (hq : 0 < q)
    (hx : (inner ℝ x (allOnes (F × F)) : ℝ) = 0) :
    ‖normalizedOp (affinePlane (F := F)) x‖ ≤ (1 / Real.sqrt q) * ‖x‖ := by
  have hqpos : (0:ℝ) < q := by exact_mod_cast hq
  -- `q²‖Mx‖² ≤ q‖x‖²` ⟹ `‖Mx‖² ≤ (1/q)‖x‖²`
  have hsq := sq_q_norm_sq_le (F := F) x hx
  have hMxsq : ‖normalizedOp (affinePlane (F := F)) x‖ ^ 2 ≤ (1 / (q : ℝ)) * ‖x‖ ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hqpos]
    nlinarith [hsq]
  -- take square roots: `(1/√q)‖x‖ = √((1/q)‖x‖²)`
  have hrhs : (1 / Real.sqrt q) * ‖x‖ = Real.sqrt ((1 / (q : ℝ)) * ‖x‖ ^ 2) := by
    rw [Real.sqrt_mul (by positivity), Real.sqrt_sq (norm_nonneg _), one_div, one_div,
      Real.sqrt_inv]
  rw [hrhs, ← Real.sqrt_sq (norm_nonneg (normalizedOp (affinePlane (F := F)) x))]
  exact Real.sqrt_le_sqrt hMxsq

/-! ### `lambda2 (affinePlane F) ≤ 1/√q` -/

/-- For `x ⟂ 𝟙` and `0 < q`, `rayleigh (affinePlane F) x ≤ 1/√q` (Cauchy–Schwarz and
`norm_le_inv_sqrt`). -/
lemma rayleigh_le_inv_sqrt (x : EuclideanSpace ℝ (F × F)) (hq : 0 < q)
    (hx : (inner ℝ x (allOnes (F × F)) : ℝ) = 0) :
    rayleigh (affinePlane (F := F)) x ≤ 1 / Real.sqrt q := by
  have hsqpos : (0:ℝ) < Real.sqrt q := by
    apply Real.sqrt_pos.mpr; exact_mod_cast hq
  rcases eq_or_ne x 0 with hx0 | hx0
  · subst hx0
    unfold rayleigh
    simp only [norm_zero]
    rw [show ((0:ℝ)) ^ 2 = 0 by ring, div_zero]
    positivity
  · have hnpos : (0:ℝ) < ‖x‖ ^ 2 := by positivity
    have hnb := norm_le_inv_sqrt (F := F) x hq hx
    unfold rayleigh
    rw [div_le_iff₀ hnpos]
    calc |(inner ℝ x (normalizedOp (affinePlane (F := F)) x) : ℝ)|
        ≤ ‖x‖ * ‖normalizedOp (affinePlane (F := F)) x‖ :=
          abs_real_inner_le_norm x (normalizedOp (affinePlane (F := F)) x)
      _ ≤ ‖x‖ * ((1 / Real.sqrt q) * ‖x‖) :=
          mul_le_mul_of_nonneg_left hnb (norm_nonneg _)
      _ = 1 / Real.sqrt q * ‖x‖ ^ 2 := by ring

/-- **The affine-plane spectral bound** (RVW §5.1): for `0 < q`, `λ(AP_q) ≤ 1/√q`. -/
theorem lambda2_affinePlane_le (hq : 0 < q) :
    lambda2 (affinePlane (F := F)) ≤ 1 / Real.sqrt q := by
  apply Real.sSup_le
  · rintro r ⟨x, _, hx, rfl⟩
    exact rayleigh_le_inv_sqrt (F := F) x hq hx
  · have hsqpos : (0:ℝ) < Real.sqrt q := by
      apply Real.sqrt_pos.mpr; exact_mod_cast hq
    positivity

end AffinePlane

end Expanders.ZigZag
