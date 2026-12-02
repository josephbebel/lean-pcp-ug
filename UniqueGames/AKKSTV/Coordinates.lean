import UniqueGames.VectorRelaxation
import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Coordinates and tensor powers

Section 2.4 of Arora–Khot–Kolla–Steurer–Tulsiani–Vishnoi (AKKSTV), *Unique Games on Expanding
Constraint Graphs are Easy*, builds, out of an SDP solution `{uᵢ}`, the single vector

`V_u = k^{-1/2} ∑ᵢ ‖uᵢ‖ ūᵢ^{⊗t}`,

where `⊗t` is the `t`-fold tensor power.  Only *one* property of tensor powers is used:

`⟪a^{⊗t}, b^{⊗t}⟫ = ⟪a, b⟫^t`.

Rather than build an inner-product structure on `PiTensorProduct` (Mathlib has none), this file
works with an explicit coordinate model.  A finite family of vectors of any real inner-product
space is first written in coordinates with respect to an orthonormal basis of its span
(`exists_coords`), and the `t`-fold tensor power of a coordinate vector `a : ι → ℝ` is the
coordinate vector

`tpow t a : (Fin t → ι) → ℝ`, `φ ↦ ∏ s, a (φ s)`,

for which `ip_tpow_tpow` is a two-line computation.

The ambient vectors here are plain functions `Φ → ℝ` with the explicit inner product `ip` and
squared distance `sqd`; no `PiLp` structure is used, so every later rewrite is a plain
`Finset` manipulation.  The file also proves Bessel's inequality (`bessel`) for orthogonal
families of norm at most one.
-/

namespace UniqueGames.AKKSTV

open scoped BigOperators InnerProductSpace

noncomputable section

/-! ## The coordinate inner product -/

variable {Φ J : Type*} [Fintype Φ]

/-- The standard inner product of two coordinate vectors. -/
def ip (x y : Φ → ℝ) : ℝ := ∑ φ, x φ * y φ

/-- The standard squared distance of two coordinate vectors. -/
def sqd (x y : Φ → ℝ) : ℝ := ∑ φ, (x φ - y φ) ^ 2

theorem ip_comm (x y : Φ → ℝ) : ip x y = ip y x :=
  Finset.sum_congr rfl fun _ _ => mul_comm _ _

theorem ip_self_nonneg (x : Φ → ℝ) : 0 ≤ ip x x :=
  Finset.sum_nonneg fun _ _ => mul_self_nonneg _

theorem sqd_nonneg (x y : Φ → ℝ) : 0 ≤ sqd x y :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- `‖x − y‖² = ‖x‖² − 2⟪x,y⟫ + ‖y‖²`. -/
theorem sqd_eq (x y : Φ → ℝ) : sqd x y = ip x x - 2 * ip x y + ip y y := by
  unfold sqd ip
  rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun φ _ => by ring

/-- A finite linear combination of coordinate vectors. -/
def lc [Fintype J] (n : J → ℝ) (g : J → Φ → ℝ) : Φ → ℝ := fun φ => ∑ j, n j * g j φ

theorem ip_lc_lc [Fintype J] (n m : J → ℝ) (g h : J → Φ → ℝ) :
    ip (lc n g) (lc m h) = ∑ i, ∑ j, n i * m j * ip (g i) (h j) := by
  unfold ip lc
  have hexp : ∀ φ : Φ, (∑ i, n i * g i φ) * (∑ j, m j * h j φ)
      = ∑ i, ∑ j, n i * m j * (g i φ * h j φ) := by
    intro φ
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun φ _ => hexp φ]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.mul_sum]

theorem ip_smul_left (a : ℝ) (x y : Φ → ℝ) : ip (fun φ => a * x φ) y = a * ip x y := by
  unfold ip
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => by ring

theorem ip_smul_smul (a b : ℝ) (x y : Φ → ℝ) :
    ip (fun φ => a * x φ) (fun φ => b * y φ) = a * b * ip x y := by
  unfold ip
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun φ _ => by ring

theorem ip_lc_right [Fintype J] (x : Φ → ℝ) (m : J → ℝ) (h : J → Φ → ℝ) :
    ip x (lc m h) = ∑ j, m j * ip x (h j) := by
  unfold ip lc
  have hexp : ∀ φ : Φ, x φ * (∑ j, m j * h j φ) = ∑ j, m j * (x φ * h j φ) := by
    intro φ
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  rw [Finset.sum_congr rfl fun φ _ => hexp φ, Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ => (Finset.mul_sum _ _ _).symm

/-- **Bessel's inequality** for an orthogonal family of vectors of norm at most one.  (The family
of *normalized* SDP vectors at a vertex is orthogonal with norms in `{0, 1}` — a vector of the
solution may vanish — so the orthonormal version of Mathlib does not apply directly.) -/
theorem bessel [Fintype J] (x : Φ → ℝ) (e : J → Φ → ℝ)
    (horth : ∀ i j, i ≠ j → ip (e i) (e j) = 0) (hnorm : ∀ i, ip (e i) (e i) ≤ 1) :
    ∑ j, (ip x (e j)) ^ 2 ≤ ip x x := by
  classical
  set c : J → ℝ := fun j => ip x (e j) with hc
  set y : Φ → ℝ := lc c e with hy
  have h1 : ip x y = ∑ j, (c j) ^ 2 := by
    rw [hy, ip_lc_right]
    exact Finset.sum_congr rfl fun j _ => by rw [hc]; ring
  have h2 : ip y y ≤ ∑ j, (c j) ^ 2 := by
    rw [hy, ip_lc_lc]
    have hdiag : ∀ i, (∑ j, c i * c j * ip (e i) (e j)) = (c i) ^ 2 * ip (e i) (e i) := by
      intro i
      rw [Finset.sum_eq_single i]
      · ring
      · intro j _ hji
        rw [horth i j (Ne.symm hji)]
        ring
      · intro hi
        exact absurd (Finset.mem_univ i) hi
    rw [Finset.sum_congr rfl fun i _ => hdiag i]
    refine Finset.sum_le_sum fun i _ => ?_
    nlinarith [sq_nonneg (c i), hnorm i]
  have h3 := sqd_nonneg x y
  rw [sqd_eq] at h3
  linarith

/-! ## Tensor powers -/

/-- The `t`-fold tensor power of a coordinate vector, in coordinates: the `φ`-th coordinate of
`a^{⊗t}` is `∏ₛ a (φ s)`. -/
def tpow {ι : Type*} (t : ℕ) (a : ι → ℝ) : (Fin t → ι) → ℝ := fun φ => ∏ s, a (φ s)

/-- **The only property of tensor powers used in this component**:
`⟪a^{⊗t}, b^{⊗t}⟫ = ⟪a, b⟫^t`. -/
theorem ip_tpow_tpow {ι : Type*} [Fintype ι] (t : ℕ) (a b : ι → ℝ) :
    ip (tpow t a) (tpow t b) = (ip a b) ^ t := by
  classical
  unfold ip tpow
  rw [Fintype.sum_pow]
  exact Finset.sum_congr rfl fun _ _ => (Finset.prod_mul_distrib).symm

/-! ## Writing a finite family of vectors in coordinates -/

/-- **Every finite family of vectors of a real inner-product space has an isometric coordinate
representation.**  Take an orthonormal basis of the (finite-dimensional) span. -/
theorem exists_coords {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype J] (f : J → H) :
    ∃ (d : ℕ) (c : J → (Fin d → ℝ)), ∀ p q, ip (c p) (c q) = ⟪f p, f q⟫_ℝ := by
  classical
  set S := Submodule.span ℝ (Set.range f) with hS
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range f)
  set b := stdOrthonormalBasis ℝ S with hb
  refine ⟨Module.finrank ℝ S,
    fun p => fun x => (b.repr ⟨f p, Submodule.subset_span ⟨p, rfl⟩⟩) x, ?_⟩
  intro p q
  have h : ip (fun x => (b.repr ⟨f p, Submodule.subset_span ⟨p, rfl⟩⟩) x)
      (fun x => (b.repr ⟨f q, Submodule.subset_span ⟨q, rfl⟩⟩) x)
      = ⟪b.repr ⟨f p, Submodule.subset_span ⟨p, rfl⟩⟩,
          b.repr ⟨f q, Submodule.subset_span ⟨q, rfl⟩⟩⟫_ℝ := by
    rw [PiLp.inner_apply]
    simp [ip, mul_comm]
  rw [h, LinearIsometryEquiv.inner_map_map]
  rfl

end

end UniqueGames.AKKSTV
