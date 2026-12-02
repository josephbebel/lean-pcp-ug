import Slice.BKM.Gap.Triangle
import Slice.BKM.Gap.DirichletForm

/-!
# The Section 4 comparison and Theorem B

Source: the notes *The BKM Balanced Multislice: Exact Extremizers, a Constant Spectral Gap, and
Robust Stability*, Sections 4 and 7.

This file proves the Section 4 comparison `⟨h,(T_n+I/2)h⟩ ≥ (1/24)⟨h,A₂h⟩` between the triangle
form and the disjoint double-transposition class sum `A₂`, and combines it with the
Dirichlet-form estimates of `Slice.BKM.Gap.DirichletForm` into Theorem B, the constant spectral
gap `⟨h, T_n h⟩ ≥ (-1/2 + c) ⟨h,h⟩` on `(1 ⊕ L₁)^⊥` (`walkOp_ge_of_perp_degreeOne`).

The comparison is proved by averaging over orbits of the coordinate action: an ordered disjoint
transposition pair together with a source vertex is sorted into one of finitely many colour
patterns, the coordinate and colour actions are transitive on each pattern, and an explicit local
trade at a base point bounds the average squared mixed difference on each pattern by `16` times
the triangle energy (`fullSource_sq_avg_leSourceOrbit`).

## Main results

* `actOnFun_disjointTranspositionOp_comm`: the class sum `A₂` commutes with the coordinate
  action.
* `innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall`: the Section 4 comparison.
* `walkOp_ge_of_perp_degreeOne`: Theorem B.
* `measureSymmDiff`: the normalized symmetric-difference distance used in Theorem C.
-/

noncomputable section

namespace Slice.BKM.Gap

open scoped BigOperators

/-- For a disjoint transposition pair `((i j), (k l))` and a vertex `x`, the colour pattern in
which both transpositions swap the same two colours in the same orientation:
`x_i ≠ x_j`, `x_k ≠ x_l`, `x_i = x_k` and `x_j = x_l`. -/
def samePatternSourceOrbit {n : ℕ}
    (q : DisjointTransPair (6 * n) × MultiSlice n) : Prop :=
  q.2.1 q.1.1.1 ≠ q.2.1 q.1.1.2.1 ∧
    q.2.1 q.1.1.2.2.1 ≠ q.2.1 q.1.1.2.2.2 ∧
    q.2.1 q.1.1.1 = q.2.1 q.1.1.2.2.1 ∧
    q.2.1 q.1.1.2.1 = q.2.1 q.1.1.2.2.2

/-- The pairs (disjoint transposition pair, vertex) in the colour pattern
`samePatternSourceOrbit`. -/
def SameSourceSourceOrbit (n : ℕ) :=
  {q : DisjointTransPair (6 * n) × MultiSlice n // samePatternSourceOrbit q}

instance sameSourceFintypeSourceOrbit {n : ℕ} : Fintype (SameSourceSourceOrbit n) := by
  classical
  exact Subtype.fintype _

/-- A coordinate permutation `τ` acts on disjoint transposition pairs by applying `τ` to all four
endpoints, i.e. by conjugating both transpositions. -/
def pairMapSourceOrbit {N : ℕ} (τ : Equiv.Perm (Fin N)) (p : DisjointTransPair N) :
    DisjointTransPair N :=
  ⟨(τ p.1.1, τ p.1.2.1, τ p.1.2.2.1, τ p.1.2.2.2), by
    rcases p.property with ⟨h01, h23, h02, h03, h12, h13⟩
    constructor
    · exact τ.injective.ne h01
    constructor
    · exact τ.injective.ne h23
    constructor
    · exact τ.injective.ne h02
    constructor
    · exact τ.injective.ne h03
    constructor
    · exact τ.injective.ne h12
    · exact τ.injective.ne h13⟩

lemma pairMapSourceOrbit_one {N : ℕ} (q : DisjointTransPair N) :
    pairMapSourceOrbit (1 : Equiv.Perm (Fin N)) q = q := by
  apply Subtype.ext
  rfl

lemma pairMapSourceOrbit_mul {N : ℕ} (g h : Equiv.Perm (Fin N))
    (q : DisjointTransPair N) :
    pairMapSourceOrbit (g * h) q = pairMapSourceOrbit g (pairMapSourceOrbit h q) := by
  apply Subtype.ext
  change ((g * h) q.1.1, (g * h) q.1.2.1,
    (g * h) q.1.2.2.1, (g * h) q.1.2.2.2) =
      (g (h q.1.1), g (h q.1.2.1),
        g (h q.1.2.2.1), g (h q.1.2.2.2))
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
    Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]

/-- Conjugation by `τ` as a bijection of ordered disjoint transposition pairs, with inverse
conjugation by `τ⁻¹`.  It reindexes the average defining `A₂` in the proof that `A₂` commutes with
the coordinate action. -/
def pairMapSourceOrbitEquiv {N : ℕ} (τ : Equiv.Perm (Fin N)) :
    DisjointTransPair N ≃ DisjointTransPair N where
  toFun := pairMapSourceOrbit τ
  invFun := pairMapSourceOrbit (τ⁻¹)
  left_inv := by
    intro p
    rw [← pairMapSourceOrbit_mul, inv_mul_cancel, pairMapSourceOrbit_one]
  right_inv := by
    intro p
    rw [← pairMapSourceOrbit_mul, mul_inv_cancel, pairMapSourceOrbit_one]

/-- Transporting a mixed difference through a coordinate permutation `ρ` conjugates both swaps:
`ρ · ((I - (i j))(I - (k l)) h) = (I - (ρ⁻¹i ρ⁻¹j))(I - (ρ⁻¹k ρ⁻¹l)) (ρ · h)`. -/
lemma actOnFun_mixedDifference_pairMap {n : ℕ} (ρ : Equiv.Perm (Fin (6 * n)))
    (p : DisjointTransPair (6 * n)) (h : MultiSlice n → ℝ) :
    actOnFun n ρ
        (mixedDifference n
          (Equiv.swap p.1.1 p.1.2.1)
          (Equiv.swap p.1.2.2.1 p.1.2.2.2) h) =
      mixedDifference n
        (Equiv.swap (ρ⁻¹ p.1.1) (ρ⁻¹ p.1.2.1))
        (Equiv.swap (ρ⁻¹ p.1.2.2.1) (ρ⁻¹ p.1.2.2.2))
        (actOnFun n ρ h) := by
  let τ' := Equiv.swap (ρ⁻¹ p.1.1) (ρ⁻¹ p.1.2.1)
  let σ' := Equiv.swap (ρ⁻¹ p.1.2.2.1) (ρ⁻¹ p.1.2.2.2)
  let τ := Equiv.swap p.1.1 p.1.2.1
  let σ := Equiv.swap p.1.2.2.1 p.1.2.2.2
  have hτ (x : MultiSlice n) :
      coordAct n ρ (coordAct n τ' x) = coordAct n τ (coordAct n ρ x) := by
    exact coordAct_swap_transport n ρ x
      (ρ⁻¹ p.1.1) (ρ⁻¹ p.1.2.1) p.1.1 p.1.2.1
      (by simp) (by simp)
  have hσ (x : MultiSlice n) :
      coordAct n ρ (coordAct n σ' x) = coordAct n σ (coordAct n ρ x) := by
    exact coordAct_swap_transport n ρ x
      (ρ⁻¹ p.1.2.2.1) (ρ⁻¹ p.1.2.2.2)
      p.1.2.2.1 p.1.2.2.2
      (by simp) (by simp)
  funext x
  change
    h (coordAct n ρ x) - h (coordAct n τ (coordAct n ρ x)) -
        h (coordAct n σ (coordAct n ρ x)) +
          h (coordAct n σ (coordAct n τ (coordAct n ρ x))) =
      h (coordAct n ρ x) - h (coordAct n ρ (coordAct n τ' x)) -
        h (coordAct n ρ (coordAct n σ' x)) +
          h (coordAct n ρ (coordAct n σ' (coordAct n τ' x)))
  rw [← hτ x, ← hσ x, ← hσ (coordAct n τ' x)]

/-- The Section 4 disjoint-double-transposition class sum `A₂` commutes with the coordinate
action: `ρ · (A₂ h) = A₂ (ρ · h)` for every coordinate permutation `ρ`. -/
theorem actOnFun_disjointTranspositionOp_comm (n : ℕ)
    (ρ : Equiv.Perm (Fin (6 * n))) (h : MultiSlice n → ℝ) :
    actOnFun n ρ (disjointTranspositionOp n h) =
      disjointTranspositionOp n (actOnFun n ρ h) := by
  funext x
  unfold disjointTranspositionOp
  change Probability.avg (fun p : DisjointTransPair (6 * n) =>
      mixedDifference n
        (Equiv.swap p.1.1 p.1.2.1)
        (Equiv.swap p.1.2.2.1 p.1.2.2.2) h (coordAct n ρ x)) =
    Probability.avg (fun p : DisjointTransPair (6 * n) =>
      mixedDifference n
        (Equiv.swap p.1.1 p.1.2.1)
        (Equiv.swap p.1.2.2.1 p.1.2.2.2)
        (actOnFun n ρ h) x)
  have hpoint : ∀ p : DisjointTransPair (6 * n),
      mixedDifference n
        (Equiv.swap p.1.1 p.1.2.1)
        (Equiv.swap p.1.2.2.1 p.1.2.2.2) h (coordAct n ρ x) =
      mixedDifference n
        (Equiv.swap (ρ⁻¹ p.1.1) (ρ⁻¹ p.1.2.1))
        (Equiv.swap (ρ⁻¹ p.1.2.2.1) (ρ⁻¹ p.1.2.2.2))
        (actOnFun n ρ h) x := by
    intro p
    exact congrFun (actOnFun_mixedDifference_pairMap ρ p h) x
  rw [show Probability.avg (fun p : DisjointTransPair (6 * n) =>
      mixedDifference n
        (Equiv.swap p.1.1 p.1.2.1)
        (Equiv.swap p.1.2.2.1 p.1.2.2.2) h (coordAct n ρ x)) =
      Probability.avg (fun p : DisjointTransPair (6 * n) =>
        mixedDifference n
          (Equiv.swap (ρ⁻¹ p.1.1) (ρ⁻¹ p.1.2.1))
          (Equiv.swap (ρ⁻¹ p.1.2.2.1) (ρ⁻¹ p.1.2.2.2))
          (actOnFun n ρ h) x) by
    apply Probability.avg_eq_of_const
    intro p
    exact hpoint p]
  have havg := Probability.avg_equiv (pairMapSourceOrbitEquiv ρ)
    (fun p : DisjointTransPair (6 * n) =>
      mixedDifference n
        (Equiv.swap (ρ⁻¹ p.1.1) (ρ⁻¹ p.1.2.1))
        (Equiv.swap (ρ⁻¹ p.1.2.2.1) (ρ⁻¹ p.1.2.2.2))
        (actOnFun n ρ h) x)
  simpa [pairMapSourceOrbitEquiv, pairMapSourceOrbit] using havg.symm

lemma colorRelabel_coordAct_atSourceOrbit (n : ℕ) (p : Equiv.Perm (Fin 3))
    (τ : Equiv.Perm (Fin (6 * n))) (x : MultiSlice n) (i : Fin (6 * n)) :
    (colorRelabel n p (coordAct n τ x)).1 (τ i) = p (x.1 i) := by
  change p (x.1 (τ.symm (τ i))) = p (x.1 i)
  rw [τ.symm_apply_apply]

lemma samePatternSourceOrbit_map {n : ℕ} (τ : Equiv.Perm (Fin (6 * n)))
    (p : Equiv.Perm (Fin 3))
    (q : DisjointTransPair (6 * n) × MultiSlice n)
    (hq : samePatternSourceOrbit q) :
    samePatternSourceOrbit
      (pairMapSourceOrbit τ q.1, colorRelabel n p (coordAct n τ q.2)) := by
  rcases hq with ⟨h01, h23, h02, h13⟩
  dsimp [samePatternSourceOrbit, pairMapSourceOrbit]
  simp only [colorRelabel_coordAct_atSourceOrbit]
  constructor
  · intro he
    apply h01
    exact p.injective he
  constructor
  · intro he
    apply h23
    exact p.injective he
  constructor
  · exact congrArg p h02
  · exact congrArg p h13

/-- The joint action of a coordinate permutation and a colour permutation on
`SameSourceSourceOrbit n`: conjugate the transposition pair by the coordinate permutation and
move the vertex by both permutations. -/
def sourceMapSourceOrbit {n : ℕ}
    (g : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (q : SameSourceSourceOrbit n) : SameSourceSourceOrbit n :=
  ⟨(pairMapSourceOrbit g.1 q.1.1,
      colorRelabel n g.2 (coordAct n g.1 q.1.2)),
    samePatternSourceOrbit_map g.1 g.2 q.1 q.2⟩

lemma sourceMapSourceOrbit_one {n : ℕ} (q : SameSourceSourceOrbit n) :
    sourceMapSourceOrbit
        ((1 : Equiv.Perm (Fin (6 * n))), (1 : Equiv.Perm (Fin 3))) q = q := by
  apply Subtype.ext
  change (pairMapSourceOrbit (1 : Equiv.Perm (Fin (6 * n))) q.1.1,
      colorRelabel n (1 : Equiv.Perm (Fin 3))
        (coordAct n (1 : Equiv.Perm (Fin (6 * n))) q.1.2)) = q.1
  rw [pairMapSourceOrbit_one]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext i
    change (1 : Equiv.Perm (Fin 3))
        (q.1.2.1 ((1 : Equiv.Perm (Fin (6 * n))).symm i)) = q.1.2.1 i
    rfl

lemma colorRelabel_coordAct_mulSourceOrbit {n : ℕ}
    (g h : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (x : MultiSlice n) :
    colorRelabel n (g.2 * h.2) (coordAct n (g.1 * h.1) x) =
      colorRelabel n g.2 (coordAct n g.1
        (colorRelabel n h.2 (coordAct n h.1 x))) := by
  apply Subtype.ext
  funext i
  change (g.2 * h.2) (x.1 ((g.1 * h.1).symm i)) =
    g.2 (h.2 (x.1 (h.1.symm (g.1.symm i))))
  rw [Equiv.Perm.mul_apply, Equiv.Perm.mul_def]
  rfl

lemma sourceMapSourceOrbit_mul {n : ℕ}
    (g h : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (q : SameSourceSourceOrbit n) :
    sourceMapSourceOrbit (g * h) q = sourceMapSourceOrbit g (sourceMapSourceOrbit h q) := by
  apply Subtype.ext
  change (pairMapSourceOrbit (g.1 * h.1) q.1.1,
      colorRelabel n (g.2 * h.2)
        (coordAct n (g.1 * h.1) q.1.2)) =
      (pairMapSourceOrbit g.1 (pairMapSourceOrbit h.1 q.1.1),
        colorRelabel n g.2
          (coordAct n g.1
            (colorRelabel n h.2 (coordAct n h.1 q.1.2))))
  rw [pairMapSourceOrbit_mul, colorRelabel_coordAct_mulSourceOrbit]

instance sourceMulActionSourceOrbit (n : ℕ) :
    MulAction (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
      (SameSourceSourceOrbit n) where
  smul g q := sourceMapSourceOrbit g q
  one_smul q := sourceMapSourceOrbit_one q
  mul_smul g h q := sourceMapSourceOrbit_mul g h q

/-- A colour permutation sending `a ↦ c` and `b ↦ d` (for `a ≠ b`, `c ≠ d`), and hence the third
colour of `a, b` to the third colour of `c, d`. -/
def twoColorPermSourceOrbit (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
    Equiv.Perm (Fin 3) :=
  (fin3PermOfTriple a b (thirdColor a b) hab
      (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm).symm.trans
    (fin3PermOfTriple c d (thirdColor c d) hcd
      (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm)

lemma twoColorPermSourceOrbit_left (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
    twoColorPermSourceOrbit a b c d hab hcd a = c := by
  let src := fin3PermOfTriple a b (thirdColor a b) hab
    (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm
  let tgt := fin3PermOfTriple c d (thirdColor c d) hcd
    (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm
  have hsrc0 : src 0 = a := by
    simpa [src] using fin3PermOfTriple_zero a b (thirdColor a b) hab
      (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm
  have htgt0 : tgt 0 = c := by
    simpa [tgt] using fin3PermOfTriple_zero c d (thirdColor c d) hcd
      (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm
  have hsrc : src.symm a = 0 := by
    rw [← hsrc0, src.symm_apply_apply]
  change tgt (src.symm a) = c
  rw [hsrc, htgt0]

lemma twoColorPermSourceOrbit_right (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
    twoColorPermSourceOrbit a b c d hab hcd b = d := by
  let src := fin3PermOfTriple a b (thirdColor a b) hab
    (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm
  let tgt := fin3PermOfTriple c d (thirdColor c d) hcd
    (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm
  have hsrc1 : src 1 = b := by
    simpa [src] using fin3PermOfTriple_one a b (thirdColor a b) hab
      (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm
  have htgt1 : tgt 1 = d := by
    simpa [tgt] using fin3PermOfTriple_one c d (thirdColor c d) hcd
      (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm
  have hsrc : src.symm b = 1 := by
    rw [← hsrc1, src.symm_apply_apply]
  change tgt (src.symm b) = d
  rw [hsrc, htgt1]

lemma sourceMapSourceOrbit_transitive {n : ℕ} (q q' : SameSourceSourceOrbit n) :
    ∃ g : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3),
      sourceMapSourceOrbit g q = q' := by
  let s₀ := q.1.1.1.1
  let s₁ := q.1.1.1.2.1
  let s₂ := q.1.1.1.2.2.1
  let s₃ := q.1.1.1.2.2.2
  let t₀ := q'.1.1.1.1
  let t₁ := q'.1.1.1.2.1
  let t₂ := q'.1.1.1.2.2.1
  let t₃ := q'.1.1.1.2.2.2
  have hs : samePatternSourceOrbit q.1 := q.2
  have ht : samePatternSourceOrbit q'.1 := q'.2
  dsimp [samePatternSourceOrbit] at hs ht
  have hs₀₁ : s₀ ≠ s₁ := q.1.1.property.1
  have hs₂₃ : s₂ ≠ s₃ := q.1.1.property.2.1
  have hs₀₂ : s₀ ≠ s₂ := q.1.1.property.2.2.1
  have hs₀₃ : s₀ ≠ s₃ := q.1.1.property.2.2.2.1
  have hs₁₂ : s₁ ≠ s₂ := q.1.1.property.2.2.2.2.1
  have hs₁₃ : s₁ ≠ s₃ := q.1.1.property.2.2.2.2.2
  have ht₀₁ : t₀ ≠ t₁ := q'.1.1.property.1
  have ht₂₃ : t₂ ≠ t₃ := q'.1.1.property.2.1
  have ht₀₂ : t₀ ≠ t₂ := q'.1.1.property.2.2.1
  have ht₀₃ : t₀ ≠ t₃ := q'.1.1.property.2.2.2.1
  have ht₁₂ : t₁ ≠ t₂ := q'.1.1.property.2.2.2.2.1
  have ht₁₃ : t₁ ≠ t₃ := q'.1.1.property.2.2.2.2.2
  let a := q.1.2.1 s₀
  let b := q.1.2.1 s₁
  let c := q'.1.2.1 t₀
  let d := q'.1.2.1 t₁
  have hab : a ≠ b := by
    simpa [a, b] using hs.1
  have hcd : c ≠ d := by
    simpa [c, d] using ht.1
  let ρ := twoColorPermSourceOrbit a b c d hab hcd
  have hρa : ρ a = c := by
    exact twoColorPermSourceOrbit_left a b c d hab hcd
  have hρb : ρ b = d := by
    exact twoColorPermSourceOrbit_right a b c d hab hcd
  let v := colorRelabel n ρ.symm q'.1.2
  have hρ0 : ρ (q.1.2.1 s₀) = q'.1.2.1 t₀ := by
    simpa [a, c] using hρa
  have hρ1 : ρ (q.1.2.1 s₁) = q'.1.2.1 t₁ := by
    simpa [b, d] using hρb
  have hv₀ : q.1.2.1 s₀ = v.1 t₀ := by
    change q.1.2.1 s₀ = ρ.symm (q'.1.2.1 t₀)
    rw [← hρ0, ρ.symm_apply_apply]
  have hv₁ : q.1.2.1 s₁ = v.1 t₁ := by
    change q.1.2.1 s₁ = ρ.symm (q'.1.2.1 t₁)
    rw [← hρ1, ρ.symm_apply_apply]
  have hv₂ : q.1.2.1 s₂ = v.1 t₂ := by
    change q.1.2.1 s₂ = ρ.symm (q'.1.2.1 t₂)
    have hsource : q.1.2.1 s₂ = q.1.2.1 s₀ := by
      simpa [s₀, s₂] using hs.2.2.1.symm
    have htarget : q'.1.2.1 t₂ = q'.1.2.1 t₀ := by
      simpa [t₀, t₂] using ht.2.2.1.symm
    rw [hsource, htarget, ← hρ0, ρ.symm_apply_apply]
  have hv₃ : q.1.2.1 s₃ = v.1 t₃ := by
    change q.1.2.1 s₃ = ρ.symm (q'.1.2.1 t₃)
    have hsource : q.1.2.1 s₃ = q.1.2.1 s₁ := by
      simpa [s₁, s₃] using hs.2.2.2.symm
    have htarget : q'.1.2.1 t₃ = q'.1.2.1 t₁ := by
      simpa [t₁, t₃] using ht.2.2.2.symm
    rw [hsource, htarget, ← hρ1, ρ.symm_apply_apply]
  have hmarked := markedCoordinatePerm_spec n q.1.2 v
    s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃
    hs₀₁ hs₀₂ hs₀₃ hs₁₂ hs₁₃ hs₂₃
    ht₀₁ ht₀₂ ht₀₃ ht₁₂ ht₁₃ ht₂₃
    hv₀ hv₁ hv₂ hv₃
  let τ := markedCoordinatePerm n q.1.2 v
    s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃
  have hbase : coordAct n τ q.1.2 = v := by
    simpa [τ] using hmarked.1
  have hm₀ : τ s₀ = t₀ := by simpa [τ] using hmarked.2.1
  have hm₁ : τ s₁ = t₁ := by simpa [τ] using hmarked.2.2.1
  have hm₂ : τ s₂ = t₂ := by simpa [τ] using hmarked.2.2.2.1
  have hm₃ : τ s₃ = t₃ := by simpa [τ] using hmarked.2.2.2.2
  have hpair : pairMapSourceOrbit τ q.1.1 = q'.1.1 := by
    apply Subtype.ext
    change (τ s₀, τ s₁, τ s₂, τ s₃) = (t₀, t₁, t₂, t₃)
    rw [hm₀, hm₁, hm₂, hm₃]
  have hback : colorRelabel n ρ v = q'.1.2 := by
    apply Subtype.ext
    funext i
    change ρ (ρ.symm (q'.1.2.1 i)) = q'.1.2.1 i
    exact ρ.apply_symm_apply _
  have hword : colorRelabel n ρ (coordAct n τ q.1.2) = q'.1.2 := by
    rw [hbase, hback]
  have hsource : sourceMapSourceOrbit (τ, ρ) q = q' := by
    apply Subtype.ext
    change (pairMapSourceOrbit τ q.1.1,
      colorRelabel n ρ (coordAct n τ q.1.2)) = q'.1
    rw [hpair, hword]
  exact ⟨(τ, ρ), hsource⟩

instance sourcePretransitiveSourceOrbit (n : ℕ) :
    MulAction.IsPretransitive
      (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
      (SameSourceSourceOrbit n) where
  exists_smul_eq q q' := by
    obtain ⟨g, hg⟩ := sourceMapSourceOrbit_transitive q q'
    exact ⟨g, hg⟩

lemma avg_sourceMapSourceOrbit_eq_avg (n : ℕ) (q : SameSourceSourceOrbit n)
    (f : SameSourceSourceOrbit n → ℝ) :
    Probability.avg (fun g :
        Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
      f (sourceMapSourceOrbit g q)) = Probability.avg f := by
  let := sourceMulActionSourceOrbit n
  let := sourcePretransitiveSourceOrbit n
  let : Fintype
      (MulAction.orbit
        (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) :=
    Fintype.ofFinite _
  let : Fintype
      (MulAction.stabilizer
        (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) :=
    Fintype.ofFinite _
  let : Nonempty
      (MulAction.orbit
        (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) :=
    ⟨⟨q, by simp⟩⟩
  let : Nonempty
      (MulAction.stabilizer
        (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) := ⟨1⟩
  change Probability.avg (fun g :
      Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) => f (g • q)) =
    Probability.avg f
  let e :=
    MulAction.orbitProdStabilizerEquivGroup
      (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q
  have he (r :
      MulAction.orbit
          (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q ×
        MulAction.stabilizer
          (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) :
      e r • q = r.1 := by
    let p :
        ((Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) ⧸
            MulAction.stabilizer
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) ×
          MulAction.stabilizer
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q :=
      (MulAction.orbitEquivQuotientStabilizer
        (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q r.1, r.2)
    have hp :
        (Subgroup.groupEquivQuotientProdSubgroup
          (s := MulAction.stabilizer
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) (e r)).1 =
          p.1 := by
      have hright :=
        (Subgroup.groupEquivQuotientProdSubgroup
          (s := MulAction.stabilizer
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q)).right_inv p
      exact congrArg Prod.fst hright
    have hquot :
        (QuotientGroup.mk (e r) :
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) ⧸
              MulAction.stabilizer
                (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) =
          MulAction.orbitEquivQuotientStabilizer
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q r.1 := by
      change (Subgroup.groupEquivQuotientProdSubgroup
        (s := MulAction.stabilizer
          (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q) (e r)).1 =
        MulAction.orbitEquivQuotientStabilizer
          (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q r.1
      exact hp
    have hact := congrArg
        (fun z :
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) ⧸
              MulAction.stabilizer
                (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          ((MulAction.orbitEquivQuotientStabilizer
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q).symm z :
              SameSourceSourceOrbit n)) hquot
    simpa [e] using hact
  have hgroup := Probability.avg_equiv e
    (fun g :
        Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) => f (g • q))
  have hprod :
      Probability.avg (fun r :
          MulAction.orbit
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q ×
            MulAction.stabilizer
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
        f (r.1 : SameSourceSourceOrbit n)) =
        Probability.avg (fun x :
            MulAction.orbit
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          Probability.avg (fun _ :
              MulAction.stabilizer
                (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
            f (x : SameSourceSourceOrbit n))) := by
    exact Probability.avg_prod_eq_avg_avg
      (fun x :
          MulAction.orbit
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
        fun _ :
            MulAction.stabilizer
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          f (x : SameSourceSourceOrbit n))
  have hinner :
      (fun x :
          MulAction.orbit
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
        Probability.avg (fun _ :
            MulAction.stabilizer
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          f (x : SameSourceSourceOrbit n))) =
      (fun x :
          MulAction.orbit
            (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
        f (x : SameSourceSourceOrbit n)) := by
    funext x
    exact Probability.avg_const (f (x : SameSourceSourceOrbit n))
  let eo :
      MulAction.orbit
          (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q ≃
        SameSourceSourceOrbit n :=
    (Set.equivOfEq
      (MulAction.orbit_eq_univ
        (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q)).trans
      (Equiv.Set.univ (SameSourceSourceOrbit n))
  have horbit := Probability.avg_equiv eo f
  calc
    Probability.avg (fun g :
        Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) => f (g • q)) =
        Probability.avg (fun r :
          MulAction.orbit
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q ×
            MulAction.stabilizer
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          f (e r • q)) := hgroup.symm
    _ = Probability.avg (fun r :
          MulAction.orbit
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q ×
            MulAction.stabilizer
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          f (r.1 : SameSourceSourceOrbit n)) := by
      apply Probability.avg_eq_of_const
      intro r
      rw [he]
    _ = Probability.avg (fun x :
          MulAction.orbit
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          Probability.avg (fun _ :
              MulAction.stabilizer
                (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
            f (x : SameSourceSourceOrbit n))) := hprod
    _ = Probability.avg (fun x :
          MulAction.orbit
              (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) q =>
          f (x : SameSourceSourceOrbit n)) := by
      rw [hinner]
    _ = Probability.avg f := by
      simpa [eo] using horbit

/-- Coordinate `0` of `Fin (6n)` (for `n ≥ 2`), one of the four coordinates carrying the base
transposition pair. -/
def e0SourceOrbit (n : ℕ) (hn : 2 ≤ n) : Fin (6 * n) :=
  Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (0 : Fin (6 * 2))

/-- Coordinate `1` of `Fin (6n)` (for `n ≥ 2`). -/
def e1SourceOrbit (n : ℕ) (hn : 2 ≤ n) : Fin (6 * n) :=
  Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (1 : Fin (6 * 2))

/-- Coordinate `2` of `Fin (6n)` (for `n ≥ 2`). -/
def e2SourceOrbit (n : ℕ) (hn : 2 ≤ n) : Fin (6 * n) :=
  Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (2 : Fin (6 * 2))

/-- Coordinate `3` of `Fin (6n)` (for `n ≥ 2`). -/
def e3SourceOrbit (n : ℕ) (hn : 2 ≤ n) : Fin (6 * n) :=
  Fin.castLE (by omega : 6 * 2 ≤ 6 * n) (3 : Fin (6 * 2))

/-- The base disjoint transposition pair `((e₀ e₁), (e₂ e₃))` on the first four coordinates. -/
def basePairSourceOrbit (n : ℕ) (hn : 2 ≤ n) : DisjointTransPair (6 * n) := by
  refine ⟨(e0SourceOrbit n hn, e1SourceOrbit n hn, e2SourceOrbit n hn, e3SourceOrbit n hn), ?_⟩
  have hcast : 6 * 2 ≤ 6 * n := by omega
  have h01 : e0SourceOrbit n hn ≠ e1SourceOrbit n hn := by
    intro h
    have h' := (Fin.castLE_injective hcast) h
    exact (by decide : (0 : Fin (6 * 2)) ≠ 1) h'
  have h23 : e2SourceOrbit n hn ≠ e3SourceOrbit n hn := by
    intro h
    have h' := (Fin.castLE_injective hcast) h
    exact (by decide : (2 : Fin (6 * 2)) ≠ 3) h'
  have h02 : e0SourceOrbit n hn ≠ e2SourceOrbit n hn := by
    intro h
    have h' := (Fin.castLE_injective hcast) h
    exact (by decide : (0 : Fin (6 * 2)) ≠ 2) h'
  have h03 : e0SourceOrbit n hn ≠ e3SourceOrbit n hn := by
    intro h
    have h' := (Fin.castLE_injective hcast) h
    exact (by decide : (0 : Fin (6 * 2)) ≠ 3) h'
  have h12 : e1SourceOrbit n hn ≠ e2SourceOrbit n hn := by
    intro h
    have h' := (Fin.castLE_injective hcast) h
    exact (by decide : (1 : Fin (6 * 2)) ≠ 2) h'
  have h13 : e1SourceOrbit n hn ≠ e3SourceOrbit n hn := by
    intro h
    have h' := (Fin.castLE_injective hcast) h
    exact (by decide : (1 : Fin (6 * 2)) ≠ 3) h'
  exact ⟨h01, h23, h02, h03, h12, h13⟩

lemma baseP_color0SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedP n hn).1 (e0SourceOrbit n hn) = 0 := by
  have h : (kernelPaddedP n hn).1 (e0SourceOrbit n hn) =
      kernelTradeP.1 (0 : Fin (6 * 2)) := by
    dsimp [kernelPaddedP, e0SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 0
  simpa [kernelTradeP] using h

lemma baseP_color1SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedP n hn).1 (e1SourceOrbit n hn) = 1 := by
  have h : (kernelPaddedP n hn).1 (e1SourceOrbit n hn) =
      kernelTradeP.1 (1 : Fin (6 * 2)) := by
    dsimp [kernelPaddedP, e1SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 1
  simpa [kernelTradeP] using h

lemma baseP_color2SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedP n hn).1 (e2SourceOrbit n hn) = 0 := by
  have h : (kernelPaddedP n hn).1 (e2SourceOrbit n hn) =
      kernelTradeP.1 (2 : Fin (6 * 2)) := by
    dsimp [kernelPaddedP, e2SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 2
  simpa [kernelTradeP] using h

lemma baseP_color3SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedP n hn).1 (e3SourceOrbit n hn) = 1 := by
  have h : (kernelPaddedP n hn).1 (e3SourceOrbit n hn) =
      kernelTradeP.1 (3 : Fin (6 * 2)) := by
    dsimp [kernelPaddedP, e3SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeP (kernelFillerW (n - 2)) 3
  simpa [kernelTradeP] using h

/-- The base point of `SameSourceSourceOrbit n`: the base pair `basePairSourceOrbit` together with
the padded trade word `kernelPaddedP n hn`, whose colours on `e₀, e₁, e₂, e₃` are `0, 1, 0, 1`. -/
def baseSameSourceSourceOrbit (n : ℕ) (hn : 2 ≤ n) : SameSourceSourceOrbit n := by
  refine ⟨(basePairSourceOrbit n hn, kernelPaddedP n hn), ?_⟩
  change
    (kernelPaddedP n hn).1 (e0SourceOrbit n hn) ≠
        (kernelPaddedP n hn).1 (e1SourceOrbit n hn) ∧
      (kernelPaddedP n hn).1 (e2SourceOrbit n hn) ≠
        (kernelPaddedP n hn).1 (e3SourceOrbit n hn) ∧
      (kernelPaddedP n hn).1 (e0SourceOrbit n hn) =
        (kernelPaddedP n hn).1 (e2SourceOrbit n hn) ∧
      (kernelPaddedP n hn).1 (e1SourceOrbit n hn) =
        (kernelPaddedP n hn).1 (e3SourceOrbit n hn)
  constructor
  · rw [baseP_color0SourceOrbit, baseP_color1SourceOrbit]
    decide
  constructor
  · rw [baseP_color2SourceOrbit, baseP_color3SourceOrbit]
    decide
  constructor
  · rw [baseP_color0SourceOrbit, baseP_color2SourceOrbit]
  · rw [baseP_color1SourceOrbit, baseP_color3SourceOrbit]

/-- The mixed difference `((I - τ)(I - σ) h)(x)` at a point `((τ, σ), x)` of
`SameSourceSourceOrbit n`. -/
def sourceDifferenceSourceOrbit (n : ℕ) (h : MultiSlice n → ℝ)
    (q : SameSourceSourceOrbit n) : ℝ :=
  mixedDifference n
    (Equiv.swap q.1.1.1.1 q.1.1.1.2.1)
    (Equiv.swap q.1.1.1.2.2.1 q.1.1.1.2.2.2)
    h q.1.2

lemma sourceMapSourceOrbit_trade (n : ℕ) (hn : 2 ≤ n)
    (g : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (h : MultiSlice n → ℝ) :
    sourceDifferenceSourceOrbit n h (sourceMapSourceOrbit g (baseSameSourceSourceOrbit n hn)) =
      triangleIncidence n h
        (colorRelabelTriangle n g.2
          (triangleMap n g.1 (kernelPaddedTrianglePAB n hn))) +
      triangleIncidence n h
        (colorRelabelTriangle n g.2
          (triangleMap n g.1 (kernelPaddedTriangleDSE n hn))) -
      triangleIncidence n h
        (colorRelabelTriangle n g.2
          (triangleMap n g.1 (kernelPaddedTriangleRAE n hn))) -
      triangleIncidence n h
        (colorRelabelTriangle n g.2
          (triangleMap n g.1 (kernelPaddedTriangleDQB n hn))) := by
  let τ := g.1
  let p := g.2
  let u := kernelPaddedP n hn
  let v := coordAct n τ u
  let e₀ := e0SourceOrbit n hn
  let e₁ := e1SourceOrbit n hn
  let e₂ := e2SourceOrbit n hn
  let e₃ := e3SourceOrbit n hn
  have htransport := transport_exchange_eq n h p τ u v
    e₀ e₁ e₂ e₃ (τ e₀) (τ e₁) (τ e₂) (τ e₃)
    (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)
  have hsource :
      (fun z => h (colorRelabel n p (coordAct n τ z))) u -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₀ e₁) u) -
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₂ e₃) u) +
          (fun z => h (colorRelabel n p (coordAct n τ z)))
            (coordAct n (Equiv.swap e₂ e₃)
              (coordAct n (Equiv.swap e₀ e₁) u)) =
        triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTrianglePAB n hn))) +
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDSE n hn))) -
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleRAE n hn))) -
          triangleIncidence n h
            (colorRelabelTriangle n p
              (triangleMap n τ (kernelPaddedTriangleDQB n hn))) := by
    have htrade := kernelPadded_sameColorPair_eval n hn
      (fun z => h (colorRelabel n p (coordAct n τ z)))
    have hPQ : coordAct n (Equiv.swap e₀ e₁) u = kernelPaddedQ n hn := by
      have hq := kernelPaddedP_coordAct_swap01 n hn
      rw [show e₀ = Fin.castLE (by omega : 6 * 2 ≤ 6 * n)
          (0 : Fin (6 * 2)) by apply Fin.ext; rfl,
        show e₁ = Fin.castLE (by omega : 6 * 2 ≤ 6 * n)
          (1 : Fin (6 * 2)) by apply Fin.ext; rfl]
      simpa [u] using hq
    have hPR : coordAct n (Equiv.swap e₂ e₃) u = kernelPaddedR n hn := by
      have hq := kernelPaddedP_coordAct_swap23 n hn
      rw [show e₂ = Fin.castLE (by omega : 6 * 2 ≤ 6 * n)
          (2 : Fin (6 * 2)) by apply Fin.ext; rfl,
        show e₃ = Fin.castLE (by omega : 6 * 2 ≤ 6 * n)
          (3 : Fin (6 * 2)) by apply Fin.ext; rfl]
      simpa [u] using hq
    have hQS : coordAct n (Equiv.swap e₂ e₃)
        (coordAct n (Equiv.swap e₀ e₁) u) = kernelPaddedS n hn := by
      rw [hPQ]
      have hq := kernelPaddedQ_coordAct_swap23 n hn
      rw [show e₂ = Fin.castLE (by omega : 6 * 2 ≤ 6 * n)
          (2 : Fin (6 * 2)) by apply Fin.ext; rfl,
        show e₃ = Fin.castLE (by omega : 6 * 2 ≤ 6 * n)
          (3 : Fin (6 * 2)) by apply Fin.ext; rfl]
      simpa [u] using hq
    rw [← hPQ, ← hPR, ← hQS] at htrade
    calc
      _ = (fun z => h (colorRelabel n p (coordAct n τ z))) u -
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₀ e₁) u) -
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₂ e₃) u) +
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (coordAct n (Equiv.swap e₂ e₃)
                (coordAct n (Equiv.swap e₀ e₁) u)) := by rfl
      _ = triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTrianglePAB n hn) +
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDSE n hn) -
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleRAE n hn) -
          triangleIncidence n
            (fun z => h (colorRelabel n p (coordAct n τ z)))
              (kernelPaddedTriangleDQB n hn) := htrade
      _ = _ := by
        rw [triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport,
          triangleIncidence_coordColor_transport]
  have htarget := htransport.trans hsource
  simpa [sourceDifferenceSourceOrbit, sourceMapSourceOrbit, baseSameSourceSourceOrbit,
    basePairSourceOrbit, pairMapSourceOrbit, τ, p, v, u, e₀, e₁, e₂, e₃,
    mixedDifference, actOnFun] using htarget

lemma colorRelabelTriangle_triangleMap_commuteSourceOrbit (n : ℕ)
    (p : Equiv.Perm (Fin 3)) (τ : Equiv.Perm (Fin (6 * n)))
    (C : Triangle n) :
    colorRelabelTriangle n p (triangleMap n τ C) =
      triangleMap n τ (colorRelabelTriangle n p C) := by
  apply Subtype.ext
  change Finset.image (colorRelabel n p)
      (Finset.image (coordActEquiv n τ) C.1) =
    Finset.image (coordActEquiv n τ)
      (Finset.image (colorRelabel n p) C.1)
  rw [Finset.image_image, Finset.image_image]
  have hfun :
      (⇑(colorRelabel n p) ∘ ⇑(coordActEquiv n τ)) =
        (⇑(coordActEquiv n τ) ∘ ⇑(colorRelabel n p)) := by
    funext x
    exact colorRelabel_coordAct_commute n p τ x
  rw [hfun]

lemma avg_coordColorTriangleSourceOrbit (n : ℕ) (hn : 2 ≤ n)
    (C : Triangle n) (f : Triangle n → ℝ) :
    Probability.avg (fun g :
        Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
      f (colorRelabelTriangle n g.2
        (triangleMap n g.1 C))) = Probability.avg f := by
  have hprod :
      Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        f (colorRelabelTriangle n g.2
          (triangleMap n g.1 C))) =
        Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) =>
          Probability.avg (fun p : Equiv.Perm (Fin 3) =>
            f (colorRelabelTriangle n p (triangleMap n τ C)))) := by
    exact Probability.avg_prod_eq_avg_avg
      (fun τ : Equiv.Perm (Fin (6 * n)) =>
        fun p : Equiv.Perm (Fin 3) =>
          f (colorRelabelTriangle n p (triangleMap n τ C)))
  have hcomm := avg_avg_comm_any
    (fun p : Equiv.Perm (Fin 3) =>
      fun τ : Equiv.Perm (Fin (6 * n)) =>
        f (colorRelabelTriangle n p (triangleMap n τ C)))
  have hfixed (p : Equiv.Perm (Fin 3)) :
      Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) =>
        f (colorRelabelTriangle n p (triangleMap n τ C))) = Probability.avg f := by
    have heq (τ : Equiv.Perm (Fin (6 * n))) :
        f (colorRelabelTriangle n p (triangleMap n τ C)) =
          f (triangleMap n τ (colorRelabelTriangle n p C)) := by
      rw [colorRelabelTriangle_triangleMap_commuteSourceOrbit]
    simp_rw [heq]
    exact avg_triangleMap_eq_avg n hn
      (colorRelabelTriangle n p C) f
  calc
    Probability.avg (fun g :
        Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
      f (colorRelabelTriangle n g.2
        (triangleMap n g.1 C))) =
        Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) =>
          Probability.avg (fun p : Equiv.Perm (Fin 3) =>
            f (colorRelabelTriangle n p (triangleMap n τ C)))) := hprod
    _ = Probability.avg (fun p : Equiv.Perm (Fin 3) =>
          Probability.avg (fun τ : Equiv.Perm (Fin (6 * n)) =>
            f (colorRelabelTriangle n p (triangleMap n τ C)))) := hcomm.symm
    _ = Probability.avg (fun p : Equiv.Perm (Fin 3) => Probability.avg f) := by
      apply Probability.avg_eq_of_const
      intro p
      exact hfixed p
    _ = Probability.avg f := by
      rw [Probability.avg_const]

lemma samePattern_sq_avg_leSourceOrbit (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) :
    Probability.avg (fun q : SameSourceSourceOrbit n =>
      (sourceDifferenceSourceOrbit n h q) ^ 2) ≤
      16 * Probability.avg (fun C : Triangle n =>
        (triangleIncidence n h C) ^ 2) := by
  let base := baseSameSourceSourceOrbit n hn
  let : Nonempty (SameSourceSourceOrbit n) := ⟨base⟩
  let F : SameSourceSourceOrbit n → ℝ := fun q =>
    (sourceDifferenceSourceOrbit n h q) ^ 2
  have hsource :
      Probability.avg F = Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        F (sourceMapSourceOrbit g base)) := by
    symm
    exact avg_sourceMapSourceOrbit_eq_avg n base F
  have hpoint (g :
      Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) :
      F (sourceMapSourceOrbit g base) ≤
        4 * ((triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTrianglePAB n hn)))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleDSE n hn)))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleRAE n hn)))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleDQB n hn)))) ^ 2) := by
    have ht := sourceMapSourceOrbit_trade n hn g h
    dsimp [F]
    rw [ht]
    exact fourTermSquare_le _ _ _ _
  calc
    Probability.avg (fun q : SameSourceSourceOrbit n =>
        (sourceDifferenceSourceOrbit n h q) ^ 2) = Probability.avg F := by
      rfl
    _ = Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        F (sourceMapSourceOrbit g base)) := hsource
    _ ≤ Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        4 * ((triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTrianglePAB n hn)))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleDSE n hn)))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleRAE n hn)))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleDQB n hn)))) ^ 2)) := by
      apply Probability.avg_le_avg
      exact hpoint
    _ = 4 * (Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTrianglePAB n hn)))) ^ 2) +
        Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleDSE n hn)))) ^ 2) +
        Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleRAE n hn)))) ^ 2) +
        Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 (kernelPaddedTriangleDQB n hn)))) ^ 2)) := by
      rw [show (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
          4 * ((triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTrianglePAB n hn)))) ^ 2 +
            (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTriangleDSE n hn)))) ^ 2 +
            (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTriangleRAE n hn)))) ^ 2 +
            (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTriangleDQB n hn)))) ^ 2)) =
          (fun g => 4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTrianglePAB n hn)))) ^ 2 +
            4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTriangleDSE n hn)))) ^ 2 +
            4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTriangleRAE n hn)))) ^ 2 +
            4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 (kernelPaddedTriangleDQB n hn)))) ^ 2) by
            funext g; ring,
        Probability.avg_add, Probability.avg_add, Probability.avg_add,
        Probability.avg_mul_left, Probability.avg_mul_left, Probability.avg_mul_left,
        Probability.avg_mul_left]
      ring
    _ = 16 * Probability.avg (fun C : Triangle n =>
          (triangleIncidence n h C) ^ 2) := by
      have hP := avg_coordColorTriangleSourceOrbit n hn
        (kernelPaddedTrianglePAB n hn)
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      have hD := avg_coordColorTriangleSourceOrbit n hn
        (kernelPaddedTriangleDSE n hn)
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      have hR := avg_coordColorTriangleSourceOrbit n hn
        (kernelPaddedTriangleRAE n hn)
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      have hQ := avg_coordColorTriangleSourceOrbit n hn
        (kernelPaddedTriangleDQB n hn)
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      rw [hP, hD, hR, hQ]
      ring

/-- The six colour patterns of a disjoint transposition pair `((i j), (k l))` at a vertex with
colours `a = x_i`, `b = x_j`, `c = x_k`, `d = x_l`, where both transpositions move the vertex
(`a ≠ b`, `c ≠ d`).  Pattern `0` is `a = c, b = d` and pattern `1` is `a = d, b = c`; in patterns
`2`-`5` the two transpositions share exactly one colour (`a = c`, `a = d`, `b = c`, `b = d`
respectively). -/
def patternRelSourceOrbit (r : Fin 6) (a b c d : Fin 3) : Prop :=
  a ≠ b ∧ c ≠ d ∧
    match r.1 with
    | 0 => a = c ∧ b = d
    | 1 => a = d ∧ b = c
    | 2 => a = c ∧ b ≠ d
    | 3 => a = d ∧ b ≠ c
    | 4 => b = c ∧ a ≠ d
    | 5 => b = d ∧ a ≠ c
    | _ => False

/-- The pairs (disjoint transposition pair, vertex) in colour pattern `r`. -/
def PatternSourceSourceOrbit (n : ℕ) (r : Fin 6) :=
  {q : DisjointTransPair (6 * n) × MultiSlice n //
    patternRelSourceOrbit r
      (q.2.1 q.1.1.1) (q.2.1 q.1.1.2.1)
      (q.2.1 q.1.1.2.2.1) (q.2.1 q.1.1.2.2.2)}

instance patternSourceFintypeSourceOrbit {n : ℕ} {r : Fin 6} :
    Fintype (PatternSourceSourceOrbit n r) := by
  classical
  exact Subtype.fintype _

lemma patternRelSourceOrbit_map {r : Fin 6}
    {a b c d : Fin 3} (h : patternRelSourceOrbit r a b c d)
    (p : Equiv.Perm (Fin 3)) :
    patternRelSourceOrbit r (p a) (p b) (p c) (p d) := by
  fin_cases r
  · exact ⟨p.injective.ne h.1, p.injective.ne h.2.1,
      congrArg p h.2.2.1, congrArg p h.2.2.2⟩
  · exact ⟨p.injective.ne h.1, p.injective.ne h.2.1,
      congrArg p h.2.2.1, congrArg p h.2.2.2⟩
  · exact ⟨p.injective.ne h.1, p.injective.ne h.2.1,
      congrArg p h.2.2.1, p.injective.ne h.2.2.2⟩
  · exact ⟨p.injective.ne h.1, p.injective.ne h.2.1,
      congrArg p h.2.2.1, p.injective.ne h.2.2.2⟩
  · exact ⟨p.injective.ne h.1, p.injective.ne h.2.1,
      congrArg p h.2.2.1, p.injective.ne h.2.2.2⟩
  · exact ⟨p.injective.ne h.1, p.injective.ne h.2.1,
      congrArg p h.2.2.1, p.injective.ne h.2.2.2⟩

/-- The joint action of coordinate and colour permutations on `PatternSourceSourceOrbit n r`. -/
def patternMapSourceOrbit {n : ℕ} {r : Fin 6}
    (g : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (q : PatternSourceSourceOrbit n r) : PatternSourceSourceOrbit n r :=
  ⟨(pairMapSourceOrbit g.1 q.1.1,
      colorRelabel n g.2 (coordAct n g.1 q.1.2)), by
    have hrel := patternRelSourceOrbit_map (r := r) q.2 g.2
    simpa only [pairMapSourceOrbit, colorRelabel_coordAct_atSourceOrbit] using hrel
  ⟩

lemma twoColorPermSourceOrbit_third (a b c d : Fin 3) (hab : a ≠ b) (hcd : c ≠ d) :
    twoColorPermSourceOrbit a b c d hab hcd (thirdColor a b) = thirdColor c d := by
  let src := fin3PermOfTriple a b (thirdColor a b) hab
    (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm
  let tgt := fin3PermOfTriple c d (thirdColor c d) hcd
    (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm
  have hsrc2 : src 2 = thirdColor a b := by
    simpa [src] using fin3PermOfTriple_two a b (thirdColor a b) hab
      (thirdColor_ne_left a b).symm (thirdColor_ne_right a b).symm
  have htgt2 : tgt 2 = thirdColor c d := by
    simpa [tgt] using fin3PermOfTriple_two c d (thirdColor c d) hcd
      (thirdColor_ne_left c d).symm (thirdColor_ne_right c d).symm
  have hsrc : src.symm (thirdColor a b) = 2 := by
    rw [← hsrc2, src.symm_apply_apply]
  change tgt (src.symm (thirdColor a b)) = thirdColor c d
  rw [hsrc, htgt2]

lemma patternColorTransportSourceOrbit {r : Fin 6}
    {a b c d a' b' c' d' : Fin 3}
    (h : patternRelSourceOrbit r a b c d)
    (h' : patternRelSourceOrbit r a' b' c' d') :
    ∃ ρ : Equiv.Perm (Fin 3),
      ρ a = a' ∧ ρ b = b' ∧ ρ c = c' ∧ ρ d = d' := by
  have hab : a ≠ b := h.1
  have h'ab : a' ≠ b' := h'.1
  let ρ := twoColorPermSourceOrbit a b a' b' hab h'ab
  have hρa : ρ a = a' := twoColorPermSourceOrbit_left a b a' b' hab h'ab
  have hρb : ρ b = b' := twoColorPermSourceOrbit_right a b a' b' hab h'ab
  fin_cases r
  · refine ⟨ρ, hρa, hρb, ?_, ?_⟩
    · calc
        ρ c = ρ a := congrArg ρ h.2.2.1.symm
        _ = a' := hρa
        _ = c' := h'.2.2.1
    · calc
        ρ d = ρ b := congrArg ρ h.2.2.2.symm
        _ = b' := hρb
        _ = d' := h'.2.2.2
  · refine ⟨ρ, hρa, hρb, ?_, ?_⟩
    · calc
        ρ c = ρ b := congrArg ρ h.2.2.2.symm
        _ = b' := hρb
        _ = c' := h'.2.2.2
    · calc
        ρ d = ρ a := congrArg ρ h.2.2.1.symm
        _ = a' := hρa
        _ = d' := h'.2.2.1
  · have hda : d ≠ a := by
      intro hda
      exact h.2.1 (h.2.2.1.symm.trans hda.symm)
    have h'da : d' ≠ a' := by
      intro h'da
      exact h'.2.1 (h'.2.2.1.symm.trans h'da.symm)
    have hdb : d ≠ b := h.2.2.2.symm
    have h'db : d' ≠ b' := h'.2.2.2.symm
    have hd : d = thirdColor a b :=
      (thirdColor_eq_of_ne hab hda hdb).symm
    have h'd : d' = thirdColor a' b' :=
      (thirdColor_eq_of_ne h'ab h'da h'db).symm
    refine ⟨ρ, hρa, hρb, ?_, ?_⟩
    · calc
        ρ c = ρ a := congrArg ρ h.2.2.1.symm
        _ = a' := hρa
        _ = c' := h'.2.2.1
    · calc
        ρ d = ρ (thirdColor a b) := congrArg ρ hd
        _ = thirdColor a' b' :=
          twoColorPermSourceOrbit_third a b a' b' hab h'ab
        _ = d' := h'd.symm
  · have hca : c ≠ a := by
      intro hca
      exact h.2.1 (hca.trans h.2.2.1)
    have h'ca : c' ≠ a' := by
      intro h'ca
      exact h'.2.1 (h'ca.trans h'.2.2.1)
    have hcb : c ≠ b := h.2.2.2.symm
    have h'cb : c' ≠ b' := h'.2.2.2.symm
    have hc : c = thirdColor a b :=
      (thirdColor_eq_of_ne hab hca hcb).symm
    have h'c : c' = thirdColor a' b' :=
      (thirdColor_eq_of_ne h'ab h'ca h'cb).symm
    refine ⟨ρ, hρa, hρb, ?_, ?_⟩
    · calc
        ρ c = ρ (thirdColor a b) := congrArg ρ hc
        _ = thirdColor a' b' :=
          twoColorPermSourceOrbit_third a b a' b' hab h'ab
        _ = c' := h'c.symm
    · calc
        ρ d = ρ a := congrArg ρ h.2.2.1.symm
        _ = a' := hρa
        _ = d' := h'.2.2.1
  · have hda : d ≠ a := h.2.2.2.symm
    have h'da : d' ≠ a' := h'.2.2.2.symm
    have hdb : d ≠ b := by
      intro hdb
      exact h.2.1 (h.2.2.1.symm.trans hdb.symm)
    have h'db : d' ≠ b' := by
      intro h'db
      exact h'.2.1 (h'.2.2.1.symm.trans h'db.symm)
    have hd : d = thirdColor a b :=
      (thirdColor_eq_of_ne hab hda hdb).symm
    have h'd : d' = thirdColor a' b' :=
      (thirdColor_eq_of_ne h'ab h'da h'db).symm
    refine ⟨ρ, hρa, hρb, ?_, ?_⟩
    · calc
        ρ c = ρ b := congrArg ρ h.2.2.1.symm
        _ = b' := hρb
        _ = c' := h'.2.2.1
    · calc
        ρ d = ρ (thirdColor a b) := congrArg ρ hd
        _ = thirdColor a' b' :=
          twoColorPermSourceOrbit_third a b a' b' hab h'ab
        _ = d' := h'd.symm
  · have hca : c ≠ a := h.2.2.2.symm
    have h'ca : c' ≠ a' := h'.2.2.2.symm
    have hcb : c ≠ b := by
      intro hcb
      exact h.2.1 (hcb.trans h.2.2.1)
    have h'cb : c' ≠ b' := by
      intro h'cb
      exact h'.2.1 (h'cb.trans h'.2.2.1)
    have hc : c = thirdColor a b :=
      (thirdColor_eq_of_ne hab hca hcb).symm
    have h'c : c' = thirdColor a' b' :=
      (thirdColor_eq_of_ne h'ab h'ca h'cb).symm
    refine ⟨ρ, hρa, hρb, ?_, ?_⟩
    · calc
        ρ c = ρ (thirdColor a b) := congrArg ρ hc
        _ = thirdColor a' b' :=
          twoColorPermSourceOrbit_third a b a' b' hab h'ab
        _ = c' := h'c.symm
    · calc
        ρ d = ρ b := congrArg ρ h.2.2.1.symm
        _ = b' := hρb
        _ = d' := h'.2.2.1
lemma patternMapSourceOrbit_one {n : ℕ} {r : Fin 6} (q : PatternSourceSourceOrbit n r) :
    patternMapSourceOrbit
        ((1 : Equiv.Perm (Fin (6 * n))), (1 : Equiv.Perm (Fin 3))) q = q := by
  apply Subtype.ext
  change (pairMapSourceOrbit (1 : Equiv.Perm (Fin (6 * n))) q.1.1,
      colorRelabel n (1 : Equiv.Perm (Fin 3))
        (coordAct n (1 : Equiv.Perm (Fin (6 * n))) q.1.2)) = q.1
  rw [pairMapSourceOrbit_one]
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    funext i
    change (1 : Equiv.Perm (Fin 3))
        (q.1.2.1 ((1 : Equiv.Perm (Fin (6 * n))).symm i)) = q.1.2.1 i
    rfl

lemma patternMapSourceOrbit_mul {n : ℕ} {r : Fin 6}
    (g h : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (q : PatternSourceSourceOrbit n r) :
    patternMapSourceOrbit (g * h) q = patternMapSourceOrbit g (patternMapSourceOrbit h q) := by
  apply Subtype.ext
  change (pairMapSourceOrbit (g.1 * h.1) q.1.1,
      colorRelabel n (g.2 * h.2)
        (coordAct n (g.1 * h.1) q.1.2)) =
      (pairMapSourceOrbit g.1 (pairMapSourceOrbit h.1 q.1.1),
        colorRelabel n g.2
          (coordAct n g.1
            (colorRelabel n h.2 (coordAct n h.1 q.1.2))))
  rw [pairMapSourceOrbit_mul, colorRelabel_coordAct_mulSourceOrbit]

instance patternMulActionSourceOrbit (n : ℕ) (r : Fin 6) :
    MulAction (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
      (PatternSourceSourceOrbit n r) where
  smul g q := patternMapSourceOrbit g q
  one_smul q := patternMapSourceOrbit_one q
  mul_smul g h q := patternMapSourceOrbit_mul g h q

lemma patternMapSourceOrbit_transitive {n : ℕ} {r : Fin 6}
    (q q' : PatternSourceSourceOrbit n r) :
    ∃ g : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3),
      patternMapSourceOrbit g q = q' := by
  let s₀ := q.1.1.1.1
  let s₁ := q.1.1.1.2.1
  let s₂ := q.1.1.1.2.2.1
  let s₃ := q.1.1.1.2.2.2
  let t₀ := q'.1.1.1.1
  let t₁ := q'.1.1.1.2.1
  let t₂ := q'.1.1.1.2.2.1
  let t₃ := q'.1.1.1.2.2.2
  have hs : patternRelSourceOrbit r
      (q.1.2.1 s₀) (q.1.2.1 s₁) (q.1.2.1 s₂) (q.1.2.1 s₃) := q.2
  have ht : patternRelSourceOrbit r
      (q'.1.2.1 t₀) (q'.1.2.1 t₁) (q'.1.2.1 t₂) (q'.1.2.1 t₃) := q'.2
  have hcolor := patternColorTransportSourceOrbit hs ht
  rcases hcolor with ⟨ρ, hρ₀, hρ₁, hρ₂, hρ₃⟩
  have hs₀₁ : s₀ ≠ s₁ := q.1.1.property.1
  have hs₂₃ : s₂ ≠ s₃ := q.1.1.property.2.1
  have hs₀₂ : s₀ ≠ s₂ := q.1.1.property.2.2.1
  have hs₀₃ : s₀ ≠ s₃ := q.1.1.property.2.2.2.1
  have hs₁₂ : s₁ ≠ s₂ := q.1.1.property.2.2.2.2.1
  have hs₁₃ : s₁ ≠ s₃ := q.1.1.property.2.2.2.2.2
  have ht₀₁ : t₀ ≠ t₁ := q'.1.1.property.1
  have ht₂₃ : t₂ ≠ t₃ := q'.1.1.property.2.1
  have ht₀₂ : t₀ ≠ t₂ := q'.1.1.property.2.2.1
  have ht₀₃ : t₀ ≠ t₃ := q'.1.1.property.2.2.2.1
  have ht₁₂ : t₁ ≠ t₂ := q'.1.1.property.2.2.2.2.1
  have ht₁₃ : t₁ ≠ t₃ := q'.1.1.property.2.2.2.2.2
  let v := colorRelabel n ρ.symm q'.1.2
  have hv₀ : q.1.2.1 s₀ = v.1 t₀ := by
    change q.1.2.1 s₀ = ρ.symm (q'.1.2.1 t₀)
    rw [← hρ₀, ρ.symm_apply_apply]
  have hv₁ : q.1.2.1 s₁ = v.1 t₁ := by
    change q.1.2.1 s₁ = ρ.symm (q'.1.2.1 t₁)
    rw [← hρ₁, ρ.symm_apply_apply]
  have hv₂ : q.1.2.1 s₂ = v.1 t₂ := by
    change q.1.2.1 s₂ = ρ.symm (q'.1.2.1 t₂)
    rw [← hρ₂, ρ.symm_apply_apply]
  have hv₃ : q.1.2.1 s₃ = v.1 t₃ := by
    change q.1.2.1 s₃ = ρ.symm (q'.1.2.1 t₃)
    rw [← hρ₃, ρ.symm_apply_apply]
  have hmarked := markedCoordinatePerm_spec n q.1.2 v
    s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃
    hs₀₁ hs₀₂ hs₀₃ hs₁₂ hs₁₃ hs₂₃
    ht₀₁ ht₀₂ ht₀₃ ht₁₂ ht₁₃ ht₂₃
    hv₀ hv₁ hv₂ hv₃
  let τ := markedCoordinatePerm n q.1.2 v
    s₀ s₁ s₂ s₃ t₀ t₁ t₂ t₃
  have hbase : coordAct n τ q.1.2 = v := by
    simpa [τ] using hmarked.1
  have hm₀ : τ s₀ = t₀ := by simpa [τ] using hmarked.2.1
  have hm₁ : τ s₁ = t₁ := by simpa [τ] using hmarked.2.2.1
  have hm₂ : τ s₂ = t₂ := by simpa [τ] using hmarked.2.2.2.1
  have hm₃ : τ s₃ = t₃ := by simpa [τ] using hmarked.2.2.2.2
  have hpair : pairMapSourceOrbit τ q.1.1 = q'.1.1 := by
    apply Subtype.ext
    change (τ s₀, τ s₁, τ s₂, τ s₃) = (t₀, t₁, t₂, t₃)
    rw [hm₀, hm₁, hm₂, hm₃]
  have hback : colorRelabel n ρ v = q'.1.2 := by
    apply Subtype.ext
    funext i
    change ρ (ρ.symm (q'.1.2.1 i)) = q'.1.2.1 i
    exact ρ.apply_symm_apply _
  have hword : colorRelabel n ρ (coordAct n τ q.1.2) = q'.1.2 := by
    rw [hbase, hback]
  have hsource : patternMapSourceOrbit (τ, ρ) q = q' := by
    apply Subtype.ext
    change (pairMapSourceOrbit τ q.1.1,
      colorRelabel n ρ (coordAct n τ q.1.2)) = q'.1
    rw [hpair, hword]
  exact ⟨(τ, ρ), hsource⟩

instance patternPretransitiveSourceOrbit (n : ℕ) (r : Fin 6) :
    MulAction.IsPretransitive
      (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
      (PatternSourceSourceOrbit n r) where
  exists_smul_eq q q' := by
    obtain ⟨g, hg⟩ := patternMapSourceOrbit_transitive q q'
    exact ⟨g, hg⟩

lemma avg_smul_eq_avg_of_pretransitive
    {G X : Type*} [Fintype G] [Fintype X] [Group G] [MulAction G X]
    [MulAction.IsPretransitive G X] (x : X) (f : X → ℝ) :
    Probability.avg (fun g : G => f (g • x)) = Probability.avg f := by
  let : Fintype (MulAction.orbit G x) := Fintype.ofFinite _
  let : Fintype (MulAction.stabilizer G x) := Fintype.ofFinite _
  let : Nonempty (MulAction.orbit G x) := ⟨⟨x, by simp⟩⟩
  let : Nonempty (MulAction.stabilizer G x) := ⟨1⟩
  let e := MulAction.orbitProdStabilizerEquivGroup G x
  have he (r : MulAction.orbit G x × MulAction.stabilizer G x) :
      e r • x = r.1 := by
    let p : (G ⧸ MulAction.stabilizer G x) × MulAction.stabilizer G x :=
      (MulAction.orbitEquivQuotientStabilizer G x r.1, r.2)
    have hp :
        (Subgroup.groupEquivQuotientProdSubgroup
          (s := MulAction.stabilizer G x) (e r)).1 = p.1 := by
      have hright :=
        (Subgroup.groupEquivQuotientProdSubgroup
          (s := MulAction.stabilizer G x)).right_inv p
      exact congrArg Prod.fst hright
    have hquot :
        (QuotientGroup.mk (e r) : G ⧸ MulAction.stabilizer G x) =
          MulAction.orbitEquivQuotientStabilizer G x r.1 := by
      change (Subgroup.groupEquivQuotientProdSubgroup
        (s := MulAction.stabilizer G x) (e r)).1 =
        MulAction.orbitEquivQuotientStabilizer G x r.1
      exact hp
    have hact := congrArg
        (fun z : G ⧸ MulAction.stabilizer G x =>
          ((MulAction.orbitEquivQuotientStabilizer G x).symm z : X)) hquot
    simpa [e] using hact
  have hgroup := Probability.avg_equiv e (fun g : G => f (g • x))
  have hprod :
      Probability.avg (fun r : MulAction.orbit G x × MulAction.stabilizer G x =>
        f (r.1 : X)) =
        Probability.avg (fun y : MulAction.orbit G x =>
          Probability.avg (fun _ : MulAction.stabilizer G x => f (y : X))) := by
    exact Probability.avg_prod_eq_avg_avg
      (fun y : MulAction.orbit G x =>
        fun _ : MulAction.stabilizer G x => f (y : X))
  have hinner :
      (fun y : MulAction.orbit G x =>
        Probability.avg (fun _ : MulAction.stabilizer G x => f (y : X))) =
      (fun y : MulAction.orbit G x => f (y : X)) := by
    funext y
    exact Probability.avg_const (f (y : X))
  let eo : MulAction.orbit G x ≃ X :=
    (Set.equivOfEq (MulAction.orbit_eq_univ G x)).trans
      (Equiv.Set.univ X)
  have horbit := Probability.avg_equiv eo f
  calc
    Probability.avg (fun g : G => f (g • x)) =
        Probability.avg (fun r : MulAction.orbit G x × MulAction.stabilizer G x =>
          f (e r • x)) := hgroup.symm
    _ = Probability.avg (fun r : MulAction.orbit G x × MulAction.stabilizer G x =>
          f (r.1 : X)) := by
      apply Probability.avg_eq_of_const
      intro r
      rw [he]
    _ = Probability.avg (fun y : MulAction.orbit G x =>
          Probability.avg (fun _ : MulAction.stabilizer G x => f (y : X))) := hprod
    _ = Probability.avg (fun y : MulAction.orbit G x => f (y : X)) := by
      rw [hinner]
    _ = Probability.avg f := by
      simpa [eo] using horbit

/-- The base transposition pair for pattern `r`: a pair supported on `e₀, …, e₃`, with the
endpoints ordered so that the base word of pattern `r` realizes that pattern. -/
def patternBasePairSourceOrbit (n : ℕ) (hn : 2 ≤ n) (r : Fin 6) :
    DisjointTransPair (6 * n) := by
  let e₀ := e0SourceOrbit n hn
  let e₁ := e1SourceOrbit n hn
  let e₂ := e2SourceOrbit n hn
  let e₃ := e3SourceOrbit n hn
  have h01' : e₀ ≠ e₁ := by
    simpa [basePairSourceOrbit, e₀, e₁] using (basePairSourceOrbit n hn).property.1
  have h23' : e₂ ≠ e₃ := by
    simpa [basePairSourceOrbit, e₂, e₃] using (basePairSourceOrbit n hn).property.2.1
  have h02' : e₀ ≠ e₂ := by
    simpa [basePairSourceOrbit, e₀, e₂] using (basePairSourceOrbit n hn).property.2.2.1
  have h03' : e₀ ≠ e₃ := by
    simpa [basePairSourceOrbit, e₀, e₃] using (basePairSourceOrbit n hn).property.2.2.2.1
  have h12' : e₁ ≠ e₂ := by
    simpa [basePairSourceOrbit, e₁, e₂] using (basePairSourceOrbit n hn).property.2.2.2.2.1
  have h13' : e₁ ≠ e₃ := by
    simpa [basePairSourceOrbit, e₁, e₃] using (basePairSourceOrbit n hn).property.2.2.2.2.2
  let p₀ : DisjointTransPair (6 * n) := basePairSourceOrbit n hn
  let p₁ : DisjointTransPair (6 * n) :=
    ⟨(e₀, e₁, e₃, e₂), ⟨h01', h23'.symm, h03', h02', h13', h12'⟩⟩
  let p₂ : DisjointTransPair (6 * n) := basePairSourceOrbit n hn
  let p₃ : DisjointTransPair (6 * n) := p₁
  let p₄ : DisjointTransPair (6 * n) :=
    ⟨(e₁, e₀, e₂, e₃), ⟨h01'.symm, h23', h12', h13', h02', h03'⟩⟩
  let p₅ : DisjointTransPair (6 * n) :=
    ⟨(e₁, e₀, e₃, e₂), ⟨h01'.symm, h23'.symm, h13', h12', h03', h02'⟩⟩
  exact Fin.cases p₀
    (fun r => Fin.cases p₁
      (fun r => Fin.cases p₂
        (fun r => Fin.cases p₃
          (fun r => Fin.cases p₄
            (fun r => Fin.cases p₅
              (fun r => nomatch r) r) r) r) r) r) r

lemma baseDifferentP_color0SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedDifferentP n hn).1 (e0SourceOrbit n hn) = 0 := by
  have h : (kernelPaddedDifferentP n hn).1 (e0SourceOrbit n hn) =
      kernelTradeDifferentP.1 (0 : Fin (6 * 2)) := by
    dsimp [kernelPaddedDifferentP, e0SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 0
  simpa [kernelTradeDifferentP] using h

lemma baseDifferentP_color1SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedDifferentP n hn).1 (e1SourceOrbit n hn) = 1 := by
  have h : (kernelPaddedDifferentP n hn).1 (e1SourceOrbit n hn) =
      kernelTradeDifferentP.1 (1 : Fin (6 * 2)) := by
    dsimp [kernelPaddedDifferentP, e1SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 1
  simpa [kernelTradeDifferentP] using h

lemma baseDifferentP_color2SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedDifferentP n hn).1 (e2SourceOrbit n hn) = 0 := by
  have h : (kernelPaddedDifferentP n hn).1 (e2SourceOrbit n hn) =
      kernelTradeDifferentP.1 (2 : Fin (6 * 2)) := by
    dsimp [kernelPaddedDifferentP, e2SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 2
  simpa [kernelTradeDifferentP] using h

lemma baseDifferentP_color3SourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    (kernelPaddedDifferentP n hn).1 (e3SourceOrbit n hn) = 2 := by
  have h : (kernelPaddedDifferentP n hn).1 (e3SourceOrbit n hn) =
      kernelTradeDifferentP.1 (3 : Fin (6 * 2)) := by
    dsimp [kernelPaddedDifferentP, e3SourceOrbit]
    exact kernelPadRaw_left n hn kernelTradeDifferentP (kernelFillerW (n - 2)) 3
  simpa [kernelTradeDifferentP] using h

/-- The base point of `PatternSourceSourceOrbit n r`: `patternBasePairSourceOrbit n hn r` together
with a padded trade word whose colours on `e₀, …, e₃` realize pattern `r`. -/
def patternBaseSourceSourceOrbit (n : ℕ) (hn : 2 ≤ n) (r : Fin 6) :
    PatternSourceSourceOrbit n r := by
  let e₀ := e0SourceOrbit n hn
  let e₁ := e1SourceOrbit n hn
  let e₂ := e2SourceOrbit n hn
  let e₃ := e3SourceOrbit n hn
  have h01 : e₀ ≠ e₁ := by
    simpa [basePairSourceOrbit, e₀, e₁] using (basePairSourceOrbit n hn).property.1
  have h23 : e₂ ≠ e₃ := by
    simpa [basePairSourceOrbit, e₂, e₃] using (basePairSourceOrbit n hn).property.2.1
  have h02 : e₀ ≠ e₂ := by
    simpa [basePairSourceOrbit, e₀, e₂] using (basePairSourceOrbit n hn).property.2.2.1
  have h03 : e₀ ≠ e₃ := by
    simpa [basePairSourceOrbit, e₀, e₃] using (basePairSourceOrbit n hn).property.2.2.2.1
  have h12 : e₁ ≠ e₂ := by
    simpa [basePairSourceOrbit, e₁, e₂] using (basePairSourceOrbit n hn).property.2.2.2.2.1
  have h13 : e₁ ≠ e₃ := by
    simpa [basePairSourceOrbit, e₁, e₃] using (basePairSourceOrbit n hn).property.2.2.2.2.2
  let p₀ : DisjointTransPair (6 * n) := basePairSourceOrbit n hn
  let p₁ : DisjointTransPair (6 * n) :=
    ⟨(e₀, e₁, e₃, e₂), ⟨h01, h23.symm, h03, h02, h13, h12⟩⟩
  let p₂ : DisjointTransPair (6 * n) := basePairSourceOrbit n hn
  let p₃ : DisjointTransPair (6 * n) := p₁
  let p₄ : DisjointTransPair (6 * n) :=
    ⟨(e₁, e₀, e₂, e₃), ⟨h01.symm, h23, h12, h13, h02, h03⟩⟩
  let p₅ : DisjointTransPair (6 * n) :=
    ⟨(e₁, e₀, e₃, e₂), ⟨h01.symm, h23.symm, h13, h12, h03, h02⟩⟩
  let s₀ : PatternSourceSourceOrbit n 0 := by
    refine ⟨(p₀, kernelPaddedP n hn), ?_⟩
    change
      (kernelPaddedP n hn).1 e₀ ≠ (kernelPaddedP n hn).1 e₁ ∧
        (kernelPaddedP n hn).1 e₂ ≠ (kernelPaddedP n hn).1 e₃ ∧
        ((kernelPaddedP n hn).1 e₀ = (kernelPaddedP n hn).1 e₂ ∧
          (kernelPaddedP n hn).1 e₁ = (kernelPaddedP n hn).1 e₃)
    rw [baseP_color0SourceOrbit, baseP_color1SourceOrbit,
      baseP_color2SourceOrbit, baseP_color3SourceOrbit]
    decide
  let s₁ : PatternSourceSourceOrbit n 1 := by
    refine ⟨(p₁, kernelPaddedP n hn), ?_⟩
    change
      (kernelPaddedP n hn).1 e₀ ≠ (kernelPaddedP n hn).1 e₁ ∧
        (kernelPaddedP n hn).1 e₃ ≠ (kernelPaddedP n hn).1 e₂ ∧
        ((kernelPaddedP n hn).1 e₀ = (kernelPaddedP n hn).1 e₂ ∧
          (kernelPaddedP n hn).1 e₁ = (kernelPaddedP n hn).1 e₃)
    rw [baseP_color0SourceOrbit, baseP_color1SourceOrbit,
      baseP_color2SourceOrbit, baseP_color3SourceOrbit]
    decide
  let s₂ : PatternSourceSourceOrbit n 2 := by
    refine ⟨(p₂, kernelPaddedDifferentP n hn), ?_⟩
    change
      (kernelPaddedDifferentP n hn).1 e₀ ≠
          (kernelPaddedDifferentP n hn).1 e₁ ∧
        (kernelPaddedDifferentP n hn).1 e₂ ≠
          (kernelPaddedDifferentP n hn).1 e₃ ∧
        ((kernelPaddedDifferentP n hn).1 e₀ =
            (kernelPaddedDifferentP n hn).1 e₂ ∧
          (kernelPaddedDifferentP n hn).1 e₁ ≠
            (kernelPaddedDifferentP n hn).1 e₃)
    rw [baseDifferentP_color0SourceOrbit, baseDifferentP_color1SourceOrbit,
      baseDifferentP_color2SourceOrbit, baseDifferentP_color3SourceOrbit]
    decide
  let s₃ : PatternSourceSourceOrbit n 3 := by
    refine ⟨(p₃, kernelPaddedDifferentP n hn), ?_⟩
    change
      (kernelPaddedDifferentP n hn).1 e₀ ≠
          (kernelPaddedDifferentP n hn).1 e₁ ∧
        (kernelPaddedDifferentP n hn).1 e₃ ≠
          (kernelPaddedDifferentP n hn).1 e₂ ∧
        ((kernelPaddedDifferentP n hn).1 e₀ =
            (kernelPaddedDifferentP n hn).1 e₂ ∧
          (kernelPaddedDifferentP n hn).1 e₁ ≠
            (kernelPaddedDifferentP n hn).1 e₃)
    rw [baseDifferentP_color0SourceOrbit, baseDifferentP_color1SourceOrbit,
      baseDifferentP_color2SourceOrbit, baseDifferentP_color3SourceOrbit]
    decide
  let s₄ : PatternSourceSourceOrbit n 4 := by
    refine ⟨(p₄, kernelPaddedDifferentP n hn), ?_⟩
    dsimp [p₄]
    norm_num [patternRelSourceOrbit]
    change
      (kernelPaddedDifferentP n hn).1 e₁ ≠
          (kernelPaddedDifferentP n hn).1 e₀ ∧
        (kernelPaddedDifferentP n hn).1 e₂ ≠
          (kernelPaddedDifferentP n hn).1 e₃ ∧
        ((kernelPaddedDifferentP n hn).1 e₀ =
            (kernelPaddedDifferentP n hn).1 e₂ ∧
          (kernelPaddedDifferentP n hn).1 e₁ ≠
            (kernelPaddedDifferentP n hn).1 e₃)
    rw [baseDifferentP_color0SourceOrbit, baseDifferentP_color1SourceOrbit,
      baseDifferentP_color2SourceOrbit, baseDifferentP_color3SourceOrbit]
    decide
  let s₅ : PatternSourceSourceOrbit n 5 := by
    refine ⟨(p₅, kernelPaddedDifferentP n hn), ?_⟩
    dsimp [p₅]
    norm_num [patternRelSourceOrbit]
    change
      (kernelPaddedDifferentP n hn).1 e₁ ≠
          (kernelPaddedDifferentP n hn).1 e₀ ∧
        (kernelPaddedDifferentP n hn).1 e₃ ≠
          (kernelPaddedDifferentP n hn).1 e₂ ∧
        ((kernelPaddedDifferentP n hn).1 e₀ =
            (kernelPaddedDifferentP n hn).1 e₂ ∧
          (kernelPaddedDifferentP n hn).1 e₁ ≠
            (kernelPaddedDifferentP n hn).1 e₃)
    rw [baseDifferentP_color0SourceOrbit, baseDifferentP_color1SourceOrbit,
      baseDifferentP_color2SourceOrbit, baseDifferentP_color3SourceOrbit]
    decide
  exact Fin.cases s₀
    (fun r => Fin.cases s₁
      (fun r => Fin.cases s₂
        (fun r => Fin.cases s₃
          (fun r => Fin.cases s₄
            (fun r => Fin.cases s₅
              (fun r => nomatch r) r) r) r) r) r) r

/-- The mixed difference `((I - τ)(I - σ) h)(x)` at a point `((τ, σ), x)` of
`PatternSourceSourceOrbit n r`. -/
def patternDifferenceSourceOrbit {n : ℕ} {r : Fin 6}
    (h : MultiSlice n → ℝ) (q : PatternSourceSourceOrbit n r) : ℝ :=
  mixedDifference n
    (Equiv.swap q.1.1.1.1 q.1.1.1.2.1)
    (Equiv.swap q.1.1.1.2.2.1 q.1.1.1.2.2.2)
    h q.1.2

lemma patternDifference_map_eq_compSourceOrbit {n : ℕ} {r : Fin 6}
    (g : Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
    (base : PatternSourceSourceOrbit n r) (h : MultiSlice n → ℝ) :
    patternDifferenceSourceOrbit h (patternMapSourceOrbit g base) =
      (fun z => h (colorRelabel n g.2 (coordAct n g.1 z))) base.1.2 -
        (fun z => h (colorRelabel n g.2 (coordAct n g.1 z)))
          (coordAct n (Equiv.swap base.1.1.1.1 base.1.1.1.2.1) base.1.2) -
        (fun z => h (colorRelabel n g.2 (coordAct n g.1 z)))
          (coordAct n
            (Equiv.swap base.1.1.1.2.2.1 base.1.1.1.2.2.2) base.1.2) +
        (fun z => h (colorRelabel n g.2 (coordAct n g.1 z)))
          (coordAct n
            (Equiv.swap base.1.1.1.2.2.1 base.1.1.1.2.2.2)
            (coordAct n
              (Equiv.swap base.1.1.1.1 base.1.1.1.2.1) base.1.2)) := by
  let s₀ := base.1.1.1.1
  let s₁ := base.1.1.1.2.1
  let s₂ := base.1.1.1.2.2.1
  let s₃ := base.1.1.1.2.2.2
  have htransport := transport_exchange_eq n h g.2 g.1 base.1.2
    (coordAct n g.1 base.1.2)
    s₀ s₁ s₂ s₃ (g.1 s₀) (g.1 s₁) (g.1 s₂) (g.1 s₃)
    (by rfl) (by rfl) (by rfl) (by rfl)
  simpa [patternDifferenceSourceOrbit, mixedDifference, actOnFun,
    patternMapSourceOrbit, pairMapSourceOrbit,
    s₀, s₁, s₂, s₃] using htransport

lemma patternRelSourceOrbit_exhaustive (a b c d : Fin 3)
    (hab : a ≠ b) (hcd : c ≠ d) :
    ∃ r : Fin 6, patternRelSourceOrbit r a b c d := by
  by_cases hac : a = c
  · by_cases hbd : b = d
    · exact ⟨0, ⟨hab, hcd, hac, hbd⟩⟩
    · exact ⟨2, ⟨hab, hcd, hac, hbd⟩⟩
  · by_cases had : a = d
    · by_cases hbc : b = c
      · exact ⟨1, ⟨hab, hcd, had, hbc⟩⟩
      · exact ⟨3, ⟨hab, hcd, had, hbc⟩⟩
    · by_cases hbc : b = c
      · exact ⟨4, ⟨hab, hcd, hbc, had⟩⟩
      · have hbd : b = d := by
          omega
        exact ⟨5, ⟨hab, hcd, hbd, hac⟩⟩

/-- The pattern index of colours `(a, b, c, d)`: the index `r ∈ {0, …, 5}` of
`patternRelSourceOrbit` when it applies, and `6` otherwise (in particular when `a = b` or
`c = d`, so that one transposition fixes the vertex). -/
def patternIndexFromColors (a b c d : Fin 3) : Fin 7 :=
  if _h₀₁ : a = b then 6
  else if _h₂₃ : c = d then 6
  else if _h₀₂ : a = c then
    if _h₁₃ : b = d then 0 else 2
  else if _h₀₃ : a = d then
    if _h₁₂ : b = c then 1 else 3
  else if _h₁₂ : b = c then 4
  else if _h₁₃ : b = d then 5
  else 6

/-- The pattern index of a (disjoint transposition pair, vertex), from the colours of the vertex
at the four endpoints. -/
def patternIndexSourceOrbit
    (q : DisjointTransPair (6 * n) × MultiSlice n) : Fin 7 :=
  patternIndexFromColors
    (q.2.1 q.1.1.1) (q.2.1 q.1.1.2.1)
    (q.2.1 q.1.1.2.2.1) (q.2.1 q.1.1.2.2.2)

lemma patternIndexSourceOrbit_eq_cast_of_rel {n : ℕ}
    (p : DisjointTransPair (6 * n)) (x : MultiSlice n) {r : Fin 6}
    (h : patternRelSourceOrbit r
      (x.1 p.1.1) (x.1 p.1.2.1)
      (x.1 p.1.2.2.1) (x.1 p.1.2.2.2)) :
    patternIndexSourceOrbit (p, x) = Fin.castSucc r := by
  let a := (x.1) (p.1.1)
  let b := (x.1) (p.1.2.1)
  let c := (x.1) (p.1.2.2.1)
  let d := (x.1) (p.1.2.2.2)
  fin_cases r
  · have h0 : a ≠ b ∧ c ≠ d ∧ a = c ∧ b = d := by
      simpa [patternRelSourceOrbit] using h
    change patternIndexFromColors a b c d = _
    unfold patternIndexFromColors
    rw [dite_eq_right h0.1, dite_eq_right h0.2.1, dite_eq_left h0.2.2.1,
      dite_eq_left h0.2.2.2]; norm_num
  · have h1 : a ≠ b ∧ c ≠ d ∧ a = d ∧ b = c := by
      simpa [patternRelSourceOrbit] using h
    have hac : a ≠ c := by
      intro hac
      exact h1.1 (hac.trans h1.2.2.2.symm)
    change patternIndexFromColors a b c d = _
    unfold patternIndexFromColors
    rw [dite_eq_right h1.1, dite_eq_right h1.2.1, dite_eq_right hac,
      dite_eq_left h1.2.2.1, dite_eq_left h1.2.2.2]; norm_num
  · have h2 : a ≠ b ∧ c ≠ d ∧ a = c ∧ b ≠ d := by
      simpa [patternRelSourceOrbit] using h
    change patternIndexFromColors a b c d = _
    unfold patternIndexFromColors
    rw [dite_eq_right h2.1, dite_eq_right h2.2.1, dite_eq_left h2.2.2.1,
      dite_eq_right h2.2.2.2]
    apply Fin.ext
    rfl
  · have h3 : a ≠ b ∧ c ≠ d ∧ a = d ∧ b ≠ c := by
      simpa [patternRelSourceOrbit] using h
    have hac : a ≠ c := by
      intro hac
      exact h3.2.1 (hac.symm.trans h3.2.2.1)
    change patternIndexFromColors a b c d = _
    unfold patternIndexFromColors
    rw [dite_eq_right h3.1, dite_eq_right h3.2.1, dite_eq_right hac,
      dite_eq_left h3.2.2.1, dite_eq_right h3.2.2.2]
    apply Fin.ext
    rfl
  · have h4 : a ≠ b ∧ c ≠ d ∧ b = c ∧ a ≠ d := by
      simpa [patternRelSourceOrbit] using h
    have hac : a ≠ c := by
      intro hac
      exact h4.1 (hac.trans h4.2.2.1.symm)
    change patternIndexFromColors a b c d = _
    unfold patternIndexFromColors
    rw [dite_eq_right h4.1, dite_eq_right h4.2.1, dite_eq_right hac,
      dite_eq_right h4.2.2.2, dite_eq_left h4.2.2.1]
    apply Fin.ext
    rfl
  · have h5 : a ≠ b ∧ c ≠ d ∧ b = d ∧ a ≠ c := by
      simpa [patternRelSourceOrbit] using h
    have had : a ≠ d := by
      intro had
      exact h5.1 (had.trans h5.2.2.1.symm)
    have hbc : b ≠ c := by
      intro hbc
      exact h5.2.1 (hbc.symm.trans h5.2.2.1)
    change patternIndexFromColors a b c d = _
    unfold patternIndexFromColors
    rw [dite_eq_right h5.1, dite_eq_right h5.2.1, dite_eq_right h5.2.2.2,
      dite_eq_right had, dite_eq_right hbc, dite_eq_left h5.2.2.1]
    apply Fin.ext
    rfl

lemma patternIndexSourceOrbit_eq_cast_of_source {n : ℕ} {r : Fin 6}
    (q : PatternSourceSourceOrbit n r) :
    patternIndexSourceOrbit q.1 = Fin.castSucc r := by
  exact patternIndexSourceOrbit_eq_cast_of_rel q.1.1 q.1.2 q.2

set_option maxHeartbeats 1000000 in
lemma patternIndexFromColors_eq_cast_iffSourceOrbit
    (a b c d : Fin 3) {r : Fin 6} :
    patternIndexFromColors a b c d = Fin.castSucc r ↔
      patternRelSourceOrbit r a b c d := by
  classical
  fin_cases r <;> fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;>
    simp [patternIndexFromColors, patternRelSourceOrbit]

lemma patternIndexSourceOrbit_eq_cast_iffSourceOrbit {n : ℕ}
    (q : DisjointTransPair (6 * n) × MultiSlice n) {r : Fin 6} :
    patternIndexSourceOrbit q = Fin.castSucc r ↔
      patternRelSourceOrbit r
        (q.2.1 q.1.1.1) (q.2.1 q.1.1.2.1)
        (q.2.1 q.1.1.2.2.1) (q.2.1 q.1.1.2.2.2) := by
  exact patternIndexFromColors_eq_cast_iffSourceOrbit _ _ _ _

/-- The fibre of `patternIndexSourceOrbit` over `r < 6` is `PatternSourceSourceOrbit n r`. -/
def patternFiberEquivSourceOrbit (n : ℕ) (r : Fin 6) :
    {q : DisjointTransPair (6 * n) × MultiSlice n //
        patternIndexSourceOrbit q = Fin.castSucc r} ≃ PatternSourceSourceOrbit n r :=
  { toFun := fun q => ⟨q.1, (patternIndexSourceOrbit_eq_cast_iffSourceOrbit q.1).mp q.2⟩
    invFun := fun q =>
      ⟨q.1, (patternIndexSourceOrbit_eq_cast_iffSourceOrbit q.1).mpr q.2⟩
    left_inv := by
      intro q
      rfl
    right_inv := by
      intro q
      rfl }

lemma mixedDifference_eq_zero_of_same_color_pairSourceOrbit {n : ℕ}
    (h : MultiSlice n → ℝ) (x : MultiSlice n)
    (i j k l : Fin (6 * n))
    (_hij : i ≠ j) (_hik : i ≠ k) (_hil : i ≠ l)
    (_hjk : j ≠ k) (_hjl : j ≠ l) (_hkl : k ≠ l)
    (hcolor : x.1 i = x.1 j) :
    mixedDifference n (Equiv.swap i j) (Equiv.swap k l) h x = 0 := by
  have hswap := coordAct_swap_self_of_eq n i j x hcolor
  unfold mixedDifference actOnFun
  change h x - h (coordAct n (Equiv.swap i j) x) -
    h (coordAct n (Equiv.swap k l) x) +
    h (coordAct n (Equiv.swap k l)
      (coordAct n (Equiv.swap i j) x)) = 0
  rw [hswap]
  ring

lemma mixedDifference_eq_zero_of_patternIndex_sixSourceOrbit {n : ℕ}
    (h : MultiSlice n → ℝ)
    (q : DisjointTransPair (6 * n) × MultiSlice n)
    (hidx : patternIndexSourceOrbit q = 6) :
    mixedDifference n
        (Equiv.swap q.1.1.1 q.1.1.2.1)
        (Equiv.swap q.1.1.2.2.1 q.1.1.2.2.2) h q.2 = 0 := by
  by_cases h01 : q.2.1 q.1.1.1 = q.2.1 q.1.1.2.1
  · exact mixedDifference_eq_zero_of_same_color_pairSourceOrbit h q.2
      q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
      q.1.property.1 q.1.property.2.2.1 q.1.property.2.2.2.1
      q.1.property.2.2.2.2.1 q.1.property.2.2.2.2.2 q.1.property.2.1 h01
  · by_cases h23 : q.2.1 q.1.1.2.2.1 = q.2.1 q.1.1.2.2.2
    · have hswap := coordAct_swap_self_of_eq n q.1.1.2.2.1
        q.1.1.2.2.2 q.2 h23
      unfold mixedDifference actOnFun
      change h q.2 - h (coordAct n
          (Equiv.swap q.1.1.1 q.1.1.2.1) q.2) -
        h (coordAct n (Equiv.swap q.1.1.2.2.1 q.1.1.2.2.2) q.2) +
        h (coordAct n (Equiv.swap q.1.1.2.2.1 q.1.1.2.2.2)
          (coordAct n (Equiv.swap q.1.1.1 q.1.1.2.1) q.2)) = 0
      rw [hswap]
      have hcomm := coordAct_disjoint_swap_comm n q.2
        q.1.1.1 q.1.1.2.1 q.1.1.2.2.1 q.1.1.2.2.2
        q.1.property.1 q.1.property.2.2.1
        q.1.property.2.2.2.1 q.1.property.2.2.2.2.1
        q.1.property.2.2.2.2.2 q.1.property.2.1
      rw [← hcomm, hswap]
      ring
    · obtain ⟨r, hr⟩ := patternRelSourceOrbit_exhaustive
        (q.2.1 q.1.1.1) (q.2.1 q.1.1.2.1)
        (q.2.1 q.1.1.2.2.1) (q.2.1 q.1.1.2.2.2) h01 h23
      have hcast := patternIndexSourceOrbit_eq_cast_of_rel q.1 q.2 hr
      have heq : Fin.castSucc r = (6 : Fin 7) := hcast.symm.trans hidx
      have hne : Fin.castSucc r ≠ (6 : Fin 7) := by
        simpa using Fin.castSucc_ne_last r
      exact (hne heq).elim

lemma canonicalSameTradeSourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      ∀ h : MultiSlice n → ℝ,
        mixedDifference n
            (Equiv.swap (e0SourceOrbit n hn) (e1SourceOrbit n hn))
            (Equiv.swap (e2SourceOrbit n hn) (e3SourceOrbit n hn))
            h (kernelPaddedP n hn) =
          triangleIncidence n h C₁ + triangleIncidence n h C₂ -
            triangleIncidence n h C₃ - triangleIncidence n h C₄ := by
  have hp := (basePairSourceOrbit n hn).property
  have hdecomp := mixedDifference_samePattern_triangle_decomposition n hn
      (kernelPaddedP n hn)
      (e0SourceOrbit n hn) (e1SourceOrbit n hn) (e2SourceOrbit n hn) (e3SourceOrbit n hn)
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hp.2.1
      (by rw [baseP_color0SourceOrbit, baseP_color1SourceOrbit]; decide)
      (by rw [baseP_color2SourceOrbit, baseP_color3SourceOrbit]; decide)
      (by rw [baseP_color0SourceOrbit, baseP_color2SourceOrbit])
      (by rw [baseP_color1SourceOrbit, baseP_color3SourceOrbit])
  exact hdecomp

lemma canonicalDifferentTradeSourceOrbit (n : ℕ) (hn : 2 ≤ n) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      ∀ h : MultiSlice n → ℝ,
        mixedDifference n
            (Equiv.swap (e0SourceOrbit n hn) (e1SourceOrbit n hn))
            (Equiv.swap (e2SourceOrbit n hn) (e3SourceOrbit n hn))
            h (kernelPaddedDifferentP n hn) =
          triangleIncidence n h C₁ + triangleIncidence n h C₂ -
            triangleIncidence n h C₃ - triangleIncidence n h C₄ := by
  have hp := (basePairSourceOrbit n hn).property
  have hdecomp := mixedDifference_differentPattern_triangle_decomposition n hn
      (kernelPaddedDifferentP n hn)
      (e0SourceOrbit n hn) (e1SourceOrbit n hn) (e2SourceOrbit n hn) (e3SourceOrbit n hn)
      hp.1 hp.2.2.1 hp.2.2.2.1 hp.2.2.2.2.1 hp.2.2.2.2.2 hp.2.1
      (by rw [baseDifferentP_color0SourceOrbit, baseDifferentP_color1SourceOrbit]; decide)
      (by rw [baseDifferentP_color2SourceOrbit, baseDifferentP_color3SourceOrbit]; decide)
      (by rw [baseDifferentP_color0SourceOrbit, baseDifferentP_color2SourceOrbit])
      (by rw [baseDifferentP_color1SourceOrbit, baseDifferentP_color3SourceOrbit]; decide)
  exact hdecomp

lemma patternBaseTradeSourceOrbit (n : ℕ) (hn : 2 ≤ n) (r : Fin 6) :
    ∃ C₁ C₂ C₃ C₄ : Triangle n,
      ∀ h : MultiSlice n → ℝ,
        patternDifferenceSourceOrbit h (patternBaseSourceSourceOrbit n hn r) =
          triangleIncidence n h C₁ + triangleIncidence n h C₂ -
            triangleIncidence n h C₃ - triangleIncidence n h C₄ := by
  fin_cases r
  · obtain ⟨C₁, C₂, C₃, C₄, hC⟩ := canonicalSameTradeSourceOrbit n hn
    refine ⟨C₁, C₂, C₃, C₄, ?_⟩
    intro h
    change mixedDifference n
        (Equiv.swap (e0SourceOrbit n hn) (e1SourceOrbit n hn))
        (Equiv.swap (e2SourceOrbit n hn) (e3SourceOrbit n hn))
        h (kernelPaddedP n hn) = _
    exact hC h
  · obtain ⟨C₁, C₂, C₃, C₄, hC⟩ := canonicalSameTradeSourceOrbit n hn
    refine ⟨C₁, C₂, C₃, C₄, ?_⟩
    intro h
    change mixedDifference n
        (Equiv.swap (e0SourceOrbit n hn) (e1SourceOrbit n hn))
        (Equiv.swap (e3SourceOrbit n hn) (e2SourceOrbit n hn))
        h (kernelPaddedP n hn) = _
    simpa only [Equiv.swap_comm] using hC h
  · obtain ⟨C₁, C₂, C₃, C₄, hC⟩ := canonicalDifferentTradeSourceOrbit n hn
    refine ⟨C₁, C₂, C₃, C₄, ?_⟩
    intro h
    change mixedDifference n
        (Equiv.swap (e0SourceOrbit n hn) (e1SourceOrbit n hn))
        (Equiv.swap (e2SourceOrbit n hn) (e3SourceOrbit n hn))
        h (kernelPaddedDifferentP n hn) = _
    exact hC h
  · obtain ⟨C₁, C₂, C₃, C₄, hC⟩ := canonicalDifferentTradeSourceOrbit n hn
    refine ⟨C₁, C₂, C₃, C₄, ?_⟩
    intro h
    change mixedDifference n
        (Equiv.swap (e0SourceOrbit n hn) (e1SourceOrbit n hn))
        (Equiv.swap (e3SourceOrbit n hn) (e2SourceOrbit n hn))
        h (kernelPaddedDifferentP n hn) = _
    simpa only [Equiv.swap_comm] using hC h
  · obtain ⟨C₁, C₂, C₃, C₄, hC⟩ := canonicalDifferentTradeSourceOrbit n hn
    refine ⟨C₁, C₂, C₃, C₄, ?_⟩
    intro h
    change mixedDifference n
        (Equiv.swap (e1SourceOrbit n hn) (e0SourceOrbit n hn))
        (Equiv.swap (e2SourceOrbit n hn) (e3SourceOrbit n hn))
        h (kernelPaddedDifferentP n hn) = _
    simpa only [Equiv.swap_comm] using hC h
  · obtain ⟨C₁, C₂, C₃, C₄, hC⟩ := canonicalDifferentTradeSourceOrbit n hn
    refine ⟨C₁, C₂, C₃, C₄, ?_⟩
    intro h
    change mixedDifference n
        (Equiv.swap (e1SourceOrbit n hn) (e0SourceOrbit n hn))
        (Equiv.swap (e3SourceOrbit n hn) (e2SourceOrbit n hn))
        h (kernelPaddedDifferentP n hn) = _
    simpa only [Equiv.swap_comm] using hC h

lemma pattern_sq_avg_leSourceOrbit (n : ℕ) (hn : 2 ≤ n) (r : Fin 6)
    (h : MultiSlice n → ℝ) :
    Probability.avg (fun q : PatternSourceSourceOrbit n r =>
      (patternDifferenceSourceOrbit h q) ^ 2) ≤
      16 * Probability.avg (fun C : Triangle n =>
        (triangleIncidence n h C) ^ 2) := by
  let base := patternBaseSourceSourceOrbit n hn r
  let F : PatternSourceSourceOrbit n r → ℝ := fun q =>
    (patternDifferenceSourceOrbit h q) ^ 2
  let : MulAction (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
      (PatternSourceSourceOrbit n r) := patternMulActionSourceOrbit n r
  let : MulAction.IsPretransitive
      (Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3))
      (PatternSourceSourceOrbit n r) := patternPretransitiveSourceOrbit n r
  let : Nonempty (PatternSourceSourceOrbit n r) := ⟨base⟩
  have hsource :
      Probability.avg F = Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        F (patternMapSourceOrbit g base)) := by
    symm
    change Probability.avg (fun g :
        Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
      F (g • base)) = Probability.avg F
    exact avg_smul_eq_avg_of_pretransitive base F
  obtain ⟨C₁, C₂, C₃, C₄, hbase⟩ :=
    patternBaseTradeSourceOrbit n hn r
  have hpoint (g :
      Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3)) :
      F (patternMapSourceOrbit g base) ≤
        4 * ((triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₁))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₂))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₃))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₄))) ^ 2) := by
    let Fg : MultiSlice n → ℝ := fun z =>
      h (colorRelabel n g.2 (coordAct n g.1 z))
    have hmap := patternDifference_map_eq_compSourceOrbit g base h
    have hdiff :
        patternDifferenceSourceOrbit h (patternMapSourceOrbit g base) =
          patternDifferenceSourceOrbit Fg base := by
      simpa [patternDifferenceSourceOrbit, mixedDifference, actOnFun, Fg] using hmap
    have htrade :
        patternDifferenceSourceOrbit h (patternMapSourceOrbit g base) =
          triangleIncidence n h
              (colorRelabelTriangle n g.2 (triangleMap n g.1 C₁)) +
            triangleIncidence n h
              (colorRelabelTriangle n g.2 (triangleMap n g.1 C₂)) -
            triangleIncidence n h
              (colorRelabelTriangle n g.2 (triangleMap n g.1 C₃)) -
            triangleIncidence n h
              (colorRelabelTriangle n g.2 (triangleMap n g.1 C₄)) := by
      calc
        patternDifferenceSourceOrbit h (patternMapSourceOrbit g base) =
            patternDifferenceSourceOrbit Fg base := hdiff
        _ = triangleIncidence n Fg C₁ + triangleIncidence n Fg C₂ -
              triangleIncidence n Fg C₃ - triangleIncidence n Fg C₄ := hbase Fg
        _ = _ := by
          rw [triangleIncidence_coordColor_transport,
            triangleIncidence_coordColor_transport,
            triangleIncidence_coordColor_transport,
            triangleIncidence_coordColor_transport]
    dsimp [F]
    rw [htrade]
    exact fourTermSquare_le _ _ _ _
  calc
    Probability.avg (fun q : PatternSourceSourceOrbit n r =>
        (patternDifferenceSourceOrbit h q) ^ 2) = Probability.avg F := by
      rfl
    _ = Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        F (patternMapSourceOrbit g base)) := hsource
    _ ≤ Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        4 * ((triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₁))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₂))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₃))) ^ 2 +
          (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₄))) ^ 2)) := by
      apply Probability.avg_le_avg
      exact hpoint
    _ = 4 * (Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₁))) ^ 2) +
        Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₂))) ^ 2) +
        Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₃))) ^ 2) +
        Probability.avg (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
        (triangleIncidence n h
          (colorRelabelTriangle n g.2
            (triangleMap n g.1 C₄))) ^ 2)) := by
      rw [show (fun g :
          Equiv.Perm (Fin (6 * n)) × Equiv.Perm (Fin 3) =>
          4 * ((triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₁))) ^ 2 +
            (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₂))) ^ 2 +
            (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₃))) ^ 2 +
            (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₄))) ^ 2)) =
          (fun g => 4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₁))) ^ 2 +
            4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₂))) ^ 2 +
            4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₃))) ^ 2 +
            4 * (triangleIncidence n h
            (colorRelabelTriangle n g.2
              (triangleMap n g.1 C₄))) ^ 2) by
            funext g; ring,
        Probability.avg_add, Probability.avg_add, Probability.avg_add,
        Probability.avg_mul_left, Probability.avg_mul_left, Probability.avg_mul_left,
        Probability.avg_mul_left]
      ring
    _ = 16 * Probability.avg (fun C : Triangle n =>
          (triangleIncidence n h C) ^ 2) := by
      have h₁ := avg_coordColorTriangleSourceOrbit n hn C₁
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      have h₂ := avg_coordColorTriangleSourceOrbit n hn C₂
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      have h₃ := avg_coordColorTriangleSourceOrbit n hn C₃
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      have h₄ := avg_coordColorTriangleSourceOrbit n hn C₄
        (fun C : Triangle n => (triangleIncidence n h C) ^ 2)
      rw [h₁, h₂, h₃, h₄]
      ring

lemma patternFiberAverage_eqSourceOrbit (n : ℕ) (r : Fin 6)
    (h : MultiSlice n → ℝ) :
    Probability.avg (fun q :
        {q : DisjointTransPair (6 * n) × MultiSlice n //
          patternIndexSourceOrbit q = Fin.castSucc r} =>
      (mixedDifference n
        (Equiv.swap q.1.1.1.1 q.1.1.1.2.1)
        (Equiv.swap q.1.1.1.2.2.1 q.1.1.1.2.2.2) h q.1.2) ^ 2) =
      Probability.avg (fun q : PatternSourceSourceOrbit n r =>
        (patternDifferenceSourceOrbit h q) ^ 2) := by
  have heq := Probability.avg_equiv (patternFiberEquivSourceOrbit n r)
    (fun q : PatternSourceSourceOrbit n r =>
      (patternDifferenceSourceOrbit h q) ^ 2)
  calc
    Probability.avg (fun q :
          {q : DisjointTransPair (6 * n) × MultiSlice n //
            patternIndexSourceOrbit q = Fin.castSucc r} =>
        (mixedDifference n
          (Equiv.swap q.1.1.1.1 q.1.1.1.2.1)
          (Equiv.swap q.1.1.1.2.2.1 q.1.1.1.2.2.2) h q.1.2) ^ 2) =
        Probability.avg (fun q :
          {q : DisjointTransPair (6 * n) × MultiSlice n //
            patternIndexSourceOrbit q = Fin.castSucc r} =>
          (patternDifferenceSourceOrbit h
            (patternFiberEquivSourceOrbit n r q)) ^ 2) := by
      apply Probability.avg_eq_of_const
      intro q
      rfl
    _ = Probability.avg (fun q : PatternSourceSourceOrbit n r =>
          (patternDifferenceSourceOrbit h q) ^ 2) := heq

lemma avg_sum_le_card_mul_of_avg_leSourceOrbit
    {α : Type*} [Fintype α] (f : α → ℝ) (c : ℝ)
    (havg : Probability.avg f ≤ c) :
    ∑ a : α, f a ≤ (Fintype.card α : ℝ) * c := by
  classical
  by_cases hcard : Fintype.card α = 0
  · let : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    simp
  · have hcardPos : 0 < Fintype.card α := Nat.pos_of_ne_zero hcard
    have hcardPosR : (0 : ℝ) < Fintype.card α := by
      exact_mod_cast hcardPos
    unfold Probability.avg at havg
    have hmul := (div_le_iff₀ hcardPosR).mp havg
    simpa [mul_comm] using hmul

lemma fullSource_sq_avg_leSourceOrbit (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) :
    Probability.avg (fun q : DisjointTransPair (6 * n) × MultiSlice n =>
      (mixedDifference n
        (Equiv.swap q.1.1.1 q.1.1.2.1)
        (Equiv.swap q.1.1.2.2.1 q.1.1.2.2.2) h q.2) ^ 2) ≤
      16 * Probability.avg (fun C : Triangle n =>
        (triangleIncidence n h C) ^ 2) := by
  let Ω := DisjointTransPair (6 * n) × MultiSlice n
  let f : Ω → ℝ := fun q =>
    (mixedDifference n
      (Equiv.swap q.1.1.1 q.1.1.2.1)
      (Equiv.swap q.1.1.2.2.1 q.1.1.2.2.2) h q.2) ^ 2
  let c : ℝ := 16 * Probability.avg (fun C : Triangle n =>
    (triangleIncidence n h C) ^ 2)
  let : Nonempty Ω :=
    ⟨(basePairSourceOrbit n hn, kernelPaddedP n hn)⟩
  let : Nonempty (Triangle n) := by
    exact Fintype.card_pos_iff.mp (triangle_card_pos n (by omega))
  have hc : 0 ≤ c := by
    dsimp [c]
    apply mul_nonneg (by norm_num)
    apply Probability.avg_nonneg
    intro C
    exact sq_nonneg _
  have hfiber_avg (r : Fin 7) :
      Probability.avg (fun q : {q : Ω // patternIndexSourceOrbit q = r} =>
        f q.1) ≤ c := by
    fin_cases r
    · have hlocal := pattern_sq_avg_leSourceOrbit n hn (0 : Fin 6) h
      rw [← patternFiberAverage_eqSourceOrbit n (0 : Fin 6) h] at hlocal
      simpa [f, c] using hlocal
    · have hlocal := pattern_sq_avg_leSourceOrbit n hn (1 : Fin 6) h
      rw [← patternFiberAverage_eqSourceOrbit n (1 : Fin 6) h] at hlocal
      simpa [f, c] using hlocal
    · have hlocal := pattern_sq_avg_leSourceOrbit n hn (2 : Fin 6) h
      rw [← patternFiberAverage_eqSourceOrbit n (2 : Fin 6) h] at hlocal
      simpa [f, c] using hlocal
    · have hlocal := pattern_sq_avg_leSourceOrbit n hn (3 : Fin 6) h
      rw [← patternFiberAverage_eqSourceOrbit n (3 : Fin 6) h] at hlocal
      simpa [f, c] using hlocal
    · have hlocal := pattern_sq_avg_leSourceOrbit n hn (4 : Fin 6) h
      rw [← patternFiberAverage_eqSourceOrbit n (4 : Fin 6) h] at hlocal
      simpa [f, c] using hlocal
    · have hlocal := pattern_sq_avg_leSourceOrbit n hn (5 : Fin 6) h
      rw [← patternFiberAverage_eqSourceOrbit n (5 : Fin 6) h] at hlocal
      simpa [f, c] using hlocal
    · have hzero :
          Probability.avg (fun q : {q : Ω // patternIndexSourceOrbit q = (6 : Fin 7)} =>
            f q.1) = 0 := by
        have hpoint : ∀ q : {q : Ω //
            patternIndexSourceOrbit q = (6 : Fin 7)}, f q.1 = 0 := by
          intro q
          have hz := mixedDifference_eq_zero_of_patternIndex_sixSourceOrbit h
            q.1 q.2
          have hz' := congrArg (fun z : ℝ => z ^ 2) hz
          simpa [f] using hz'
        calc
          Probability.avg (fun q : {q : Ω // patternIndexSourceOrbit q = (6 : Fin 7)} =>
              f q.1) = Probability.avg (fun _ : {q : Ω //
                patternIndexSourceOrbit q = (6 : Fin 7)} => (0 : ℝ)) :=
            Probability.avg_eq_of_const hpoint
          _ = 0 := by simp [Probability.avg]
      calc
        Probability.avg (fun q : {q : Ω // patternIndexSourceOrbit q = (6 : Fin 7)} =>
            f q.1) = 0 := hzero
        _ ≤ c := hc
  have hfiber_sum (r : Fin 7) :
      (∑ q : {q : Ω // patternIndexSourceOrbit q = r}, f q.1) ≤
        (Fintype.card {q : Ω // patternIndexSourceOrbit q = r} : ℝ) * c := by
    exact avg_sum_le_card_mul_of_avg_leSourceOrbit
      (fun q : {q : Ω // patternIndexSourceOrbit q = r} => f q.1) c
      (hfiber_avg r)
  have hsum :
      (∑ q : Ω, f q) =
        ∑ r : Fin 7, ∑ q : {q : Ω // patternIndexSourceOrbit q = r}, f q.1 := by
    calc
      (∑ q : Ω, f q) =
          ∑ r : Fin 7, ∑ q ∈
            (Finset.univ : Finset Ω).filter
              (fun q => patternIndexSourceOrbit q = r), f q := by
        symm
        exact Finset.sum_fiberwise (Finset.univ : Finset Ω)
          patternIndexSourceOrbit f
      _ = ∑ r : Fin 7, ∑ q : {q : Ω // patternIndexSourceOrbit q = r}, f q.1 := by
        apply Finset.sum_congr rfl
        intro r hr
        exact Finset.sum_subtype
          ((Finset.univ : Finset Ω).filter
            (fun q => patternIndexSourceOrbit q = r))
          (by intro q; simp)
          f
  have hsum_le :
      (∑ r : Fin 7, ∑ q : {q : Ω // patternIndexSourceOrbit q = r}, f q.1) ≤
        ∑ r : Fin 7, (Fintype.card {q : Ω // patternIndexSourceOrbit q = r} : ℝ) * c := by
    apply Finset.sum_le_sum
    intro r hr
    exact hfiber_sum r
  have hcard_sum :
      ∑ r : Fin 7, (Fintype.card {q : Ω // patternIndexSourceOrbit q = r} : ℝ) =
        (Fintype.card Ω : ℝ) := by
    have hcard := Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset Ω)) (t := (Finset.univ : Finset (Fin 7)))
      (f := patternIndexSourceOrbit) (by
        intro q hq
        simp)
    have hcard' :
        Fintype.card Ω =
          ∑ r : Fin 7, Fintype.card {q : Ω // patternIndexSourceOrbit q = r} := by
      simpa [Ω, Fintype.card_subtype] using hcard
    exact_mod_cast hcard'.symm
  have hsum_weighted :
      (∑ r : Fin 7, (Fintype.card {q : Ω // patternIndexSourceOrbit q = r} : ℝ) * c) =
        (Fintype.card Ω : ℝ) * c := by
    rw [← Finset.sum_mul, hcard_sum]
  have hfullsum : (∑ q : Ω, f q) ≤ (Fintype.card Ω : ℝ) * c := by
    calc
      (∑ q : Ω, f q) =
          ∑ r : Fin 7, ∑ q : {q : Ω // patternIndexSourceOrbit q = r}, f q.1 := hsum
      _ ≤ ∑ r : Fin 7, (Fintype.card {q : Ω // patternIndexSourceOrbit q = r} : ℝ) * c :=
        hsum_le
      _ = (Fintype.card Ω : ℝ) * c := hsum_weighted
  have hcardPos : (0 : ℝ) < Fintype.card Ω := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card Ω)
  have hdiv : (∑ q : Ω, f q) / (Fintype.card Ω : ℝ) ≤ c := by
    apply (div_le_iff₀ hcardPos).2
    simpa [mul_comm] using hfullsum
  change Probability.avg f ≤ c
  simpa [Probability.avg] using hdiv

/-- **The Section 4 comparison** `⟨h,(T_n+I/2)h⟩ ≥ (1/24)⟨h,A₂h⟩`, for every `h` and `n ≥ 2`: the
proof uses neither centering nor degree-one orthogonality.
`innerProd_walkOp_add_half_ge_disjointTranspositionOp` below is the specialization in the
paper's form, with those hypotheses. -/
theorem innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) :
    innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
      ≥ (1 / 24) * innerProd n h (disjointTranspositionOp n h) := by
  have hprod_nonempty : Nonempty (DisjointTransPair (6 * n) × MultiSlice n) := by
    exact ⟨(basePairSourceOrbit n hn, kernelPaddedP n hn)⟩
  let : Nonempty (DisjointTransPair (6 * n) × MultiSlice n) := hprod_nonempty
  let : Nonempty (DisjointTransPair (6 * n)) :=
    ⟨basePairSourceOrbit n hn⟩
  let : Nonempty (MultiSlice n) :=
    ⟨kernelPaddedP n hn⟩
  have hprod_avg := fullSource_sq_avg_leSourceOrbit n hn h
  have havg_prod :
      Probability.avg (fun q : DisjointTransPair (6 * n) × MultiSlice n =>
        (mixedDifference n
          (Equiv.swap q.1.1.1 q.1.1.2.1)
          (Equiv.swap q.1.1.2.2.1 q.1.1.2.2.2) h q.2) ^ 2) =
        Probability.avg (fun p : DisjointTransPair (6 * n) =>
          Probability.avg (fun x : MultiSlice n =>
            (mixedDifference n
              (Equiv.swap p.1.1 p.1.2.1)
              (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x) ^ 2)) := by
    exact Probability.avg_prod_eq_avg_avg (fun p : DisjointTransPair (6 * n)
      => fun x : MultiSlice n =>
        (mixedDifference n
          (Equiv.swap p.1.1 p.1.2.1)
          (Equiv.swap p.1.2.2.1 p.1.2.2.2) h x) ^ 2
    )
  rw [triangleIdentity n (by omega) h]
  rw [innerProd_disjointTranspositionOp_eq_quarter_avg_sq]
  rw [havg_prod] at hprod_avg
  nlinarith [hprod_avg]

/-- **Section 4 comparison** (paper form): `⟨h,(T_n+I/2)h⟩ ≥ (1/24)⟨h,A₂h⟩` for `h` centered and
orthogonal to `L₁`.  Neither hypothesis is used; see
`innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall`. -/
theorem innerProd_walkOp_add_half_ge_disjointTranspositionOp (n : ℕ) (hn : 2 ≤ n)
    (h : MultiSlice n → ℝ) (_hconst : Probability.avg h = 0)
    (_hperp : ∀ f ∈ degreeOneSpace n, innerProd n h f = 0) :
    innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
      ≥ (1 / 24) * innerProd n h (disjointTranspositionOp n h) :=
  innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall n hn h


/-! ## Theorems B and C -/

/-- Two quadratic-form bounds give a constant gap once the disjointness correction is small. -/
lemma spectral_gap_of_two_form_bounds {S D Q W B C θ N cmin : ℝ}
    (hS : 0 ≤ S) (hC : 0 < C) (hθ : 0 < θ) (hN : 0 < N)
    (hthr : 80 / θ ≤ N) (hCθ : C * θ = B / 2)
    (hCS : D ^ 2 ≤ Q * S)
    (hbase : B * S - C * D ≤ W + (1 / 2) * S)
    (hquad : (1 / 24) * (Q - 10 * D / N) ≤ W + (1 / 2) * S) :
    (-(1 / 2) + min (min (B / 2) (θ ^ 2 / 48)) cmin) * S ≤ W := by
  rcases le_or_gt D (θ * S) with hD | hD
  · have hCD := mul_le_mul_of_nonneg_left hD hC.le
    rw [← mul_assoc, hCθ] at hCD
    have hmin : min (min (B / 2) (θ ^ 2 / 48)) cmin ≤ B / 2 :=
      (min_le_left _ _).trans (min_le_left _ _)
    nlinarith only [hbase, hCD, mul_le_mul_of_nonneg_right hmin hS]
  · have hDpos := (mul_nonneg hθ.le hS).trans_lt hD
    have hSpos : 0 < S := by
      by_contra h
      have hzero : S = 0 := le_antisymm (le_of_not_gt h) hS
      rw [hzero, mul_zero] at hCS
      exact (not_lt_of_ge hCS) (sq_pos_of_pos hDpos)
    have hQ : θ * D ≤ Q := by
      apply le_of_mul_le_mul_right _ hSpos
      nlinarith only [mul_le_mul_of_nonneg_right hD.le hDpos.le, hCS]
    have h80 := (div_le_iff₀ hθ).mp hthr
    have hcorr : 10 * D / N ≤ (θ / 8) * D := by
      apply (div_le_iff₀ hN).mpr
      nlinarith only [mul_le_mul_of_nonneg_right h80 hDpos.le]
    have hθD : θ ^ 2 * S ≤ θ * D := by
      nlinarith only [mul_le_mul_of_nonneg_left hD.le hθ.le]
    have hθS := mul_nonneg (sq_nonneg θ) hS
    have hmin : min (min (B / 2) (θ ^ 2 / 48)) cmin ≤ θ ^ 2 / 48 :=
      (min_le_left _ _).trans (min_le_right _ _)
    nlinarith only [hquad, hQ, hcorr, hθD, hθS, mul_le_mul_of_nonneg_right hmin hS]

/-- **Theorem B, constant spectral gap.**

There is an absolute constant `c > 0`, independent of `n`, such that for every `n ≥ 2` and every
`h : V_n → ℝ` orthogonal to the constants (`Probability.avg h = 0`) and to `L_1`
(`∀ f ∈ degreeOneSpace n, innerProd n h f = 0`),

`⟨h, T_n h⟩ ≥ (-1/2 + c) ⟨h,h⟩`.

Equivalently (via `triangleIdentity`), `B*B ⪰ 6c · P_{(1⊕L_1)^⊥}`.

The proof combines the §4 comparison, with its `O(D/N)` disjointness correction
(`innerProd_disjointTranspositionOp_ge_dirichlet`, an elementary argument without
representation theory), and the §6 estimate `walkOp_ge_sub_dirichlet`.

No level decomposition and no threshold `δ` is needed: the "level" of `h` enters only through
the transposition Dirichlet form `D(h) = ⟨h,(I-τ̄)h⟩`, and Cauchy--Schwarz
`D(h)² ≤ ‖(I-τ̄)h‖²‖h‖²` combines the two estimates.  Because the §4 bound carries the `O(D/N)`
correction, it is effective only past an absolute threshold `N ≥ 80/θ`; the finitely many `n`
below it are covered by `exists_triangleForm_gap` (positivity for each fixed `n`, proved by
compactness from the kernel isolation `ker B = L₁`), and the constant is the minimum of the
three. -/
theorem walkOp_ge_of_perp_degreeOne :
    ∃ c : ℝ, 0 < c ∧ ∀ n : ℕ, 2 ≤ n → ∀ h : MultiSlice n → ℝ,
      Probability.avg h = 0 → (∀ f ∈ degreeOneSpace n, innerProd n h f = 0) →
      innerProd n h (walkOp n h) ≥ (-(1 / 2) + c) * innerProd n h h := by
  classical
  obtain ⟨β, C, _hβ0, hβ, hC, h6⟩ := walkOp_ge_sub_dirichlet
  set θ : ℝ := (1 / 2 - β) / (2 * C) with hθdef
  have hθpos : 0 < θ := div_pos (by linarith) (by linarith)
  set N₀ : ℕ := max 2 ⌈80 / θ⌉₊ with hN₀def
  have hN₀ : 2 ≤ N₀ := le_max_left _ _
  -- the per-`n` gaps, for the finitely many `n` below the threshold
  set γ : ℕ → ℝ := fun k =>
    if hk : 2 ≤ k then Classical.choose (exists_triangleForm_gap k hk) else 1 with hγdef
  have hγspec : ∀ k (hk : 2 ≤ k), 0 < γ k ∧ ∀ h : MultiSlice k → ℝ,
      (∀ f ∈ degreeOneSpace k, innerProd k h f = 0) →
      γ k * innerProd k h h
        ≤ innerProd k h (walkOp k h) + (1 / 2) * innerProd k h h := by
    intro k hk
    have := Classical.choose_spec (exists_triangleForm_gap k hk)
    simpa [hγdef, dite_eq_left hk] using this
  have hIccne : (Finset.Icc 2 N₀).Nonempty := ⟨2, by simp [hN₀]⟩
  set cmin : ℝ := (Finset.Icc 2 N₀).inf' hIccne γ with hcmindef
  have hcminpos : 0 < cmin := by
    rw [hcmindef, Finset.lt_inf'_iff]
    intro k hk
    exact (hγspec k (Finset.mem_Icc.mp hk).1).1
  refine ⟨min (min ((1 / 2 - β) / 2) (θ ^ 2 / 48)) cmin, ?_, ?_⟩
  · exact lt_min (lt_min (by linarith) (by positivity)) hcminpos
  · intro n hn h hconst hperp
    have hS : 0 ≤ innerProd n h h := innerProd_self_nonneg n h
    by_cases hsmall : n ≤ N₀
    · -- below the threshold: the per-`n` gap
      have hmem : n ∈ Finset.Icc 2 N₀ := Finset.mem_Icc.mpr ⟨hn, hsmall⟩
      have hle : cmin ≤ γ n := Finset.inf'_le _ hmem
      have hbound := (hγspec n hn).2 h hperp
      have hmin : min (min ((1 / 2 - β) / 2) (θ ^ 2 / 48)) cmin ≤ γ n :=
        le_trans (min_le_right _ _) hle
      nlinarith [hbound, hmin, hS]
    · -- past the threshold: the §4 correction plus the §6 bound
      push Not at hsmall
      have hNr : (0 : ℝ) < ((6 * n : ℕ) : ℝ) := by
        have : 0 < 6 * n := by omega
        exact_mod_cast this
      have hthr : 80 / θ ≤ ((6 * n : ℕ) : ℝ) := by
        have h1 : (⌈80 / θ⌉₊ : ℝ) ≤ (n : ℝ) := by
          have : ⌈80 / θ⌉₊ ≤ n := le_trans (le_max_right 2 _) (le_of_lt hsmall)
          exact_mod_cast this
        have h2 : 80 / θ ≤ (⌈80 / θ⌉₊ : ℝ) := Nat.le_ceil _
        have h3 : (n : ℝ) ≤ ((6 * n : ℕ) : ℝ) := by
          have : n ≤ 6 * n := by omega
          exact_mod_cast this
        linarith
      have hcorr := innerProd_disjointTranspositionOp_ge_dirichlet n hn h
      have hcomp := innerProd_walkOp_add_half_ge_disjointTranspositionOp_of_forall n hn h
      have h4 : innerProd n h (walkOp n h) + (1 / 2) * innerProd n h h
          ≥ (1 / 24) * (innerProd n (transDiff n h) (transDiff n h)
            - 10 * innerProd n h (transDiff n h) / ((6 * n : ℕ) : ℝ)) := by
        linarith [hcorr, hcomp]
      have hCS : (innerProd n h (transDiff n h)) ^ 2
          ≤ innerProd n (transDiff n h) (transDiff n h) * innerProd n h h := by
        simpa [mul_comm] using innerProd_sq_le n h (transDiff n h)
      have hsix := h6 n hn h hconst hperp
      have hCθ : C * θ = (1 / 2 - β) / 2 := by
        rw [hθdef]; field_simp
      exact spectral_gap_of_two_form_bounds hS hC hθpos hNr hthr hCθ hCS
        (by linarith only [hsix]) h4

/-- **The normalized symmetric-difference distance** between two subsets of `V_n`. -/
def measureSymmDiff (n : ℕ) (A B : Finset (MultiSlice n)) : ℝ :=
  measure n ((A \ B) ∪ (B \ A))


end Slice.BKM.Gap
