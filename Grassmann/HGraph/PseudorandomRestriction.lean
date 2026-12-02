import Grassmann.HGraph.ZoomIn

/-!
# Pseudorandom restrictions for the tuple graph

This file formalizes the pseudorandomness condition on `H_{k,l}` of Khot–Minzer–Safra,
*Pseudorandom sets in Grassmann graph have near-perfect expansion* (ECCC TR18-006),
Definition 2.5. It is built in two layers: `hLocalDensity`, the density of a function after
fixing a prefix of `q` coordinates and sampling the remaining ones from a subspace `W`, and
`HPseudorandom`, which bounds that density for every split `q + n = ℓ` and every `W` with
`q + codim W ≤ r`. The file then shows how the condition is inherited by restricting to a
subspace, to a hyperplane, and to a fixed prefix (used in Lemmas 3.19 and 3.20 of the paper).
-/

noncomputable section

namespace Grassmann

open Boolean

universe u

/-- Cast a tuple along an equality of its finite coordinate lengths. -/
def hVertexCast {m n : ℕ} {V : Type u} (h : m = n)
    (x : HVertex (Fin m) V) : HVertex (Fin n) V :=
  fun i => x (Fin.cast h.symm i)

@[simp] theorem hVertexCast_rfl {n : ℕ} {V : Type u}
    (x : HVertex (Fin n) V) :
    hVertexCast rfl x = x := by
  rfl

/-- Tuple casts along equal coordinate lengths form an equivalence. -/
def hVertexCastEquiv {m n : ℕ} {V : Type u} (h : m = n) :
    HVertex (Fin m) V ≃ HVertex (Fin n) V where
  toFun := hVertexCast h
  invFun := hVertexCast h.symm
  left_inv x := by
    cases h
    rfl
  right_inv x := by
    cases h
    rfl

/-- Uniform averages are invariant under tuple-length casts. -/
theorem avg_hVertexCast {m n : ℕ} {V : Type u} [Fintype V]
    (h : m = n) (F : HVertex (Fin n) V → ℝ) :
    Probability.avg (fun x : HVertex (Fin m) V => F (hVertexCast h x)) = Probability.avg F :=
  avg_comp_equiv (hVertexCastEquiv h) F

/-- The codimension of a subspace, as used in Definition 2.5. -/
def submoduleCodim {V : Type u} [AddCommGroup V] [Module F2 V]
    (W : Submodule F2 V) : ℕ :=
  Module.finrank F2 V - Module.finrank F2 W

@[simp] theorem submoduleCodim_top {V : Type u} [AddCommGroup V] [Module F2 V] :
    submoduleCodim (⊤ : Submodule F2 V) = 0 := by
  simp [submoduleCodim]

/-- Larger subspaces have no larger codimension. -/
theorem submoduleCodim_le_of_le {V : Type u} [AddCommGroup V] [Module F2 V]
    [Module.Finite F2 V]
    {U W : Submodule F2 V} (hUW : U ≤ W) :
    submoduleCodim W ≤ submoduleCodim U := by
  dsimp [submoduleCodim]
  exact Nat.sub_le_sub_left (Submodule.finrank_mono hUW) (Module.finrank F2 V)

/-- Codimension is subadditive under intersection: cutting out `U` and then further cutting out
`W` cannot cost more codimension than cutting out each separately. -/
theorem submoduleCodim_inf_le {V : Type u} [AddCommGroup V] [Module F2 V]
    [Module.Finite F2 V] (U W : Submodule F2 V) :
    submoduleCodim (U ⊓ W) ≤ submoduleCodim U + submoduleCodim W := by
  dsimp [submoduleCodim]
  have hsupinf := Submodule.finrank_sup_add_finrank_inf_eq U W
  have hsupV : Module.finrank F2 ↥(U ⊔ W) ≤ Module.finrank F2 V := Submodule.finrank_le _
  have hU : Module.finrank F2 U ≤ Module.finrank F2 V := Submodule.finrank_le U
  have hW : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
  omega

/--
Codimension is additive along a subspace inclusion `U ≤ W ≤ V`, expressed via
the image of `U` under the subtype map from `W` to `V`.
-/
theorem submoduleCodim_map_subtype {V : Type u} [AddCommGroup V] [Module F2 V]
    [Module.Finite F2 V] (W : Submodule F2 V) (U : Submodule F2 W) :
    submoduleCodim (U.map W.subtype) = submoduleCodim W + submoduleCodim U := by
  dsimp [submoduleCodim]
  rw [Submodule.finrank_map_subtype_eq]
  have hUW : Module.finrank F2 U ≤ Module.finrank F2 W := Submodule.finrank_le U
  have hWV : Module.finrank F2 W ≤ Module.finrank F2 V := Submodule.finrank_le W
  omega

/-- Every element of `F₂` is either zero or one. -/
theorem f2_eq_zero_or_one (z : F2) : z = 0 ∨ z = 1 := by
  fin_cases z
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- A nonzero linear functional to `F₂` is surjective. -/
theorem linearMap_to_f2_surjective_of_ne_zero {V : Type u}
    [AddCommGroup V] [Module F2 V]
    {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    Function.Surjective φ := by
  have hnonzero : ∃ x, φ x ≠ 0 := by
    by_contra h
    apply hφ
    ext x
    have hx : ¬φ x ≠ 0 := by
      intro hx
      exact h ⟨x, hx⟩
    exact not_ne_iff.mp hx
  rcases hnonzero with ⟨x, hx⟩
  have hx_one : φ x = 1 := by
    rcases f2_eq_zero_or_one (φ x) with hzero | hone
    · exact False.elim (hx hzero)
    · exact hone
  intro y
  rcases f2_eq_zero_or_one y with rfl | rfl
  · exact ⟨0, by simp⟩
  · exact ⟨x, hx_one⟩

/-- The `{±1}` character of the zero linear functional has average one. -/
theorem avg_f2Sign_linearMap_eq_one_of_eq_zero {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    {φ : V →ₗ[F2] F2} (hφ : φ = 0) :
    Probability.avg (fun x : V => f2Sign (φ x)) = 1 := by
  calc
    Probability.avg (fun x : V => f2Sign (φ x)) = Probability.avg (fun _ : V => (1 : ℝ)) := by
      apply Probability.avg_eq_of_const
      intro x
      rw [hφ]
      simp
    _ = 1 := Probability.avg_const 1

/-- The `{±1}` character of a nonzero linear functional has average zero. -/
theorem avg_f2Sign_linearMap_eq_zero_of_ne_zero {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    Probability.avg (fun x : V => f2Sign (φ x)) = 0 := by
  calc
    Probability.avg (fun x : V => f2Sign (φ x)) =
        Probability.avg (fun y : F2 => f2Sign y) := by
          exact avg_comp_surjective_linearMap φ
            (linearMap_to_f2_surjective_of_ne_zero hφ) f2Sign
    _ = 0 := by
          unfold Probability.avg
          rw [show (Finset.univ : Finset F2) = {0, 1} by
            ext x
            fin_cases x
            · constructor
              · intro _
                exact Finset.mem_insert_self 0 {1}
              · intro _
                exact Finset.mem_univ 0
            · constructor
              · intro _
                exact Finset.mem_insert_of_mem (Finset.mem_singleton_self 1)
              · intro _
                exact Finset.mem_univ 1]
          norm_num [f2Sign]

/--
Over `F₂`, if a nonzero functional's kernel is contained in another
functional's kernel, then the second functional is either zero or the same
functional.
-/
theorem linearMap_to_f2_eq_zero_or_eq_of_ker_le {V : Type u}
    [AddCommGroup V] [Module F2 V]
    {φ ψ : V →ₗ[F2] F2} (hφ : φ ≠ 0)
    (hker : LinearMap.ker φ ≤ LinearMap.ker ψ) :
    ψ = 0 ∨ ψ = φ := by
  rcases linearMap_to_f2_surjective_of_ne_zero hφ 1 with ⟨v, hv⟩
  have hpoint : ∀ x, ψ x = φ x • ψ v := by
    intro x
    let y : V := x + φ x • v
    have hyφ : φ y = 0 := by
      dsimp [y]
      rw [map_add, map_smul, hv]
      simp [add_self_eq_zero_of_f2]
    have hyψ : ψ y = 0 := hker hyφ
    dsimp [y] at hyψ
    rw [map_add, map_smul] at hyψ
    exact (add_eq_zero_iff_eq_of_f2 (ψ x) (φ x • ψ v)).mp hyψ
  rcases f2_eq_zero_or_one (ψ v) with hψv | hψv
  · left
    ext x
    rw [hpoint x, hψv]
    simp
  · right
    ext x
    rw [hpoint x, hψv]
    simp

/-- The kernel of a nonzero `F₂`-linear functional has codimension one. -/
theorem submoduleCodim_ker_linearMap_to_f2 {V : Type u}
    [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0) :
    submoduleCodim (LinearMap.ker φ) = 1 := by
  have hrange : LinearMap.range φ = ⊤ :=
    LinearMap.range_eq_top.mpr (linearMap_to_f2_surjective_of_ne_zero hφ)
  have hrank := LinearMap.finrank_range_add_finrank_ker φ
  dsimp [submoduleCodim]
  rw [hrange] at hrank
  simp at hrank
  omega

/-- TR18-006 Definition 3.3: the hyperplane orthogonal to a character. -/
def orthogonalSubmodule {V : Type u} [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) : Submodule F2 V :=
  LinearMap.ker (B A)

instance fintypeOrthogonalSubmodule {V : Type u}
    [Fintype V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) : Fintype (orthogonalSubmodule B A) :=
  Fintype.ofFinite (orthogonalSubmodule B A)

/-- Under an orthogonal pairing, a nonzero character defines a nonzero functional. -/
theorem pairing_apply_ne_zero_of_ne_zero {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0) :
    B A ≠ 0 := by
  intro hBA
  have hpoint : (fun y : V => walsh B A y) = fun _ : V => (1 : ℝ) := by
    funext y
    unfold walsh
    rw [hBA]
    simp
  have havg := hB A
  rw [hpoint, Probability.avg_const, ite_eq_right hA] at havg
  norm_num at havg

/-- Under an orthogonal pairing, the left kernel is trivial. -/
theorem pairing_apply_eq_zero_iff {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) (A : V) :
    B A = 0 ↔ A = 0 := by
  constructor
  · intro hBA
    by_contra hA
    exact pairing_apply_ne_zero_of_ne_zero hB hA hBA
  · intro hA
    subst A
    simp

/-- Under an orthogonal pairing, characters are determined by their functionals. -/
theorem pairing_apply_injective {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) :
    Function.Injective B := by
  intro R S hRS
  have hzero : B (R + S) = 0 := by
    ext x
    rw [map_add, hRS]
    exact add_self_eq_zero_of_f2 (B S x)
  exact (add_eq_zero_iff_eq_of_f2 R S).mp ((pairing_apply_eq_zero_iff hB (R + S)).mp hzero)

/-- The orthogonal hyperplane to a nonzero character has codimension one. -/
theorem submoduleCodim_orthogonalSubmodule {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0) :
    submoduleCodim (orthogonalSubmodule B A) = 1 := by
  exact submoduleCodim_ker_linearMap_to_f2 (pairing_apply_ne_zero_of_ne_zero hB hA)

/--
If `R` is neither `0` nor `A`, its character is nontrivial on the hyperplane
orthogonal to `A`.
-/
theorem orthogonalSubmodule_restrict_pairing_ne_zero {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A R : V}
    (hA : A ≠ 0) (hR0 : R ≠ 0) (hRA : R ≠ A) :
    (B R).comp (orthogonalSubmodule B A).subtype ≠ 0 := by
  intro hrestrict
  have hker : LinearMap.ker (B A) ≤ LinearMap.ker (B R) := by
    intro x hx
    change B R x = 0
    have hx' : ((B R).comp (orthogonalSubmodule B A).subtype) ⟨x, hx⟩ = 0 := by
      rw [hrestrict]
      rfl
    exact hx'
  rcases linearMap_to_f2_eq_zero_or_eq_of_ker_le
      (pairing_apply_ne_zero_of_ne_zero hB hA) hker with hR | hR
  · exact hR0 ((pairing_apply_eq_zero_iff hB R).mp hR)
  · exact hRA (pairing_apply_injective hB hR)

/-- The zero character has average one on every orthogonal hyperplane. -/
theorem avg_walsh_orthogonalSubmodule_eq_one_of_zero {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) :
    Probability.avg (fun x : orthogonalSubmodule B A => walsh B 0 ((x : orthogonalSubmodule B A) : V)) =
      1 := by
  calc
    Probability.avg
        (fun x : orthogonalSubmodule B A => walsh B 0 ((x : orthogonalSubmodule B A) : V))
        = Probability.avg (fun _ : orthogonalSubmodule B A => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro x
          simp [walsh]
    _ = 1 := Probability.avg_const 1

/-- The defining character `A` is trivial on its orthogonal hyperplane. -/
theorem avg_walsh_orthogonalSubmodule_eq_one_of_self {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (B : Pairing V) (A : V) :
    Probability.avg (fun x : orthogonalSubmodule B A => walsh B A ((x : orthogonalSubmodule B A) : V)) =
      1 := by
  calc
    Probability.avg
        (fun x : orthogonalSubmodule B A => walsh B A ((x : orthogonalSubmodule B A) : V))
        = Probability.avg (fun _ : orthogonalSubmodule B A => (1 : ℝ)) := by
          apply Probability.avg_eq_of_const
          intro x
          have hx : B A ((x : orthogonalSubmodule B A) : V) = 0 := x.2
          simp [walsh, hx]
    _ = 1 := Probability.avg_const 1

/--
Every other character has zero average on the hyperplane orthogonal to `A`.
This is the finite-average observation used in TR18-006 Lemma 3.4.
-/
theorem avg_walsh_orthogonalSubmodule_eq_zero_of_ne_zero_ne_self {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A R : V}
    (hA : A ≠ 0) (hR0 : R ≠ 0) (hRA : R ≠ A) :
    Probability.avg (fun x : orthogonalSubmodule B A => walsh B R ((x : orthogonalSubmodule B A) : V)) =
      0 := by
  let φ : orthogonalSubmodule B A →ₗ[F2] F2 :=
    (B R).comp (orthogonalSubmodule B A).subtype
  change Probability.avg (fun x : orthogonalSubmodule B A => f2Sign (φ x)) = 0
  exact avg_f2Sign_linearMap_eq_zero_of_ne_zero
    (orthogonalSubmodule_restrict_pairing_ne_zero hB hA hR0 hRA)

/-- Append a free tail sampled from a submodule to a fixed prefix. -/
def appendSubmoduleTail {q n : ℕ} {V : Type u} [AddCommGroup V] [Module F2 V]
    {W : Submodule F2 V} (pref : HVertex (Fin q) V)
    (tail : HVertex (Fin n) W) : HVertex (Fin (q + n)) V :=
  Fin.append pref (fun i => (tail i : V))

/--
When the prefix is empty and the subspace is the whole ambient space, sampling a
submodule tail is just sampling an unrestricted tuple.
-/
def zeroPrefixTopTailEquiv {n : ℕ} {V : Type u} [AddCommGroup V] [Module F2 V] :
    HVertex (Fin n) (⊤ : Submodule F2 V) ≃ HVertex (Fin (0 + n)) V where
  toFun tail := fun i => (tail (Fin.cast (Nat.zero_add n) i) : V)
  invFun x := fun i => ⟨x (Fin.cast (Nat.zero_add n).symm i), trivial⟩
  left_inv tail := by
    ext i
    simp
  right_inv x := by
    ext i
    simp

/--
The local density obtained by fixing `q` prefix coordinates and sampling the
remaining `n` coordinates independently from a subspace `W`.
-/
def hLocalDensity {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (q + n)) V → ℝ)
    (pref : HVertex (Fin q) V) (W : Submodule F2 V) : ℝ := by
  classical
  letI : Fintype W := Fintype.ofFinite W
  exact Probability.avg (fun tail : HVertex (Fin n) W =>
    F (appendSubmoduleTail (W := W) pref tail))

/-- Restrict every coordinate of an `H`-tuple function to a submodule. -/
def submoduleTupleRestriction {ell : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ell) V → ℝ) (W0 : Submodule F2 V) :
    HVertex (Fin ell) W0 → ℝ :=
  fun x => F (fun i => ((x i : W0) : V))

/-- Submodule inclusion commutes with finite frequency combinations. -/
theorem frequencyCombination_subtype {ι : Type*} {V : Type u}
    [Fintype ι] [AddCommGroup V] [Module F2 V]
    (W0 : Submodule F2 V) (x : HVertex ι W0) (c : ι → F2) :
    ((frequencyCombination x c : W0) : V) =
      frequencyCombination (fun i => ((x i : W0) : V)) c := by
  classical
  unfold frequencyCombination
  simp [Fintype.linearCombination_apply]

/-- Tuple-coordinate actions commute with submodule inclusion. -/
theorem tupleLinearEquivAction_subtype {ι : Type*} {V : Type u}
    [Fintype ι] [DecidableEq ι] [AddCommGroup V] [Module F2 V]
    (W0 : Submodule F2 V) (E : (ι → F2) ≃ₗ[F2] (ι → F2))
    (x : HVertex ι W0) :
    (fun i => ((tupleLinearEquivAction E x i : W0) : V)) =
      tupleLinearEquivAction E (fun i => ((x i : W0) : V)) := by
  ext i
  unfold tupleLinearEquivAction tupleLinearMapAction
  rw [frequencyCombination_subtype]

/-- Basis invariance is inherited by a zoom-out/submodule tuple restriction. -/
theorem submoduleTupleRestriction_basisInvariant {ell : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ell) V → ℝ} (hF : BasisInvariant F)
    (W0 : Submodule F2 V) :
    BasisInvariant (submoduleTupleRestriction F W0) := by
  intro E x
  unfold submoduleTupleRestriction
  have h := hF E (fun i => ((x i : W0) : V))
  rw [← h]
  congr 1
  exact tupleLinearEquivAction_subtype W0 E x

/-- Coordinatewise subtype-image equivalence for tails sampled from `U ≤ W0`. -/
def submoduleTailImageEquiv {n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (W0 : Submodule F2 V) (U : Submodule F2 W0) :
    HVertex (Fin n) U ≃ HVertex (Fin n) (U.map W0.subtype) :=
  Equiv.piCongrRight fun _ => (W0.equivSubtypeMap U).toEquiv

@[simp] theorem submoduleTailImageEquiv_apply_coe {n : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (W0 : Submodule F2 V) (U : Submodule F2 W0)
    (tail : HVertex (Fin n) U) (i : Fin n) :
    ((submoduleTailImageEquiv W0 U tail i : U.map W0.subtype) : V) =
      (((tail i : U) : W0) : V) := by
  simp [submoduleTailImageEquiv]

theorem hLocalDensity_zero_top {n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (0 + n)) V → ℝ) (pref : HVertex (Fin 0) V) :
    hLocalDensity F pref (⊤ : Submodule F2 V) = Probability.avg F := by
  classical
  let : Fintype (⊤ : Submodule F2 V) := Fintype.ofFinite (⊤ : Submodule F2 V)
  have hpoint :
      (fun tail : HVertex (Fin n) (⊤ : Submodule F2 V) =>
        F (appendSubmoduleTail (W := (⊤ : Submodule F2 V)) pref tail)) =
      fun tail : HVertex (Fin n) (⊤ : Submodule F2 V) =>
        F (zeroPrefixTopTailEquiv (V := V) tail) := by
    funext tail
    congr 1
    ext i
    exact congrFun (Fin.append_left_nil pref (fun i => (tail i : V)) rfl) i
  rw [hLocalDensity]
  rw [hpoint]
  exact avg_comp_equiv (zeroPrefixTopTailEquiv (V := V)) F

/--
Zooming out to a submodule commutes with local-density averaging, after
identifying a sub-submodule with its subtype image in the ambient space.
-/
theorem hLocalDensity_submoduleTupleRestriction {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin (q + n)) V → ℝ) (W0 : Submodule F2 V)
    [Fintype W0] [DecidableEq W0]
    (pref : HVertex (Fin q) W0) (U : Submodule F2 W0) :
    hLocalDensity (V := W0) (submoduleTupleRestriction F W0) pref U =
      hLocalDensity (V := V) F (fun i => ((pref i : W0) : V)) (U.map W0.subtype) := by
  classical
  let : Fintype U := Fintype.ofFinite U
  let : Fintype (U.map W0.subtype) := Fintype.ofFinite (U.map W0.subtype)
  dsimp [hLocalDensity, submoduleTupleRestriction]
  have hpoint :
      (fun tail : HVertex (Fin n) U =>
        F (fun i => ((appendSubmoduleTail (V := W0) (W := U) pref tail i : W0) : V))) =
      fun tail : HVertex (Fin n) U =>
        F (appendSubmoduleTail (V := V) (W := U.map W0.subtype)
          (fun i => ((pref i : W0) : V)) (submoduleTailImageEquiv W0 U tail)) := by
    funext tail
    congr 1
    ext i
    refine Fin.addCases (fun i0 : Fin q => ?_) (fun i1 : Fin n => ?_) i
    · simp [appendSubmoduleTail]
    · simp [appendSubmoduleTail]
  rw [hpoint]
  exact avg_comp_equiv (submoduleTailImageEquiv (n := n) W0 U)
    (fun tail => F (appendSubmoduleTail (V := V) (W := U.map W0.subtype)
      (fun i => ((pref i : W0) : V)) tail))

/-- The canonical split equality after adding one fixed leading coordinate. -/
theorem consSplit {q n m : ℕ} (hsplit : q + n = m) :
    (q + 1) + n = m + 1 := by
  rw [← hsplit]
  exact Nat.add_right_comm q 1 n

/--
Appending a submodule tail after adding one fixed coordinate to the prefix
agrees with first appending the old tail and then consing the fixed coordinate,
up to the canonical tuple-length casts.
-/
theorem hVertexCast_appendSubmoduleTail_cons {q n m : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (hsplit : q + n = m) (a : V) (pref : HVertex (Fin q) V) {W : Submodule F2 V}
    (tail : HVertex (Fin n) W) :
    hVertexCast (consSplit hsplit)
        (appendSubmoduleTail (W := W) (Fin.cons a pref) tail) =
      Fin.cons a (hVertexCast hsplit (appendSubmoduleTail (W := W) pref tail)) := by
  subst m
  ext i
  simp [hVertexCast, appendSubmoduleTail, Fin.append_cons]

/-- The canonical split equality after adding a fixed prefix. -/
theorem prefixSplit {s q n m : ℕ} (hsplit : q + n = m) :
    (s + q) + n = s + m := by
  rw [← hsplit]
  exact Nat.add_assoc s q n

/-- Restrict a tuple function by fixing a leading prefix. -/
def prefixTupleRestriction {s m : ℕ} {V : Type u}
    (F : HVertex (Fin (s + m)) V → ℝ) (pref : HVertex (Fin s) V) :
    HVertex (Fin m) V → ℝ :=
  fun x => F (Fin.append pref x)

/--
Block coefficient equivalence that fixes a leading block of `s` coordinates and
applies `E` to the remaining `m` coordinates.
-/
def prefixTailLinearEquiv (s m : ℕ) (E : (Fin m → F2) ≃ₗ[F2] (Fin m → F2)) :
    (Fin (s + m) → F2) ≃ₗ[F2] (Fin (s + m) → F2) where
  toFun c := Fin.append (prefixPart s m c) (E (tailPart s m c))
  invFun c := Fin.append (prefixPart s m c) (E.symm (tailPart s m c))
  left_inv c := by
    ext i
    refine Fin.addCases (fun i0 : Fin s => ?_) (fun i1 : Fin m => ?_) i
    · simp [prefixPart]
    · simp [tailPart]
  right_inv c := by
    ext i
    refine Fin.addCases (fun i0 : Fin s => ?_) (fun i1 : Fin m => ?_) i
    · simp [prefixPart]
    · simp [tailPart]
  map_add' c d := by
    ext i
    refine Fin.addCases (fun i0 : Fin s => ?_) (fun i1 : Fin m => ?_) i
    · simp [prefixPart_add]
    · simp [tailPart_add]
  map_smul' a c := by
    ext i
    refine Fin.addCases (fun i0 : Fin s => ?_) (fun i1 : Fin m => ?_) i
    · simp [prefixPart_smul]
    · simp [tailPart_smul]

/-- The prefix-tail block equivalence changes only the tail tuple coordinates. -/
theorem tupleLinearEquivAction_prefixTail {s m : ℕ} {V : Type u}
    [AddCommMonoid V] [Module F2 V]
    (E : (Fin m → F2) ≃ₗ[F2] (Fin m → F2))
    (fixed : HVertex (Fin s) V) (x : HVertex (Fin m) V) :
    tupleLinearEquivAction (prefixTailLinearEquiv s m E) (Fin.append fixed x) =
      Fin.append fixed (tupleLinearEquivAction E x) := by
  classical
  ext i
  refine Fin.addCases (fun i0 : Fin s => ?_) (fun i1 : Fin m => ?_) i
  · unfold tupleLinearEquivAction tupleLinearMapAction
    rw [frequencyCombination_append]
    simp [prefixTailLinearEquiv]
  · unfold tupleLinearEquivAction tupleLinearMapAction
    rw [frequencyCombination_append]
    simp [prefixTailLinearEquiv]

/-- Basis invariance is inherited by a fixed-prefix tuple restriction. -/
theorem prefixTupleRestriction_basisInvariant {s m : ℕ} {V : Type u}
    [AddCommMonoid V] [Module F2 V]
    {F : HVertex (Fin (s + m)) V → ℝ} (hF : BasisInvariant F)
    (fixed : HVertex (Fin s) V) :
    BasisInvariant (prefixTupleRestriction F fixed) := by
  intro E x
  unfold prefixTupleRestriction
  have h := hF (prefixTailLinearEquiv s m E) (Fin.append fixed x)
  rw [tupleLinearEquivAction_prefixTail] at h
  exact h

/--
Appending a submodule tail after concatenating two prefixes agrees with first
appending the short prefix/tail tuple and then concatenating the fixed prefix,
up to the canonical tuple-length casts.
-/
theorem hVertexCast_appendSubmoduleTail_prefix {s q n m : ℕ} {V : Type u}
    [AddCommGroup V] [Module F2 V]
    (hsplit : q + n = m) (fixed : HVertex (Fin s) V)
    (pref : HVertex (Fin q) V) {W : Submodule F2 V}
    (tail : HVertex (Fin n) W) :
    hVertexCast (prefixSplit (s := s) hsplit)
        (appendSubmoduleTail (W := W) (Fin.append fixed pref) tail) =
      Fin.append fixed (hVertexCast hsplit (appendSubmoduleTail (W := W) pref tail)) := by
  subst m
  ext i
  simp [hVertexCast, appendSubmoduleTail, Fin.append_assoc]

/--
TR18-006 Definition 2.5 for a real function `F` on `H_{k,l}` (in the paper, an indicator):
`F` is `(r, eps)`-pseudorandom if every restriction fixing `q` prefix points and sampling the
rest inside a subspace of codimension `c` has density at most `eps`, whenever `q + c ≤ r`.
-/
def HPseudorandom {ell : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    (F : HVertex (Fin ell) V → ℝ) (r : ℕ) (eps : ℝ) : Prop :=
  ∀ ⦃q n : ℕ⦄, (hsplit : q + n = ell) →
    ∀ (pref : HVertex (Fin q) V) (W : Submodule F2 V),
      q + submoduleCodim W ≤ r →
        hLocalDensity
            (fun x : HVertex (Fin (q + n)) V => F (hVertexCast hsplit x))
            pref W ≤ eps

theorem HPseudorandom.mono_rank {ell : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ell) V → ℝ} {r₁ r₂ : ℕ} {eps : ℝ}
    (hF : HPseudorandom F r₂ eps) (hr : r₁ ≤ r₂) :
    HPseudorandom F r₁ eps := by
  intro q n hsplit pref W hbudget
  exact hF hsplit pref W (hbudget.trans hr)

theorem HPseudorandom.mono_eps {ell : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ell) V → ℝ} {r : ℕ} {eps₁ eps₂ : ℝ}
    (hF : HPseudorandom F r eps₁) (heps : eps₁ ≤ eps₂) :
    HPseudorandom F r eps₂ := by
  intro q n hsplit pref W hbudget
  exact (hF hsplit pref W hbudget).trans heps

theorem hLocalDensity_mono {q n : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F G : HVertex (Fin (q + n)) V → ℝ}
    (hFG : ∀ x, F x ≤ G x) (pref : HVertex (Fin q) V) (W : Submodule F2 V) :
    hLocalDensity F pref W ≤ hLocalDensity G pref W := by
  classical
  let : Fintype W := Fintype.ofFinite W
  dsimp [hLocalDensity]
  apply Probability.avg_le_avg
  intro tail
  exact hFG (appendSubmoduleTail (W := W) pref tail)

theorem HPseudorandom.of_le {ell : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F G : HVertex (Fin ell) V → ℝ} {r : ℕ} {eps : ℝ}
    (hFG : ∀ x, F x ≤ G x) (hG : HPseudorandom G r eps) :
    HPseudorandom F r eps := by
  intro q n hsplit pref W hbudget
  calc
    hLocalDensity (fun x : HVertex (Fin (q + n)) V => F (hVertexCast hsplit x)) pref W
        ≤ hLocalDensity
            (fun x : HVertex (Fin (q + n)) V => G (hVertexCast hsplit x)) pref W :=
          hLocalDensity_mono (fun x => hFG (hVertexCast hsplit x)) pref W
    _ ≤ eps := hG hsplit pref W hbudget

/-- Definition 2.5 with no fixed coordinates and no outside restriction bounds the density. -/
theorem HPseudorandom.avg_le_eps {ell : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin ell) V → ℝ} {r : ℕ} {eps : ℝ}
    (hF : HPseudorandom F r eps) :
    Probability.avg F ≤ eps := by
  have hlocal :=
    hF (q := 0) (n := ell) (Nat.zero_add ell) (fun _ : Fin 0 => 0)
      (⊤ : Submodule F2 V) (by simp)
  have hdensity :
      Probability.avg (fun x : HVertex (Fin (0 + ell)) V =>
        F (hVertexCast (Nat.zero_add ell) x)) ≤ eps := by
    simpa [hLocalDensity_zero_top] using hlocal
  calc
    Probability.avg F =
        Probability.avg (fun x : HVertex (Fin (0 + ell)) V =>
          F (hVertexCast (Nat.zero_add ell) x)) := by
          exact (avg_hVertexCast (Nat.zero_add ell) F).symm
    _ ≤ eps := hdensity

/--
Restricting every coordinate to a submodule `W0` lowers the pseudorandomness parameter `r` by
exactly the codimension of `W0`.
-/
theorem HPseudorandom.submoduleTupleRestriction {ell r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [Module.Finite F2 V]
    (W0 : Submodule F2 V) [Fintype W0] [DecidableEq W0]
    {F : HVertex (Fin ell) V → ℝ} {eps : ℝ}
    (hF : HPseudorandom F (submoduleCodim W0 + r) eps) :
    HPseudorandom (Grassmann.submoduleTupleRestriction F W0) r eps := by
  intro q n hsplit pref U hbudget
  have hbudget' :
      q + submoduleCodim (U.map W0.subtype) ≤ submoduleCodim W0 + r := by
    rw [submoduleCodim_map_subtype W0 U]
    omega
  have hlocal :=
    hF hsplit (fun i => ((pref i : W0) : V)) (U.map W0.subtype) hbudget'
  calc
    hLocalDensity
        (fun x : HVertex (Fin (q + n)) W0 =>
          Grassmann.submoduleTupleRestriction F W0 (hVertexCast hsplit x))
        pref U =
      hLocalDensity
        (Grassmann.submoduleTupleRestriction
          (fun x : HVertex (Fin (q + n)) V => F (hVertexCast hsplit x)) W0)
        pref U := by
          rfl
    _ =
      hLocalDensity
        (fun x : HVertex (Fin (q + n)) V => F (hVertexCast hsplit x))
        (fun i => ((pref i : W0) : V)) (U.map W0.subtype) :=
          hLocalDensity_submoduleTupleRestriction
            (fun x : HVertex (Fin (q + n)) V => F (hVertexCast hsplit x)) W0 pref U
    _ ≤ eps := hlocal

/--
Restricting all coordinates to the kernel of a nonzero `F₂`-linear functional lowers the
pseudorandomness parameter by one. This is the pseudorandomness inheritance used for the
hyperplane restriction `F_{W_A}` in TR18-006 Lemma 3.19.
-/
theorem HPseudorandom.kerLinearMapRestriction_succ {ell r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {F : HVertex (Fin ell) V → ℝ} {eps : ℝ}
    {φ : V →ₗ[F2] F2} (hφ : φ ≠ 0)
    (hF : HPseudorandom F (r + 1) eps) :
    HPseudorandom
      (Grassmann.submoduleTupleRestriction F (LinearMap.ker φ)) r eps := by
  have hcodim := submoduleCodim_ker_linearMap_to_f2 hφ
  have hF' : HPseudorandom F (submoduleCodim (LinearMap.ker φ) + r) eps := by
    rwa [hcodim, Nat.add_comm]
  exact HPseudorandom.submoduleTupleRestriction (LinearMap.ker φ) hF'

/--
The paper's hyperplane restriction `F_{W_A}` is pseudorandom with parameter one less
whenever `A` is a nonzero character.
-/
theorem HPseudorandom.orthogonalRestriction_succ {ell r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V] [FiniteDimensional F2 V]
    {B : Pairing V} (hB : PairingOrthogonal B) {A : V} (hA : A ≠ 0)
    {F : HVertex (Fin ell) V → ℝ} {eps : ℝ}
    (hF : HPseudorandom F (r + 1) eps) :
    HPseudorandom
      (Grassmann.submoduleTupleRestriction F (orthogonalSubmodule B A)) r
      eps := by
  exact HPseudorandom.kerLinearMapRestriction_succ
    (pairing_apply_ne_zero_of_ne_zero hB hA) hF

/--
Fixing a leading prefix of length `s` lowers the pseudorandomness parameter by `s`. This is
the multi-coordinate form of the restriction inheritance used in TR18-006 Lemma 3.20.
-/
theorem HPseudorandom.prefixTupleRestriction {s m r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (s + m)) V → ℝ} {eps : ℝ}
    (fixed : HVertex (Fin s) V)
    (hF : HPseudorandom F (s + r) eps) :
    HPseudorandom (Grassmann.prefixTupleRestriction F fixed) r eps := by
  intro q n hsplit pref W hbudget
  let hsplit' : (s + q) + n = s + m := prefixSplit (s := s) hsplit
  have hbudget' : (s + q) + submoduleCodim W ≤ s + r := by omega
  have hlocal := hF (q := s + q) (n := n) hsplit' (Fin.append fixed pref) W hbudget'
  have hdensity :
      hLocalDensity
          (fun x : HVertex (Fin (q + n)) V =>
            Grassmann.prefixTupleRestriction F fixed (hVertexCast hsplit x))
          pref W =
        hLocalDensity
          (fun x : HVertex (Fin ((s + q) + n)) V =>
            F (hVertexCast hsplit' x))
          (Fin.append fixed pref) W := by
    classical
    let : Fintype W := Fintype.ofFinite W
    dsimp [hLocalDensity, Grassmann.prefixTupleRestriction]
    congr 1
    funext tail
    congr 1
    exact (hVertexCast_appendSubmoduleTail_prefix hsplit fixed pref tail).symm
  rw [hdensity]
  exact hlocal

/--
Fixing one leading coordinate lowers the pseudorandomness parameter by one. This is the
prefix-conditioning step used by the induction in TR18-006 Lemma 3.20.
-/
theorem HPseudorandom.consTupleRestriction_succ {m r : ℕ} {V : Type u}
    [Fintype V] [DecidableEq V] [AddCommGroup V] [Module F2 V]
    {F : HVertex (Fin (m + 1)) V → ℝ} {eps : ℝ}
    (hF : HPseudorandom F (r + 1) eps) (a : V) :
    HPseudorandom (fun x : HVertex (Fin m) V => F (Fin.cons a x)) r eps := by
  intro q n hsplit pref W hbudget
  let hsplit' : (q + 1) + n = m + 1 := consSplit hsplit
  have hbudget' : (q + 1) + submoduleCodim W ≤ r + 1 := by omega
  have hlocal := hF (q := q + 1) (n := n) hsplit' (Fin.cons a pref) W hbudget'
  have hdensity :
      hLocalDensity
          (fun x : HVertex (Fin (q + n)) V =>
            F (Fin.cons a (hVertexCast hsplit x)))
          pref W =
        hLocalDensity
          (fun x : HVertex (Fin ((q + 1) + n)) V =>
            F (hVertexCast hsplit' x))
          (Fin.cons a pref) W := by
    classical
    let : Fintype W := Fintype.ofFinite W
    dsimp [hLocalDensity]
    congr 1
    funext tail
    congr 1
    exact (hVertexCast_appendSubmoduleTail_cons hsplit a pref tail).symm
  rw [hdensity]
  exact hlocal

end Grassmann
