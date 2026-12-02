import Grassmann.DegreeOne.Polar

/-!
# Complementary totally isotropic flats

Inside a split binary quadratic space, a maximal totally isotropic flat
has a totally isotropic complement. Agreement with addition on singular
vectors then determines an ambient linear functional: decompose a
singular vector into its two maximal-flat components.
-/

namespace Grassmann.DegreeOne.Polar

open Grassmann.Affine

universe u

variable {V : Type u} [AddCommGroup V] [Module (ZMod 2) V]
  [FiniteDimensional (ZMod 2) V]

/-- In the split even-dimensional case, the polar form is nondegenerate. -/
theorem polarBilin_nondegenerate_of_maximal {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : Q.Nondegenerate)
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier) :
    Q.polarBilin.Nondegenerate := by
  have hsymm : Q.polarBilin.IsSymm :=
    ⟨fun x y => by
      change Q.polarBilin x y = Q.polarBilin y x
      simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]⟩
  rw [hsymm.isRefl.nondegenerate_iff_separatingLeft, LinearMap.separatingLeft_iff_ker_eq_bot]
  apply bot_unique
  intro x hx
  have hxA : x ∈ A.carrier := by
    rw [← isotropic_orthogonal_eq hV Q A hA hQ]
    intro y _
    rw [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q y x,
      ← QuadraticMap.polarBilin_apply_apply]
    exact DFunLike.congr_fun (LinearMap.mem_ker.mp hx) y
  have hrad : x ∈ Q.radical := ⟨hA x hxA, LinearMap.mem_ker.mp hx⟩
  rwa [hQ.radical_eq_bot] at hrad

/-- Extend an isotropic subspace disjoint from a maximal one by one
singular direction, keeping it disjoint. -/
theorem exists_isotropic_disjoint_succ {n d : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (hd : d < n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : Q.Nondegenerate)
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier)
    (S : LinFlat (ZMod 2) V d) (hS : IsIsotropicSubmodule Q S.carrier)
    (hdisj : Disjoint A.carrier S.carrier) :
    ∃ T : LinFlat (ZMod 2) V (d + 1),
      IsIsotropicSubmodule Q T.carrier ∧ Disjoint A.carrier T.carrier ∧ S.carrier ≤ T.carrier := by
  classical
  let B : LinearMap.BilinForm (ZMod 2) V := Q.polarBilin
  have hsymm : B.IsSymm :=
    ⟨fun x y => by
      change B x y = B y x
      simp only [B, QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar_comm Q x y]⟩
  have hB : B.Nondegenerate := polarBilin_nondegenerate_of_maximal hV Q hQ A hA
  let O := B.orthogonal S.carrier
  have hO : Module.finrank (ZMod 2) O = 2 * n - d := by
    rw [show O = B.orthogonal S.carrier from rfl, B.finrank_orthogonal hB, hV, S.finrank_eq]
  have hsum := Submodule.finrank_sup_add_finrank_inf_eq A.carrier O
  have hsup := Submodule.finrank_mono (show A.carrier ⊔ O ≤ ⊤ from le_top)
  rw [A.finrank_eq, hO] at hsum
  rw [finrank_top, hV] at hsup
  have hpos : 0 < Module.finrank (ZMod 2) (A.carrier ⊓ O : Submodule (ZMod 2) V) := by omega
  obtain ⟨a, ha, hane⟩ : ∃ a ∈ A.carrier ⊓ O, a ≠ (0 : V) := by
    by_contra! ha
    have hbot : A.carrier ⊓ O = ⊥ := (Submodule.eq_bot_iff _).mpr ha
    rw [hbot, finrank_bot] at hpos
    exact (Nat.lt_irrefl 0 hpos)
  have haS : a ∉ S.carrier := by
    intro haS
    have habot : a ∈ (⊥ : Submodule (ZMod 2) V) := hdisj.le_bot ⟨ha.1, haS⟩
    exact hane (by simpa using habot)
  obtain ⟨v, hvO, hv⟩ : ∃ v ∈ O, B v a ≠ 0 := by
    by_contra! hv
    have haOO : a ∈ B.orthogonal O := hv
    rw [show O = B.orthogonal S.carrier from rfl, B.orthogonal_orthogonal hB hsymm.isRefl] at haOO
    exact haS haOO
  have hv1 : B v a = 1 := by
    generalize B v a = x at hv ⊢
    fin_cases x
    · exact (hv rfl).elim
    · rfl
  let b := v + Q v • a
  have hbO : b ∈ O := O.add_mem hvO (O.smul_mem _ ha.2)
  have hbaa : B a a = 0 := polarBilin_eq_zero_of_isotropic hA ha.1 ha.1
  have hba : B b a = 1 := by
    simp [b, map_add, map_smul, LinearMap.add_apply, LinearMap.smul_apply, hv1, hbaa]
  have hbQ : Q b = 0 := by
    have hpolar : QuadraticMap.polar (Q : V → ZMod 2) v (Q v • a) = Q v := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_smul, smul_eq_mul]
      change Q v * B v a = Q v
      rw [hv1, mul_one]
    dsimp [b]
    rw [QuadraticMap.map_add Q, Q.map_smul, hA a ha.1, smul_zero, add_zero, hpolar]
    exact CharTwo.add_self_eq_zero _
  have hbnot : b ∉ A.carrier ⊔ S.carrier := by
    intro hb
    obtain ⟨x, hx, y, hy, hxy⟩ := Submodule.mem_sup.mp hb
    have hxa : B x a = 0 := polarBilin_eq_zero_of_isotropic hA hx ha.1
    have hya : B y a = 0 := ha.2 y hy
    have hzero : B b a = 0 := by
      rw [← hxy, map_add, LinearMap.add_apply, hxa, hya, add_zero]
    rw [hba] at hzero
    exact one_ne_zero hzero
  let T : LinFlat (ZMod 2) V (d + 1) :=
    ⟨S.carrier ⊔ Submodule.span (ZMod 2) {b},
      by
        have hle : S.carrier ≤ A.carrier ⊔ S.carrier := le_sup_right
        rw [Submodule.finrank_sup_span_singleton (fun h => hbnot (hle h)), S.finrank_eq]⟩
  refine ⟨T, ?_, ?_, le_sup_left⟩
  · intro x hx
    obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp hx
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    have hpol : QuadraticMap.polar (Q : V → ZMod 2) y (c • b) = 0 := by
      rw [← QuadraticMap.polarBilin_apply_apply, map_smul]
      change c • B y b = 0
      rw [show B y b = 0 from hbO y hy, smul_zero]
    rw [← hsum, QuadraticMap.map_add Q, hS y hy, Q.map_smul, hbQ, hpol]
    simp
  · rw [disjoint_iff_inf_le]
    intro x hx
    obtain ⟨y, hy, z, hz, hsum⟩ := Submodule.mem_sup.mp hx.2
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hz
    by_cases hc : c = 0
    · have hxy : y = x := by simpa only [hc, zero_smul, add_zero] using hsum
      exact hdisj.le_bot ⟨hx.1, hxy ▸ hy⟩
    · have hc' : c = 1 := by
        fin_cases c
        · exact (hc rfl).elim
        · rfl
      have hxb : b = x - y := by
        rw [← hsum, hc', one_smul, add_comm y, add_sub_cancel_right]
      have hleA : A.carrier ≤ A.carrier ⊔ S.carrier := le_sup_left
      have hleS : S.carrier ≤ A.carrier ⊔ S.carrier := le_sup_right
      exact (hbnot (hxb.symm ▸ (A.carrier ⊔ S.carrier).sub_mem (hleA hx.1) (hleS hy))).elim

/-- Every maximal totally isotropic flat of a split binary space has a
totally isotropic complement of the same dimension. -/
theorem exists_complementary_maximal_isotropic {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n)
    (Q : QuadraticForm (ZMod 2) V) (hQ : Q.Nondegenerate)
    (A : LinFlat (ZMod 2) V n) (hA : IsIsotropicSubmodule Q A.carrier) :
    ∃ C : LinFlat (ZMod 2) V n, IsIsotropicSubmodule Q C.carrier ∧ IsCompl A.carrier C.carrier := by
  have hs (d : ℕ) (hd : d ≤ n) :
      ∃ S : LinFlat (ZMod 2) V d,
        IsIsotropicSubmodule Q S.carrier ∧ Disjoint A.carrier S.carrier := by
    induction d with
    | zero =>
      refine ⟨⟨⊥, finrank_bot _ _⟩, ?_, disjoint_bot_right⟩
      intro x hx
      rw [show x = 0 by simpa using hx, map_zero]
    | succ d ih =>
      obtain ⟨S, hS, hdisj⟩ := ih (by omega)
      obtain ⟨T, hT, ht, _⟩ := exists_isotropic_disjoint_succ hV (by omega) Q hQ A hA S hS hdisj
      exact ⟨T, hT, ht⟩
  obtain ⟨C, hC, hdisj⟩ := hs n le_rfl
  exact ⟨C, hC, (Submodule.isCompl_iff_disjoint _ _
    (by rw [hV, A.finrank_eq, C.finrank_eq]; omega)).mpr hdisj⟩

/-- A function additive on singular triples extends as a linear functional
on a split binary quadratic space. -/
theorem exists_linearMap_eq_on_singular {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (g : V → ZMod 2)
    (hadd : ∀ x y, Q x = 0 → Q y = 0 → Q (x + y) = 0 → g (x + y) = g x + g y) :
    ∃ φ : V →ₗ[ZMod 2] ZMod 2, ∀ x, Q x = 0 → φ x = g x := by
  classical
  obtain ⟨A, hA⟩ := hQ.2
  obtain ⟨C, hC, hcomp⟩ := exists_complementary_maximal_isotropic hV Q hQ.1 A hA
  have hg0 : g 0 = 0 := by
    have h := hadd 0 0 (map_zero Q) (map_zero Q) (by simp)
    simpa [CharTwo.add_self_eq_zero] using h
  let restrict (U : Submodule (ZMod 2) V) (hU : IsIsotropicSubmodule Q U) :
      U →ₗ[ZMod 2] ZMod 2 :=
    { toFun := fun x => g x
      map_add' := fun x y => hadd x y (hU x x.2) (hU y y.2) (hU _ (U.add_mem x.2 y.2))
      map_smul' := by
        intro c x
        change g (c • (x : V)) = c * g (x : V)
        have hc : c = 0 ∨ c = 1 := by
          fin_cases c
          · exact Or.inl rfl
          · exact Or.inr rfl
        rcases hc with rfl | rfl <;> simp [hg0] }
  let e := A.carrier.prodEquivOfIsCompl C.carrier hcomp
  refine ⟨((restrict A.carrier hA).coprod (restrict C.carrier hC)).comp e.symm.toLinearMap, ?_⟩
  intro x hx
  let y := e.symm x
  have heq : (y.1 : V) + (y.2 : V) = x := e.apply_symm_apply x
  change g y.1 + g y.2 = g x
  have h := hadd y.1 y.2 (hA y.1 y.1.2) (hC y.2 y.2.2) (heq.symm ▸ hx)
  rw [heq] at h
  exact h.symm

/-- Singular vectors whose sum is singular lie in a common maximal
totally isotropic flat. -/
theorem exists_maximal_isotropic_containing_singular_pair {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) {x y : V}
    (hx : Q x = 0) (hy : Q y = 0) (hxy : Q (x + y) = 0) :
    ∃ A : LinFlat (ZMod 2) V n, IsIsotropicSubmodule Q A.carrier ∧
      x ∈ A.carrier ∧ y ∈ A.carrier := by
  classical
  let : Finite V := Module.finite_of_finite (ZMod 2)
  let : Fintype V := Fintype.ofFinite V
  let X := Submodule.span (ZMod 2) {x}
  let Y := Submodule.span (ZMod 2) {y}
  have hpolar : Q.polarBilin x y = 0 := by
    rw [QuadraticMap.polarBilin_apply_apply]
    simpa only [hx, hy, zero_add] using (QuadraticMap.map_add Q x y).symm.trans hxy
  let T : LinFlat (ZMod 2) V (Module.finrank (ZMod 2) ↥(X ⊔ Y)) := ⟨X ⊔ Y, rfl⟩
  have hT : IsIsotropicSubmodule Q T.carrier := by
    intro z hz
    obtain ⟨a, ha, b, hb, rfl⟩ := Submodule.mem_sup.mp hz
    obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp ha
    obtain ⟨d, rfl⟩ := Submodule.mem_span_singleton.mp hb
    rw [QuadraticMap.map_add Q, Q.map_smul, Q.map_smul, hx, hy,
      ← QuadraticMap.polarBilin_apply_apply, map_smul, map_smul, LinearMap.smul_apply, hpolar]
    simp
  obtain ⟨A, hA, hTA⟩ := exists_maximal_isotropic_containing hV Q hQ T hT
  exact ⟨A, hA, hTA (Submodule.mem_sup_left (Submodule.mem_span_singleton_self x)),
    hTA (Submodule.mem_sup_right (Submodule.mem_span_singleton_self y))⟩

/-- A function on singular vectors that restricts to a linear functional
on each maximal totally isotropic flat extends to the ambient space. -/
theorem exists_linearMap_eq_on_singular_of_maximal {n : ℕ}
    (hV : Module.finrank (ZMod 2) V = 2 * n) (Q : QuadraticForm (ZMod 2) V)
    (hQ : IsPlusType Q n) (g : V → ZMod 2)
    (hg : ∀ A : LinFlat (ZMod 2) V n, IsIsotropicSubmodule Q A.carrier →
      ∃ φ : A.carrier →ₗ[ZMod 2] ZMod 2, ∀ x : A.carrier, φ x = g x) :
    ∃ φ : V →ₗ[ZMod 2] ZMod 2, ∀ x, Q x = 0 → φ x = g x := by
  apply exists_linearMap_eq_on_singular hV Q hQ g
  intro x y hx hy hxy
  obtain ⟨A, hA, hxA, hyA⟩ := exists_maximal_isotropic_containing_singular_pair hV Q hQ hx hy hxy
  obtain ⟨φ, hφ⟩ := hg A hA
  let x' : A.carrier := ⟨x, hxA⟩
  let y' : A.carrier := ⟨y, hyA⟩
  calc
    g (x + y) = φ (x' + y') := (hφ (x' + y')).symm
    _ = φ x' + φ y' := map_add φ _ _
    _ = g x + g y := by rw [hφ x', hφ y']

end Grassmann.DegreeOne.Polar
