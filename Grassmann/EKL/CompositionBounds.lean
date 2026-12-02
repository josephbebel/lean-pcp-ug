import Grassmann.EKL.Laplacian.Restriction
import Grassmann.EKL.Derivative.Averaging
import Grassmann.EKL.F2.SubspaceCounting

/-!
# Bounds on the composition of Laplacians

The fourth-moment estimate of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions
on spaces of linear maps* (EKL) for the restriction of a composition of Laplacians, their lemma
"bounds on composition". For `dim V₁ = i` and `codim W₁ = j`, the squared norm of
`(L_{V₁} L_{W₁} f)²` restricted along `(V₁, W₁)` at a shift `T` is at most `q^{5(i² + j²)}` times a
sum over triples `(V₂, W₂, X)` with `V₂ ≤ V₁`, `W₁ ≤ W₂` and `X` of prescribed range and kernel
(`bounds_on_composition`); `bounds_on_composition_native` writes the terms as `X`-derivatives of
hybrid derivatives.
-/

noncomputable section

namespace Grassmann.EKL

open scoped BigOperators Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance compositionBoundsFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance compositionBoundsFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance compositionBoundsFiniteQuotNorm (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance compositionBoundsFiniteRestrictedNorm (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance compositionBoundsFintypeRestrictedNorm (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _

/-- The canonical quotient/subspace transport `compositionTransportFunction` does not change the
normalized `L²` norm. -/
theorem compositionTransportFunction_l2NormSq
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (C : (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
      (W₁.comap W₂.subtype)) → ℂ) :
    l2NormSq (compositionTransportFunction V₂ V₁ W₁ W₂ hV hW C) =
      l2NormSq C := by
  let eV := compositionQuotientEquiv V₂ V₁ hV
  let eW := compositionSubtypeEquiv W₁ W₂ hW
  let e : (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
      (W₁.comap W₂.subtype)) ≃ₗ[K] ((V ⧸ V₁) →ₗ[K] W₁) :=
    eV.arrowCongr eW
  have htransport : compositionTransportFunction V₂ V₁ W₁ W₂ hV hW C =
      (fun B => C (e.symm B)) := by
    funext B
    dsimp [compositionTransportFunction, e, eV, eW]
    rfl
  rw [htransport]
  unfold l2NormSq
  have hc : Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) =
      Fintype.card (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
        (W₁.comap W₂.subtype)) := by
    exact Fintype.card_congr e.toEquiv.symm
  rw [hc]
  change (∑ B : (V ⧸ V₁) →ₗ[K] W₁, ‖C (e.symm B)‖ ^ 2) /
      (Fintype.card (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
        (W₁.comap W₂.subtype)) : ℝ) = _
  have hs : (∑ B : (V ⧸ V₁) →ₗ[K] W₁, ‖C (e.symm B)‖ ^ 2) =
      ∑ D : (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
        (W₁.comap W₂.subtype)), ‖C D‖ ^ 2 := by
    exact e.symm.toEquiv.sum_comp (fun D => ‖C D‖ ^ 2)
  rw [hs]
local instance compositionBoundsFiniteDual : Finite (W →ₗ[K] V) :=
  Finite.of_injective (fun f : W →ₗ[K] V => (f : W → V)) DFunLike.coe_injective
local instance compositionBoundsFintypeDual : Fintype (W →ₗ[K] V) := Fintype.ofFinite _
local instance compositionBoundsFintypeV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance compositionBoundsFintypeW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance compositionBoundsFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance compositionBoundsFiniteRestricted (P : Submodule K V) (Q : Submodule K W) :
    Finite ((V ⧸ P) →ₗ[K] Q) :=
  Finite.of_injective (fun f : (V ⧸ P) →ₗ[K] Q => (f : (V ⧸ P) → Q))
    DFunLike.coe_injective
local instance compositionBoundsFintypeRestricted (P : Submodule K V) (Q : Submodule K W) :
    Fintype ((V ⧸ P) →ₗ[K] Q) := Fintype.ofFinite _
local instance compositionBoundsFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance compositionBoundsFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _

local instance compositionBoundsFiniteSubmodule (P : Submodule K W) : Finite P :=
  Finite.of_injective (fun x : P => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance compositionBoundsFiniteComap (P Q : Submodule K W) :
    Finite (P.comap Q.subtype) :=
  Finite.of_injective (fun x : P.comap Q.subtype => (x : W)) (by
    intro x y h
    apply Subtype.ext
    apply Subtype.ext
    exact h)
local instance compositionBoundsFiniteQuotQuot (P : Submodule K V)
    (Q : Submodule K (V ⧸ P)) : Finite ((V ⧸ P) ⧸ Q) :=
  Finite.of_surjective Q.mkQ Q.mkQ_surjective
local instance compositionBoundsFiniteNativeMap (P : Submodule K V)
    (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P)) :
    Finite (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Finite.of_injective (fun f => (f : _ → _)) DFunLike.coe_injective
local instance compositionBoundsFintypeNativeMap (P : Submodule K V)
    (Q : Submodule K W) (X : Q →ₗ[K] (V ⧸ P)) :
    Fintype (((V ⧸ P) ⧸ LinearMap.range X) →ₗ[K] (LinearMap.ker X)) :=
  Fintype.ofFinite _

lemma l2NormSq_sq_cast_domain {A B : Type u} [Fintype A] [Fintype B]
    (h : A = B) (g : A → ℂ) :
    l2NormSq (fun b : B =>
      cast (congrArg (fun T => T → ℂ) h) g b *
        cast (congrArg (fun T => T → ℂ) h) g b) =
      l2NormSq (fun a : A => g a * g a) := by
  subst B
  congr 1
  exact Subsingleton.elim _ _

lemma fourth_moment_sum_le {α β : Type*} [Fintype α] [Fintype β]
    [Nonempty α] [Nonempty β] (u : α → β → ℂ) :
    l2NormSq (fun b => (∑ a, u a b) * (∑ a, u a b)) ≤
      (Fintype.card α : ℝ)^3 *
        ∑ a, l2NormSq (fun b => u a b * u a b) := by
  classical
  let c : ℝ := Fintype.card α
  have hbpos : 0 < (Fintype.card β : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card β)
  have hpoint (b : β) :
      ‖(∑ a, u a b) * (∑ a, u a b)‖ ^ 2 ≤
        c^3 * ∑ a, ‖u a b * u a b‖ ^ 2 := by
    rw [norm_mul]
    have h1 := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset α)) (f := fun a => ‖u a b‖)
    have h2 := sq_sum_le_card_mul_sum_sq
      (s := (Finset.univ : Finset α)) (f := fun a => ‖u a b‖ ^ 2)
    have hnorm : ‖∑ a, u a b‖ ≤ ∑ a, ‖u a b‖ := norm_sum_le _ _
    have hnormsq : ‖∑ a, u a b‖ ^ 2 ≤
        c * ∑ a, ‖u a b‖ ^ 2 := by
      calc
        ‖∑ a, u a b‖ ^ 2 ≤ (∑ a, ‖u a b‖) ^ 2 :=
          (sq_le_sq₀ (norm_nonneg _) (by positivity)).2 hnorm
        _ ≤ c * ∑ a, ‖u a b‖ ^ 2 := by
          simpa [c, Finset.card_univ] using h1
    have h2' : (∑ a : α, ‖u a b‖ ^ 2)^2 ≤
        c * ∑ a : α, (‖u a b‖ ^ 2)^2 := by
      simpa [c, Finset.card_univ] using h2
    calc
      (‖∑ a, u a b‖ * ‖∑ a, u a b‖) ^ 2 =
          (‖∑ a, u a b‖ ^ 2)^2 := by ring
      _ ≤ (c * ∑ a : α, ‖u a b‖ ^ 2)^2 :=
        (sq_le_sq₀ (by positivity) (by positivity)).2 hnormsq
      _ = c^2 * (∑ a : α, ‖u a b‖ ^ 2)^2 := by ring
      _ ≤ c^2 * (c * ∑ a : α, (‖u a b‖ ^ 2)^2) := by
        gcongr
      _ = c^3 * ∑ a : α, ‖u a b * u a b‖ ^ 2 := by
        simp only [norm_mul]
        ring_nf
  have hsum := Finset.sum_le_sum
    (fun b (_ : b ∈ (Finset.univ : Finset β)) => hpoint b)
  unfold l2NormSq
  change (∑ b : β, ‖(∑ a, u a b) * ∑ a, u a b‖ ^ 2) /
      (Fintype.card β : ℝ) ≤ _
  calc
    _ ≤ (∑ b : β, c^3 * ∑ a, ‖u a b * u a b‖ ^ 2) /
          (Fintype.card β : ℝ) :=
      div_le_div_of_nonneg_right hsum (by positivity)
    _ = c^3 * ((∑ b : β, ∑ a, ‖u a b * u a b‖ ^ 2) /
          (Fintype.card β : ℝ)) := by
      field_simp [ne_of_gt hbpos]
      conv_lhs => rw [← Finset.mul_sum]
    _ = (Fintype.card α : ℝ)^3 *
        (∑ a, ((∑ b : β, ‖u a b * u a b‖ ^ 2) /
          (Fintype.card β : ℝ))) := by
      congr 1
      conv_rhs => rw [← Finset.sum_div]
      have hd : (Fintype.card β : ℝ) ≠ 0 := ne_of_gt hbpos
      field_simp [hd]
      rw [Finset.sum_comm]
    _ = _ := by rfl

theorem submodule_card_le_endomorphism (E : Type*) [AddCommGroup E]
    [Module K E] [FiniteDimensional K E] [Finite E] :
    Nat.card (Submodule K E) ≤ Nat.card K ^ (Module.finrank K E) ^ 2 := by
  letI : Finite (E →ₗ[K] E) :=
    Finite.of_injective (fun f : E →ₗ[K] E => (f : E → E)) DFunLike.coe_injective
  letI : Fintype (E →ₗ[K] E) := Fintype.ofFinite _
  letI : Finite (Submodule K E) :=
    Finite.of_injective (fun P : Submodule K E => (P : Set E)) SetLike.coe_injective
  letI : Fintype (Submodule K E) := Fintype.ofFinite _
  have hs : Function.Surjective (LinearMap.range : (E →ₗ[K] E) → Submodule K E) := by
    intro P
    obtain ⟨Q, hQ⟩ := P.exists_isCompl
    exact ⟨P.projection Q hQ, Submodule.range_projection hQ⟩
  have hc := Nat.card_le_card_of_surjective
    (LinearMap.range : (E →ₗ[K] E) → Submodule K E) hs
  calc
    Nat.card (Submodule K E) ≤ Nat.card (E →ₗ[K] E) := hc
    _ = Nat.card K ^ (Module.finrank K E) ^ 2 := by
      rw [Module.natCard_eq_pow_finrank (K := K) (V := E →ₗ[K] E)]
      rw [Module.finrank_linearMap]
      ring

/-- The index set of the composition bound: triples `(V₂, W₂, X)` with `V₂ ≤ V₁`, `W₁ ≤ W₂` and
`X : W₂ →ₗ[K] V ⧸ V₂` with range `V₁ / V₂` and kernel `W₁` (as a subspace of `W₂`). -/
def compositionBoundsIndex (V₁ : Submodule K V) (W₁ : Submodule K W) : Type _ :=
  Σ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
    Σ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
      {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
        LinearMap.range X = V₁.map V₂.1.mkQ ∧
        LinearMap.ker X = W₁.comap W₂.1.subtype}

theorem linearMap_range_kernel_card_le {E F : Type*}
    [AddCommGroup E] [Module K E] [FiniteDimensional K E] [Finite E]
    [AddCommGroup F] [Module K F] [FiniteDimensional K F] [Finite F]
    (A : Submodule K E) (B : Submodule K F) :
    Nat.card {f : E →ₗ[K] F // LinearMap.range f ≤ B ∧ A ≤ LinearMap.ker f} ≤
      Nat.card K ^ (Module.finrank K (E ⧸ A) * Module.finrank K B) := by
  let S := {f : E →ₗ[K] F // LinearMap.range f ≤ B ∧ A ≤ LinearMap.ker f}
  let enc : S → ((E ⧸ A) →ₗ[K] B) := fun f =>
    A.liftQ (f.1.codRestrict B (fun x => f.2.1 ⟨x, rfl⟩)) (by
      intro x hx
      apply Subtype.ext
      exact f.2.2 hx)
  have hinj : Function.Injective enc := by
    intro f g h
    apply Subtype.ext
    apply LinearMap.ext
    intro x
    have hh := congrArg (fun L : (E ⧸ A) →ₗ[K] B => (L (A.mkQ x) : F)) h
    exact hh
  letI : Finite (E ⧸ A) := Finite.of_surjective A.mkQ A.mkQ_surjective
  letI : Finite ((E ⧸ A) →ₗ[K] B) := Finite.of_injective
    (fun f : (E ⧸ A) →ₗ[K] B => (f : (E ⧸ A) → B)) DFunLike.coe_injective
  calc
    Nat.card S ≤ Nat.card ((E ⧸ A) →ₗ[K] B) :=
      Nat.card_le_card_of_injective enc hinj
    _ = _ := by
      rw [Module.natCard_eq_pow_finrank (K := K), Module.finrank_linearMap]

theorem compositionBounds_fibre_card_le
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV₂ : V₂ ≤ V₁) (hW₂ : W₁ ≤ W₂) (i j : ℕ)
    (hV : Module.finrank K V₁ = i)
    (hW : Module.finrank K (W ⧸ W₁) = j) :
    Nat.card {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype} ≤
        Nat.card K ^ (i * j) := by
  let A := W₁.comap W₂.subtype
  let B := V₁.map V₂.mkQ
  have hraw := linearMap_range_kernel_card_le (K := K) A B
  have hdom : Module.finrank K (W₂ ⧸ A) ≤ j := by
    let L := W₁.mkQ.comp W₂.subtype
    have hker : LinearMap.ker L = A := by
      simp [L, A, LinearMap.ker_comp]
    calc
      Module.finrank K (W₂ ⧸ A) = Module.finrank K (LinearMap.range L) := by
        rw [← hker]
        exact (LinearMap.quotKerEquivRange L).finrank_eq
      _ ≤ Module.finrank K (W ⧸ W₁) := Submodule.finrank_le _
      _ = j := hW
  have hcod : Module.finrank K B ≤ i := by
    calc
      Module.finrank K B ≤ Module.finrank K V₁ :=
        Submodule.finrank_map_le V₂.mkQ V₁
      _ = i := hV
  have hmul : Module.finrank K (W₂ ⧸ A) * Module.finrank K B ≤ j * i :=
    Nat.mul_le_mul hdom hcod
  have hpow := Nat.pow_le_pow_right (Nat.card_pos (α := K)) hmul
  let S := {f : W₂ →ₗ[K] (V ⧸ V₂) //
    LinearMap.range f ≤ B ∧ A ≤ LinearMap.ker f}
  let inc : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype} → S := fun X =>
    ⟨X.1, by rw [X.2.1], by
      change A ≤ LinearMap.ker X.1
      rw [X.2.2]⟩
  have hinj : Function.Injective inc := by
    intro X Y h
    apply Subtype.ext
    exact congrArg (fun Z : S => Z.1) h
  have hcardX : Nat.card {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype} ≤ Nat.card S :=
    Nat.card_le_card_of_injective inc hinj
  have hpow' : Nat.card K ^ (Module.finrank K (W₂ ⧸ A) *
      Module.finrank K B) ≤ Nat.card K ^ (i * j) := by
    simpa [Nat.mul_comm] using hpow
  exact hcardX.trans (hraw.trans hpow')

/-- For `dim V₁ = i` and `codim W₁ = j`, the index set `compositionBoundsIndex V₁ W₁` has at most
`q^{i² + j² + ij}` elements.  The proof counts the subspace choices and the maps over each pair,
relaxing the exact range and kernel conditions to containments and counting maps from the
corresponding quotient into the prescribed range. -/
theorem compositionBoundsIndex_card_le
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (i j : ℕ) (hV : Module.finrank K V₁ = i)
    (hW : Module.finrank K (W ⧸ W₁) = j) :
    Nat.card (compositionBoundsIndex V₁ W₁) ≤
      Nat.card K ^ (i^2 + j^2 + i*j) := by
  classical
  let V₂ι := {V₂ : Submodule K V // V₂ ≤ V₁}
  let W₂ι := {W₂ : Submodule K W // W₁ ≤ W₂}
  letI : Fintype V₂ι := Fintype.ofFinite _
  letI : Fintype W₂ι := Fintype.ofFinite _
  have hVcard : Nat.card V₂ι ≤ Nat.card K ^ (i^2) := by
    let e : Submodule K V₁ ≃o (Set.Iic V₁ : Type _) := Submodule.mapIic V₁
    have he : Nat.card V₂ι = Nat.card (Submodule K V₁) := by
      exact (Nat.card_congr e.toEquiv).symm
    rw [he]
    simpa [hV] using (submodule_card_le_endomorphism (K := K) V₁)
  have hWcard : Nat.card W₂ι ≤ Nat.card K ^ (j^2) := by
    let e : Submodule K (W ⧸ W₁) ≃o (Set.Ici W₁ : Type _) :=
      Submodule.comapMkQRelIso W₁
    have he : Nat.card W₂ι = Nat.card (Submodule K (W ⧸ W₁)) := by
      exact (Nat.card_congr e.toEquiv).symm
    rw [he]
    simpa [hW] using
      (submodule_card_le_endomorphism (K := K) (W ⧸ W₁))
  have hsum :
      Nat.card (compositionBoundsIndex V₁ W₁) =
        ∑ V₂ : V₂ι, ∑ W₂ : W₂ι,
          Nat.card {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
            LinearMap.range X = V₁.map V₂.1.mkQ ∧
            LinearMap.ker X = W₁.comap W₂.1.subtype} := by
    rw [show compositionBoundsIndex V₁ W₁ =
        Σ V₂ : V₂ι, Σ W₂ : W₂ι,
          {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
            LinearMap.range X = V₁.map V₂.1.mkQ ∧
            LinearMap.ker X = W₁.comap W₂.1.subtype} from rfl]
    rw [Nat.card_sigma]
    apply Finset.sum_congr rfl
    intro V₂ hV₂'
    rw [Nat.card_sigma]
  have hsum_le :
      (∑ V₂ : V₂ι, ∑ W₂ : W₂ι,
          Nat.card {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
            LinearMap.range X = V₁.map V₂.1.mkQ ∧
            LinearMap.ker X = W₁.comap W₂.1.subtype}) ≤
        ∑ V₂ : V₂ι, ∑ W₂ : W₂ι, Nat.card K ^ (i*j) := by
    apply Finset.sum_le_sum
    intro V₂ hV₂'
    apply Finset.sum_le_sum
    intro W₂ hW₂'
    exact compositionBounds_fibre_card_le V₁ W₁ V₂.1 W₂.1 V₂.2 W₂.2 i j hV hW
  calc
    Nat.card (compositionBoundsIndex V₁ W₁) ≤
        ∑ V₂ : V₂ι, ∑ W₂ : W₂ι, Nat.card K ^ (i*j) := by
      rw [hsum]
      exact hsum_le
    _ = Nat.card V₂ι * (Nat.card W₂ι * Nat.card K ^ (i*j)) := by
      simp
    _ ≤ Nat.card K ^ (i^2) *
        (Nat.card K ^ (j^2) * Nat.card K ^ (i*j)) := by
      gcongr
    _ = Nat.card K ^ (i^2 + j^2 + i*j) := by
      rw [← pow_add, ← pow_add]
      simp [Nat.add_assoc]

theorem restrictionTripleTerm_l2NormSq_sq_eq_xDerivative
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (V₂ : Submodule K V) (W₂ : Submodule K W)
    (hV : V₂ ≤ V₁) (hW : W₁ ≤ W₂)
    (X : {X : W₂ →ₗ[K] (V ⧸ V₂) //
      LinearMap.range X = V₁.map V₂.mkQ ∧
      LinearMap.ker X = W₁.comap W₂.subtype})
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (fun B => restrictionTripleTerm ψ hψ V₁ W₁
        V₂ W₂ hV hW X T f B *
        restrictionTripleTerm ψ hψ V₁ W₁
        V₂ W₂ hV hW X T f B) =
      l2NormSq (fun A => xDerivative ψ hψ X.1 0
        (hybridDerivative ψ hψ V₂ W₂ T f) A *
        xDerivative ψ hψ X.1 0
          (hybridDerivative ψ hψ V₂ W₂ T f) A) := by
  let D := (((V ⧸ V₂) ⧸ LinearMap.range X.1) →ₗ[K]
    (LinearMap.ker X.1))
  let C := (((V ⧸ V₂) ⧸ V₁.map V₂.mkQ) →ₗ[K]
    (W₁.comap W₂.subtype))
  let hdom : D = C := by
    dsimp [D, C]
    rw [X.property.1, X.property.2]
  let htypes : (D → ℂ) = (C → ℂ) :=
    congrArg (fun Z => Z → ℂ) hdom
  let g : D → ℂ := xDerivative ψ hψ X.1 0
    (hybridDerivative ψ hψ V₂ W₂ T f)
  let gc : C → ℂ := cast htypes g
  let e : ((V ⧸ V₁) →ₗ[K] W₁) ≃ₗ[K] C :=
    (compositionQuotientEquiv V₂ V₁ hV).symm.arrowCongr
      (compositionSubtypeEquiv W₁ W₂ hW).symm
  have hrt :
      (fun B => restrictionTripleTerm ψ hψ V₁ W₁
        V₂ W₂ hV hW X T f B) =
      (fun B => gc (e B)) := by
    funext B
    rfl
  have hcast : l2NormSq (fun c : C => gc c * gc c) =
      l2NormSq (fun a : D => g a * g a) := by
    dsimp [gc]
    exact l2NormSq_sq_cast_domain hdom g
  simp_rw [hrt]
  unfold l2NormSq
  change (∑ B : ((V ⧸ V₁) →ₗ[K] W₁),
      ‖gc (e.toEquiv B) * gc (e.toEquiv B)‖ ^ 2) /
      (Fintype.card ((V ⧸ V₁) →ₗ[K] W₁) : ℝ) =
    l2NormSq (fun a : D => g a * g a)
  rw [Fintype.card_congr e.toEquiv]
  rw [e.toEquiv.sum_comp (fun c => ‖gc c * gc c‖ ^ 2)]
  exact hcast

/-- EKL's bounds on composition: for `dim V₁ = i` and `codim W₁ = j`, the squared norm of the
square of the restricted composition `L_{V₁} L_{W₁} f` is at most `q^{5(i² + j²)}` times the
sum of the corresponding quantities for the restriction triple terms. -/
theorem bounds_on_composition
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (i j : ℕ) (hV : Module.finrank K V₁ = i)
    (hW : Module.finrank K (W ⧸ W₁) = j)
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (fun B => restrictFunction V₁ W₁ T
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) B *
        restrictFunction V₁ W₁ T
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) B) ≤
      (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
              l2NormSq (fun B => restrictionTripleTerm ψ hψ V₁ W₁
                V₂.1 W₂.1 V₂.2 W₂.2 X T f B *
                restrictionTripleTerm ψ hψ V₁ W₁
                V₂.1 W₂.1 V₂.2 W₂.2 X T f B) := by
  classical
  let α := compositionBoundsIndex V₁ W₁
  let β := (V ⧸ V₁) →ₗ[K] W₁
  letI : Fintype α := by
    dsimp [α, compositionBoundsIndex]
    infer_instance
  letI : Fintype β := Fintype.ofFinite _
  let u : α → β → ℂ := fun p B =>
    restrictionTripleTerm ψ hψ V₁ W₁ p.1.1 p.2.1.1 p.1.2 p.2.1.2 p.2.2 T f B
  have hα : Nonempty α := by
    exact ⟨⟨⟨V₁, le_rfl⟩, ⟨W₁, le_rfl⟩, ⟨0, by simp, by simp⟩⟩⟩
  have hβ : Nonempty β := ⟨0⟩
  have hsum := fourth_moment_sum_le u
  have hindex : Nat.card α ≤ Nat.card K ^ (i^2 + j^2 + i*j) := by
    simpa [α] using (compositionBoundsIndex_card_le V₁ W₁ i j hV hW)
  have hcardR : (Fintype.card α : ℝ)^3 ≤
      (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) := by
    have hcard : Fintype.card α = Nat.card α := (Nat.card_eq_fintype_card).symm
    rw [hcard]
    exact_mod_cast (by
      calc
        Nat.card α ^ 3 ≤
            (Nat.card K ^ (i^2 + j^2 + i*j)) ^ 3 :=
          Nat.pow_le_pow_left hindex 3
        _ ≤ Nat.card K ^ (5 * (i^2 + j^2)) := by
          rw [← Nat.pow_mul]
          apply Nat.pow_le_pow_right (Nat.card_pos)
          have hexp : ((i : ℤ)^2 + (j : ℤ)^2 + (i : ℤ) * j) * 3 ≤
              5 * ((i : ℤ)^2 + (j : ℤ)^2) := by
            nlinarith [sq_nonneg ((i : ℤ) - (j : ℤ))]
          exact_mod_cast hexp)
  let s : β → ℂ := fun B =>
    ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
      ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
        ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
          LinearMap.range X = V₁.map V₂.1.mkQ ∧
          LinearMap.ker X = W₁.comap W₂.1.subtype},
          restrictionTripleTerm ψ hψ V₁ W₁ V₂.1 W₂.1
            V₂.2 W₂.2 X T f B
  have hsource : restrictFunction V₁ W₁ T
      (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) =
      s := by
    funext B
    dsimp [s]
    simpa [Finset.sum_apply] using
      congrFun (taking_restrictions_of_laplacians ψ hψ V₁ W₁ T f) B
  have hsum' : l2NormSq (fun B => s B * s B) ≤
      (Fintype.card α : ℝ)^3 * (∑ p : α,
        l2NormSq (fun B => u p B * u p B)) := by
    have hsumfun : (fun B : β => ∑ p : α, u p B) = s := by
      funext B
      dsimp [s, u, α, compositionBoundsIndex]
      simp only [Fintype.sum_sigma]
    have hsum'' := hsum
    rw [show (fun B : β => (∑ p : α, u p B) * (∑ p : α, u p B)) =
      (fun B => s B * s B) by
        funext B
        rw [← hsumfun]] at hsum''
    exact hsum''
  calc
    _ = l2NormSq (fun B => s B * s B) := by rw [hsource]
    _ ≤ (Fintype.card α : ℝ)^3 * (∑ p : α,
        l2NormSq (fun B => u p B * u p B)) := hsum'
    _ ≤ (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) * (∑ p : α,
        l2NormSq (fun B => u p B * u p B)) := by
      apply mul_le_mul_of_nonneg_right hcardR
      apply Finset.sum_nonneg
      intro p hp
      unfold l2NormSq
      positivity
    _ = _ := by
      congr 1
      dsimp [u, α, compositionBoundsIndex]
      simp only [Fintype.sum_sigma]
      rfl

/-- `bounds_on_composition` with each restriction triple term written as the `X`-derivative of
the hybrid derivative along `(V₂, W₂)`. -/
theorem bounds_on_composition_native
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (V₁ : Submodule K V) (W₁ : Submodule K W)
    (i j : ℕ) (hV : Module.finrank K V₁ = i)
    (hW : Module.finrank K (W ⧸ W₁) = j)
    (T : V →ₗ[K] W) (f : (V →ₗ[K] W) → ℂ) :
    l2NormSq (fun B => restrictFunction V₁ W₁ T
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) B *
        restrictFunction V₁ W₁ T
        (laplacianV ψ hψ V₁ (laplacianW ψ hψ W₁ f)) B) ≤
      (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
              l2NormSq (fun A => xDerivative ψ hψ X.1 0
                (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A *
                xDerivative ψ hψ X.1 0
                  (hybridDerivative ψ hψ V₂.1 W₂.1 T f) A) := by
  calc
    _ ≤ (Nat.card K : ℝ) ^ (5 * (i^2 + j^2)) *
        ∑ V₂ : {V₂ : Submodule K V // V₂ ≤ V₁},
          ∑ W₂ : {W₂ : Submodule K W // W₁ ≤ W₂},
            ∑ X : {X : W₂.1 →ₗ[K] (V ⧸ V₂.1) //
              LinearMap.range X = V₁.map V₂.1.mkQ ∧
              LinearMap.ker X = W₁.comap W₂.1.subtype},
              l2NormSq (fun B => restrictionTripleTerm ψ hψ V₁ W₁
                V₂.1 W₂.1 V₂.2 W₂.2 X T f B *
                restrictionTripleTerm ψ hψ V₁ W₁
                V₂.1 W₂.1 V₂.2 W₂.2 X T f B) :=
      bounds_on_composition ψ hψ V₁ W₁ i j hV hW T f
    _ = _ := by
      simp only [restrictionTripleTerm_l2NormSq_sq_eq_xDerivative]

end Grassmann.EKL
