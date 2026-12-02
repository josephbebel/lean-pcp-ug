import Grassmann.EKL.Switching.NativeAggregate
import Grassmann.EKL.Derivative.Cutoffs

/-!
# Reindexing the sum after switching derivatives

In the induction step of the proof of the conditional hypercontractive inequality of
Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on spaces of linear maps* (EKL,
§6), after the derivatives are switched the error terms form a sum over triples `(P, Q, X)` with
`0 < |(P, Q, X)| = dim P + codim Q + rank X ≤ d`, weighted by
`q^{100(d - |(P,Q,X)|)² + 24d|(P,Q,X)| + 6d rank X}`, of the fourth moments `nativeSwitchingMass` of
`D_Y D_{R,S,T} f` over the pairs `(R, S)` incident to `(P, Q, X)`. This file regroups that sum by
`(R, S)` through the index type `switchingSourceIndex` and bounds it by
`2 q^{100d²} q^{-28d} ∑_{R, S} 𝔼_T ‖D_{R,S,T} f‖₂⁴` (`after_switching_native_aggregate_le`). The
degree cutoff `nativeSwitchingMass_eq_zero_of_target_size` removes the terms with
`rank Y + dim R + codim S > d`.
-/

noncomputable section

namespace Grassmann.EKL

open scoped BigOperators Classical

variable {K V W : Type*} [Field K] [Fintype K]
  [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Finite V]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] [Finite W]

local instance afterSwitchingFiniteHom : Finite (V →ₗ[K] W) :=
  Finite.of_injective (fun f : V →ₗ[K] W => (f : V → W)) DFunLike.coe_injective
local instance afterSwitchingFintypeHom : Fintype (V →ₗ[K] W) := Fintype.ofFinite _
local instance afterSwitchingFiniteSubmoduleV : Finite (Submodule K V) :=
  Finite.of_injective (fun P : Submodule K V => (P : Set V)) SetLike.coe_injective
local instance afterSwitchingFiniteSubmoduleW : Finite (Submodule K W) :=
  Finite.of_injective (fun Q : Submodule K W => (Q : Set W)) SetLike.coe_injective
local instance afterSwitchingFintypeSubmoduleV : Fintype (Submodule K V) := Fintype.ofFinite _
local instance afterSwitchingFintypeSubmoduleW : Fintype (Submodule K W) := Fintype.ofFinite _
local instance afterSwitchingFiniteQuot (P : Submodule K V) : Finite (V ⧸ P) :=
  Finite.of_surjective P.mkQ P.mkQ_surjective
local instance afterSwitchingFiniteSubmodule (Q : Submodule K W) : Finite Q :=
  Finite.of_injective (fun x : Q => (x : W)) (by
    intro x y h
    exact Subtype.ext h)
local instance afterSwitchingFiniteMap (P : Submodule K V) (Q : Submodule K W) :
    Finite (Q →ₗ[K] (V ⧸ P)) :=
  Finite.of_injective (fun f : Q →ₗ[K] (V ⧸ P) => (f : Q → (V ⧸ P)))
    DFunLike.coe_injective
local instance afterSwitchingFintypeMap (P : Submodule K V) (Q : Submodule K W) :
    Fintype (Q →ₗ[K] (V ⧸ P)) := Fintype.ofFinite _
local instance afterSwitchingFintypeSource (R : Submodule K V) (S : Submodule K W)
    (i j k : ℕ) : Fintype (switchingSourceIndex R S i j k) := by
  dsimp [switchingSourceIndex]
  infer_instance

/-- For `f` of degree at most `d`, the fourth moment `nativeSwitchingMass` of `D_Y D_{R,S,T} f`
vanishes when `rank Y + dim R + codim S > d`. -/
lemma nativeSwitchingMass_eq_zero_of_target_size
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0)
    (R : Submodule K V) (S : Submodule K W)
    (Y : S →ₗ[K] (V ⧸ R))
    (hsize : d < Module.finrank K (LinearMap.range Y) +
      (Module.finrank K R + (Module.finrank K W - Module.finrank K S))) :
    nativeSwitchingMass ψ hψ f R S Y = 0 := by
  unfold nativeSwitchingMass
  have hx (T : V →ₗ[K] W) :
      xDerivative ψ hψ Y 0 (hybridDerivative ψ hψ R S T f) = 0 := by
    exact xDerivative_hybrid_low_degree ψ hψ R S Y T f d hdeg (by omega)
  simp [hx, l2NormSq]

/-- For `P ≤ R` and `X : Q → V ⧸ P`, `range X` meets `R ⧸ P` trivially exactly when
`R ⊓ π⁻¹(range X) = P`, where `π : V → V ⧸ P`. -/
lemma switching_v_guard_iff
    (P R : Submodule K V) {Q : Submodule K W}
    (X : Q →ₗ[K] (V ⧸ P)) (hPR : P ≤ R) :
    LinearMap.range X ⊓ R.map P.mkQ = ⊥ ↔
      R ⊓ (LinearMap.range X).comap P.mkQ = P := by
  rw [← (Submodule.comap_injective_of_surjective P.mkQ_surjective).eq_iff]
  simp [Submodule.comap_inf, Submodule.comap_map_mkQ,
    sup_eq_right.mpr hPR, inf_comm]

/-- For `S ≤ Q` and `X : Q → V ⧸ P`, `S` and `ker X` span `Q` (inside `Q`) exactly when
`S ⊔ ker X = Q` inside `W`. -/
lemma switching_w_guard_iff
    (S Q : Submodule K W) {P : Submodule K V}
    (X : Q →ₗ[K] (V ⧸ P)) (hSQ : S ≤ Q) :
    S.comap Q.subtype ⊔ LinearMap.ker X = ⊤ ↔
      S ⊔ (LinearMap.ker X).map Q.subtype = Q := by
  rw [← (Submodule.map_injective_of_injective Q.subtype_injective).eq_iff]
  simp [Submodule.map_sup, Submodule.map_comap_subtype,
    inf_eq_right.mpr hSQ]

/-- A sum of `if p z then g z else 0` is the sum of `g` over the subtype `{z // p z}`. -/
lemma sum_if_subtype {α : Type*} [Fintype α] (p : α → Prop)
    [DecidablePred p]
    (g : α → ℝ) :
    (∑ z : α, if p z then g z else 0) =
      ∑ z : {z : α // p z}, g z.1 := by
  rw [← Finset.sum_filter]
  exact Finset.sum_subtype (Finset.univ.filter p) (by intro z; simp) g

/-- The sum after switching, regrouped by `(R, S)`: for `f` of degree at most `d`, the weighted
sum over `(P, Q, X)` with `0 < dim P + codim Q + rank X ≤ d` of the fourth moments of
`D_Y D_{R,S,T} f` over the incident `(R, S)` is at most
`2 q^{100d²} q^{-28d} ∑_{R, S} 𝔼_T (‖D_{R,S,T} f‖₂²)²`. -/
theorem after_switching_native_aggregate_le
    (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (f : (V →ₗ[K] W) → ℂ) (d : ℕ)
    (hdeg : ∀ Y : W →ₗ[K] V,
      d < Module.finrank K (LinearMap.range Y) → semanticCoeff ψ hψ f Y = 0) :
    (∑ P : Submodule K V, ∑ Q : Submodule K W,
      ∑ X : Q →ₗ[K] (V ⧸ P),
        if 0 < Module.finrank K P +
              (Module.finrank K (W ⧸ Q)) +
              Module.finrank K (LinearMap.range X) ∧
            Module.finrank K P +
              (Module.finrank K (W ⧸ Q)) +
              Module.finrank K (LinearMap.range X) ≤ d then
          (Nat.card K : ℝ) ^
              (100 * (d - (Module.finrank K P +
                Module.finrank K (W ⧸ Q) +
                Module.finrank K (LinearMap.range X))) ^ 2 +
                24 * d * (Module.finrank K P +
                  Module.finrank K (W ⧸ Q) +
                  Module.finrank K (LinearMap.range X)) +
                6 * d * Module.finrank K (LinearMap.range X)) *
            ∑ R : {R : Submodule K V // P ≤ R},
              ∑ S : {S : Submodule K W // S ≤ Q},
                if R.1 ⊓ (LinearMap.range X).comap P.mkQ = P ∧
                    S.1 ⊔ (LinearMap.ker X).map Q.subtype = Q then
                  nativeSwitchingMass ψ hψ f R.1 S.1
                    ((Submodule.factor R.2).comp
                      (X.comp (Submodule.inclusion S.2)))
                else 0
        else 0) ≤
      2 * (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ R : Submodule K V, ∑ S : Submodule K W,
          ((∑ T : V →ₗ[K] W,
            (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
            (Fintype.card (V →ₗ[K] W) : ℝ)) := by
  classical
  let Source : Type _ :=
    Σ P : Submodule K V, Σ Q : Submodule K W,
      Σ X : Q →ₗ[K] (V ⧸ P),
        Σ R : {R : Submodule K V // P ≤ R}, {S : Submodule K W // S ≤ Q}
  let Target : Type _ :=
    Σ R : Submodule K V, Σ S : Submodule K W,
      Σ k : {k : ℕ // k ∈ Finset.range (d + 1)},
        Σ i : {i : ℕ // i ∈ Finset.range (d + 1)},
          Σ j : {j : ℕ // j ∈ Finset.range (d + 1)},
            switchingSourceIndex R S i.1 j.1 k.1
  letI : Fintype Source := by
    dsimp [Source]
    infer_instance
  letI : Fintype Target := by
    dsimp [Target]
    infer_instance
  let srcPred : Source → Prop := fun z =>
    0 < Module.finrank K z.1 + Module.finrank K (W ⧸ z.2.1) +
          Module.finrank K (LinearMap.range z.2.2.1) ∧
      Module.finrank K z.1 + Module.finrank K (W ⧸ z.2.1) +
          Module.finrank K (LinearMap.range z.2.2.1) ≤ d ∧
      z.2.2.2.1.1 ⊓ (LinearMap.range z.2.2.1).comap z.1.mkQ = z.1 ∧
      z.2.2.2.2.1 ⊔ (LinearMap.ker z.2.2.1).map z.2.1.subtype = z.2.1
  let srcTerm : Source → ℝ := fun z =>
    (Nat.card K : ℝ) ^
        (100 * (d - (Module.finrank K z.1 +
          Module.finrank K (W ⧸ z.2.1) +
          Module.finrank K (LinearMap.range z.2.2.1))) ^ 2 +
          24 * d * (Module.finrank K z.1 +
            Module.finrank K (W ⧸ z.2.1) +
            Module.finrank K (LinearMap.range z.2.2.1)) +
          6 * d * Module.finrank K (LinearMap.range z.2.2.1)) *
      nativeSwitchingMass ψ hψ f z.2.2.2.1.1 z.2.2.2.2.1
        ((Submodule.factor z.2.2.2.1.2).comp
          (z.2.2.1.comp (Submodule.inclusion z.2.2.2.2.2)))
  let tgtPred : Target → Prop := fun z =>
    0 < z.2.2.2.1.1 + z.2.2.2.2.1.1 + z.2.2.1.1 ∧
      z.2.2.2.1.1 + z.2.2.2.2.1.1 + z.2.2.1.1 ≤ d
  let tgtTerm : Target → ℝ := fun z =>
    (Nat.card K : ℝ) ^
        (100 * (d - (z.2.2.2.1.1 + z.2.2.2.2.1.1 + z.2.2.1.1)) ^ 2 +
          24 * d * (z.2.2.2.1.1 + z.2.2.2.2.1.1 + z.2.2.1.1) +
          6 * d * z.2.2.1.1) *
      nativeSwitchingMass ψ hψ f z.1 z.2.1
        (switchingSourceComposite z.1 z.2.1 z.2.2.2.1.1 z.2.2.2.2.1.1
          z.2.2.1.1 z.2.2.2.2.2)
  let Source' := {z : Source // srcPred z}
  let Target' := {z : Target // tgtPred z}
  let forward : Source' → Target' := fun z => by
    rcases z with ⟨⟨P, Q, X, R, S⟩, hz⟩
    change 0 < Module.finrank K P + Module.finrank K (W ⧸ Q) +
          Module.finrank K (LinearMap.range X) ∧
        Module.finrank K P + Module.finrank K (W ⧸ Q) +
          Module.finrank K (LinearMap.range X) ≤ d ∧
        R.1 ⊓ (LinearMap.range X).comap P.mkQ = P ∧
        S.1 ⊔ (LinearMap.ker X).map Q.subtype = Q at hz
    let i : {i : ℕ // i ∈ Finset.range (d + 1)} :=
      ⟨Module.finrank K P, by simp; omega⟩
    let j : {j : ℕ // j ∈ Finset.range (d + 1)} :=
      ⟨Module.finrank K (W ⧸ Q), by simp; omega⟩
    let k : {k : ℕ // k ∈ Finset.range (d + 1)} :=
      ⟨Module.finrank K (LinearMap.range X), by simp; omega⟩
    let z' : switchingSourceIndex R.1 S.1 i.1 j.1 k.1 :=
      ⟨⟨P, R.2, rfl⟩, ⟨⟨Q, S.2, rfl⟩,
        ⟨X, rfl,
          (switching_v_guard_iff P R.1 X R.2).mpr hz.2.2.1,
          (switching_w_guard_iff S.1 Q X S.2).mpr hz.2.2.2⟩⟩⟩
    refine ⟨⟨R.1, S.1, k, i, j, z'⟩, ?_⟩
    exact ⟨by simpa [i, j, k] using hz.1,
      by simpa [i, j, k] using hz.2.1⟩
  let backward : Target' → Source' := fun z => by
    rcases z with ⟨⟨R, S, k, i, j, z'⟩, hz⟩
    change 0 < i.1 + j.1 + k.1 ∧ i.1 + j.1 + k.1 ≤ d at hz
    rcases z' with ⟨⟨P, hPR, hi⟩, ⟨⟨Q, hSQ, hj⟩, ⟨X, hk, hV, hW⟩⟩⟩
    have hV' : R ⊓ (LinearMap.range X).comap P.mkQ = P :=
      (switching_v_guard_iff P R X hPR).mp hV
    have hW' : S ⊔ (LinearMap.ker X).map Q.subtype = Q :=
      (switching_w_guard_iff S Q X hSQ).mp hW
    refine ⟨⟨P, Q, X, ⟨R, hPR⟩, ⟨S, hSQ⟩⟩, ?_⟩
    refine ⟨?_, ?_, hV', hW'⟩
    · rw [hi, hj, hk]
      exact hz.1
    · rw [hi, hj, hk]
      exact hz.2
  have hleft : Function.LeftInverse backward forward := by
    intro z
    rcases z with ⟨⟨P, Q, X, R, S⟩, hz⟩
    apply Subtype.ext
    rfl
  have hsum_le :
      (∑ z : Source', srcTerm z.1) ≤ ∑ z : Target', tgtTerm z.1 := by
    have h := Finset.sum_le_sum_of_injOn
      (f := fun z : Source' => srcTerm z.1)
      (g := fun z : Target' => tgtTerm z.1)
      (s := (Finset.univ : Finset Source'))
      (t := (Finset.univ : Finset Target'))
      forward
      (by
        intro s hs t ht hst
        exact hleft.injective hst)
      (by
        intro t ht
        simp)
      (by
        intro s hs
        exact le_of_eq (by
          rcases s with ⟨⟨P, Q, X, R, S⟩, hz⟩
          rfl))
      (by
        intro t ht hnot
        dsimp [tgtTerm]
        unfold nativeSwitchingMass
        positivity)
    simpa using h
  calc
    _ = ∑ z : Source', srcTerm z.1 := by
      change _ = ∑ z : {z : Source // srcPred z}, srcTerm z.1
      calc
        _ = ∑ z : Source, if srcPred z then srcTerm z else 0 := by
          simp only [Source, srcPred, srcTerm, Fintype.sum_sigma]
          apply Finset.sum_congr rfl
          intro P hP
          apply Finset.sum_congr rfl
          intro Q hQ
          apply Finset.sum_congr rfl
          intro X hX
          by_cases hp : 0 < Module.finrank K P +
              Module.finrank K (W ⧸ Q) + Module.finrank K (LinearMap.range X)
          · by_cases hs : Module.finrank K P +
                Module.finrank K (W ⧸ Q) + Module.finrank K (LinearMap.range X) ≤ d
            · simp [hp, hs, Finset.mul_sum, mul_ite, and_assoc]
            · simp [hp, hs]
          · simp [hp]
        _ = ∑ z : {z : Source // srcPred z}, srcTerm z.1 := by
          simpa using (sum_if_subtype (α := Source) srcPred srcTerm)
    _ ≤ ∑ z : Target', tgtTerm z.1 := hsum_le
    _ = ∑ z : Target, if tgtPred z then tgtTerm z else 0 := by
      simpa using
        (sum_if_subtype (α := Target) tgtPred tgtTerm).symm
    _ = ∑ R : Submodule K V, ∑ S : Submodule K W,
        ∑ k ∈ Finset.range (d + 1),
          ∑ i ∈ Finset.range (d + 1),
            ∑ j ∈ Finset.range (d + 1),
              (if Module.finrank K R + (Module.finrank K W - Module.finrank K S) + k ≤ d ∧
                  0 < i + j + k ∧ i + j + k ≤ d then
                (Nat.card K : ℝ) ^
                    (100 * (d - (i + j + k)) ^ 2 +
                      24 * d * (i + j + k) + 6 * d * k) *
                  ∑ z : switchingSourceIndex R S i j k,
                    (if Module.finrank K
                        (LinearMap.range (switchingSourceComposite R S i j k z)) = k then
                      nativeSwitchingMass ψ hψ f R S
                        (switchingSourceComposite R S i j k z) else 0)
                else 0) := by
      dsimp [Target, tgtPred, tgtTerm]
      simp only [Fintype.sum_sigma]
      apply Finset.sum_congr
      · ext R
        simp
      · intro R hR
        apply Finset.sum_congr
        · ext S
          simp
        · intro S hS
          rw [Finset.sum_subtype (Finset.range (d + 1)) (by intro k; rfl)]
          apply Finset.sum_congr rfl
          intro k hk
          rw [Finset.sum_subtype (Finset.range (d + 1)) (by intro i; rfl)]
          apply Finset.sum_congr rfl
          intro i hi
          rw [Finset.sum_subtype (Finset.range (d + 1)) (by intro j; rfl)]
          apply Finset.sum_congr rfl
          intro j hj
          by_cases hsize : Module.finrank K R +
              (Module.finrank K W - Module.finrank K S) + k ≤ d
          · by_cases houter : 0 < (i : ℕ) + j + k ∧ (i : ℕ) + j + k ≤ d
            · simp [hsize, houter, switchingSourceComposite_rank_eq, Finset.mul_sum]
            · have hguard : ¬ (Module.finrank K R +
                    (Module.finrank K W - Module.finrank K S) + (k : ℕ) ≤ d ∧
                    0 < (i : ℕ) + j + k ∧ (i : ℕ) + j + k ≤ d) := by
                intro h
                exact houter h.2
              simp only [if_neg houter, if_neg hguard, Finset.sum_const_zero]
          · by_cases houter : 0 < (i : ℕ) + j + k ∧ (i : ℕ) + j + k ≤ d
            · have hm (z : switchingSourceIndex R S i j k) :
                  nativeSwitchingMass ψ hψ f R S
                    (switchingSourceComposite R S i j k z) = 0 := by
                apply nativeSwitchingMass_eq_zero_of_target_size ψ hψ f d hdeg R S
                rw [switchingSourceComposite_rank_eq]
                omega
              simp [hsize, houter, hm]
            · have hguard : ¬ (Module.finrank K R +
                  (Module.finrank K W - Module.finrank K S) + (k : ℕ) ≤ d ∧
                  0 < (i : ℕ) + j + k ∧ (i : ℕ) + j + k ≤ d) := by
                intro h
                exact hsize h.1
              simp only [if_neg houter, if_neg hguard, Finset.sum_const_zero]
    _ ≤ 2 * (Nat.card K : ℝ) ^ (100 * d ^ 2) *
          (Nat.card K : ℝ) ^ (-(28 * d : ℤ)) *
        ∑ R : Submodule K V, ∑ S : Submodule K W,
          ((∑ T : V →ₗ[K] W,
            (l2NormSq (hybridDerivative ψ hψ R S T f)) ^ 2) /
            (Fintype.card (V →ₗ[K] W) : ℝ)) :=
      switching_native_full_aggregate_le ψ hψ f d hdeg

end Grassmann.EKL
