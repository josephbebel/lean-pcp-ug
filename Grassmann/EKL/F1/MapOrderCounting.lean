import Grassmann.EKL.Derivative.Rank

/-!
# Counting maps below a fixed linear map

In the proof of Lemma 5.3 of Ellis–Kindler–Lifshitz, *An analogue of Bonami's lemma for functions on
spaces of linear maps* (EKL), a map `Y' ≤ Y` (in the order `MapLE`) is determined by the map it
induces from `W ⧸ ker Y` to `range Y`. This file constructs that induced map and deduces
`#{Y' | Y' ≤ Y} ≤ q^{(rank Y)²}` (`mapLE_card_le`).
-/

noncomputable section

namespace Grassmann.EKL

variable {K V W : Type*} [DivisionRing K] [Finite K]
  [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
  [FiniteDimensional K V] [FiniteDimensional K W]

/-- For `Y' ≤ Y`, the linear map `W ⧸ ker Y → range Y` induced by `Y'` (well defined because
`ker Y ≤ ker Y'` and `range Y' ≤ range Y`). -/
noncomputable def mapLE_factor (Y' Y : W →ₗ[K] V) (h : MapLE Y' Y) :
    (W ⧸ LinearMap.ker Y) →ₗ[K] LinearMap.range Y := by
  have hker : LinearMap.ker Y ≤ LinearMap.ker Y' := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    have hy : Y w ∈ LinearMap.range Y' := by
      rw [LinearMap.mem_ker.mp hw]
      exact ⟨0, by simp⟩
    rw [h.2 w hy]
    exact LinearMap.mem_ker.mp hw
  have hc : LinearMap.ker Y ≤ LinearMap.ker
      (LinearMap.codRestrict (LinearMap.range Y) Y'
        (fun w => h.1 ⟨w, rfl⟩)) := by
    intro w hw
    apply LinearMap.mem_ker.mpr
    exact Subtype.ext (LinearMap.mem_ker.mp (hker hw))
  exact (LinearMap.ker Y).liftQ
    (LinearMap.codRestrict (LinearMap.range Y) Y'
      (fun w => h.1 ⟨w, rfl⟩)) hc

theorem mapLE_factor_comp (Y' Y : W →ₗ[K] V) (h : MapLE Y' Y) :
    (mapLE_factor Y' Y h).comp (LinearMap.ker Y).mkQ =
      LinearMap.codRestrict (LinearMap.range Y) Y'
        (fun w => h.1 ⟨w, rfl⟩) := by
  apply Submodule.liftQ_mkQ

/-- There are at most `q^{(rank Y)²}` maps `Y' ≤ Y`, where `q = |K|`. -/
theorem mapLE_card_le (Y : W →ₗ[K] V) :
    Nat.card {Y' : W →ₗ[K] V // MapLE Y' Y} ≤
      Nat.card K ^ (Module.finrank K (LinearMap.range Y)) ^ 2 := by
  letI := Fintype.ofFinite K
  let bQ := Module.Free.chooseBasis K (W ⧸ LinearMap.ker Y)
  let bR := Module.Free.chooseBasis K (LinearMap.range Y)
  letI : Finite (W ⧸ LinearMap.ker Y) :=
    Finite.of_injective bQ.equivFun bQ.equivFun.injective
  letI : Finite (LinearMap.range Y) :=
    Finite.of_injective bR.equivFun bR.equivFun.injective
  letI : Finite (W ⧸ LinearMap.ker Y →ₗ[K] LinearMap.range Y) :=
    Finite.of_injective (bQ.constr K).symm (bQ.constr K).symm.injective
  let F : {Y' : W →ₗ[K] V // MapLE Y' Y} →
      (W ⧸ LinearMap.ker Y) →ₗ[K] LinearMap.range Y :=
    fun A => mapLE_factor A.1 Y A.2
  have hF : Function.Injective F := by
    intro A B hab
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    have hh := congrArg (fun f => f ((LinearMap.ker Y).mkQ w)) hab
    have hcompA := congrArg (fun f => f w)
      (mapLE_factor_comp A.1 Y A.2)
    have hcompB := congrArg (fun f => f w)
      (mapLE_factor_comp B.1 Y B.2)
    have hsub :
        (LinearMap.codRestrict (LinearMap.range Y) A.1
          (fun w => A.2.1 ⟨w, rfl⟩)) w =
        (LinearMap.codRestrict (LinearMap.range Y) B.1
          (fun w => B.2.1 ⟨w, rfl⟩)) w := by
      rw [← hcompA, ← hcompB]
      simpa [F] using hh
    exact congrArg Subtype.val hsub
  have hcard : Nat.card {Y' : W →ₗ[K] V // MapLE Y' Y} ≤
      Nat.card ((W ⧸ LinearMap.ker Y) →ₗ[K] LinearMap.range Y) :=
    Nat.card_le_card_of_injective F hF
  calc
    Nat.card {Y' : W →ₗ[K] V // MapLE Y' Y} ≤
        Nat.card ((W ⧸ LinearMap.ker Y) →ₗ[K] LinearMap.range Y) := hcard
    _ = Nat.card K ^ (Module.finrank K (LinearMap.range Y)) ^ 2 := by
      have hmaps : Nat.card (W ⧸ LinearMap.ker Y →ₗ[K] LinearMap.range Y) =
          Nat.card K ^ (Module.finrank K (LinearMap.range Y) *
            Module.finrank K (W ⧸ LinearMap.ker Y)) := by
        have hι : Nat.card (Module.Free.ChooseBasisIndex K
            (W ⧸ LinearMap.ker Y)) =
            Fintype.card (Module.Free.ChooseBasisIndex K
              (W ⧸ LinearMap.ker Y)) := Nat.card_eq_fintype_card
        calc
          Nat.card (W ⧸ LinearMap.ker Y →ₗ[K] LinearMap.range Y) =
              Nat.card (Module.Free.ChooseBasisIndex K
                (W ⧸ LinearMap.ker Y) → LinearMap.range Y) :=
            Nat.card_congr (bQ.constr K).toEquiv.symm
          _ = Nat.card (LinearMap.range Y) ^
              Nat.card (Module.Free.ChooseBasisIndex K
                (W ⧸ LinearMap.ker Y)) := Nat.card_fun
          _ = Nat.card K ^ (Module.finrank K (LinearMap.range Y) *
              Module.finrank K (W ⧸ LinearMap.ker Y)) := by
            rw [Module.natCard_eq_pow_finrank (K := K)
              (V := LinearMap.range Y), hι]
            rw [Module.finrank_eq_card_chooseBasisIndex K
              (W ⧸ LinearMap.ker Y)]
            rw [Nat.pow_mul]
      rw [hmaps]
      rw [← LinearMap.quotKerEquivRange Y |>.finrank_eq]
      simp [pow_two]

end Grassmann.EKL
