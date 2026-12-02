import PCP.ABSSW.ZeroGrid
import Mathlib.Algebra.MvPolynomial.Equiv

/-!
# Appendix E, Algorithm 10: one-coordinate polynomial division

The `PolyDivide` step of Algorithm 10 (Appendix E of Amireddy–Behera–Srinivasan–Sudan–
Willumsgaard, *A simple algebraic proof of the PCP theorem*, ECCC TR26-134) divides a
polynomial by the monic grid polynomial `Z_i = ∏_{h ∈ H} (X_i - h)` in one chosen variable `X_i`.
This file proves that such a division exists: for `X_0` by viewing `MvPolynomial (Fin (n+1)) F`
as univariate polynomials over `MvPolynomial (Fin n) F` through `MvPolynomial.finSuccEquiv` and
using monic division, and for any other `X_i` by swapping `X_i` with `X_0`. Iterating the
division over a list of coordinates gives the loop of `PCP.ABSSW.Algorithm10.MultiDivide`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F]

/-- The univariate polynomial `∏_{h ∈ H} (X - h)` over `MvPolynomial (Fin n) F`; it is the image of
`Z_0` under `MvPolynomial.finSuccEquiv`. -/
def appendixEAlgorithm10FirstVanishing {n : ℕ} (H : Finset F) :
    Polynomial (MvPolynomial (Fin n) F) :=
  ∏ x ∈ H, (Polynomial.X - Polynomial.C (MvPolynomial.C x))

/-- The polynomial `∏_{h ∈ H} (X - h)` is monic. -/
theorem appendixEAlgorithm10_firstVanishing_monic {n : ℕ} (H : Finset F) :
    (appendixEAlgorithm10FirstVanishing (n := n) H).Monic := by
  unfold appendixEAlgorithm10FirstVanishing
  apply Polynomial.monic_prod_of_monic
  intro x _
  exact Polynomial.monic_X_sub_C _

/-- `MvPolynomial.finSuccEquiv` sends the grid polynomial `Z_0 = ∏_{h ∈ H} (X_0 - h)` to
`appendixEAlgorithm10FirstVanishing H`. -/
theorem appendixEAlgorithm10_firstVanishing_transport {n : ℕ} (H : Finset F) :
    let E := MvPolynomial.finSuccEquiv F n
    E (zeroGridVanishingCoordinate H (0 : Fin (n + 1))) =
      appendixEAlgorithm10FirstVanishing (n := n) H := by
  dsimp
  rw [zeroGridVanishingCoordinate, map_prod]
  apply Finset.prod_congr rfl
  intro x hx
  rw [map_sub, MvPolynomial.finSuccEquiv_X_zero]
  congr 1
  exact (MvPolynomial.finSuccEquiv F n).commutes x

/-- Renaming by the transposition of `X_i` and `X_0` sends `Z_i` to `Z_0`. -/
theorem appendixEAlgorithm10_swap_vanishing
    {n : ℕ} (H : Finset F) (i : Fin (n + 1)) :
    MvPolynomial.rename (Equiv.swap i 0)
        (zeroGridVanishingCoordinate H i) =
      zeroGridVanishingCoordinate H 0 := by
  rw [zeroGridVanishingCoordinate, zeroGridVanishingCoordinate, map_prod]
  apply Finset.prod_congr rfl
  intro x hx
  rw [map_sub, MvPolynomial.rename_X, MvPolynomial.rename_C,
    Equiv.swap_apply_left]

/-- Division by `∏_{h ∈ H} (X - h)` over `MvPolynomial (Fin n) F`: every `p` can be written as
`p = Z · q + r` with `deg r < deg Z = |H|`. -/
theorem exists_appendixEAlgorithm10_firstPolyDivide
    {n : ℕ} (H : Finset F) (p : Polynomial (MvPolynomial (Fin n) F)) :
    ∃ q r : Polynomial (MvPolynomial (Fin n) F),
      p = appendixEAlgorithm10FirstVanishing (n := n) H * q + r ∧
      r.degree < (appendixEAlgorithm10FirstVanishing (n := n) H).degree := by
  refine ⟨p /ₘ appendixEAlgorithm10FirstVanishing (n := n) H,
    p %ₘ appendixEAlgorithm10FirstVanishing (n := n) H, ?_, ?_⟩
  · simpa [add_comm] using
      (p.modByMonic_add_div (appendixEAlgorithm10FirstVanishing (n := n) H)).symm
  · exact Polynomial.degree_modByMonic_lt p
      (appendixEAlgorithm10_firstVanishing_monic (n := n) H)

/-- Division by `Z_0` in the first variable: every `P` can be written as `P = Z_0 · Q + R` where
`R`, viewed as a polynomial in `X_0` through `finSuccEquiv`, has degree less than that of
`Z_0`. -/
theorem exists_appendixEAlgorithm10_firstPolyDivide_mv
    {n : ℕ} (H : Finset F) (P : MvPolynomial (Fin (n + 1)) F) :
    let E := MvPolynomial.finSuccEquiv F n
    ∃ Q R : MvPolynomial (Fin (n + 1)) F,
      P = zeroGridVanishingCoordinate H 0 * Q + R ∧
      (E R).degree < (E (zeroGridVanishingCoordinate H 0)).degree := by
  dsimp
  let E := MvPolynomial.finSuccEquiv F n
  obtain ⟨q, r, hp, hr⟩ :=
    exists_appendixEAlgorithm10_firstPolyDivide (n := n) H (E P)
  refine ⟨E.symm q, E.symm r, ?_, ?_⟩
  · apply E.injective
    rw [map_add, map_mul, E.apply_symm_apply, E.apply_symm_apply,
      appendixEAlgorithm10_firstVanishing_transport]
    exact hp
  · rw [E.apply_symm_apply, appendixEAlgorithm10_firstVanishing_transport]
    exact hr

/-- Division by `Z_i` in any variable `X_i`: every `P` can be written as `P = Z_i · Q + R` where,
after swapping `X_i` with `X_0`, the degree of `R` in `X_0` is less than that of `Z_i`. -/
theorem exists_appendixEAlgorithm10_coordinatePolyDivide
    {n : ℕ} (H : Finset F) (i : Fin (n + 1))
    (P : MvPolynomial (Fin (n + 1)) F) :
    ∃ Q R : MvPolynomial (Fin (n + 1)) F,
      P = zeroGridVanishingCoordinate H i * Q + R ∧
      let e := Equiv.swap i 0
      (MvPolynomial.finSuccEquiv F n (MvPolynomial.rename e R)).degree <
        (MvPolynomial.finSuccEquiv F n
          (MvPolynomial.rename e (zeroGridVanishingCoordinate H i))).degree := by
  let e : Fin (n + 1) ≃ Fin (n + 1) := Equiv.swap i 0
  have hid : ∀ p : MvPolynomial (Fin (n + 1)) F,
      MvPolynomial.rename (fun x => x) p = p := by
    intro p
    change MvPolynomial.rename (id : Fin (n + 1) → Fin (n + 1)) p = p
    exact MvPolynomial.rename_id_apply p
  have hzi : MvPolynomial.rename e
      (zeroGridVanishingCoordinate H i) =
      zeroGridVanishingCoordinate H 0 := by
    exact appendixEAlgorithm10_swap_vanishing H i
  obtain ⟨q, r, hp, hr⟩ :=
    exists_appendixEAlgorithm10_firstPolyDivide_mv (n := n) H
      (MvPolynomial.rename e P)
  have hzero : MvPolynomial.rename e
      (zeroGridVanishingCoordinate H 0) =
      zeroGridVanishingCoordinate H i := by
    have h := congrArg (MvPolynomial.rename e)
      (appendixEAlgorithm10_swap_vanishing H i)
    calc
      MvPolynomial.rename e (zeroGridVanishingCoordinate H 0) =
          MvPolynomial.rename e (MvPolynomial.rename e
            (zeroGridVanishingCoordinate H i)) := h.symm
      _ = zeroGridVanishingCoordinate H i := by
        rw [MvPolynomial.rename_rename]
        simp [e, Function.comp_def, Equiv.swap_apply_self]
        exact hid _
  refine ⟨MvPolynomial.rename e q, MvPolynomial.rename e r, ?_, ?_⟩
  · have h := congrArg (MvPolynomial.rename e) hp
    rw [MvPolynomial.rename_rename] at h
    simp [e, Function.comp_def, Equiv.swap_apply_self,
      MvPolynomial.rename_id_apply] at h
    rw [hid P] at h
    rw [hzero] at h
    simpa [e] using h
  · dsimp
    rw [MvPolynomial.rename_rename]
    simp [e, Function.comp_def, Equiv.swap_apply_self,
      MvPolynomial.rename_id_apply]
    rw [hid r]
    rw [hzi]
    exact hr

end

end
end PCP.ABSSW
