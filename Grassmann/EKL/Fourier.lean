import Grassmann.EKL.Definitions

/-!
# Fourier orthogonality on matrices over a finite field

Characters `A ↦ ψ(⟨S, A⟩)` of the additive group `Bil K n m` of `n × m` matrices, for a
nontrivial additive character `ψ` of `K`, are orthonormal for the uniform average `cavg`
(`bilChar_orthogonality`).  Consequently the level-`d` part `levelPart ψ d f` (the Fourier
expansion of `f` restricted to frequencies of rank `d`) has squared norm `∑_{rank S = d} |f̂(S)|²`,
and pairing it with `f` gives the same value (`levelPart_pairing_projection`), so it is an
orthogonal projection. -/

noncomputable section

namespace Grassmann.EKL

open Finset

variable {K : Type*} [Field K] [Fintype K] [DecidableEq K]

omit [DecidableEq K] in
lemma bilChar_star (ψ : AddChar K ℂ) (S A : Bil K n m) :
    star (bilChar ψ S A) = bilChar ψ (-S) A := by
  unfold bilChar
  have hstar : star (ψ (bilPairing S A)) = (ψ (bilPairing S A))⁻¹ := by
    rw [Complex.inv_def]
    have hn : ‖ψ (bilPairing S A)‖ = 1 := AddChar.norm_apply ψ _
    rw [Complex.normSq_eq_norm_sq, hn]
    norm_num
  rw [hstar]
  rw [show bilPairing (-S) A = -bilPairing S A by
    simp [bilPairing, Matrix.neg_mul]]
  exact (AddChar.map_neg_eq_inv ψ (bilPairing S A)).symm

/-- Orthonormality of the characters of `Bil K n m`: the average of
`bilChar ψ S A * conj (bilChar ψ T A)` over `A` is `1` if `S = T` and `0` otherwise. -/
theorem bilChar_orthogonality (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (S T : Bil K n m) :
    cavg (fun A => bilChar ψ S A * star (bilChar ψ T A)) =
      if S = T then 1 else 0 := by
  let D : Bil K n m := S - T
  let L : Bil K n m →+ K :=
    { toFun := fun A => bilPairing D A
      map_zero' := by simp [bilPairing]
      map_add' := by
        intro A B
        simp [bilPairing, Matrix.mul_add, Matrix.trace_add] }
  let φ : AddChar (Bil K n m) ℂ :=
    { toFun := fun A => ψ (L A)
      map_zero_eq_one' := by simp [L]
      map_add_eq_mul' := by
        intro A B
        rw [L.map_add, AddChar.map_add_eq_mul] }
  have hφ0 : φ = 0 ↔ D = 0 := by
    constructor
    · intro h
      by_contra hD
      obtain ⟨i, j, hij⟩ : ∃ i j, D i j ≠ 0 := by
        by_contra h'
        apply hD
        ext i j
        by_contra hij
        exact h' ⟨i, j, hij⟩
      obtain ⟨t, ht⟩ := AddChar.ne_one_iff.mp hψ
      let A : Bil K n m := Matrix.single i j (t / D i j)
      have hpair : L A = t := by
        change bilPairing D A = t
        change Matrix.trace (D.transpose * Matrix.single i j (t / D i j)) = t
        rw [Matrix.trace_mul_single]
        change D i j * (t / D i j) = t
        field_simp [hij]
      have hx := congrArg (fun g : AddChar (Bil K n m) ℂ => g A) h
      simp [φ, hpair] at hx
      exact ht hx
    · intro hD
      have hL : L = 0 := by
        ext A
        simp [L, hD, bilPairing]
      have hφ : φ = 0 := by
        ext A
        simp [φ, L, hL]
      exact hφ
  rw [show cavg (fun A => bilChar ψ S A * star (bilChar ψ T A)) =
      (∑ A : Bil K n m, φ A) / (Fintype.card (Bil K n m) : ℂ) by
    congr 1
    funext A
    change ψ (bilPairing S A) * star (bilChar ψ T A) = ψ (L A)
    rw [bilChar_star]
    simp only [bilChar]
    rw [← AddChar.map_add_eq_mul]
    congr 1
    simp [L, D, bilPairing, Matrix.add_mul, Matrix.trace_add, sub_eq_add_neg]
  ]
  rw [AddChar.sum_eq_ite]
  by_cases hST : S = T
  · subst T
    simp [hφ0, D, div_self]
  · have hD : D ≠ 0 := by
      intro h
      apply hST
      dsimp [D] at h
      exact sub_eq_zero.mp h
    simp [hφ0, hD, hST]

/-- Parseval for the level-`d` part: `E |levelPart ψ d f|² = ∑_{rank S = d} |f̂(S)|²`. -/
theorem levelPart_pairing_self (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (d : ℕ) (f : Bil K n m → ℂ) :
    cavg (fun A => levelPart ψ d f A * star (levelPart ψ d f A)) =
      ∑ S ∈ Finset.univ.filter (fun S : Bil K n m => S.rank = d),
        fourierCoeff ψ f S * star (fourierCoeff ψ f S) := by
  classical
  unfold cavg levelPart
  simp only [star_sum, star_mul]
  simp only [Finset.sum_mul, Finset.mul_sum]
  have hmul (i x : Bil K n m) (y : Bil K n m) :
      fourierCoeff ψ f i * bilChar ψ i y *
          (star (bilChar ψ x y) * star (fourierCoeff ψ f x)) =
        (fourierCoeff ψ f i * star (fourierCoeff ψ f x)) *
          (bilChar ψ i y * star (bilChar ψ x y)) := by ring
  simp_rw [hmul]
  rw [Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ.filter (fun S : Bil K n m => S.rank = d))]
  simp_rw [Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ.filter (fun S : Bil K n m => S.rank = d))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro x hx
  rw [Finset.sum_div]
  calc
    (∑ i with Matrix.rank i = d,
        (∑ A, fourierCoeff ψ f i * star (fourierCoeff ψ f x) *
          (bilChar ψ i A * star (bilChar ψ x A))) /
          (Fintype.card (Bil K n m) : ℂ)) =
      ∑ i with Matrix.rank i = d,
        (fourierCoeff ψ f i * star (fourierCoeff ψ f x)) *
          cavg (fun A => bilChar ψ i A * star (bilChar ψ x A)) := by
      apply Finset.sum_congr rfl
      intro i hi
      rw [← Finset.mul_sum, mul_div_assoc]
      rfl
    _ = fourierCoeff ψ f x * star (fourierCoeff ψ f x) := by
      rw [Finset.sum_eq_single x]
      · rw [bilChar_orthogonality ψ hψ]
        simp
      · intro i hi hix
        rw [bilChar_orthogonality ψ hψ]
        simp [hix]
      · intro hnot
        exact (hnot hx).elim

omit [DecidableEq K] in
/-- `E[levelPart ψ d f · conj f] = ∑_{rank S = d} |f̂(S)|²`. -/
theorem levelPart_pairing_fourier (ψ : AddChar K ℂ)
    (d : ℕ) (f : Bil K n m → ℂ) :
    cavg (fun A => levelPart ψ d f A * star (f A)) =
      ∑ S ∈ Finset.univ.filter (fun S : Bil K n m => S.rank = d),
        fourierCoeff ψ f S * star (fourierCoeff ψ f S) := by
  classical
  have hstarCoeff (S : Bil K n m) :
      star (fourierCoeff ψ f S) =
        cavg (fun A => star (f A) * bilChar ψ S A) := by
    unfold fourierCoeff cavg
    simp only [star_div₀, star_sum, star_mul, star_star, star_natCast]
    apply congrArg (fun z : ℂ => z / (Fintype.card (Bil K n m) : ℂ))
    apply Finset.sum_congr rfl
    intro A hA
    ring
  rw [show (∑ S ∈ Finset.univ.filter (fun S : Bil K n m => S.rank = d),
      fourierCoeff ψ f S * star (fourierCoeff ψ f S)) =
      ∑ S ∈ Finset.univ.filter (fun S : Bil K n m => S.rank = d),
        fourierCoeff ψ f S * cavg (fun A => star (f A) * bilChar ψ S A) by
    apply Finset.sum_congr rfl
    intro S hS
    rw [hstarCoeff]]
  unfold cavg levelPart
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ)
    (t := Finset.univ.filter (fun S : Bil K n m => S.rank = d))]
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro S hS
  rw [← mul_div_assoc, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro A hA
  ring

/-- `E[levelPart ψ d f · conj f] = E |levelPart ψ d f|²`: the level-`d` part is the orthogonal
projection of `f`. -/
theorem levelPart_pairing_projection (ψ : AddChar K ℂ) (hψ : ψ ≠ 1)
    (d : ℕ) (f : Bil K n m → ℂ) :
    cavg (fun A => levelPart ψ d f A * star (f A)) =
      cavg (fun A => levelPart ψ d f A * star (levelPart ψ d f A)) := by
  rw [levelPart_pairing_fourier ψ d f, levelPart_pairing_self ψ hψ d f]

end Grassmann.EKL
