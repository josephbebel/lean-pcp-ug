import Mathlib.Basic.Complex.BigOperators
import Probability.Events.Basic
import Codes.ListDecoding.LocalDecoding
import PCP.LDT.SamplerVariance
import PCP.LDT.Fourier.LineExpansion

/-!
# Variance of finite character expansions

This file proves the Parseval identities for finite additive-character expansions. Once a line
average has been expanded as a sum over the surviving additive characters, its second moment,
averaged over directions and basepoints, is the sum of the squared magnitudes of the
coefficients weighted by their survival probabilities
(`ustAvg_normSq_activeCharacterCoeffExpansion`).
-/

namespace PCP
section



open scoped BigOperators ComplexConjugate
open Probability

noncomputable section

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- Linear combination of finite complex additive characters. -/
def characterCoeffExpansion (coeff : AddChar G ℂ → ℂ) (z : G) : ℂ :=
  ∑ ψ : AddChar G ℂ, coeff ψ * ψ z

/-- The coefficient `coeff ψ` if `ψ` is active at direction `y`, and `0` otherwise. -/
def activeCharacterCoeff {Y : Type*}
    (coeff : AddChar G ℂ → ℂ) (active : AddChar G ℂ → Y → Prop)
    (y : Y) (ψ : AddChar G ℂ) : ℂ := by
  classical
  exact if active ψ y then coeff ψ else 0

/-- Direction-dependent character expansion, keeping only active frequencies. -/
def activeCharacterCoeffExpansion {Y : Type*}
    (coeff : AddChar G ℂ → ℂ) (active : AddChar G ℂ → Y → Prop)
    (y : Y) (z : G) : ℂ :=
  characterCoeffExpansion (activeCharacterCoeff coeff active y) z

/--
Complex orthogonality of additive characters in the `complexAvg` normalization.
-/
theorem complexAvg_conj_mul_addChar_eq_ite (ψ η : AddChar G ℂ) :
    complexAvg (fun z : G => conj (ψ z) * η z) =
      if ψ = η then 1 else 0 := by
  have h := AddChar.wInner_cWeight_eq_boole ψ η
  rw [RCLike.wInner_cWeight_eq_expect] at h
  simpa [complexAvg, Fintype.expect_eq_sum_div_card, RCLike.inner_apply, mul_comm] using h

/--
The basis coordinate `addCharFourierCoeff` is the usual normalized Fourier
coefficient: average `f` against the conjugate character.
-/
theorem addCharFourierCoeff_eq_complexAvg_conj_mul
    (f : G → ℂ) (ψ : AddChar G ℂ) :
    addCharFourierCoeff f ψ =
      complexAvg (fun z : G => conj (ψ z) * f z) := by
  classical
  symm
  calc
    complexAvg (fun z : G => conj (ψ z) * f z)
        =
      complexAvg
        (fun z : G =>
          conj (ψ z) *
            ∑ η : AddChar G ℂ, addCharFourierCoeff f η * η z) := by
        apply congrArg complexAvg
        funext z
        have hrepr := congrFun ((AddChar.complexBasis G).sum_repr f) z
        have hsum :
            f z =
              ∑ η : AddChar G ℂ, addCharFourierCoeff f η * η z := by
          simpa [addCharFourierCoeff, AddChar.complexBasis_apply,
            Pi.smul_apply, smul_eq_mul] using hrepr.symm
        rw [hsum]
    _ =
      complexAvg
        (fun z : G =>
          ∑ η : AddChar G ℂ,
            addCharFourierCoeff f η * (conj (ψ z) * η z)) := by
        apply congrArg complexAvg
        funext z
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro η _hη
        ring
    _ =
      ∑ η : AddChar G ℂ,
        complexAvg
          (fun z : G =>
            addCharFourierCoeff f η * (conj (ψ z) * η z)) := by
        rw [complexAvg.sum]
    _ =
      ∑ η : AddChar G ℂ,
        addCharFourierCoeff f η * (if ψ = η then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro η _hη
        rw [complexAvg.const_mul, complexAvg_conj_mul_addChar_eq_ite]
    _ = addCharFourierCoeff f ψ := by
        rw [Finset.sum_eq_single ψ]
        · simp
        · intro η _hη hηψ
          simp [Ne.symm hηψ]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ ψ))

/-- The trivial-character coefficient is the global average of `f`. -/
theorem addCharFourierCoeff_zero_eq_complexAvg (f : G → ℂ) :
    addCharFourierCoeff f 0 = complexAvg f := by
  rw [addCharFourierCoeff_eq_complexAvg_conj_mul]
  apply congrArg complexAvg
  funext z
  simp

/-- The additive-character coefficient expansion recovers the original function. -/
theorem characterCoeffExpansion_addCharFourierCoeff
    (f : G → ℂ) (z : G) :
    characterCoeffExpansion (addCharFourierCoeff f) z = f z := by
  have hrepr := congrFun ((AddChar.complexBasis G).sum_repr f) z
  simpa [characterCoeffExpansion, addCharFourierCoeff, AddChar.complexBasis_apply,
    Pi.smul_apply, smul_eq_mul] using hrepr

/-- Inner product of two finite character expansions is the coefficient inner product. -/
theorem complexAvg_conj_expansion_mul_expansion
    (c d : AddChar G ℂ → ℂ) :
    complexAvg
      (fun z : G =>
        conj (characterCoeffExpansion c z) * characterCoeffExpansion d z) =
      ∑ ψ : AddChar G ℂ, conj (c ψ) * d ψ := by
  classical
  calc
    complexAvg
        (fun z : G =>
          conj (characterCoeffExpansion c z) * characterCoeffExpansion d z)
        =
      complexAvg
        (fun z : G =>
          (∑ ψ : AddChar G ℂ, conj (c ψ) * conj (ψ z)) *
            (∑ η : AddChar G ℂ, d η * η z)) := by
        apply congrArg complexAvg
        funext z
        simp [characterCoeffExpansion, Finset.sum_mul]
    _ =
      complexAvg
        (fun z : G =>
          ∑ ψ : AddChar G ℂ, ∑ η : AddChar G ℂ,
            (conj (c ψ) * d η) * (conj (ψ z) * η z)) := by
        apply congrArg complexAvg
        funext z
        calc
          (∑ ψ : AddChar G ℂ, conj (c ψ) * conj (ψ z)) *
              (∑ η : AddChar G ℂ, d η * η z)
              =
            ∑ ψ : AddChar G ℂ,
              (conj (c ψ) * conj (ψ z)) *
                (∑ η : AddChar G ℂ, d η * η z) := by
            rw [Finset.sum_mul]
          _ =
            ∑ ψ : AddChar G ℂ, ∑ η : AddChar G ℂ,
              (conj (c ψ) * conj (ψ z)) * (d η * η z) := by
            refine Finset.sum_congr rfl ?_
            intro ψ _hψ
            rw [Finset.mul_sum]
          _ =
            ∑ ψ : AddChar G ℂ, ∑ η : AddChar G ℂ,
              (conj (c ψ) * d η) * (conj (ψ z) * η z) := by
            refine Finset.sum_congr rfl ?_
            intro ψ _hψ
            refine Finset.sum_congr rfl ?_
            intro η _hη
            ring
    _ =
      ∑ ψ : AddChar G ℂ, ∑ η : AddChar G ℂ,
        complexAvg
          (fun z : G =>
            (conj (c ψ) * d η) * (conj (ψ z) * η z)) := by
        rw [complexAvg.sum]
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        rw [complexAvg.sum]
    _ =
      ∑ ψ : AddChar G ℂ, ∑ η : AddChar G ℂ,
        (conj (c ψ) * d η) *
          (if ψ = η then 1 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        refine Finset.sum_congr rfl ?_
        intro η _hη
        rw [complexAvg.const_mul, complexAvg_conj_mul_addChar_eq_ite]
    _ =
      ∑ ψ : AddChar G ℂ, conj (c ψ) * d ψ := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        rw [Finset.sum_eq_single ψ]
        · simp
        · intro η _hη hηψ
          simp [Ne.symm hηψ]
        · intro hnot
          exact False.elim (hnot (Finset.mem_univ ψ))

/-- Parseval identity for finite complex additive-character expansions. -/
theorem complexAvg_normSq_expansion
    (c : AddChar G ℂ → ℂ) :
    complexAvg (fun z : G => (Complex.normSq (characterCoeffExpansion c z) : ℂ)) =
      ∑ ψ : AddChar G ℂ, (Complex.normSq (c ψ) : ℂ) := by
  calc
    complexAvg (fun z : G => (Complex.normSq (characterCoeffExpansion c z) : ℂ))
        =
      complexAvg
        (fun z : G =>
          conj (characterCoeffExpansion c z) * characterCoeffExpansion c z) := by
        apply congrArg complexAvg
        funext z
        rw [Complex.normSq_eq_conj_mul_self]
    _ = ∑ ψ : AddChar G ℂ, conj (c ψ) * c ψ :=
        complexAvg_conj_expansion_mul_expansion c c
    _ = ∑ ψ : AddChar G ℂ, (Complex.normSq (c ψ) : ℂ) := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        rw [Complex.normSq_eq_conj_mul_self]

/-- Complex uniform averaging of real-valued functions agrees with `Probability.avg`. -/
theorem complexAvg_ofReal {Ω : Type*} [Fintype Ω] (f : Ω → ℝ) :
    complexAvg (fun ω : Ω => (f ω : ℂ)) = (Probability.avg f : ℂ) := by
  classical
  unfold complexAvg Probability.avg
  simp

/-- Uniform real averaging commutes with finite sums. -/
theorem ustAvg_sum {Ω ι : Type*} [Fintype Ω] [Fintype ι] (F : ι → Ω → ℝ) :
    Probability.avg (fun ω : Ω => ∑ i : ι, F i ω) =
      ∑ i : ι, Probability.avg (F i) := by
  unfold Probability.avg
  rw [Finset.sum_comm, Finset.sum_div]

/-- Real Parseval identity for finite complex additive-character expansions. -/
theorem ustAvg_normSq_characterCoeffExpansion
    (c : AddChar G ℂ → ℂ) :
    Probability.avg (fun z : G => Complex.normSq (characterCoeffExpansion c z)) =
      ∑ ψ : AddChar G ℂ, Complex.normSq (c ψ) := by
  apply Complex.ofReal_injective
  calc
    (Probability.avg (fun z : G => Complex.normSq (characterCoeffExpansion c z)) : ℂ)
        =
      complexAvg
        (fun z : G => (Complex.normSq (characterCoeffExpansion c z) : ℂ)) := by
        rw [complexAvg_ofReal]
    _ = ∑ ψ : AddChar G ℂ, (Complex.normSq (c ψ) : ℂ) :=
        complexAvg_normSq_expansion c
    _ = ((Finset.univ.sum (fun ψ : AddChar G ℂ => Complex.normSq (c ψ)) : ℝ) : ℂ) := by
        exact (Complex.ofReal_sum
          (s := Finset.univ) (f := fun ψ : AddChar G ℂ => Complex.normSq (c ψ))).symm

/-- Parseval identity for an arbitrary complex-valued function on a finite additive group. -/
theorem sum_normSq_addCharFourierCoeff_eq_ustAvg_normSq
    (f : G → ℂ) :
    (∑ ψ : AddChar G ℂ, Complex.normSq (addCharFourierCoeff f ψ)) =
      Probability.avg (fun z : G => Complex.normSq (f z)) := by
  rw [← ustAvg_normSq_characterCoeffExpansion (addCharFourierCoeff f)]
  apply Probability.avg_eq_of_const
  intro z
  rw [characterCoeffExpansion_addCharFourierCoeff]

omit [Fintype G] in
/-- Averaged over directions `y`, the squared magnitude of the active coefficient of `ψ` is
`|coeff ψ|²` times the probability that `ψ` is active. -/
theorem avg_normSq_activeCoeff_eq_mul_eventProb
    {Y : Type*} [Fintype Y]
    (coeff : AddChar G ℂ → ℂ) (active : AddChar G ℂ → Y → Prop)
    (ψ : AddChar G ℂ) :
    Probability.avg
        (fun y : Y =>
          Complex.normSq (activeCharacterCoeff coeff active y ψ)) =
      Complex.normSq (coeff ψ) * eventProb (fun y : Y => active ψ y) := by
  classical
  have hpoint :
      (fun y : Y => Complex.normSq (activeCharacterCoeff coeff active y ψ)) =
        fun y : Y =>
          Complex.normSq (coeff ψ) *
            (if active ψ y then (1 : ℝ) else 0) := by
    funext y
    by_cases hy : active ψ y
    · simp [activeCharacterCoeff, hy]
    · simp [activeCharacterCoeff, hy]
  rw [hpoint, Codes.Agreement.avg_const_mul]
  rfl

/--
Exact second moment for active finite character expansions: averaging over
directions and basepoints gives the sum of coefficient energies weighted by
their active probabilities.
-/
theorem ustAvg_normSq_activeCharacterCoeffExpansion
    {Y : Type*} [Fintype Y]
    (coeff : AddChar G ℂ → ℂ) (active : AddChar G ℂ → Y → Prop) :
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (activeCharacterCoeffExpansion coeff active sample.1 sample.2)) =
      ∑ ψ : AddChar G ℂ,
        Complex.normSq (coeff ψ) * eventProb (fun y : Y => active ψ y) := by
  classical
  calc
    Probability.avg
        (fun sample : Y × G =>
          Complex.normSq
            (activeCharacterCoeffExpansion coeff active sample.1 sample.2))
        =
      Probability.avg
        (fun y : Y =>
          Probability.avg
            (fun z : G =>
              Complex.normSq (activeCharacterCoeffExpansion coeff active y z))) := by
        rw [avg_prod_eq_avg_right]
    _ =
      Probability.avg
        (fun y : Y =>
          ∑ ψ : AddChar G ℂ,
            Complex.normSq (if active ψ y then coeff ψ else 0)) := by
        apply Probability.avg_eq_of_const
        intro y
        unfold activeCharacterCoeffExpansion
        exact ustAvg_normSq_characterCoeffExpansion
          (activeCharacterCoeff coeff active y)
    _ =
      ∑ ψ : AddChar G ℂ,
        Probability.avg
          (fun y : Y =>
            Complex.normSq (if active ψ y then coeff ψ else 0)) := by
        exact ustAvg_sum
          (fun ψ y => Complex.normSq (activeCharacterCoeff coeff active y ψ))
    _ =
      ∑ ψ : AddChar G ℂ,
        Complex.normSq (coeff ψ) * eventProb (fun y : Y => active ψ y) := by
        refine Finset.sum_congr rfl ?_
        intro ψ _hψ
        exact avg_normSq_activeCoeff_eq_mul_eventProb coeff active ψ

end

end
end PCP
