import PCP.DHK.BLR.FourierLowerCoefficients
import PCP.DHK.HadLintest.FoldedPatching

/-!
# The folded BLR inverse theorem

The Blum–Luby–Rubinfeld (BLR) inverse theorem of Appendix C of Moshkovitz–Raz (MR) is applied
to folded Hadamard words, which are represented here by their homogeneous extensions to the
ambient space `F^m`. This file collects the two BLR estimates needed for homogeneous words, the
plane-local lower bound and the global upper bound (`FoldedBLRLinearityBounds`), and derives from
them the folded inverse theorem for the line test, `FoldedLinTestInverseBLRContract`, with loss
`2 / |F|` from degenerate planes. It also reduces each estimate to identities and inequalities
for Fourier coefficients (`FoldedBLRLocalLowerCoefficientSystems`,
`FoldedBLRGlobalUpperCoefficientSystem`).
-/

namespace PCP.DHK

open scoped BigOperators

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F]

/-- Homogeneous word on the two-parameter BLR plane. -/
def HomogeneousPlaneWord (g : HadPlaneParam F → F) : Prop :=
  ∀ a : F, ∀ t : HadPlaneParam F, g (a • t) = a * g t

/-- Restriction of an ambient Hadamard word to the plane spanned by `z,y`. -/
def planeRestrictionWord
    (f : HadAmbient F m → F) (z y : HadAmbient F m) :
    HadPlaneParam F → F :=
  fun t => f (LinTestSample.planeLinearMap z y t)

/--
The restriction of a homogeneous folded word to the plane spanned by any `z, y` is again
homogeneous, so the plane-local folded BLR lower bound applies to it.
-/
theorem HomogeneousWord.planeRestriction
    {f : HadAmbient F m → F} (hf : HomogeneousWord f)
    (z y : HadAmbient F m) :
    HomogeneousPlaneWord (planeRestrictionWord f z y) := by
  intro a t
  unfold planeRestrictionWord
  calc
    f (LinTestSample.planeLinearMap z y (a • t))
        = f (a • LinTestSample.planeLinearMap z y t) := by
          rw [map_smul]
    _ = a * f (LinTestSample.planeLinearMap z y t) := hf a _

variable [Fintype F] [DecidableEq F]

/--
The two BLR estimates for homogeneous words `f : F^m → F`: on every plane spanned by `z, y`, the
cube of the best linear agreement is at most the plane BLR acceptance probability
(`local_lower`), and the global BLR acceptance probability is at most the agreement with some
linear functional (`global_upper`).
-/
structure FoldedBLRLinearityBounds (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (m : ℕ) where
  local_lower :
    ∀ f : HadAmbient F m → F,
      HomogeneousWord f →
        ∀ z y : HadAmbient F m,
          planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y
  global_upper :
    ∀ f : HadAmbient F m → F,
      HomogeneousWord f →
        ∃ L : HadAmbient F m →ₗ[F] F,
          globalBLRAcceptProb f ≤ linearAgreementProb f L

/--
The folded inverse theorem for the line test, with loss `2 / |F|` from degenerate planes,
derived from the folded BLR estimates.
-/
def foldedLinTestInverseBLRContractOfFoldedBLRLinearityBounds
    [Nonempty (HadAmbient F m)]
    (B : FoldedBLRLinearityBounds F m) :
    FoldedLinTestInverseBLRContract F m where
  loss := 2 / (Fintype.card F : ℝ)
  exists_linear := by
    intro f A hf
    exact exists_linear_of_linTestAcceptProb_cube_sub_two_div_card_le
      (F := F) (m := m) f A (B.local_lower f hf) (B.global_upper f hf)

/--
A plane-local Fourier coefficient system (`PlaneBLRLowerCoefficientSystem`) for every
homogeneous word and every plane; it implies `FoldedBLRLinearityBounds.local_lower`.
-/
structure FoldedBLRLocalLowerCoefficientSystems
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) where
  lower_coefficients :
    ∀ f : HadAmbient F m → F,
      HomogeneousWord f →
        ∀ z y : HadAmbient F m,
          PlaneBLRLowerCoefficientSystem f z y

namespace FoldedBLRLocalLowerCoefficientSystems

/--
The local coefficient identities and cubic moment inequality imply the folded
plane-local BLR lower bound.
-/
theorem local_lower
    (C : FoldedBLRLocalLowerCoefficientSystems F m) :
    ∀ f : HadAmbient F m → F,
      HomogeneousWord f →
        ∀ z y : HadAmbient F m,
          planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y := by
  intro f hf z y
  exact (C.lower_coefficients f hf z y).planeBestLinearAgreement_cube_le_planeBLRAcceptProb

end FoldedBLRLocalLowerCoefficientSystems

/--
Fourier coefficient data for the global BLR upper bound of one homogeneous word: real
coefficients `c_L`, one per linear functional, with `∑_L c_L² = 1`,
`BLR(f) = (1 + (|F| - 1) ∑_L c_L³) / |F|` and `Pr[f = L] = (1 + (|F| - 1) c_L) / |F|`.
-/
structure FoldedBLRGlobalUpperCoefficientSystem
    (f : HadAmbient F m → F) [Fintype (HadAmbient F m →ₗ[F] F)] where
  coeff : (HadAmbient F m →ₗ[F] F) → ℝ
  square_sum :
    (∑ L : HadAmbient F m →ₗ[F] F, coeff L ^ (2 : ℕ)) = 1
  blr_identity :
    globalBLRAcceptProb f =
      (1 + ((Fintype.card F : ℝ) - 1) *
        ∑ L : HadAmbient F m →ₗ[F] F, coeff L ^ (3 : ℕ)) /
          (Fintype.card F : ℝ)
  linear_identity :
    ∀ L : HadAmbient F m →ₗ[F] F,
      linearAgreementProb f L =
        (1 + ((Fintype.card F : ℝ) - 1) * coeff L) /
          (Fintype.card F : ℝ)

namespace FoldedBLRGlobalUpperCoefficientSystem

omit [DecidableEq F] in
/--
The coefficient identities imply the global BLR upper bound for the word: some linear functional
`L` has `BLR(f) ≤ Pr[f = L]`.
-/
theorem global_upper
    [Fintype (HadAmbient F m →ₗ[F] F)]
    (C : FoldedBLRGlobalUpperCoefficientSystem (F := F) (m := m) f) :
    ∃ L : HadAmbient F m →ₗ[F] F,
      globalBLRAcceptProb f ≤ linearAgreementProb f L :=
  exists_linear_globalBLRAcceptProb_le_linearAgreementProb_of_foldedFourierCoefficients
    (F := F) (m := m) f C.coeff C.square_sum C.blr_identity C.linear_identity

end FoldedBLRGlobalUpperCoefficientSystem

/--
Local and global coefficient systems for every homogeneous word imply the folded BLR
estimates `FoldedBLRLinearityBounds`.
-/
theorem foldedBLRLinearityBoundsOfCoefficientSystems
    [Fintype (HadAmbient F m →ₗ[F] F)]
    (Local : FoldedBLRLocalLowerCoefficientSystems F m)
    (Global :
      ∀ f : HadAmbient F m → F,
        HomogeneousWord f →
          FoldedBLRGlobalUpperCoefficientSystem (F := F) (m := m) f) :
    FoldedBLRLinearityBounds F m := by
  exact
    { local_lower := Local.local_lower
      global_upper := by
        intro f hf
        exact (Global f hf).global_upper }

end HadLintest

end

end PCP.DHK
