import PCP.DHK.BLR.FoldedGlobalUpper

/-!
# Folded BLR bounds from the plane-local lower bound

This file reduces the folded Blum–Luby–Rubinfeld (BLR) bounds of Appendix C of Moshkovitz–Raz
(MR) to the plane-local lower inequality

`Lin(f|plane)^3 ≤ BLR(f|plane)`

for homogeneous folded words, where `Lin` is the best linear agreement and `BLR` the BLR
acceptance probability on a plane. The global upper half is proved in
`PCP.DHK.BLR.FoldedGlobalUpper`. With the local inequality, which is
`foldedBLRLocalLowerBounds` in `PCP.DHK.BLR.Plane.FinalLower`, this gives the folded inverse
theorem for the line test, `FoldedLinTestInverseBLRContract`.
-/

namespace PCP.DHK

noncomputable section

namespace HadLintest

variable {F : Type*} {m : ℕ} [Field F] [Fintype F] [DecidableEq F]

local instance : Fintype (HadAmbient F m →ₗ[F] F) :=
  Fintype.ofEquiv (HadAmbient F m) (hadAmbientDualEquiv F m).toEquiv

/--
The plane-local finite-field BLR lower bound for homogeneous folded words: for every homogeneous
word `f` and all `z, y`, the cube of the best linear agreement of `f` on the plane spanned by `z`
and `y` is at most its BLR acceptance probability there.
-/
structure FoldedBLRLocalLowerBounds
    (F : Type*) [Field F] [Fintype F] [DecidableEq F] (m : ℕ) where
  local_lower :
    ∀ f : HadAmbient F m → F,
      HomogeneousWord f →
        ∀ z y : HadAmbient F m,
          planeBestLinearAgreement f z y ^ (3 : ℕ) ≤ planeBLRAcceptProb f z y

/--
The local lower theorem together with the global upper theorem of
`PCP.DHK.BLR.FoldedGlobalUpper` gives the complete folded BLR linearity bounds.
-/
theorem foldedBLRLinearityBoundsOfLocalLower
    (Local : FoldedBLRLocalLowerBounds F m) :
    FoldedBLRLinearityBounds F m := by
  exact
    { local_lower := Local.local_lower
      global_upper := by
        intro f hf
        exact
          BLRCharacters.exists_linear_globalBLRAcceptProb_le_linearAgreementProb_of_homogeneous
            (F := F) (m := m) hf }

/--
The folded inverse theorem for the line test (`FoldedLinTestInverseBLRContract`), obtained from
the plane-local lower BLR bound.
-/
def foldedLinTestInverseBLRContractOfLocalLower
    [Nonempty (HadAmbient F m)]
    (Local : FoldedBLRLocalLowerBounds F m) :
    FoldedLinTestInverseBLRContract F m :=
  foldedLinTestInverseBLRContractOfFoldedBLRLinearityBounds
    (F := F) (m := m)
    (foldedBLRLinearityBoundsOfLocalLower (F := F) (m := m) Local)

end HadLintest

end

end PCP.DHK
