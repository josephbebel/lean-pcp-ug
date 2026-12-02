import PCP.MRTwoQuery.Section10.LDTBridge

/-!
# Reed-Muller affine interpolation through two points

The interpolation step behind the reconstruction in the soundness direction of Moshkovitz–Raz
(MR), "Two Query PCP with Sub-Constant Error", Prop 18.4 ("such exists since
`depth_out ≤ d₁'`").  The Def 7.5(5) property `RMRRTreeReaderPathInterpolation` asks, for each
leaf path, for a single decoded target message (a Reed-Muller codeword of total degree `≤ d'`)
that takes the prescribed node values at the `depth` ancestor points along the path.

For `depth = 2` (the depth of the composed Reed-Muller right readers of §9.3) the path has two
ancestor points.  When they are distinct (in the §10 geometry they lie on the balanced curve at
distinct curve parameters), a single affine multivariate polynomial (total degree `≤ 1 ≤ d'`)
takes the two prescribed values.  This file constructs it in the `MvPolynomial (Fin w) F`
setting of `reedMullerFunctionDomain`: `rmAffineInterp` is the polynomial and
`rmAffineDecoded` the corresponding decoded Reed-Muller message.
-/

namespace PCP.MRTwoQuery
section

open scoped BigOperators

noncomputable section

open MvPolynomial

variable {F : Type} [Field F]

/--
The affine multivariate polynomial
`P(x) = vp + (vq - vp) / (q_i - p_i) * (x_i - p_i)` for points `p q : Fin w → F`.  It takes
the value `vp` at `p`, and, when `p` and `q` differ in coordinate `i`, the value `vq` at `q`.
Its total degree is `≤ 1` (it is affine in the single variable `X i`).
-/
def rmAffineInterp {w : ℕ} (p q : Fin w → F) (i : Fin w) (vp vq : F) :
    MvPolynomial (Fin w) F :=
  C vp + C ((vq - vp) / (q i - p i)) * (X i - C (p i))

@[simp]
theorem rmAffineInterp_eval {w : ℕ} (p q : Fin w → F) (i : Fin w) (vp vq : F)
    (x : Fin w → F) :
    MvPolynomial.eval x (rmAffineInterp p q i vp vq) =
      vp + (vq - vp) / (q i - p i) * (x i - p i) := by
  simp [rmAffineInterp]

theorem rmAffineInterp_eval_p {w : ℕ} (p q : Fin w → F) (i : Fin w) (vp vq : F) :
    MvPolynomial.eval p (rmAffineInterp p q i vp vq) = vp := by
  simp

theorem rmAffineInterp_eval_q {w : ℕ} (p q : Fin w → F) (i : Fin w) (vp vq : F)
    (hi : p i ≠ q i) :
    MvPolynomial.eval q (rmAffineInterp p q i vp vq) = vq := by
  rw [rmAffineInterp_eval]
  have hne : q i - p i ≠ 0 := sub_ne_zero.mpr (Ne.symm hi)
  field_simp
  ring

theorem rmAffineInterp_totalDegree_le {w : ℕ} (p q : Fin w → F) (i : Fin w) (vp vq : F) :
    (rmAffineInterp p q i vp vq).totalDegree ≤ 1 := by
  unfold rmAffineInterp
  refine le_trans (MvPolynomial.totalDegree_add _ _) ?_
  refine max_le (by simp) ?_
  refine le_trans (MvPolynomial.totalDegree_mul _ _) ?_
  rw [MvPolynomial.totalDegree_C]
  refine le_trans (by simp : (0 : ℕ) + (X i - C (p i)).totalDegree ≤ (X i - C (p i)).totalDegree) ?_
  refine le_trans (MvPolynomial.totalDegree_sub _ _) ?_
  refine max_le ?_ (by simp)
  simp [MvPolynomial.totalDegree_X]

/-! ### The affine interpolant as a Reed-Muller decoded message -/

variable [Fintype F] [DecidableEq F]

/--
The decoded Reed-Muller message (total degree `≤ d'`, with `1 ≤ d'`) given by the affine
interpolant `rmAffineInterp p q i vp vq`.  It takes the value `vp` at `p`, and the value `vq` at
`q` whenever `p i ≠ q i` (`rmAffineDecoded_eval_p`, `rmAffineDecoded_eval_q`).  It lies in
`(reedMullerFunctionDomain F w d d' hdd').Decoded` because the interpolant has total degree
`≤ 1 ≤ d'`.
-/
def rmAffineDecoded {w d d' : ℕ} (hdd' : d ≤ d') (h1d' : 1 ≤ d')
    (p q : Fin w → F) (i : Fin w) (vp vq : F) :
    (reedMullerFunctionDomain F w d d' hdd').Decoded :=
  reedMullerDecodedEval hdd' (rmAffineInterp p q i vp vq)
    (le_trans (rmAffineInterp_totalDegree_le p q i vp vq) h1d')

@[simp]
theorem rmAffineDecoded_eval_p {w d d' : ℕ} (hdd' : d ≤ d') (h1d' : 1 ≤ d')
    (p q : Fin w → F) (i : Fin w) (vp vq : F) :
    (rmAffineDecoded hdd' h1d' p q i vp vq).1 p = vp := by
  simp [rmAffineDecoded, reedMullerDecodedEval]
  rfl

@[simp]
theorem rmAffineDecoded_eval_q {w d d' : ℕ} (hdd' : d ≤ d') (h1d' : 1 ≤ d')
    (p q : Fin w → F) (i : Fin w) (vp vq : F) (hi : p i ≠ q i) :
    (rmAffineDecoded hdd' h1d' p q i vp vq).1 q = vq := by
  change MvPolynomial.eval q (rmAffineInterp p q i vp vq) = vq
  exact rmAffineInterp_eval_q p q i vp vq hi

end

end
end PCP.MRTwoQuery
