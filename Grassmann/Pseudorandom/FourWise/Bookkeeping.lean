import Mathlib.Tactic

/-!
# Dimension counts for the four-wise argument

Arithmetic identities for the four-wise argument of Khot–Minzer–Safra, *Pseudorandom sets in
Grassmann graph have near-perfect expansion* (ECCC TR18-006). The definitions name the row-count
expressions of the simplified argument of Section 6 (namespace `FourWiseSimplified`, Lemma 6.2)
and of the general argument of Section 7 (namespace `FourWiseGeneral`, Lemmas 7.2–7.5), in terms
of the block sizes of the normal form. The main identities `term_dims_add_rows_eq_two_ambient`
state that the two term dimensions `d_1`, `d_2` plus the row counts of the corresponding input
matrices add up to twice the ambient dimension.
-/

namespace Grassmann.Pseudorandom
namespace FourWiseSimplified

/-- The ambient dimension `d` in the simplified four-wise proof. -/
def ambientDim
    (g r v d0 d1 d2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7 :
      ℕ) : ℕ :=
  g + r + v + (2 * d0 + 2 * d1 + 2 * d2) + (gamma + gammaBar) + w +
    (3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 + phi6 + psi7)

/-- The `d_1` row count from the first high-dimensional randomized function. -/
def termOneDim
    (v d1 d2 gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ) : ℕ :=
  v + d1 + d2 + gammaBar + phi6 + r13 + 2 * sigma1 + 2 * sigma2 +
    2 * d0 + phi5

/--
Lemma 6.2: the dimension `d_1` of the first term has the shape `t + 2p + q` of the denominator
in Lemma 3.20, with `t = v + d1 + d2 + γ̄ + φ6 + r13`, `p = σ1 + σ2 + d0` and `q = φ5`.
-/
theorem termOneDim_eq_lemma320_parts
    (v d1 d2 gammaBar phi6 r13 sigma1 sigma2 d0 phi5 : ℕ) :
    termOneDim v d1 d2 gammaBar phi6 r13 sigma1 sigma2 d0 phi5 =
      (v + d1 + d2 + gammaBar + phi6 + r13) +
        2 * (sigma1 + sigma2 + d0) + phi5 := by
  dsimp [termOneDim]
  omega

/-- The `d_2` row count from the second high-dimensional randomized function. -/
def termTwoDim
    (sigma4 phi6 psi7 d1 d2 r24 gamma sigma1 sigma3 phi5 sigma2 : ℕ) : ℕ :=
  sigma4 + phi6 + psi7 + d1 + d2 + r24 + gamma + 2 * sigma1 +
    2 * sigma3 + 2 * phi5 + sigma2

/--
Lemma 6.2: the dimension `d_2` of the second term has the shape `t + 2p + q` of the denominator
in Lemma 3.20, with `t = σ4 + φ6 + ψ7 + d1 + d2 + r24 + γ`, `p = σ1 + σ3 + φ5` and `q = σ2`.
-/
theorem termTwoDim_eq_lemma320_parts
    (sigma4 phi6 psi7 d1 d2 r24 gamma sigma1 sigma3 phi5 sigma2 : ℕ) :
    termTwoDim sigma4 phi6 psi7 d1 d2 r24 gamma sigma1 sigma3 phi5 sigma2 =
      (sigma4 + phi6 + psi7 + d1 + d2 + r24 + gamma) +
        2 * (sigma1 + sigma3 + phi5) + sigma2 := by
  dsimp [termTwoDim]
  omega

/-- The row count `i` for the third input matrix in Lemma 6.2. -/
def thirdInputRows
    (g r3 gamma sigma4 d1 d2 gammaBar w sigma1 sigma2 sigma3 d0 : ℕ) : ℕ :=
  g + r3 + gamma + sigma4 + d1 + d2 + gammaBar + w + sigma1 +
    sigma2 + sigma3 + d0

/-- The row count `i` for the second input matrix in Lemma 6.2. -/
def secondInputRows
    (g r2 v d1 d2 w psi7 d0 sigma1 sigma3 phi5 : ℕ) : ℕ :=
  g + r2 + v + d1 + d2 + w + psi7 + d0 + sigma1 + sigma3 + phi5

/--
Lemma 6.2, arithmetic part: if `r = r3 + r13` and `r = r2 + r24`, then
`d_1 + (rows of the third input) + d_2 + (rows of the second input) = 2 * d`, where `d` is the
ambient dimension `ambientDim`.
-/
theorem term_dims_add_rows_eq_two_ambient
    {g rRows v d0 d1 d2 gamma gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6
      psi7 r13 r24 r3 r2 : ℕ}
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24) :
    termOneDim v d1 d2 gammaBar phi6 r13 sigma1 sigma2 d0 phi5 +
        thirdInputRows g r3 gamma sigma4 d1 d2 gammaBar w sigma1 sigma2 sigma3 d0 +
        termTwoDim sigma4 phi6 psi7 d1 d2 r24 gamma sigma1 sigma3 phi5 sigma2 +
        secondInputRows g r2 v d1 d2 w psi7 d0 sigma1 sigma3 phi5 =
      2 *
        ambientDim g rRows v d0 d1 d2 gamma gammaBar w sigma1 sigma2 sigma3
          sigma4 phi5 phi6 psi7 := by
  dsimp [termOneDim, thirdInputRows, termTwoDim, secondInputRows, ambientDim]
  omega

end FourWiseSimplified

namespace FourWiseGeneral

/-- The ambient dimension `d` in the general four-wise proof. -/
def ambientDim
    (g r v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w sigma1
      sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) : ℕ :=
  g + r + v +
    (2 * d0Left + 2 * d0Right + 2 * delta1 + 2 * deltaTail +
      2 * omega1 + 2 * omega2) +
    (gamma + gammaBar) + w +
    (3 * sigma1 + 2 * sigma2 + 2 * sigma3 + sigma4 + 2 * phi5 +
      phi6 + psi7a + psi7b)

/-- The `d_1` row count from Lemma 7.2. -/
def termOneDim
    (r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
      delta1 phi5 phi6 : ℕ) : ℕ :=
  r13 + deltaTail + omega1 + omega2 + v + gammaBar + 2 * sigma1 +
    2 * sigma2 + 2 * d0Right + psi7a + delta1 + phi5 + phi6

/--
Lemma 7.2: the first term dimension of the general case has the shape `t + 2p + q` of the
denominator in Lemma 3.20, with `t = r13 + Δtail + Ω₁ + Ω₂ + v + γ̄`, `p = σ1 + σ2 + d0''` and
`q = ψ7a + Δ₁ + φ5 + φ6`.
-/
theorem termOneDim_eq_lemma320_parts
    (r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5
      phi6 : ℕ) :
    termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a
        delta1 phi5 phi6 =
      (r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        2 * (sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6) := by
  dsimp [termOneDim]
  omega

/-- The `d_2` row count from Lemma 7.3. -/
def termTwoDim
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2
      sigma4 phi6 delta1 : ℕ) : ℕ :=
  r24 + deltaTail + omega1 + omega2 + gamma + psi7b + 2 * sigma1 +
    2 * sigma3 + 2 * phi5 + 2 * psi7a + sigma2 + sigma4 + phi6 + delta1

/--
Lemma 7.3: the second term dimension of the general case has the shape `t + 2p + q` of the
denominator in Lemma 3.20, with `t = r24 + Δtail + Ω₁ + Ω₂ + γ + ψ7b`,
`p = σ1 + σ3 + φ5 + ψ7a` and `q = σ2 + σ4 + φ6 + Δ₁`.
-/
theorem termTwoDim_eq_lemma320_parts
    (r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a sigma2 sigma4
      phi6 delta1 : ℕ) :
    termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5 psi7a
        sigma2 sigma4 phi6 delta1 =
      (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        2 * (sigma1 + sigma3 + phi5 + psi7a) +
          (sigma2 + sigma4 + phi6 + delta1) := by
  dsimp [termTwoDim]
  omega

/-- The row count `i` for the third input matrix in Lemma 7.4. -/
def thirdInputRows
    (g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right delta1 deltaTail omega1
      omega2 gamma gammaBar w : ℕ) : ℕ :=
  g + r3 + sigma1 + sigma2 + sigma3 + sigma4 + d0Left + d0Right +
    delta1 + deltaTail + omega1 + omega2 + gamma + gammaBar + w

/-- The row count `i` for the second input matrix in Lemma 7.4. -/
def secondInputRows
    (g r2 v d0Left d0Right delta1 deltaTail omega1 omega2 w sigma1 sigma3 phi5
      psi7a psi7b : ℕ) : ℕ :=
  g + r2 + v + d0Left + d0Right + delta1 + deltaTail + omega1 +
    omega2 + w + sigma1 + sigma3 + phi5 + psi7a + psi7b

/-- The row count `i` for the first input matrix `M₁` in Lemma 7.4.

In the paper, `M₁x` splits as `{g, r(1), v, p_{Δ[2:m]}, u_Γ, u_Γ̄}` (the part `J₁`) and
`{p_{Δ₀∪Δ₁}, y_{Φ₁}, y_{Φ₂}, y_{Φ₅}, y_{Φ₆}}` (the part `K₁`). In the blocks of eq. (26), the
`p`-variables span `Δ₀'` (`d0Left`), `Δ₀''` (`d0Right`), `Δ₁`, `Δtail`, `Ω₁`, `Ω₂`, the
`u`-variables span `Γ` (`gamma`) and `Γ̄` (`gammaBar`), and the `y`-variables span
`Φ₁ = Σ₁` (`sigma1`), `Φ₂ = Σ₂` (`sigma2`), `Φ₅` (`phi5`), `Φ₆` (`phi6`). -/
def firstInputRows
    (g r1 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar sigma1
      sigma2 phi5 phi6 : ℕ) : ℕ :=
  g + r1 + v + d0Left + d0Right + delta1 + deltaTail + omega1 + omega2 +
    gamma + gammaBar + sigma1 + sigma2 + phi5 + phi6

/-- The row count `i` for the fourth input matrix `M₄` in Lemma 7.5, the counterpart of
`firstInputRows` for the pair `(4, 2)`.

It is the sum of all twenty parameters of `ambientDim` (`g, r4, v, d0Left, d0Right, delta1,
deltaTail, omega1, omega2, gamma, gammaBar, w, sigma1, sigma2, sigma3, sigma4, phi5, phi6,
psi7a, psi7b`), each counted once. The `K₄` part consists of the eight blocks
`sigma1, sigma2, sigma3, sigma4, phi5, phi6, psi7a, delta1`, the blocks of
`Eq29.ClearedFrequency.TermTwoShared` and `Eq29.ClearedFrequency.TermTwoLeft`. -/
def fourthInputRows
    (g r4 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) : ℕ :=
  g + r4 + v + d0Left + d0Right + delta1 + deltaTail + omega1 + omega2 +
    gamma + gammaBar + w + sigma1 + sigma2 + sigma3 + sigma4 + phi5 + phi6 +
    psi7a + psi7b

/--
With the same `r`, `fourthInputRows` is `firstInputRows` plus the five blocks
`w + σ3 + σ4 + ψ7a + ψ7b` that occur only in `M₄`. So `fourthInputRows … = i` does not follow
from `firstInputRows … = i` with the same `r`; the row count of `M₄` has its own parameter
`r(4)`.
-/
theorem fourthInputRows_eq_firstInputRows_add_extra
    (g r v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ) :
    fourthInputRows g r v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
        gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b =
      firstInputRows g r v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
        gammaBar sigma1 sigma2 phi5 phi6 +
        (w + sigma3 + sigma4 + psi7a + psi7b) := by
  dsimp [fourthInputRows, firstInputRows]
  omega

/--
The Lemma 3.20 blocks of the second term fit in the rows of `M₄`: with
```
t = r24 + deltaTail + omega1 + omega2 + gamma + psi7b
p = sigma1 + sigma3 + phi5 + psi7a
q = sigma2 + sigma4 + phi6 + delta1
```
we have `t + (p + q) ≤ fourthInputRows …` whenever `r24 ≤ r4`. -/
theorem termTwoRankBlocks_le_fourthInputRows
    (g r4 r24 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b : ℕ)
    (hr24 : r24 ≤ r4) :
    (r24 + deltaTail + omega1 + omega2 + gamma + psi7b) +
        ((sigma1 + sigma3 + phi5 + psi7a) + (sigma2 + sigma4 + phi6 + delta1)) ≤
      fourthInputRows g r4 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
        gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b := by
  dsimp [fourthInputRows]
  omega

/--
Lemma 7.4, arithmetic part: if `r = r3 + r13`, `r = r2 + r24` and `|Ψ₇a| = |Δ₀'|`
(`psi7a = d0Left`, the cardinality identity the paper emphasizes), then
`d_1 + (rows of the third input) + d_2 + (rows of the second input) = 2 * d`, where `d` is the
ambient dimension `ambientDim`.
-/
theorem term_dims_add_rows_eq_two_ambient
    {g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar w
      sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b r13 r24 r3 r2 : ℕ}
    (hr13 : rRows = r3 + r13)
    (hr24 : rRows = r2 + r24)
    (hpsi : psi7a = d0Left) :
    termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right
        psi7a delta1 phi5 phi6 +
        thirdInputRows g r3 sigma1 sigma2 sigma3 sigma4 d0Left d0Right delta1
          deltaTail omega1 omega2 gamma gammaBar w +
        termTwoDim r24 deltaTail omega1 omega2 gamma psi7b sigma1 sigma3 phi5
          psi7a sigma2 sigma4 phi6 delta1 +
        secondInputRows g r2 v d0Left d0Right delta1 deltaTail omega1 omega2 w
          sigma1 sigma3 phi5 psi7a psi7b =
      2 *
        ambientDim g rRows v d0Left d0Right delta1 deltaTail omega1 omega2 gamma
          gammaBar w sigma1 sigma2 sigma3 sigma4 phi5 phi6 psi7a psi7b := by
  dsimp [termOneDim, thirdInputRows, termTwoDim, secondInputRows, ambientDim]
  omega

end FourWiseGeneral
end Grassmann.Pseudorandom
