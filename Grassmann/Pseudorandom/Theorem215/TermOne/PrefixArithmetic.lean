import Grassmann.Pseudorandom.FourWise.Bookkeeping
import Grassmann.Pseudorandom.Zoom.Lemma320.CoarseDisplayedForm

/-!
# Prefix and rank arithmetic for the first term

Natural-number identities used when the first term Term₁ in the proof of Theorem 2.15 of
Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect expansion*
(ECCC TR18-006), is bounded through Lemma 3.20: the Lemma 3.20 prefix denominator equals the
paper's denominator `termOneDim · l`, the Term₁ role blocks fit inside the first input row count
`FourWiseGeneral.firstInputRows`, and the truncated prefix completes the rank layout. The
statements involve only the dimension parameters (`termOneDim`, `firstInputRows`,
`lemma320PrefixDenom`).
-/

namespace Grassmann.Pseudorandom

/-! ## Lemma 3.20 denominator reconciliation -/

/--
The Lemma 3.20 fixed-prefix denominator `lemma320PrefixDenom s t p q n`, with the Term₁ role
blocks substituted for `(t, p, q)`
```
t = r13 + deltaTail + omega1 + omega2 + v + gammaBar
p = sigma1 + sigma2 + d0Right
q = psi7a + delta1 + phi5 + phi6,
```
equals `FourWiseGeneral.termOneDim … · ((s + (t + (p + q))) + n)`. In particular, when
`s + (t + (p + q)) = idx.1` and `n = l - idx.1`, so that `(s + (t + (p + q))) + n = l`, the
denominator is exactly the paper's denominator `termOneDim · l` in `lemma320FinalBound`: the two
agree as an equality, not only as an inequality. The proof is
`FourWiseGeneral.termOneDim_eq_lemma320_parts` and `ring`.
-/
theorem termOne_lemma320PrefixDenom_eq
    (r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2 d0Right psi7a delta1 phi5
      phi6 s n : ℕ) :
    lemma320PrefixDenom s (r13 + deltaTail + omega1 + omega2 + v + gammaBar)
        (sigma1 + sigma2 + d0Right) (psi7a + delta1 + phi5 + phi6) n =
      FourWiseGeneral.termOneDim r13 deltaTail omega1 omega2 v gammaBar sigma1 sigma2
          d0Right psi7a delta1 phi5 phi6 *
        ((s + ((r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
            ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)))) + n) := by
  rw [FourWiseGeneral.termOneDim_eq_lemma320_parts]
  unfold lemma320PrefixDenom
  ring

/-! ## Term₁ prefix rank layout -/

/--
**Term₁ role blocks fit in the first input rows.** The Lemma 3.20 role blocks
```
t = r13 + deltaTail + omega1 + omega2 + v + gammaBar
p = sigma1 + sigma2 + d0Right
q = psi7a + delta1 + phi5 + phi6
```
satisfy `t + (p + q) ≤ FourWiseGeneral.firstInputRows …`, the row count of the first input
matrix M₁ in §7, provided `r13 ≤ r1` (the `r13` rows are among the removed rows) and
`psi7a = d0Left`.

Under a first-row identification `Fin idx.1 ≃ FirstInputRowsIndex` this gives the inequality
`t + (p + q) ≤ idx.1` needed for the Lemma 3.20 prefix reduction. The block `phi6` appears in
neither the second- nor the third-input row index (`SecondInputRowsIndex`,
`ThirdInputRowsIndex`), so the bound uses the first input rows. -/
theorem termOneRankBlocks_le_firstInputRows
    (g r1 r13 v d0Left d0Right delta1 deltaTail omega1 omega2 gamma gammaBar
      sigma1 sigma2 phi5 phi6 psi7a : ℕ)
    (hr13 : r13 ≤ r1) (hpsi : psi7a = d0Left) :
    (r13 + deltaTail + omega1 + omega2 + v + gammaBar) +
        ((sigma1 + sigma2 + d0Right) + (psi7a + delta1 + phi5 + phi6)) ≤
      FourWiseGeneral.firstInputRows g r1 v d0Left d0Right delta1 deltaTail
        omega1 omega2 gamma gammaBar sigma1 sigma2 phi5 phi6 := by
  subst hpsi
  dsimp [FourWiseGeneral.firstInputRows]
  omega

/--
**Term₁ prefix rank layout.** If `t + (p + q) ≤ N`, then the truncated prefix length
`s := N - (t + (p + q))` satisfies the Lemma 3.20 layout `s + (t + (p + q)) = N`. With `N = idx.1`
this rewrites a Fourier sum over `T : Fin N → V` in the prefix / `t` / `p + q` shape of
`lemma320PrefixFunction_le_final`; `termOne_lemma320PrefixDenom_eq` is the corresponding
statement for the denominator. -/
theorem termOnePrefixRankLayout (t p q N : ℕ) (h : t + (p + q) ≤ N) :
    (N - (t + (p + q))) + (t + (p + q)) = N :=
  Nat.sub_add_cancel h

end Grassmann.Pseudorandom
