import Games.FeigeKilian.McKayWormald.FixedD.Fiber

/-!
# McKay–Wormald: the mixed double-link incidence

For a fixed double-link graph `D`, the mixed `X₂`/`X₃` term of the forward `d`-switching count
records a selected double-link endpoint and another double-link endpoint whose cell is linked to
the selected cell. This file defines the corresponding weighted support incidence
`∑_{(v, w) linked} deg_D(v) deg_D(w)` and rewrites its sum over a fixed-`D` fiber as a sum over
the single-link graph `S`. The asymptotic estimate for this statistic is a separate input to
Lemma 4.4 of McKay–Wormald and is not assumed here.
-/

namespace Games.FeigeKilian
section

noncomputable section

open Classical
open scoped BigOperators

/-- The weighted support incidence of a pairing in the fixed-`D` fiber: the sum, over ordered
pairs of cells `(v, w)` joined by at least one link, of `deg_D(v) deg_D(w)`. -/
def mckayWormaldDoubleLinkFiber_weightedSupportIncidence
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (p : mckayWormaldDoubleLinkFiber i D) : ℕ :=
  ∑ v : Fin n, ∑ w : Fin n,
    if pairingCellMultiplicity p.1.1.1 v w ≠ 0 then
      D.degree v * D.degree w else 0

/-- The weighted support incidence of the profile `(D, S)`: the sum, over ordered pairs `(v, w)`
adjacent in `D` or in `S`, of `deg_D(v) deg_D(w)`. -/
def mckayWormaldCleanProfile_weightedSupportIncidence
    {n : ℕ} (D S : SimpleGraph (Fin n)) : ℕ :=
  ∑ v : Fin n, ∑ w : Fin n,
    if D.Adj v w ∨ S.Adj v w then
      D.degree v * D.degree w else 0

/-- In a fiber with no loops and no triple links, the weighted support incidence of a pairing
with profile `(D, S)` is that of the profile. -/
theorem mckayWormaldDoubleLinkFiber_weightedSupportIncidence_eq_profile
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D S : SimpleGraph (Fin n))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0)
    (p : mckayWormaldDoubleLinkSingleLinkFiber i D S) :
    mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p.1 =
      mckayWormaldCleanProfile_weightedSupportIncidence D S := by
  unfold mckayWormaldDoubleLinkFiber_weightedSupportIncidence
    mckayWormaldCleanProfile_weightedSupportIncidence
  apply Finset.sum_congr rfl
  intro v hv
  apply Finset.sum_congr rfl
  intro w hw
  have hprofile :=
    mckayWormaldDoubleLinkSingleLinkFiber_cellMultiplicity_eq_profile
      i D S hloop htriple p v w
  rw [hprofile]
  by_cases hD : D.Adj v w <;> by_cases hS : S.Adj v w <;>
    simp [hD, hS]

set_option linter.constructorNameAsVariable false in
set_option maxHeartbeats 1000000 in
/-- For a class with no loops and no triple links, the weighted support incidence summed over the
fixed-`D` fiber equals the sum over all `S` of the fixed `(D, S)` fiber size times the profile
weight. This is the reindexing used by the weighted Lemma 3.4 estimate. -/
theorem mckayWormaldDoubleLinkFiber_weightedSupportIncidence_sum_eq_profile_fiber_sum
    {n d : ℕ} (i : mckayWormaldClassIndex n d)
    (D : SimpleGraph (Fin n))
    (hloop : i.1.1 = 0)
    (htriple : i.2.2.1 = 0) :
    (∑ p : mckayWormaldDoubleLinkFiber i D,
      mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p) =
      ∑ S : SimpleGraph (Fin n),
        ∑ _ : mckayWormaldDoubleLinkSingleLinkFiber i D S,
          mckayWormaldCleanProfile_weightedSupportIncidence D S := by
  let f : mckayWormaldDoubleLinkFiber i D → SimpleGraph (Fin n) :=
    fun p => mckayWormaldSingleLinkGraph p.1.1.1
  have hsum :
      (∑ p : mckayWormaldDoubleLinkFiber i D,
        mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p) =
        ∑ z : (Σ S : SimpleGraph (Fin n),
          {p : mckayWormaldDoubleLinkFiber i D // f p = S}),
          mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D z.2.1 := by
    apply Fintype.sum_equiv ((Equiv.sigmaFiberEquiv f).symm)
    intro p
    have hproj :
        ((Equiv.sigmaFiberEquiv f).symm p).2.1 = p := by
      rfl
    rw [hproj]
  rw [hsum, Fintype.sum_sigma]
  apply Finset.sum_congr rfl
  intro S _
  change
    (∑ p : {p : mckayWormaldDoubleLinkFiber i D // f p = S},
      mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p.1) =
      ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        mckayWormaldCleanProfile_weightedSupportIncidence D S
  calc
    (∑ p : {p : mckayWormaldDoubleLinkFiber i D // f p = S},
        mckayWormaldDoubleLinkFiber_weightedSupportIncidence i D p.1) =
        ∑ p : {p : mckayWormaldDoubleLinkFiber i D // f p = S},
          mckayWormaldCleanProfile_weightedSupportIncidence D S := by
      apply Finset.sum_congr rfl
      intro p hp
      let p' : mckayWormaldDoubleLinkSingleLinkFiber i D S :=
        ⟨p.1, by simpa [f] using p.2⟩
      exact mckayWormaldDoubleLinkFiber_weightedSupportIncidence_eq_profile
        i D S hloop htriple p'
    _ = ∑ p : mckayWormaldDoubleLinkSingleLinkFiber i D S,
        mckayWormaldCleanProfile_weightedSupportIncidence D S := by
      rfl

end
end
end Games.FeigeKilian
