import PCP.HarshaSudan.MIPVerifier

/-! # The MIP verifier depends only on query points and zero tests

The three-prover MIP verifier `mipAccepts` of Harsha–Sudan §3.4 reads a `GapPCS` instance only
through its query points and the zero test of each constraint circuit. `mipAccepts_congr_rule`
shows that two instances with the same query points and equivalent zero tests (`A_j(v) = 0` for
the same values `v`), possibly with different circuit-size bounds, are accepted on the same
random tapes by the same provers. -/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Equal query points and equivalent constraint zero tests give the
same acceptance decision for every prover answer and random tape. -/
theorem mipAccepts_congr_rule {m k s s' t r : ℕ}
    (I : GapPCSInstance F m k s t) (J : GapPCSInstance F m k s' t)
    (hx : I.x = J.x)
    (hA : ∀ (j : Fin t) (v : Fin k → F),
      (I.A j).eval v = 0 ↔ (J.A j).eval v = 0)
    (S : Finset F) (E : Fin k ↪ (Fin r → S))
    (jSel : UniformConstraintSelector F m t)
    (f : (Fin m → F) → F) (fp : PlanesOracle F m)
    (fv : Variety F r m → MvPolynomial (Fin r) F)
    (ω : MIPRand F m r S) :
    mipAccepts I S E jSel f fp fv ω ↔
      mipAccepts J S E jSel f fp fv ω := by
  simp only [mipAccepts, mipVariety, hx]
  exact and_congr_right fun _ => and_congr_right fun _ => hA _ _

end
end PCP.HarshaSudan
