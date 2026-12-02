import PCP.HarshaSudan.AP.PrimeGapPCSCircuit
import PCP.HarshaSudan.Encoded.Psi.Size

/-! # The `AP′` constraint with an explicit circuit for the color rule

`colorPsiGapPCSInstance` is the `GapPCS` instance of an `AP′` instance in which the first rule
uses the explicit color circuit `colorPsiOuterWordCircuit` for `ψ`, with coefficients written as
words over the outer field; the query points are those of `apPrimeGapPCSInstance`.
`colorPsiGapPCSInstance_satisfiesAt_iff` shows each constraint holds iff the `AP′` evolution
equation `APPrimePEConstraintAt` holds at that point, and `colorPsiGapPCSInstance_wire_iff` shows
its constraint circuits accept exactly the same answers as those of `apPrimeGapPCSInstance`. -/

namespace PCP.HarshaSudan
section

open PCP.BGHSV05 BinaryPolynomial

noncomputable section

/-- The `GapPCS` instance of the `AP′` instance `I` whose first-rule circuit at every point is
the explicit circuit `colorPsiOuterWordCircuit` for `ψ`, rather than the circuit built from the
monomial expansion of the polynomial `ψ`.  Constraint `j` is the `AP′` constraint circuit at the
point `pointIndex.symm j`, queried at `constraintQueryPoints`. -/
def colorPsiGapPCSInstance {m : ℕ} (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [Fintype (AdjoinRoot (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (ι : AdjoinRoot (modulus inner) →+* AdjoinRoot (modulus outer))
    (I : APPrimeInstance (AdjoinRoot (modulus inner)) m)
    (fs : Fin (m + 3) → AdjoinRoot (modulus outer))
    (pointIndex : (Fin (m + 1) → AdjoinRoot (modulus outer)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 1)))
    (enum : Fin (gridOf ι).card ≃ gridOf ι := gridEnum ι) :
    GapPCSInstance (AdjoinRoot (modulus outer)) (m + 2)
      (gapPCSQueryCount (m + 1) (gridOf ι).card)
      (gapPCSCircuitSizeBound (m + 1) (gridOf ι).card
        (Fintype.card (AdjoinRoot (modulus outer)))
        ((4 * (Fintype.card booleanRuleColorProblem.C₁ +
          Fintype.card booleanRuleColorProblem.C₂) + 5 + 1)^7 *
          (7 * (2 * (4 * (Fintype.card booleanRuleColorProblem.C₁ +
            Fintype.card booleanRuleColorProblem.C₂) + 5) + 2) + 4) + 1))
      (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 1)) := by
  let psiC : AlgCircuit (AdjoinRoot (modulus outer)) 7 :=
    (colorPsiOuterWordCircuit inner outer beta).toField outer
  refine {
    A := fun j => apPrimeGapPCSConstraintCircuit (m + 1) (gridOf ι).card
      (apPrimeThat ι I) psiC (apPrimeRhoLastHat ι I)
      (pointIndex.symm j)
    A_size_le := ?_
    x := fun j => constraintQueryPoints (m + 1) (gridOf ι).card fs
      (fun l => (enum l : AdjoinRoot (modulus outer)))
      (apPrimeQueryRhoHat ι I)
      (pointIndex.symm j) }
  intro j
  have hpsi : psiC.size ≤
      (4 * (Fintype.card booleanRuleColorProblem.C₁ +
        Fintype.card booleanRuleColorProblem.C₂) + 5 + 1)^7 *
        (7 * (2 * (4 * (Fintype.card booleanRuleColorProblem.C₁ +
          Fintype.card booleanRuleColorProblem.C₂) + 5) + 2) + 4) + 1 :=
    colorPsiOuterWordCircuit_size_le_budget inner outer beta
  exact size_apPrimeGapPCSConstraintCircuit_le _ _ _ _ _ _ _ hpsi

/-- Constraint `j` of `colorPsiGapPCSInstance` is satisfied by `p` iff the `AP′` evolution
equation `APPrimePEConstraintAt` holds at the point `pointIndex.symm j`. -/
theorem colorPsiGapPCSInstance_satisfiesAt_iff {m : ℕ}
    (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [Fintype (AdjoinRoot (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length)
    (hmonic : (modulus inner).Monic)
    (hdegree : (modulus inner).natDegree = inner.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus inner)) ^ (i.val + 1)))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) → AdjoinRoot (modulus inner))
    (α : AdjoinRoot (modulus inner)) (L : ℕ)
    (fs : Fin (m + 1 + 3) → AdjoinRoot (modulus outer))
    (pointIndex : (Fin (m + 1 + 1) → AdjoinRoot (modulus outer)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 1 + 1)))
    (enum : Fin (gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card ≃
        gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom))
    (p : MvPolynomial (Fin (m + 1 + 2)) (AdjoinRoot (modulus outer)))
    (j : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 1 + 1))) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let I := colorAPPrimeInstance TH
      (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
      (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
    (colorPsiGapPCSInstance inner outer beta ι I fs pointIndex enum).SatisfiesAt p j ↔
      APPrimePEConstraintAt ι I fs p (pointIndex.symm j) enum := by
  let ι := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  let I := colorAPPrimeInstance TH
    (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
    (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
  have hpoly : ((colorPsiOuterWordCircuit inner outer beta).toField outer).poly =
      apPrimePsiHat ι I := by
    have h := colorPsiOuterWordCircuit_poly inner outer beta
      he hcap hmonic hdegree htag hroot
    have hsemantic : apPrimePsiHat ι I =
        (apPrimePsi
          (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
          (colorPsiCanonicalCA inner hcap hmonic hdegree)).map ι := by
      rfl
    exact h.trans hsemantic.symm
  have hψ : ∀ z, ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval z =
      MvPolynomial.eval z (apPrimePsiHat ι I) := by
    intro z
    rw [← AlgCircuit.eval_poly, hpoly]
  refine Iff.trans ?_ (apPrimeConstraintHolds_iff ι I fs p
    (pointIndex.symm j) _ enum (fun a => rfl))
  exact eval_apPrimeGapPCSConstraintCircuit (m + 1 + 1) (gridOf ι).card
    (apPrimeThat ι I) (apPrimePsiHat ι I)
    ((colorPsiOuterWordCircuit inner outer beta).toField outer)
    (apPrimeRhoLastHat ι I) hψ (pointIndex.symm j)
    (fun a => MvPolynomial.eval
      (queryPoint (m + 1 + 1) (gridOf ι).card fs
        (fun l => (enum l : AdjoinRoot (modulus outer)))
        (apPrimeQueryRhoHat ι I) (pointIndex.symm j) a) p)

/-- At each constraint, the circuit of `colorPsiGapPCSInstance` (explicit `ψ` circuit) and that of
`apPrimeGapPCSInstance` (circuit from the monomial expansion of `ψ`) vanish on exactly the same
answer vectors `v`. -/
theorem colorPsiGapPCSInstance_wire_iff {m : ℕ}
    (inner outer beta : List Bool)
    [Fact (Irreducible (modulus inner))]
    [Fact (Irreducible (modulus outer))]
    [Fintype (AdjoinRoot (modulus inner))]
    [Fintype (AdjoinRoot (modulus outer))]
    [DecidableEq (AdjoinRoot (modulus outer))]
    (he : 12 ≤ inner.length) (hcap : 2049 ≤ 2 ^ inner.length)
    (hmonic : (modulus inner).Monic)
    (hdegree : (modulus inner).natDegree = inner.length)
    (htag : Function.Injective (fun i : Fin 4 =>
      (AdjoinRoot.root (modulus inner)) ^ (i.val + 1)))
    (hroot : Polynomial.aeval
      (AdjoinRoot.mk (modulus outer) (decode beta)) (modulus inner) = 0)
    (TH : (Fin (m + 1) → AdjoinRoot (modulus inner)) → AdjoinRoot (modulus inner))
    (α : AdjoinRoot (modulus inner)) (L : ℕ)
    (fs : Fin (m + 1 + 3) → AdjoinRoot (modulus outer))
    (pointIndex : (Fin (m + 1 + 1) → AdjoinRoot (modulus outer)) ≃
      Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 1 + 1)))
    (enum : Fin (gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card ≃
        gridOf ((AdjoinRoot.liftAlgHom (modulus inner)
          (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
          (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom))
    (j : Fin (Fintype.card (AdjoinRoot (modulus outer)) ^ (m + 1 + 1)))
    (v : Fin (gapPCSQueryCount (m + 1 + 1) (gridOf
      ((AdjoinRoot.liftAlgHom (modulus inner)
        (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
        (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom)).card) →
        AdjoinRoot (modulus outer)) :
    let ι := (AdjoinRoot.liftAlgHom (modulus inner)
      (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
      (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
    let I := colorAPPrimeInstance TH
      (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
      (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
    ((colorPsiGapPCSInstance inner outer beta ι I fs pointIndex enum).A j).eval v = 0 ↔
      ((apPrimeGapPCSInstance ι I fs pointIndex enum).A j).eval v = 0 := by
  let ι := (AdjoinRoot.liftAlgHom (modulus inner)
    (Algebra.ofId (ZMod 2) (AdjoinRoot (modulus outer)))
    (AdjoinRoot.mk (modulus outer) (decode beta)) hroot).toRingHom
  let I := colorAPPrimeInstance TH
    (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
    (colorPsiCanonicalCA inner hcap hmonic hdegree) α L
  have hpoly : ((colorPsiOuterWordCircuit inner outer beta).toField outer).poly =
      apPrimePsiHat ι I := by
    have h := colorPsiOuterWordCircuit_poly inner outer beta
      he hcap hmonic hdegree htag hroot
    have hsemantic : apPrimePsiHat ι I =
        (apPrimePsi
          (fun i : Fin 4 => (AdjoinRoot.root (modulus inner)) ^ (i.val + 1))
          (colorPsiCanonicalCA inner hcap hmonic hdegree)).map ι := by
      rfl
    exact h.trans hsemantic.symm
  have hψ : ∀ z, ((colorPsiOuterWordCircuit inner outer beta).toField outer).eval z =
      MvPolynomial.eval z (apPrimePsiHat ι I) := by
    intro z
    rw [← AlgCircuit.eval_poly, hpoly]
  let w : QueryIdx (m + 1 + 1) (gridOf ι).card → AdjoinRoot (modulus outer) :=
    fun a => v ((queryIdxEquiv (m + 1 + 1) (gridOf ι).card) a)
  have hc := eval_apPrimeGapPCSConstraintCircuit (m + 1 + 1) (gridOf ι).card
    (apPrimeThat ι I) (apPrimePsiHat ι I)
    ((colorPsiOuterWordCircuit inner outer beta).toField outer)
    (apPrimeRhoLastHat ι I) hψ (pointIndex.symm j) w
  have hg := eval_apPrimeGapPCSConstraintCircuit (m + 1 + 1) (gridOf ι).card
    (apPrimeThat ι I) (apPrimePsiHat ι I)
    (polyCircuitIn (apPrimePsiHat ι I) (fun k => AlgCircuit.var k))
    (apPrimeRhoLastHat ι I)
    (by intro z; simp [eval_polyCircuitIn, AlgCircuit.eval])
    (pointIndex.symm j) w
  change
    (apPrimeGapPCSConstraintCircuit (m + 1 + 1) (gridOf ι).card
      (apPrimeThat ι I) ((colorPsiOuterWordCircuit inner outer beta).toField outer)
      (apPrimeRhoLastHat ι I) (pointIndex.symm j)).eval v = 0 ↔
    (apPrimeGapPCSConstraintCircuit (m + 1 + 1) (gridOf ι).card
      (apPrimeThat ι I)
      (polyCircuitIn (apPrimePsiHat ι I) (fun k => AlgCircuit.var k))
      (apPrimeRhoLastHat ι I) (pointIndex.symm j)).eval v = 0
  simpa only [w, Equiv.apply_symm_apply] using hc.trans hg.symm

end

end
end PCP.HarshaSudan
