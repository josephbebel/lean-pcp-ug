import PCP.ABSSW.Algorithm10.Operational
import PCP.ABSSW.Algorithm10.Output
import PCP.ABSSW.Section7.GraphCompleteness

/-!
# Appendix E, Algorithm 10: the honest prover's polynomials and tables

Given a graph `G` on `n` vertices embedded in the grid `H^m` by `E` and a proper 3-colouring
`C`, the honest prover of Algorithm 10 in TR26-134 works with the low-degree extension `χ` of
the colouring (with colours `1, ω, ω²`), the colour difference `χ(X) - χ(Y)`, the validity
polynomial `χ³ - 1` and the properness polynomial `Ê · ((χ(X) - χ(Y))³ - 1)`, where `Ê` is the
low-degree extension of the edge relation. This file defines these polynomials, proves that the
validity and properness polynomials vanish on the grid, and defines their certificate polynomials
as the outputs of `MultiDivide`. `appendixEAlgorithm10GraphHonestTables` assembles the eight
tables that Algorithm 10 outputs; the remaining theorems give the values of the certificates at
the origin points `(X, 0)` and the graph points `(X, Z_H(X))`.
-/

namespace PCP.ABSSW
section

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

/-- The low-degree extension `χ = LDE(Color)` of the colouring `C`, with colours `1, ω, ω²`. -/
def appendixEAlgorithm10ColorPolynomial {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin m) F :=
  section7GraphColorPolynomial H G E omega C

/-- The colour-difference polynomial `χ(X) - χ(Y)` in `2m` variables. -/
def appendixEAlgorithm10ColorDifferencePolynomial {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin (m + m)) F :=
  threeColorDifferencePolynomial
    (appendixEAlgorithm10ColorPolynomial H G E omega C)

/-- The validity polynomial `χ³ - 1`, which vanishes on the grid `H^m` when `ω³ = 1`. -/
def appendixEAlgorithm10ValidityPolynomial {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin m) F :=
  threeColorValidityPolynomial
    (appendixEAlgorithm10ColorPolynomial H G E omega C)

/-- The properness polynomial `Ê(X, Y) · ((χ(X) - χ(Y))³ - 1)`, where `Ê` is the low-degree
extension of the edge relation of `G`; it vanishes on `H^(2m)` in characteristic `2` when `ω` is
a primitive cube root of unity. -/
def appendixEAlgorithm10PropernessPolynomial {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin (m + m)) F :=
  threeColorPropernessFromColorPolynomial
    (section7EdgeIndicator H G E)
    (appendixEAlgorithm10ColorPolynomial H G E omega C)

theorem appendixEAlgorithm10ColorPolynomial_eval_is_root {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (a : Fin m → F) (ha : ∀ i, a i ∈ H) :
    MvPolynomial.eval a (appendixEAlgorithm10ColorPolynomial H G E omega C) = 1 ∨
      MvPolynomial.eval a (appendixEAlgorithm10ColorPolynomial H G E omega C) = omega ∨
        MvPolynomial.eval a (appendixEAlgorithm10ColorPolynomial H G E omega C) =
          omega ^ 2 := by
  let aH : Fin m → H := fun i => ⟨a i, ha i⟩
  have hpoint : DHK.ReedMuller.LDE.GridPoint.val aH = a := by
    funext i
    rfl
  rw [appendixEAlgorithm10ColorPolynomial, ← hpoint]
  exact section7GraphColorPolynomial_eval_is_root H G E omega C aH

theorem appendixEAlgorithm10ColorPolynomial_totalDegree_le {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (hH : 1 ≤ H.card) :
    (appendixEAlgorithm10ColorPolynomial H G E omega C).totalDegree ≤ H.card * m := by
  exact section7GraphColorPolynomial_totalDegree_le_card_mul H G E omega C hH

theorem appendixEAlgorithm10Properness_alternative_on_grid {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (a b : Fin m → F) (ha : ∀ i, a i ∈ H) (hb : ∀ i, b i ∈ H) :
    MvPolynomial.eval (Fin.addCases a b) (section7EdgeIndicator H G E) = 0 ∨
      MvPolynomial.eval a (appendixEAlgorithm10ColorPolynomial H G E omega C) ≠
        MvPolynomial.eval b (appendixEAlgorithm10ColorPolynomial H G E omega C) := by
  by_cases hedge : MvPolynomial.eval (Fin.addCases a b)
      (section7EdgeIndicator H G E) = 0
  · exact Or.inl hedge
  · right
    let aH : Fin m → H := fun i => ⟨a i, ha i⟩
    let bH : Fin m → H := fun i => ⟨b i, hb i⟩
    have haPoint : DHK.ReedMuller.LDE.GridPoint.val aH = a := by
      funext i
      rfl
    have hbPoint : DHK.ReedMuller.LDE.GridPoint.val bH = b := by
      funext i
      rfl
    have habPoint : DHK.ReedMuller.LDE.GridPoint.val (Fin.addCases aH bH) =
        Fin.addCases a b := by
      funext k
      refine Fin.addCases ?_ ?_ k
      · intro i
        simp only [DHK.ReedMuller.LDE.GridPoint.val, Fin.addCases_left]
        rfl
      · intro i
        simp only [DHK.ReedMuller.LDE.GridPoint.val, Fin.addCases_right]
        rfl
    rw [← haPoint, ← hbPoint]
    apply section7GraphColorPolynomial_proper_on_grid H G E homega hone C aH bH
    rwa [habPoint]

theorem appendixEAlgorithm10ValidityPolynomial_vanishes_on_grid {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1)
    (a : Fin m → F) (ha : ∀ i, a i ∈ H) :
    MvPolynomial.eval a (appendixEAlgorithm10ValidityPolynomial H G E omega C) = 0 := by
  exact threeColorValidityPolynomial_eval_eq_zero_on_grid H
    (appendixEAlgorithm10ColorPolynomial H G E omega C) omega homega
    (fun x hx => appendixEAlgorithm10ColorPolynomial_eval_is_root H G E omega C x hx)
    a ha

theorem appendixEAlgorithm10PropernessPolynomial_vanishes_on_grid
    {m n : ℕ} [CharP F 2]
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (a : Fin (m + m) → F) (ha : ∀ i, a i ∈ H) :
    MvPolynomial.eval a (appendixEAlgorithm10PropernessPolynomial H G E omega C) = 0 := by
  let a₁ : Fin m → F := fun i => a (Fin.castAdd m i)
  let a₂ : Fin m → F := fun i => a (Fin.natAdd m i)
  have hsplit : Fin.addCases a₁ a₂ = a := by
    funext i
    refine Fin.addCases ?_ ?_ i
    · intro j
      simp [a₁]
    · intro j
      simp [a₁, a₂, Fin.addCases]
  have h₁ : ∀ i, a₁ i ∈ H := by
    intro i
    exact ha (Fin.castAdd m i)
  have h₂ : ∀ i, a₂ i ∈ H := by
    intro i
    exact ha (Fin.natAdd m i)
  rw [← hsplit]
  unfold appendixEAlgorithm10PropernessPolynomial
  exact threeColorPropernessFromColorPolynomial_eval_eq_zero_on_grid H
    (section7EdgeIndicator H G E)
    (appendixEAlgorithm10ColorPolynomial H G E omega C) omega homega hone
    (fun x hx => appendixEAlgorithm10ColorPolynomial_eval_is_root H G E omega C x hx)
    (fun x y hx hy => appendixEAlgorithm10Properness_alternative_on_grid H G E omega C
      homega hone x y hx hy) a₁ a₂ h₁ h₂

/-- The certificate polynomial `Σ_i A^(i)(X) · Y_i` of the validity polynomial, built from the
quotients `A^(i)` of `MultiDivide(χ³ - 1, Z_H(X_1), …, Z_H(X_m))`. These are the quotients
Algorithm 10 computes, as opposed to an arbitrary Nullstellensatz certificate such as the one
given by `exists_zeroGridVanishingCertificate`. -/

def appendixEAlgorithm10OperationalValidityCertificate {m n : ℕ}
    (hm : 0 < m) (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin (m + m)) F :=
  appendixEAlgorithm10OperationalCertificateOfPositiveDimension hm H
    (appendixEAlgorithm10ValidityPolynomial H G E omega C)

/-- The certificate polynomial `Σ_i B^(i)(X) · Y_i` of the properness polynomial, built from
the quotients `B^(i)` of `MultiDivide` by `Z_H(X_1), …, Z_H(X_2m)`. -/
def appendixEAlgorithm10OperationalPropernessCertificate {m n : ℕ}
    (hm : 0 < m) (H : Finset F) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin ((m + m) + (m + m))) F :=
  appendixEAlgorithm10OperationalCertificateOfPositiveDimension (by omega) H
    (appendixEAlgorithm10PropernessPolynomial H G E omega C)

theorem appendixEAlgorithm10OperationalValidityCertificate_totalDegree_le
    {m n D : ℕ} (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (G : SimpleGraph (Fin n)) (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (hP :
      (appendixEAlgorithm10ValidityPolynomial H G E omega C).totalDegree ≤ D) :
    (appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C).totalDegree ≤ D := by
  exact appendixEAlgorithm10OperationalCertificateOfPositiveDimension_totalDegree_le
    hm H hH (appendixEAlgorithm10ValidityPolynomial H G E omega C) D hP

theorem appendixEAlgorithm10OperationalPropernessCertificate_totalDegree_le
    {m n D : ℕ} (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (hP :
      (appendixEAlgorithm10PropernessPolynomial H G E omega C).totalDegree ≤ D) :
    (appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C).totalDegree ≤ D := by
  exact appendixEAlgorithm10OperationalCertificateOfPositiveDimension_totalDegree_le
    (m := m + m) (by omega) H hH
    (appendixEAlgorithm10PropernessPolynomial H G E omega C) D hP

/-- The eight tables output by Algorithm 10 for the colouring `C`: the degree-three Hadamard
encodings of `χ`, of `χ(X) - χ(Y)` and of the two certificate polynomials, each with its table
of line restrictions. The certificates are the `MultiDivide` outputs
`appendixEAlgorithm10OperationalValidityCertificate` and
`appendixEAlgorithm10OperationalPropernessCertificate`. The hypothesis
`5 · |H| · m ≤ D` bounds the degrees of all four polynomials by `D`. -/
noncomputable def appendixEAlgorithm10GraphHonestTables
    {m n m1 c D t : ℕ} [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hm1 : 2 ≤ m1)
    (hD : D < m1 ^ c) (hm : 0 < m) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (hbudget : 5 * H.card * m ≤ D) :
    AppendixEAlgorithm10Tables (F := F) m m1 c t := by
  let chi := appendixEAlgorithm10ColorPolynomial H G E omega C
  let edgeIndicator := section7EdgeIndicator H G E
  have hchiGrid : chi.totalDegree ≤ H.card * m := by
    exact appendixEAlgorithm10ColorPolynomial_totalDegree_le H G E omega C
      hH.card_pos
  have hmul : H.card * m ≤ 5 * H.card * m := by
    exact Nat.mul_le_mul_right m (by omega)
  have hchi : chi.totalDegree ≤ D := hchiGrid.trans (hmul.trans hbudget)
  have hcolorDifference :
      (threeColorDifferencePolynomial chi).totalDegree ≤ D :=
    (threeColorDifferencePolynomial_totalDegree_le chi).trans hchi
  have hvaliditySource :
      (appendixEAlgorithm10ValidityPolynomial H G E omega C).totalDegree ≤ D := by
    exact (threeColorValidityPolynomial_totalDegree_le_five_mul chi hchiGrid).trans
      hbudget
  have hpropernessSource :
      (appendixEAlgorithm10PropernessPolynomial H G E omega C).totalDegree ≤ D := by
    exact (threeColorPropernessFromColorPolynomial_totalDegree_le_five_mul
      edgeIndicator chi (section7EdgeIndicator_totalDegree_le H G E) hchiGrid).trans
      hbudget
  let validityCertificate :=
    appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C
  let propernessCertificate :=
    appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C
  have hvalidityCertificate : validityCertificate.totalDegree ≤ D := by
    dsimp [validityCertificate]
    exact appendixEAlgorithm10OperationalValidityCertificate_totalDegree_le
      hm H hH G E omega C hvaliditySource
  have hpropernessCertificate : propernessCertificate.totalDegree ≤ D := by
    dsimp [propernessCertificate]
    exact appendixEAlgorithm10OperationalPropernessCertificate_totalDegree_le
      hm H hH G E omega C hpropernessSource
  exact appendixEAlgorithm10HonestTables basis hm1 hD chi hchi
    (threeColorDifferencePolynomial chi) hcolorDifference validityCertificate
    hvalidityCertificate propernessCertificate hpropernessCertificate

theorem appendixEAlgorithm10OperationalValidityCertificate_substitute_eq
    {m n : ℕ} (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (G : SimpleGraph (Fin n)) (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (homega : omega ^ 3 = 1) :
    zeroGridSubstitute
        (appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C)
        (zeroGridVanishingMap H) =
      appendixEAlgorithm10ValidityPolynomial H G E omega C := by
  let P := appendixEAlgorithm10ValidityPolynomial H G E omega C
  have hP : ∀ a : Fin m → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0 := by
    intro a ha
    exact appendixEAlgorithm10ValidityPolynomial_vanishes_on_grid H G E omega C
      homega a ha
  have hid := appendixEAlgorithm10OperationalCertificateOfPositiveDimension_identity
    hm H hH P hP
  have hsub := zeroGridVanishingCertificate_substitute_vanishingMap H
    (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P)
  change zeroGridSubstitute
      (zeroGridVanishingCertificate
        (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H P))
      (zeroGridVanishingMap H) = P
  rw [hsub]
  exact hid.symm

theorem appendixEAlgorithm10OperationalValidityCertificate_origin_eq_zero
    {m n : ℕ} (hm : 0 < m) (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    zeroGridOriginSubstitute
        (appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C) = 0 := by
  change zeroGridOriginSubstitute
      (zeroGridVanishingCertificate
        (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension hm H
          (appendixEAlgorithm10ValidityPolynomial H G E omega C))) = 0
  exact zeroGridVanishingCertificate_originSubstitute _

theorem appendixEAlgorithm10OperationalPropernessCertificate_substitute_eq
    {m n : ℕ} [CharP F 2] (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1) :
    zeroGridSubstitute
        (appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C)
        (zeroGridVanishingMap H) =
      appendixEAlgorithm10PropernessPolynomial H G E omega C := by
  let P := appendixEAlgorithm10PropernessPolynomial H G E omega C
  have hP : ∀ a : Fin (m + m) → F, (∀ i, a i ∈ H) → MvPolynomial.eval a P = 0 := by
    intro a ha
    exact appendixEAlgorithm10PropernessPolynomial_vanishes_on_grid H G E omega C
      homega hone a ha
  have hid := appendixEAlgorithm10OperationalCertificateOfPositiveDimension_identity
    (m := m + m) (by omega) H hH P hP
  have hsub := zeroGridVanishingCertificate_substitute_vanishingMap H
    (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension (by omega) H P)
  change zeroGridSubstitute
      (zeroGridVanishingCertificate
        (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension (by omega) H P))
      (zeroGridVanishingMap H) = P
  rw [hsub]
  exact hid.symm

theorem appendixEAlgorithm10OperationalPropernessCertificate_origin_eq_zero
    {m n : ℕ} [CharP F 2] (hm : 0 < m) (H : Finset F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3)) :
    zeroGridOriginSubstitute
        (appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C) = 0 := by
  change zeroGridOriginSubstitute
      (zeroGridVanishingCertificate
        (appendixEAlgorithm10OperationalQuotientsOfPositiveDimension (by omega) H
          (appendixEAlgorithm10PropernessPolynomial H G E omega C))) = 0
  exact zeroGridVanishingCertificate_originSubstitute _

theorem appendixEAlgorithm10OperationalValidityCertificate_eval_origin_eq_zero
    {m n : ℕ} (hm : 0 < m) (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (a : Fin m → F) :
    MvPolynomial.eval (zeroGridOrigin a)
        (appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C) = 0 := by
  rw [← zeroGridOriginSubstitute_eval]
  rw [appendixEAlgorithm10OperationalValidityCertificate_origin_eq_zero]
  simp

theorem appendixEAlgorithm10OperationalValidityCertificate_eval_graph_eq
    {m n : ℕ} (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (G : SimpleGraph (Fin n)) (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (homega : omega ^ 3 = 1)
    (a : Fin m → F) :
    MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
        (appendixEAlgorithm10OperationalValidityCertificate hm H G E omega C) =
      MvPolynomial.eval a (appendixEAlgorithm10ValidityPolynomial H G E omega C) := by
  rw [← zeroGridSubstitute_eval]
  rw [appendixEAlgorithm10OperationalValidityCertificate_substitute_eq
    hm H hH G E omega C homega]

theorem appendixEAlgorithm10OperationalPropernessCertificate_eval_origin_eq_zero
    {m n : ℕ} [CharP F 2] (hm : 0 < m) (H : Finset F) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (a : Fin (m + m) → F) :
    MvPolynomial.eval (zeroGridOrigin a)
        (appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C) = 0 := by
  rw [← zeroGridOriginSubstitute_eval]
  rw [appendixEAlgorithm10OperationalPropernessCertificate_origin_eq_zero]
  simp

theorem appendixEAlgorithm10OperationalPropernessCertificate_eval_graph_eq
    {m n : ℕ} [CharP F 2] (hm : 0 < m) (H : Finset F) (hH : H.Nonempty)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F) (C : G.Coloring (Fin 3))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (a : Fin (m + m) → F) :
    MvPolynomial.eval
        (zeroGridGraphPoint
          (fun x i => MvPolynomial.eval x (zeroGridVanishingMap H i)) a)
        (appendixEAlgorithm10OperationalPropernessCertificate hm H G E omega C) =
      MvPolynomial.eval a (appendixEAlgorithm10PropernessPolynomial H G E omega C) := by
  rw [← zeroGridSubstitute_eval]
  rw [appendixEAlgorithm10OperationalPropernessCertificate_substitute_eq
    hm H hH G E omega C homega hone]

end

end
end PCP.ABSSW
