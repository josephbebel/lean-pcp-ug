import PCP.DHK.ReedMuller.GridInterpolation
import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
import PCP.ABSSW.Algorithm8.Corrected.ConstantSoundness

/-!
# Section 7 graph encoding

Section 7 of ABSSW (ECCC TR26-134) reduces graph three-colourability to the corrected
Algorithm 8. The input graph is placed injectively in the interpolation grid `H^m`. Its edge
table is extended by zero off embedded vertex pairs and then interpolated by the finite-grid
Lagrange construction. A three-colouring of the grid graph defined by the interpolated edge
predicate restricts to a three-colouring of the input graph.
-/

namespace PCP.ABSSW
section

open DHK PCP.DHK.ReedMuller

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

/-- Embed an ordered pair of input vertices as an ordered pair of grid
points, represented in the concatenated coordinate space. -/
def section7GridPairEmbedding {m n : ℕ} (H : Finset F)
    (E : Fin n ↪ (Fin m → H)) :
    Fin n × Fin n ↪ (Fin (m + m) → H) where
  toFun p := Fin.addCases (E p.1) (E p.2)
  inj' := by
    intro p q hpq
    apply Prod.ext
    · apply E.injective
      funext i
      have hi := congrFun hpq (Fin.castAdd m i)
      simpa only [Fin.addCases_left] using hi
    · apply E.injective
      funext i
      have hi := congrFun hpq (Fin.natAdd m i)
      simpa only [Fin.addCases_right] using hi

omit [Field F] [DecidableEq F] in
/-- The underlying function of the pair embedding is coordinate concatenation. -/
theorem section7GridPairEmbedding_coe {m n : ℕ} (H : Finset F)
    (E : Fin n ↪ (Fin m → H)) :
    ⇑(section7GridPairEmbedding H E) = fun p => Fin.addCases (E p.1) (E p.2) := by
  unfold section7GridPairEmbedding
  exact Function.Embedding.coeFn_mk _ _

/-- The total edge table on the interpolation grid: it agrees with the input
graph on encoded pairs and is zero everywhere else. -/
noncomputable def section7EdgeTable {m n : ℕ} (H : Finset F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) : (Fin (m + m) → H) → F :=
  Function.extend (section7GridPairEmbedding H E)
    (fun p => if G.Adj p.1 p.2 then 1 else 0) (fun _ => 0)

/-- The explicit Lagrange extension of the input graph's edge predicate. -/
noncomputable def section7EdgeIndicator {m n : ℕ} (H : Finset F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) :
    MvPolynomial (Fin (m + m)) F :=
  DHK.ReedMuller.LDE.gridInterpolation H (section7EdgeTable H G E)

/-- On an encoded pair, the interpolated edge predicate is exactly the
input graph's Boolean edge value. -/
theorem section7EdgeIndicator_eval_embedded {m n : ℕ} (H : Finset F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (i j : Fin n) :
    MvPolynomial.eval
        (Fin.addCases (DHK.ReedMuller.LDE.GridPoint.val (E i))
          (DHK.ReedMuller.LDE.GridPoint.val (E j)))
        (section7EdgeIndicator H G E) =
      if G.Adj i j then 1 else 0 := by
  have hpoint :
      DHK.ReedMuller.LDE.GridPoint.val (section7GridPairEmbedding H E (i, j)) =
        Fin.addCases (DHK.ReedMuller.LDE.GridPoint.val (E i))
          (DHK.ReedMuller.LDE.GridPoint.val (E j)) := by
    rw [section7GridPairEmbedding_coe]
    funext k
    refine Fin.addCases ?_ ?_ k
    · intro l
      simp only [DHK.ReedMuller.LDE.GridPoint.val, Fin.addCases_left]
    · intro r
      simp only [DHK.ReedMuller.LDE.GridPoint.val, Fin.addCases_right]
  rw [← hpoint]
  rw [section7EdgeIndicator, DHK.ReedMuller.LDE.eval_gridInterpolation]
  exact (section7GridPairEmbedding H E).injective.extend_apply
    (fun p => if G.Adj p.1 p.2 then 1 else 0) (fun _ => 0) (i, j)

/-- The graph interpolation has the paper's `2*|H|*m` total-degree bound. -/
theorem section7EdgeIndicator_totalDegree_le {m n : ℕ} (H : Finset F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) :
    (section7EdgeIndicator H G E).totalDegree ≤ 2 * H.card * m := by
  calc
    (section7EdgeIndicator H G E).totalDegree ≤ (m + m) * (H.card - 1) :=
      DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H
        (section7EdgeTable H G E)
    _ ≤ (m + m) * H.card := by
      gcongr
      omega
    _ = 2 * H.card * m := by ring

/-- Index the three distinct roots used for the paper's three-colouring. -/
def section7ColorIndex (omega x : F) : Fin 3 :=
  if x = 1 then 0 else if x = omega then 1 else 2

omit [DecidableEq F] in
/-- The nontrivial cube root has three distinct powers. -/
theorem section7_colorRootSq_ne_one {omega : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1) : omega ^ 2 ≠ 1 := by
  intro hsquare
  apply hone
  calc
    omega = omega * 1 := (mul_one omega).symm
    _ = omega * omega ^ 2 := by rw [hsquare]
    _ = omega ^ 3 := by ring
    _ = 1 := homega

omit [DecidableEq F] in
/-- The square of the nontrivial cube root differs from the root itself. -/
theorem section7_colorRootSq_ne_root {omega : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1) : omega ^ 2 ≠ omega := by
  have hnonzero : omega ≠ 0 := by
    intro hzero
    simp [hzero] at homega
  intro hsquare
  apply hone
  apply mul_left_cancel₀ hnonzero
  calc
    omega * omega = omega ^ 2 := by ring
    _ = omega := hsquare
    _ = omega * 1 := (mul_one omega).symm

/-- On the three colour roots, `section7ColorIndex` is injective. -/
theorem section7ColorIndex_injective_on_roots {omega x y : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hx : x = 1 ∨ x = omega ∨ x = omega ^ 2)
    (hy : y = 1 ∨ y = omega ∨ y = omega ^ 2)
    (hindex : section7ColorIndex omega x = section7ColorIndex omega y) : x = y := by
  have hsquareOne : omega ^ 2 ≠ 1 := section7_colorRootSq_ne_one homega hone
  have hsquareRoot : omega ^ 2 ≠ omega := section7_colorRootSq_ne_root homega hone
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals simp [section7ColorIndex, hone, hsquareOne, hsquareRoot] at hindex ⊢

/-- A three-colouring of the grid graph induced by the interpolated edge
predicate yields a standard Mathlib three-colouring of the input graph. -/
theorem section7_graphColorable_of_gridThreeColorable {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hgrid : Algorithm8CorrectedGridThreeColorable H
      (section7EdgeIndicator H G E) omega) :
    G.Colorable 3 := by
  obtain ⟨chi, hcolors, hproper⟩ := hgrid
  let color : Fin n → Fin 3 := fun i =>
    section7ColorIndex omega (MvPolynomial.eval
      (DHK.ReedMuller.LDE.GridPoint.val (E i)) chi)
  refine ⟨SimpleGraph.Coloring.mk color ?_⟩
  intro i j hij hsame
  have hvalues :
      MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) chi ≠
        MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E j)) chi :=
    hproper (DHK.ReedMuller.LDE.GridPoint.val (E i))
      (DHK.ReedMuller.LDE.GridPoint.val (E j))
      (by intro k; exact (E i k).property)
      (by intro k; exact (E j k).property)
      (by rw [section7EdgeIndicator_eval_embedded]; simp [hij])
  apply hvalues
  apply section7ColorIndex_injective_on_roots homega hone
      (hcolors _ fun k => (E i k).property)
      (hcolors _ fun k => (E j k).property)
  exact hsame

/-- Non-three-colourability of the input graph transfers to the grid graph of the interpolated
edge predicate, the graph tested by corrected Algorithm 8. -/
theorem section7_not_gridThreeColorable_of_not_graphColorable {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hnotColorable : ¬ G.Colorable 3) :
    ¬ Algorithm8CorrectedGridThreeColorable H
      (section7EdgeIndicator H G E) omega := by
  intro hgrid
  exact hnotColorable
    (section7_graphColorable_of_gridThreeColorable H G E omega homega hone hgrid)

/-- The corrected Section-7 soundness theorem specialized to a non-three-colourable input graph
whose edge predicate is the Lagrange extension `section7EdgeIndicator`: under the field-size
conditions, the rejection probability of corrected Algorithm 8 on `D` is positive. The
`gamma` is quantified after `D`, so the statement asserts positivity for each `D`, not a
uniform lower bound. -/
theorem exists_pos_algorithm8Corrected_globalRate_lt_of_not_graphColorable
    {m m1 c d t n : ℕ} [Fintype F]
    [Algebra (ZMod 2) F] [CharP F 2]
    [Fintype (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ChiLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ValLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ColorLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Nonempty (Algorithm8ProperLDTResidual (F := F) m m1 c t)]
    [Fintype (Algorithm8Line8Residual (F := F) m m1 c t)]
    [Nonempty (Algorithm8Line8Residual (F := F) m m1 c t)]
    (hcEven : Even c) {zeta omega : F}
    (hzeta : IsPrimitiveRoot zeta (c + 1))
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hroom : c + 1 < Fintype.card F)
    (hfield : 100000 * (c + 1) ^ 3 ≤ Fintype.card F)
    (H : Finset F) (hH : 1 ≤ H.card)
    (basis : Module.Basis (Fin t) (ZMod 2) F)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H))
    (D : Algorithm8CorrectedOracleData (F := F) m m1 c t)
    (hindicator : D.edgeIndicator = section7EdgeIndicator H G E)
    (hc : 2 ≤ c) (hcm : c ≤ m1) (hd : (m1 - 1) ^ c ≤ d)
    (htabfield : 100000 * (4 * c * d + 1) ^ 3 ≤ Fintype.card F)
    (hcard :
      12 * (4 * c * d) +
          4 * max (max (4 * c * d) (12 * c * d))
            (max (4 * c * d) (2 * H.card * m + 12 * c * d)) * H.card + 2 ≤
        Fintype.card F)
    (hnotColorable : ¬ G.Colorable 3) :
    ∃ gamma : ℝ, 0 < gamma ∧ gamma < D.finiteGlobalRate H basis zeta := by
  have hedge : D.edgeIndicator.totalDegree ≤ 2 * H.card * m := by
    rw [hindicator]
    exact section7EdgeIndicator_totalDegree_le H G E
  have hnotGrid : ¬ Algorithm8CorrectedGridThreeColorable H D.edgeIndicator omega := by
    rw [hindicator]
    exact section7_not_gridThreeColorable_of_not_graphColorable H G E omega
      homega hone hnotColorable
  exact exists_pos_algorithm8Corrected_globalRate_lt_of_not_threeColorable
    hcEven hzeta homega hone hroom hfield H hH basis D hedge hc hcm hd
    htabfield hcard hnotGrid

end

end
end PCP.ABSSW
