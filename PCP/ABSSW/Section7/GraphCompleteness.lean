import PCP.ABSSW.Section7.GraphVerifier

/-!
# Completeness of the Section 7 graph verifier

The honest prover of Section 7 of Amireddy–Behera–Srinivasan–Sudan–Willumsgaard (A simple
algebraic proof of the PCP theorem, ECCC TR26-134) encodes a three-colouring of the input graph
by the cube roots of unity `1, ω, ω²`, extends it to the whole grid `H^m` by the value `1` off
the embedded vertices, and interpolates. This file shows that the interpolated polynomial takes
root values on the grid and distinct values on the endpoints of every edge, and concludes that
the corrected graph verifier `section7CorrectedGraphVerifier` has perfect completeness.
-/

namespace PCP.ABSSW
section

open DHK PCP.DHK.ReedMuller PCP

noncomputable section

variable {F : Type*} [Field F] [DecidableEq F]

/-- The field value of colour `i`: `1`, `omega` or `omega²` for `i = 0, 1, 2`. -/
def section7ColorValue (omega : F) (i : Fin 3) : F :=
  if i = 0 then 1 else if i = 1 then omega else omega ^ 2

theorem section7ColorValue_is_root (omega : F) (i : Fin 3) :
    section7ColorValue omega i = 1 ∨ section7ColorValue omega i = omega ∨
      section7ColorValue omega i = omega ^ 2 := by
  fin_cases i <;> simp [section7ColorValue]

/-- `section7ColorIndex` inverts `section7ColorValue` when `omega` is a nontrivial cube root of
unity. -/
theorem section7ColorIndex_colorValue {omega : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1) (i : Fin 3) :
    section7ColorIndex omega (section7ColorValue omega i) = i := by
  have hsquareOne : omega ^ 2 ≠ 1 := section7_colorRootSq_ne_one homega hone
  have hsquareRoot : omega ^ 2 ≠ omega := section7_colorRootSq_ne_root homega hone
  fin_cases i <;>
    simp [section7ColorValue, section7ColorIndex, hone, hsquareOne, hsquareRoot]

/-- The root-value map is injective when `omega` is a nontrivial cube root. -/
theorem section7ColorValue_injective {omega : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1) :
    Function.Injective (section7ColorValue omega) := by
  intro i j hij
  have hindex := congrArg (section7ColorIndex omega) hij
  rw [section7ColorIndex_colorValue homega hone,
    section7ColorIndex_colorValue homega hone] at hindex
  exact hindex

/-- The grid colour table of a colouring `C`: the colour value of `C i` at the grid point
`E i`, and `1` at grid points outside the image of `E`. -/
noncomputable def section7GraphColorTable {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) :
    (Fin m → H) → F :=
  Function.extend E (fun i => section7ColorValue omega (C i)) (fun _ => 1)

/-- Every entry of `section7GraphColorTable` is `1`, `omega` or `omega²`. -/
theorem section7GraphColorTable_is_root {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (a : Fin m → H) :
    section7GraphColorTable H G E omega C a = 1 ∨
      section7GraphColorTable H G E omega C a = omega ∨
        section7GraphColorTable H G E omega C a = omega ^ 2 := by
  classical
  unfold section7GraphColorTable
  by_cases ha : ∃ i, E i = a
  · obtain ⟨i, rfl⟩ := ha
    rw [E.injective.extend_apply]
    exact section7ColorValue_is_root omega (C i)
  · rw [Function.extend_apply' _ _ _ ha]
    exact Or.inl rfl

/-- The honest colouring polynomial: the grid interpolation of `section7GraphColorTable`. -/
noncomputable def section7GraphColorPolynomial {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) :
    MvPolynomial (Fin m) F :=
  DHK.ReedMuller.LDE.gridInterpolation H (section7GraphColorTable H G E omega C)

/-- The honest colouring polynomial agrees with `section7GraphColorTable` on the grid. -/
theorem section7GraphColorPolynomial_eval_grid {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (a : Fin m → H) :
    MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val a)
      (section7GraphColorPolynomial H G E omega C) =
      section7GraphColorTable H G E omega C a := by
  rw [section7GraphColorPolynomial, DHK.ReedMuller.LDE.eval_gridInterpolation]

/-- The honest colouring polynomial has total degree at most `m(|H| - 1)`. -/
theorem section7GraphColorPolynomial_totalDegree_le {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) :
    (section7GraphColorPolynomial H G E omega C).totalDegree ≤ m * (H.card - 1) :=
  DHK.ReedMuller.LDE.totalDegree_gridInterpolation_le H
    (section7GraphColorTable H G E omega C)

/-- A nonzero entry of the edge table `section7EdgeTable` at `x` comes from an edge: `x` is
the pair `(E i, E j)` for some `i, j` adjacent in `G`. -/
theorem section7EdgeTable_nonzero_implies {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) (x : Fin (m + m) → H)
    (h : section7EdgeTable H G E x ≠ 0) :
    ∃ i j : Fin n, G.Adj i j ∧ x = Fin.addCases (E i) (E j) := by
  classical
  by_cases hx : ∃ p, section7GridPairEmbedding H E p = x
  · obtain ⟨⟨i, j⟩, hp⟩ := hx
    have hbool : (if G.Adj i j then 1 else 0 : F) ≠ 0 := by
      rw [← hp] at h
      simpa only [section7EdgeTable,
        (section7GridPairEmbedding H E).injective.extend_apply] using h
    have hij : G.Adj i j := by
      by_contra hnot
      simp [hnot] at hbool
    refine ⟨i, j, hij, ?_⟩
    rw [← hp, section7GridPairEmbedding_coe]
  · change Function.extend (section7GridPairEmbedding H E)
        (fun p => if G.Adj p.1 p.2 then 1 else 0) (fun _ => 0) x ≠ 0 at h
    rw [Function.extend_apply' _ _ _ hx] at h
    simp at h

/-- On the grid, the honest colouring polynomial takes only the values `1`, `omega` and
`omega²`. -/
theorem section7GraphColorPolynomial_eval_is_root {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (a : Fin m → H) :
    MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val a)
        (section7GraphColorPolynomial H G E omega C) = 1 ∨
      MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val a)
          (section7GraphColorPolynomial H G E omega C) = omega ∨
        MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val a)
            (section7GraphColorPolynomial H G E omega C) = omega ^ 2 := by
  rw [section7GraphColorPolynomial_eval_grid]
  exact section7GraphColorTable_is_root H G E omega C a

/-- For nonempty `H`, the honest colouring polynomial has total degree at most `|H| m`, the
degree bound used in Section 7. -/
theorem section7GraphColorPolynomial_totalDegree_le_card_mul {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n))
    (E : Fin n ↪ (Fin m → H)) (omega : F)
    (C : G.Coloring (Fin 3)) (hH : 1 ≤ H.card) :
    (section7GraphColorPolynomial H G E omega C).totalDegree ≤ H.card * m := by
  calc
    (section7GraphColorPolynomial H G E omega C).totalDegree ≤ m * (H.card - 1) :=
      section7GraphColorPolynomial_totalDegree_le H G E omega C
    _ ≤ m * ((H.card - 1) + 1) := by gcongr; omega
    _ = H.card * m := by rw [Nat.sub_add_cancel hH]; ring

/-- If the edge polynomial is nonzero at the grid point `(a, b)`, the honest colouring
polynomial takes different values at `a` and `b`. -/
theorem section7GraphColorPolynomial_proper_on_grid {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) {omega : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (C : G.Coloring (Fin 3)) (a b : Fin m → H)
    (hedge : MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val
      (Fin.addCases a b)) (section7EdgeIndicator H G E) ≠ 0) :
    MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val a)
        (section7GraphColorPolynomial H G E omega C) ≠
      MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val b)
        (section7GraphColorPolynomial H G E omega C) := by
  have htable : section7EdgeTable H G E (Fin.addCases a b) ≠ 0 := by
    rwa [section7EdgeIndicator, DHK.ReedMuller.LDE.eval_gridInterpolation] at hedge
  obtain ⟨i, j, hij, hab⟩ :=
    section7EdgeTable_nonzero_implies H G E (Fin.addCases a b) htable
  have ha : a = E i := by
    funext k
    have hk := congrFun hab (Fin.castAdd m k)
    simpa only [Fin.addCases_left] using hk
  have hb : b = E j := by
    funext k
    have hk := congrFun hab (Fin.natAdd m k)
    simpa only [Fin.addCases_right] using hk
  have hvalA : MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val a)
      (section7GraphColorPolynomial H G E omega C) = section7ColorValue omega (C i) := by
    rw [section7GraphColorPolynomial_eval_grid, ha]
    exact E.injective.extend_apply (fun i => section7ColorValue omega (C i))
      (fun _ => 1) i
  have hvalB : MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val b)
      (section7GraphColorPolynomial H G E omega C) = section7ColorValue omega (C j) := by
    rw [section7GraphColorPolynomial_eval_grid, hb]
    exact E.injective.extend_apply (fun i => section7ColorValue omega (C i))
      (fun _ => 1) j
  intro heq
  apply C.valid hij
  apply section7ColorValue_injective homega hone
  rw [← hvalA, heq, hvalB]

/-- A three-colourable graph has a grid three-colouring in the sense of
`Algorithm8CorrectedGridThreeColorable`: a polynomial with root values on `H^m` that differs at
the endpoints of every grid edge. -/
theorem section7_gridThreeColorable_of_graphColorable {m n : ℕ}
    (H : Finset F) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (E : Fin n ↪ (Fin m → H)) {omega : F}
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hcolorable : G.Colorable 3) :
    Algorithm8CorrectedGridThreeColorable H (section7EdgeIndicator H G E) omega := by
  obtain ⟨C⟩ := hcolorable
  refine ⟨section7GraphColorPolynomial H G E omega C, ?_, ?_⟩
  · intro a ha
    let aH : Fin m → H := fun i => ⟨a i, ha i⟩
    have hpoint : DHK.ReedMuller.LDE.GridPoint.val aH = a := by
      funext i
      rfl
    rw [← hpoint]
    exact section7GraphColorPolynomial_eval_is_root H G E omega C aH
  · intro a b ha hb hedge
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
        exact rfl
      · intro i
        simp only [DHK.ReedMuller.LDE.GridPoint.val, Fin.addCases_right]
        exact rfl
    rw [← haPoint, ← hbPoint]
    apply section7GraphColorPolynomial_proper_on_grid H G E homega hone C aH bH
    rwa [habPoint]

/-- Completeness for one graph: if `G` is three-colourable and `5|H|m ≤ D < m1^c`, some proof
is accepted by `section7CorrectedGraphVerifier` on every sample. -/
theorem exists_section7CorrectedGraphVerifier_accepts_of_graphColorable
    {m m1 c D t n : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta omega : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hn : n ≤ H.card ^ m) (G : SimpleGraph (Fin n))
    (hcolorable : G.Colorable 3)
    (hbudget : 5 * H.card * m ≤ D) (hD : D < m1 ^ c) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    ∃ pi : QueryProof (algorithm8CorrectedProofSize (F := F) m m1 c t) 1,
      ∀ s, (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
        H basis zeta hn).accepts G pi s := by
  classical
  letI : DecidableRel G.Adj := Classical.decRel _
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  let E : Fin n ↪ (Fin m → H) := section7VertexEmbedding H hn
  obtain ⟨C⟩ := hcolorable
  let chi : MvPolynomial (Fin m) F := section7GraphColorPolynomial H G E omega C
  have hchi : chi.totalDegree ≤ H.card * m := by
    dsimp only [chi]
    exact section7GraphColorPolynomial_totalDegree_le_card_mul H G E omega C
      hH.card_pos
  have hroots : ∀ a : Fin m → F, (∀ i, a i ∈ H) →
      MvPolynomial.eval a chi = 1 ∨ MvPolynomial.eval a chi = omega ∨
        MvPolynomial.eval a chi = omega ^ 2 := by
    intro a ha
    let aH : Fin m → H := fun i => ⟨a i, ha i⟩
    have hpoint : DHK.ReedMuller.LDE.GridPoint.val aH = a := by
      funext i
      rfl
    rw [← hpoint]
    exact section7GraphColorPolynomial_eval_is_root H G E omega C aH
  have hproper : ∀ a b : Fin m → F, (∀ i, a i ∈ H) → (∀ i, b i ∈ H) →
      MvPolynomial.eval (Fin.addCases a b) (section7EdgeIndicator H G E) ≠ 0 →
        MvPolynomial.eval a chi ≠ MvPolynomial.eval b chi := by
    intro a b ha hb hedge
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
        exact rfl
      · intro i
        simp only [DHK.ReedMuller.LDE.GridPoint.val, Fin.addCases_right]
        exact rfl
    rw [← haPoint, ← hbPoint]
    apply section7GraphColorPolynomial_proper_on_grid H G E homega hone C aH bH
    rwa [habPoint]
  obtain ⟨pi, hpi⟩ := exists_algorithm8CorrectedFiniteVerifier_accepts_of_coloring_data
    H hH basis hc hzeta hm1 chi (section7EdgeIndicator H G E) omega homega hone
    hchi (section7EdgeIndicator_totalDegree_le H G E) hroots
    (by
      intro a b ha hb
      by_cases hedge : MvPolynomial.eval (Fin.addCases a b)
          (section7EdgeIndicator H G E) = 0
      · exact Or.inl hedge
      · exact Or.inr (hproper a b ha hb hedge))
    hbudget hD
  refine ⟨pi, ?_⟩
  intro s
  rw [section7CorrectedGraphVerifier_accepts_iff]
  rw [section7CorrectedGraphEdgeIndicator_apply H hn G]
  apply (algorithm8CorrectedFiniteVerifier_accepts_iff H basis zeta omega
    (section7EdgeIndicator H G E) s pi).mp
  exact hpi s

/-- The corrected Section 7 graph verifier has perfect completeness when `H` is nonempty and
the honest degree bound `D` satisfies `5|H|m ≤ D < m1^c`. -/
theorem section7CorrectedGraphVerifier_completenessOne
    {m m1 c D t n : ℕ} [Fintype F] [DecidableEq F]
    [Algebra (ZMod 2) F] [CharP F 2]
    (H : Finset F) (hH : H.Nonempty)
    (basis : Module.Basis (Fin t) (ZMod 2) F) (hc : Even c)
    {zeta omega : F} (hzeta : IsPrimitiveRoot zeta (c + 1)) (hm1 : 2 ≤ m1)
    (homega : omega ^ 3 = 1) (hone : omega ≠ 1)
    (hn : n ≤ H.card ^ m)
    (hbudget : 5 * H.card * m ≤ D) (hD : D < m1 ^ c) :
    letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
      algorithm8SampleFintype m m1 c t
    (section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := c) (t := t)
      H basis zeta hn).CompletenessOne := by
  letI : Fintype (Algorithm8Sample (F := F) m m1 c t) :=
    algorithm8SampleFintype m m1 c t
  intro G hvalid
  apply exists_section7CorrectedGraphVerifier_accepts_of_graphColorable
    H hH basis hc hzeta hm1 homega hone hn G
  · exact (section7CorrectedGraphVerifier_hasValidProof_iff
      (m := m) (m1 := m1) (c := c) (t := t) H basis zeta hn G).mp hvalid
  · exact hbudget
  · exact hD

end

end
end PCP.ABSSW
