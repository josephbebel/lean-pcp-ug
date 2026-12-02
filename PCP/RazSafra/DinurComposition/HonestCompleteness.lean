import PCP.RazSafra.LowDegreeTest
import PCP.Polynomial.Arithmetization

/-!
# Completeness of the Raz–Safra plane-consistency table

Completeness for the plane-vs-plane test of Raz–Safra (RS97, "A Sub-Constant Error-Probability
Low-Degree Test"). Given a satisfiable circuit `C`, this file constructs a consistency table
`T : RS97PlaneSet F d → MvPolynomial (Fin 2) F` and proves that it is completely consistent:
every plane's table entry is the restriction of one global low-degree polynomial `Q`.

`Q` is the low-degree extension of a satisfying assignment of `C.toQSystem`, given by
`PCP.exists_lowDegreePolynomial_of_circuit_satisfiable`. The main theorem also ties the table
entries of `T`, not only `Q`, to that satisfying assignment `a`: for every arithmetized position
`i`, some plane `P` and some in-plane parameter `st` recover `a i` exactly from `T P`. Complete
consistency alone carries no information about `C`, since the zero polynomial also gives a
completely consistent table.

## Contents

* `standardAffPlaneThrough`/`standardPlaneThrough`: for `2 ≤ d`, an independent (`Indep`)
  affine-plane chart through a given point `x`, spanned by the first two standard basis
  directions, and the corresponding element of `RS97PlaneSet F d`.
* `honestPlaneSetTable`: the table obtained by restricting a fixed ambient polynomial `G` to
  every plane's chosen chart (`fun P => restrictToPlanePolynomial G P.chart`).
* `honestPlaneSetTable_restrictsTo`: every plane's entry is the restriction of `G`.
* `honestPlaneSetTable_isGloballyConsistentAtLeast_one`: complete (`γ = 1`) global consistency
  `IsGloballyConsistentAtLeast (honestPlaneSetTable G) (RS97Encoding F d r) restrictsTo 1`,
  witnessed by the constant labelling `A := fun _ => ⟨G, hG⟩`.
* `exists_honestPlaneSetTable_of_circuit_satisfiable`, the main theorem: for a satisfiable
  circuit `C`, there are an arithmetization embedding `E`, a polynomial `Q`, a satisfying
  assignment `a`, complete global consistency of `T := honestPlaneSetTable Q`, and, for every
  position `i`, a plane and parameter at which `T` recovers `a i`.

This is the completeness half of a PCP construction; no soundness result of RS97 is used.
-/

namespace PCP.RazSafra
section

open scoped BigOperators
open MvPolynomial

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ## An honest plane table from a fixed global polynomial -/

omit [Fintype F] [DecidableEq F] in
/--
The restrictions of one ambient polynomial `G` to two plane charts `p`, `q` agree on the
intersection of the planes, since both are `G` evaluated at the shared ambient point. No
independence hypothesis on the charts is needed.
-/
theorem planesAgreeOnInter_restrictToPlanePolynomial_self {d : ℕ}
    (G : MvPolynomial (Fin d) F) (p q : AffPlane F d) :
    planesAgreeOnInter (restrictToPlanePolynomial G p) (restrictToPlanePolynomial G q) p q := by
  intro x st su hst hsu
  rw [eval_restrictToPlanePolynomial G p st, hst, ← hsu,
    eval_restrictToPlanePolynomial G q su]

/-- The honest plane table of a global polynomial `G`: each plane of `RS97PlaneSet F d` is
mapped to the restriction of `G` to the plane's chosen chart. -/
noncomputable def honestPlaneSetTable {d : ℕ} (G : MvPolynomial (Fin d) F) :
    RS97PlaneSet F d → MvPolynomial (Fin 2) F :=
  fun P => restrictToPlanePolynomial G (P.chart : AffPlane F d)

/-- The honest table has total degree `≤ r` whenever the global polynomial
does: restriction never increases total degree. -/
theorem honestPlaneSetTable_degree_le {d r : ℕ}
    (G : MvPolynomial (Fin d) F) (hG : G.totalDegree ≤ r) :
    RS97PlaneSetTableDegreeLE (honestPlaneSetTable G) r := by
  intro P
  exact (restrictToPlanePolynomial_totalDegree_le G _).trans hG

/-- Every plane's honest table entry is exactly the restriction of the same
degree-bounded encoding `⟨G, hG⟩`. -/
theorem honestPlaneSetTable_restrictsTo {d r : ℕ}
    (G : MvPolynomial (Fin d) F) (hG : G.totalDegree ≤ r) (P : RS97PlaneSet F d) :
    P.restrictsTo (honestPlaneSetTable G) ⟨G, hG⟩ := by
  intro st
  exact (eval_restrictToPlanePolynomial G (P.chart : AffPlane F d) st).symm

/-- Every pair of planes satisfies the consistency-graph edge relation for the honest table
(equal, parallel, or agreeing on the intersection line). -/
theorem rs97PlaneSetGraphEdge_honestPlaneSetTable {d : ℕ}
    (G : MvPolynomial (Fin d) F) (P Q : RS97PlaneSet F d) :
    rs97PlaneSetGraphEdge (honestPlaneSetTable G) P Q := by
  classical
  unfold rs97PlaneSetGraphEdge
  by_cases hPQ : P = Q
  · exact Or.inl hPQ
  · by_cases hint : (P.chart : AffPlane F d).intersectByLine (Q.chart : AffPlane F d)
    · obtain ⟨ℓ, hline⟩ := hint
      exact Or.inr (Or.inr ⟨ℓ, hline,
        planesAgreeOnInter_restrictToPlanePolynomial_self G _ _⟩)
    · exact Or.inr (Or.inl hint)

/-! ## A concrete plane through any given point (needs `2 ≤ d`) -/

/-- The raw affine-plane chart through `x`, using the first two standard basis
directions. It is independent (hence a valid `RS97Plane` chart) whenever
`2 ≤ d`; see `standardAffPlaneThrough_indep`. -/
def standardAffPlaneThrough {d : ℕ} (_hd : 2 ≤ d) (x : Fin d → F) : AffPlane F d where
  base := x
  dir1 := Pi.single (⟨0, by omega⟩ : Fin d) (1 : F)
  dir2 := Pi.single (⟨1, by omega⟩ : Fin d) (1 : F)

omit [Fintype F] [DecidableEq F] in
/-- The two standard directions used by `standardAffPlaneThrough` are linearly
independent whenever `2 ≤ d`, so the chart is an independent (`Indep`) plane. -/
theorem standardAffPlaneThrough_indep {d : ℕ} (hd : 2 ≤ d) (x : Fin d → F) :
    (standardAffPlaneThrough hd x).Indep := by
  classical
  have hne : (⟨0, by omega⟩ : Fin d) ≠ (⟨1, by omega⟩ : Fin d) := by
    simp [Fin.ext_iff]
  intro a b h
  have h0 := h ⟨0, by omega⟩
  have h1 := h ⟨1, by omega⟩
  simp only [standardAffPlaneThrough, Pi.single_eq_same, Pi.single_eq_of_ne hne,
    Pi.single_eq_of_ne (Ne.symm hne), mul_one, mul_zero, add_zero, zero_add] at h0 h1
  exact ⟨h0, h1⟩

/-- The plane of `RS97PlaneSet F d` through the point `x` spanned by the first two standard
basis directions, for `2 ≤ d`. -/
def standardPlaneThrough {d : ℕ} (hd : 2 ≤ d) (x : Fin d → F) : RS97PlaneSet F d :=
  ⟨(standardAffPlaneThrough hd x).points,
    ⟨⟨standardAffPlaneThrough hd x, standardAffPlaneThrough_indep hd x⟩, rfl⟩⟩

/-- The base point `x` lies on the chosen chart of `standardPlaneThrough hd x`, whose point set
is that of `standardAffPlaneThrough hd x`. -/
theorem mem_chart_points_standardPlaneThrough {d : ℕ} (hd : 2 ≤ d) (x : Fin d → F) :
    x ∈ ((standardPlaneThrough hd x).chart : AffPlane F d).points := by
  rw [RS97PlaneSet.chart_points]
  show x ∈ (standardAffPlaneThrough hd x).points
  refine (AffPlane.mem_points _ x).mpr ⟨0, ?_⟩
  funext i
  simp [AffPlane.pointAt, standardAffPlaneThrough]

/-- **Decoding fact.** For `2 ≤ d`, the honest table entry at the standard
plane through `x`, evaluated at the appropriate in-plane parameter, recovers
`G`'s value at `x` exactly. -/
theorem exists_param_eval_honestPlaneSetTable_eq {d : ℕ} (hd : 2 ≤ d)
    (G : MvPolynomial (Fin d) F) (x : Fin d → F) :
    ∃ st : Fin 2 → F,
      MvPolynomial.eval st (honestPlaneSetTable G (standardPlaneThrough hd x)) =
        MvPolynomial.eval x G := by
  obtain ⟨st, hst⟩ := (AffPlane.mem_points _ x).mp (mem_chart_points_standardPlaneThrough hd x)
  refine ⟨st, ?_⟩
  unfold honestPlaneSetTable
  rw [eval_restrictToPlanePolynomial, hst]

/-! ## Complete (`γ = 1`) consistency of the honest table -/

/--
**Complete pairwise consistency of the honest table.** For `2 ≤ d`, the honest table is
pairwise consistent with probability `1`: every pair of plane entries satisfies the
consistency-graph edge relation, since both entries are restrictions of the same global
polynomial `G`.
-/
theorem isPairwiseConsistentAtLeast_honestPlaneSetTable_one {d : ℕ}
    (hd : 2 ≤ d) (G : MvPolynomial (Fin d) F) :
    IsPairwiseConsistentAtLeast (rs97PlaneSetIncidenceStructure (F := F) (d := d))
      (rs97PlaneSetTaggedAgreeLine (F := F) (d := d))
      (rs97PlaneSetTaggedTable (honestPlaneSetTable G)) 1 := by
  classical
  have hne : Nonempty (RS97PlaneSet F d) := ⟨standardPlaneThrough hd 0⟩
  have hc : (Fintype.card (RS97PlaneSet F d) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := RS97PlaneSet F d)).ne'
  unfold IsPairwiseConsistentAtLeast
  rw [rs97PlaneSetTagged_consistencyGraph_eq_rs97PlaneSetGraphEdge]
  unfold edgeProb
  have hfilter :
      (Finset.univ.filter (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        rs97PlaneSetGraphEdge (honestPlaneSetTable G) pq.1 pq.2)) = Finset.univ := by
    ext pq
    simpa using rs97PlaneSetGraphEdge_honestPlaneSetTable G pq.1 pq.2
  rw [hfilter, Finset.card_univ, Fintype.card_prod]
  have hgoal :
      ((Fintype.card (RS97PlaneSet F d) * Fintype.card (RS97PlaneSet F d) : ℕ) : ℝ) /
        (Fintype.card (RS97PlaneSet F d) : ℝ) ^ 2 = 1 := by
    push_cast
    rw [pow_two, div_self (mul_ne_zero hc hc)]
  exact le_of_eq hgoal.symm

/--
**Complete global consistency of the honest table.** For `2 ≤ d` and `G.totalDegree ≤ r`, the
constant labelling `A := fun _ => ⟨G, hG⟩` witnesses `IsGloballyConsistentAtLeast` at `γ = 1`:
every plane's label restricts to its table entry, and every pair of planes receives the same
label.
-/
theorem honestPlaneSetTable_isGloballyConsistentAtLeast_one {d r : ℕ}
    (hd : 2 ≤ d) (G : MvPolynomial (Fin d) F) (hG : G.totalDegree ≤ r) :
    IsGloballyConsistentAtLeast (honestPlaneSetTable G) (RS97Encoding F d r)
      (fun P g => P.restrictsTo (honestPlaneSetTable G) g) 1 := by
  classical
  have hne : Nonempty (RS97PlaneSet F d) := ⟨standardPlaneThrough hd 0⟩
  have hc : (Fintype.card (RS97PlaneSet F d) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α := RS97PlaneSet F d)).ne'
  refine ⟨fun _ => ⟨G, hG⟩, fun P => honestPlaneSetTable_restrictsTo G hG P, ?_⟩
  have hfilter :
      (Finset.univ.filter (fun pq : RS97PlaneSet F d × RS97PlaneSet F d =>
        (⟨G, hG⟩ : RS97Encoding F d r) = ⟨G, hG⟩)) = Finset.univ := by
    ext pq; simp
  rw [hfilter, Finset.card_univ, Fintype.card_prod]
  have hgoal :
      ((Fintype.card (RS97PlaneSet F d) * Fintype.card (RS97PlaneSet F d) : ℕ) : ℝ) /
        (Fintype.card (RS97PlaneSet F d) : ℝ) ^ 2 = 1 := by
    push_cast
    rw [pow_two, div_self (mul_ne_zero hc hc)]
  exact le_of_eq hgoal.symm

/-! ## Honest-prover completeness from a satisfiable circuit -/

/--
**Completeness of the RS97 plane-consistency table, from a satisfiable circuit.**

Let `C` be a satisfiable circuit (`Circuit.Satisfiable`), `H`, `m` a grid and dimension with
`2 * C.m ≤ H.card ^ m` (room for the `2 * C.m` arithmetized positions), and `2 ≤ m`. Then there
are an injective embedding `E` of arithmetized positions into grid points, a polynomial `Q` of
total degree `≤ m * (H.card - 1)`, and an assignment `a` satisfying `C.toQSystem`, such that:

* `Q` takes the value `a i` at every grid point `E i`;
* the honest table `T := honestPlaneSetTable Q` is completely (`γ = 1`) globally consistent;
* for every arithmetized position `i`, some plane and in-plane parameter of `T` recover `a i`
  exactly.

The last conjunct ties the table entries of `T` to the witness `a`; the zero polynomial would
satisfy the consistency conjunct whether or not `C` is satisfiable.
-/
theorem exists_honestPlaneSetTable_of_circuit_satisfiable
    {p n : ℕ} [Fact p.Prime] (C : Circuit n) (hsat : C.Satisfiable)
    (H : Finset (ZMod p)) (m : ℕ) (hgrid : 2 * C.m ≤ H.card ^ m) (hm2 : 2 ≤ m) :
    ∃ (E : Fin (2 * C.m) ↪ (Fin m → H)) (Q : MvPolynomial (Fin m) (ZMod p))
      (a : Fin (2 * C.m) → ZMod p) (_hQdeg : Q.totalDegree ≤ m * (H.card - 1)),
      (C.toQSystem (p := p)).fullySat a ∧
      (∀ i, MvPolynomial.eval (DHK.ReedMuller.LDE.GridPoint.val (E i)) Q = a i) ∧
      IsGloballyConsistentAtLeast (honestPlaneSetTable Q)
        (RS97Encoding (ZMod p) m (m * (H.card - 1)))
        (fun P g => P.restrictsTo (honestPlaneSetTable Q) g) 1 ∧
      (∀ i : Fin (2 * C.m), ∃ (P : RS97PlaneSet (ZMod p) m) (st : Fin 2 → ZMod p),
        MvPolynomial.eval st (honestPlaneSetTable Q P) = a i) := by
  obtain ⟨E, Q, a, hsatQ, hQdeg, hQeval⟩ :=
    exists_lowDegreePolynomial_of_circuit_satisfiable C hsat H m hgrid
  refine ⟨E, Q, a, hQdeg, hsatQ, hQeval,
    honestPlaneSetTable_isGloballyConsistentAtLeast_one hm2 Q hQdeg, ?_⟩
  intro i
  obtain ⟨st, hst⟩ :=
    exists_param_eval_honestPlaneSetTable_eq hm2 Q (DHK.ReedMuller.LDE.GridPoint.val (E i))
  exact ⟨standardPlaneThrough hm2 (DHK.ReedMuller.LDE.GridPoint.val (E i)), st,
    hst.trans (hQeval i)⟩

end

end
end PCP.RazSafra
