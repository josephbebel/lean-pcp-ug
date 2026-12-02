import PCP.Polynomial.Arithmetization
import PCP.DFKRS.CurveExtension.Simulation

/-!
# DFKRS Lemma 5.8: one curve-extension equation

This file formalizes the single-equation case of the curve-extension representation procedure
of Lemma 5.8 of Dinur–Fischer–Kindler–Raz–Safra (DFKRS).  A finite set `S` of curve nodes is
embedded into a principal cube `H^k` of the new active domain.  The new low-degree function
(`LDF`) is the finite-grid extension of the old assignment along the polynomial curve `Γ`.  The
conjunction generated at a field point `x` consists of the old equation, with each active value
replaced by the new LDF at the corresponding node, and the curve-verifier equation at `x`.

The main results are completeness, `curveExtension_extension` (if the old equation holds for
the old LDF, every generated conjunction holds for the new one), and soundness,
`curveExtension_restriction` (if the conjunction holds at more than an `R/|F|` fraction of
field points for some LDF, the old equation holds).
-/

namespace PCP.DFKRS
section

open scoped BigOperators

noncomputable section

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-! ### The new active domain and its selected principal-cube points -/

/-- The active domain produced by a curve-extension step: dimension `k`, degree window
`[s, r]`, and all of `F^k` as parameter set. -/
def curveExtensionDomain (k s r : ℕ) (hwindow : s ≤ r) : Domain F where
  dim := k
  lowerDeg := s
  upperDeg := r
  param := Finset.univ
  lower_le_upper := hwindow
  param_nonempty := by
    exact Finset.univ_nonempty

/-- Reindex a finite node set by `Fin S.card` for the shared LDE primitive. -/
def curveExtensionGridEmbedding {S : Finset F} {k : ℕ} {H : Finset F}
    (Y : S ↪ (Fin k → H)) : Fin S.card ↪ (Fin k → H) :=
  { toFun := fun i => Y ((Finset.equivFin S).symm i)
    inj' := by
      intro i j hij
      exact (Finset.equivFin S).symm.injective (Y.injective hij) }

/-- Forget the grid-membership proofs from selected principal-cube points. -/
def curveExtensionFieldEmbedding {S : Finset F} {k : ℕ} {H : Finset F}
    (Y : S ↪ (Fin k → H)) : S ↪ (Fin k → F) :=
  { toFun := fun i j => Y i j
    inj' := by
      intro i j hij
      apply Y.injective
      funext l
      apply Subtype.ext
      exact congrFun hij l }

/-- The old LDF evaluated along the polynomial curve at a selected node. -/
def curveExtensionNodeValues {d r : ℕ}
    (S : Finset F) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) : S → F :=
  fun x => g.eval (fun j =>
    MvPolynomial.eval (fun _ : Fin 1 => (x : F)) (Γ j))

/-- The finite-grid LDF assigned to the new domain.  At the selected point
`Y i` it takes the value of the old LDF `g` at the curve point `Γ(i)`. -/
def curveExtensionLDF {S : Finset F} {d r k : ℕ} (H : Finset F)
    (Y : S ↪ (Fin k → H)) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) :
    LDF F k (k * (H.card - 1)) where
  poly := PCP.lowDegreeExtensionOfAssignment H k S.card
    (curveExtensionGridEmbedding Y)
    (fun i => curveExtensionNodeValues S g Γ ((Finset.equivFin S).symm i))
  total_degree_le := PCP.totalDegree_lowDegreeExtensionOfAssignment_le H k S.card
    (curveExtensionGridEmbedding Y)
    (fun i => curveExtensionNodeValues S g Γ ((Finset.equivFin S).symm i))

omit [Fintype F] in
/-- The new LDF takes the prescribed curve value at every selected node point. -/
theorem curveExtensionLDF_eval_node {S : Finset F} {d r k : ℕ}
    (H : Finset F) (Y : S ↪ (Fin k → H)) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F) (i : S) :
    (curveExtensionLDF H Y g Γ).eval
        (curveExtensionFieldEmbedding Y i) =
      curveExtensionNodeValues S g Γ i := by
  let e := Finset.equivFin S
  have h := PCP.eval_lowDegreeExtensionOfAssignment H k S.card
    (curveExtensionGridEmbedding Y)
    (fun j => curveExtensionNodeValues S g Γ (e.symm j)) (e i)
  have hpoint :
      DHK.ReedMuller.LDE.GridPoint.val
          (curveExtensionGridEmbedding Y (e i)) =
        curveExtensionFieldEmbedding Y i := by
    funext j
    change (Y (e.symm (e i)) j : F) = (Y i j : F)
    simp
  change MvPolynomial.eval (curveExtensionFieldEmbedding Y i)
      (curveExtensionLDF H Y g Γ).poly = curveExtensionNodeValues S g Γ i
  rw [← hpoint]
  simpa [curveExtensionLDF, curveExtensionGridEmbedding,
    curveExtensionFieldEmbedding, e] using h

/-- The new LDF is a good assignment of the curve-extension domain whenever its grid degree
`k (|H| - 1)` is at most the new lower degree. -/
theorem curveExtensionLDF_isGoodAssignment {S : Finset F} {d r k sNew : ℕ}
    (H : Finset F) (Y : S ↪ (Fin k → H)) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hdegree : k * (H.card - 1) ≤ sNew) (hwindow : sNew ≤ r) :
    (curveExtensionDomain (F := F) k sNew r hwindow).IsGoodAssignment
      (fun x => (curveExtensionLDF H Y g Γ).eval x) := by
  refine ⟨(curveExtensionLDF H Y g Γ).ofLE hdegree, ?_⟩
  intro x _hx
  rfl

/-! ### The curve interpolant and the two generated equations -/

omit [Fintype F] in
/-- The interpolation polynomial from the values read at the new-domain node
points agrees with the old LDF restricted to the curve. -/
theorem curveExtension_interpolation_eq_curve {S : Finset F} {d r D : ℕ}
    (hS : S.Nonempty) (g : LDF F d r)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hdegree : r * D ≤ S.card - 1) :
    (curveInterpolationLDF S (curveExtensionNodeValues S g Γ)).poly =
      (g.comp Γ hΓ).poly := by
  let p : LDF F 1 (S.card - 1) := (g.comp Γ hΓ).ofLE hdegree
  have hp : ∀ i : S, p.eval (fun _ : Fin 1 => (i : F)) =
      curveExtensionNodeValues S g Γ i := by
    intro i
    change (g.comp Γ hΓ).eval (fun _ : Fin 1 => (i : F)) = _
    rw [LDF.comp_eval]
    rfl
  have hu := curveInterpolationLDF_unique S hS
    (curveExtensionNodeValues S g Γ) hp
  calc
    (curveInterpolationLDF S (curveExtensionNodeValues S g Γ)).poly = p.poly := hu.symm
    _ = (g.comp Γ hΓ).poly := rfl

/-- The curve-verifier equation at `x`, written with the selected values of a
candidate new-domain LDF. -/
def curveExtensionVerifierSatisfied {S : Finset F} {d rOld k rNew : ℕ}
    (Y : S ↪ (Fin k → F)) (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (f : LDF F k rNew) (x : F) : Prop :=
  ∑ i : S, curveInterpolationCoefficient S x i *
      f.eval (Y i) =
    g.eval (fun j => MvPolynomial.eval (fun _ : Fin 1 => x) (Γ j))

/-- The old equation after replacing each active value by its selected encoded
node value. -/
def curveExtensionEncodedEquationSatisfied {S : Finset F} {k rNew m : ℕ}
    (Y : S ↪ (Fin k → F)) (activeNode : Fin m → S)
    (ψ : MvPolynomial (Fin m) F) (f : LDF F k rNew) : Prop :=
  MvPolynomial.eval
      (fun j => f.eval (Y (activeNode j))) ψ = 0

/-- One generated curve-extension conjunction: the encoded old equation and
one curve-verifier equation indexed by a field point. -/
def curveExtensionConjunctionSatisfied {S : Finset F} {d rOld k rNew m : ℕ}
    (Y : S ↪ (Fin k → F)) (activeNode : Fin m → S)
    (ψ : MvPolynomial (Fin m) F) (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (f : LDF F k rNew) (x : F) : Prop :=
  curveExtensionEncodedEquationSatisfied Y activeNode ψ f ∧
    curveExtensionVerifierSatisfied Y g Γ f x

omit [Fintype F] in
/-- If an LDF `f` takes the values `v` at the node points and the interpolant of `v` is the
restriction of `g` to the curve, then the curve-verifier equation holds at every `x`. -/
theorem curveExtension_verifier_satisfied {d rOld rNew D : ℕ}
    (S : Finset F) (v : S → F) {k : ℕ}
    (Y : S ↪ (Fin k → F)) (g : LDF F d rOld)
    (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (f : LDF F k rNew)
    (hnode : ∀ i : S, f.eval (Y i) = v i)
    (hcurve : (curveInterpolationLDF S v).poly = (g.comp Γ hΓ).poly)
    (x : F) :
    curveExtensionVerifierSatisfied Y g Γ f x := by
  unfold curveExtensionVerifierSatisfied
  calc
    ∑ i : S, curveInterpolationCoefficient S x i *
        f.eval (Y i) =
      ∑ i : S, curveInterpolationCoefficient S x i * v i := by
        apply Finset.sum_congr rfl
        intro i _hi
        rw [hnode i]
    _ = (curveInterpolationLDF S v).eval (fun _ : Fin 1 => x) := by
      symm
      exact curveInterpolationLDF_eval S v x
    _ = (g.comp Γ hΓ).eval (fun _ : Fin 1 => x) := by
      change MvPolynomial.eval (fun _ : Fin 1 => x)
          (curveInterpolationLDF S v).poly =
        MvPolynomial.eval (fun _ : Fin 1 => x) (g.comp Γ hΓ).poly
      rw [hcurve]
    _ = g.eval (fun j => MvPolynomial.eval (fun _ : Fin 1 => x) (Γ j)) := by
      rw [LDF.comp_eval]

omit [Fintype F] in
/-- Under the same hypotheses, with `Γ` passing through `activePoint j` at the node
`activeNode j`, the old equation `ψ(g(activePoint)) = 0` holds if and only if the encoded
equation holds for `f`. -/
theorem curveExtension_encodedEquation_iff {S : Finset F}
    {d rOld rNew D m k : ℕ} (v : S → F)
    (Y : S ↪ (Fin k → F)) (activeNode : Fin m → S)
    (activePoint : Fin m → (Fin d → F))
    (g : LDF F d rOld) (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hcurve : (curveInterpolationLDF S v).poly = (g.comp Γ hΓ).poly)
    (hΓnode : ∀ j i,
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F)) (Γ i) =
        activePoint j i)
    (ψ : MvPolynomial (Fin m) F) (f : LDF F k rNew)
    (hnode : ∀ i : S, f.eval (Y i) = v i) :
    (MvPolynomial.eval (fun j => g.eval (activePoint j)) ψ = 0) ↔
      curveExtensionEncodedEquationSatisfied Y activeNode ψ f := by
  have hsim := curveEquation_simulation S v g Γ hΓ hcurve
    activeNode activePoint hΓnode ψ
  have hf :
      (fun j => f.eval (Y (activeNode j))) =
        (fun j => v (activeNode j)) := by
    funext j
    exact hnode (activeNode j)
  change (MvPolynomial.eval (fun j => g.eval (activePoint j)) ψ = 0) ↔
    MvPolynomial.eval
      (fun j => f.eval (Y (activeNode j))) ψ = 0
  rw [hf, hsim]

/-! ### Extension and restriction of the generated conjunction family -/

omit [Fintype F] in
/-- **Completeness of the curve extension (Lemma 5.8).**  If `S` is nonempty, the curve
restriction `g ∘ Γ` has degree `r D ≤ |S| - 1`, `Γ` passes through the active points at the
active nodes, and the old equation `ψ(g(activePoint)) = 0` holds, then the new LDF satisfies
every generated conjunction. -/
theorem curveExtension_extension {S : Finset F} {d r D k sNew rNew m : ℕ}
    (hS : S.Nonempty) (H : Finset F) (Y : S ↪ (Fin k → H))
    (g : LDF F d r) (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (hdegree : r * D ≤ S.card - 1)
    (activeNode : Fin m → S) (activePoint : Fin m → (Fin d → F))
    (hΓnode : ∀ j i,
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F)) (Γ i) =
        activePoint j i)
    (ψ : MvPolynomial (Fin m) F)
    (hψ : MvPolynomial.eval (fun j => g.eval (activePoint j)) ψ = 0)
    (hnewWindow : sNew ≤ rNew)
    (hgrid : k * (H.card - 1) ≤ sNew) :
    ∀ x : F,
      curveExtensionConjunctionSatisfied (curveExtensionFieldEmbedding Y)
        activeNode ψ g Γ
        ((curveExtensionLDF H Y g Γ).ofLE (hgrid.trans hnewWindow)) x := by
  let v := curveExtensionNodeValues S g Γ
  have hcurve := curveExtension_interpolation_eq_curve hS g Γ hΓ hdegree
  have hnode : ∀ i : S,
      (curveExtensionLDF H Y g Γ).eval
          (curveExtensionFieldEmbedding Y i) = v i := by
    intro i
    exact curveExtensionLDF_eval_node H Y g Γ i
  have hnode' : ∀ i : S,
      ((curveExtensionLDF H Y g Γ).ofLE (hgrid.trans hnewWindow)).eval
          (curveExtensionFieldEmbedding Y i) = v i := by
    intro i
    exact hnode i
  intro x
  refine ⟨?_, ?_⟩
  · exact (curveExtension_encodedEquation_iff v (curveExtensionFieldEmbedding Y)
      activeNode activePoint g Γ hΓ hcurve hΓnode ψ
      ((curveExtensionLDF H Y g Γ).ofLE (hgrid.trans hnewWindow)) hnode').mp hψ
  · exact curveExtension_verifier_satisfied S v
      (curveExtensionFieldEmbedding Y) g Γ hΓ
      ((curveExtensionLDF H Y g Γ).ofLE (hgrid.trans hnewWindow)) hnode' hcurve x

/-- **Soundness of the curve extension (Lemma 5.8).**  If an LDF `f` on the new domain
satisfies the generated conjunction at a fraction `δ > R/|F|` of the field points, where `R`
bounds both `|S| - 1` and the degree `r D` of `g ∘ Γ`, then the old equation
`ψ(g(activePoint)) = 0` holds.  The curve-verifier equations force the interpolant of `f` on
the nodes to equal `g ∘ Γ` (two distinct polynomials of degree `≤ R` agree on at most an
`R/|F|` fraction), and then one satisfied encoded equation gives the old one. -/
theorem curveExtension_restriction {S : Finset F} {d r D k rNew R m : ℕ}
    (Y : S ↪ (Fin k → F))
    (g : LDF F d r) (Γ : Fin d → MvPolynomial (Fin 1) F)
    (hΓ : ∀ i, (Γ i).totalDegree ≤ D)
    (activeNode : Fin m → S) (activePoint : Fin m → (Fin d → F))
    (hΓnode : ∀ j i,
      MvPolynomial.eval (fun _ : Fin 1 => (activeNode j : F)) (Γ i) =
        activePoint j i)
    (ψ : MvPolynomial (Fin m) F) (f : LDF F k rNew)
    (hinterp : S.card - 1 ≤ R) (hcomp : r * D ≤ R)
    {δ : ℝ} (hδ : 0 < δ) (hthreshold : (R : ℝ) / (Fintype.card F : ℝ) < δ)
    (hconj : δ ≤ Probability.eventProb (fun x : F =>
      curveExtensionConjunctionSatisfied Y activeNode ψ g Γ f x)) :
    MvPolynomial.eval (fun j => g.eval (activePoint j)) ψ = 0 := by
  let v : S → F := fun i => f.eval (Y i)
  let interp : LDF F 1 (S.card - 1) := curveInterpolationLDF S v
  let comp : LDF F 1 (r * D) := g.comp Γ hΓ
  have hevent :
      (fun x : F => curveExtensionVerifierSatisfied Y g Γ f x) =
        (fun x : F => curveVerifierEvent
          (LDF.ofLE hinterp interp) (LDF.ofLE hcomp comp) x) := by
    funext x
    apply propext
    change
      (∑ i : S, curveInterpolationCoefficient S x i * f.eval (Y i) =
          g.eval (fun j => MvPolynomial.eval (fun _ : Fin 1 => x) (Γ j))) ↔
        (curveInterpolationLDF S v).eval (fun _ : Fin 1 => x) =
          (g.comp Γ hΓ).eval (fun _ : Fin 1 => x)
    rw [curveInterpolationLDF_eval, LDF.comp_eval]
  have hcurveProb0 : δ ≤ Probability.eventProb (fun x : F =>
      curveExtensionVerifierSatisfied Y g Γ f x) := by
    exact hconj.trans (Probability.eventProb_mono (fun x hx => hx.2))
  have hcurveProb : δ ≤ Probability.eventProb (curveVerifierEvent
      (LDF.ofLE hinterp interp) (LDF.ofLE hcomp comp)) := by
    have h := hcurveProb0
    rw [hevent] at h
    exact h
  have hpoly : interp.poly = comp.poly := by
    by_contra hne
    have hne' : (LDF.ofLE hinterp interp).poly ≠
        (LDF.ofLE hcomp comp).poly := by
      intro heq
      apply hne
      exact heq
    have hdis := LDF.disagree_fraction (p := LDF.ofLE hinterp interp)
      (q := LDF.ofLE hcomp comp) hne'
    have hdis' : Probability.eventProb (curveVerifierEvent
        (LDF.ofLE hinterp interp) (LDF.ofLE hcomp comp)) ≤
        (R : ℝ) / (Fintype.card F : ℝ) := by
      calc
        Probability.eventProb (curveVerifierEvent
            (LDF.ofLE hinterp interp) (LDF.ofLE hcomp comp)) =
            Probability.eventProb (fun z : Fin 1 → F =>
              (LDF.ofLE hinterp interp).eval z =
                (LDF.ofLE hcomp comp).eval z) := by
              symm
              exact curveVerifierEvent_equiv
                (LDF.ofLE hinterp interp) (LDF.ofLE hcomp comp)
        _ ≤ (R : ℝ) / (Fintype.card F : ℝ) := hdis
    linarith
  have hpos : 0 < Probability.eventProb (fun x : F =>
      curveExtensionConjunctionSatisfied Y activeNode ψ g Γ f x) :=
    lt_of_lt_of_le hδ hconj
  have hex : ∃ x : F,
      curveExtensionConjunctionSatisfied Y activeNode ψ g Γ f x := by
    by_contra hnone
    have hfalse :
        (fun x : F => curveExtensionConjunctionSatisfied Y activeNode ψ g Γ f x) =
          (fun _ : F => False) := by
      funext x
      apply propext
      constructor
      · intro hx
        exact False.elim (hnone ⟨x, hx⟩)
      · intro hx
        exact False.elim hx
    rw [hfalse, Probability.eventProb_false] at hpos
    linarith
  obtain ⟨x, hx⟩ := hex
  have hnode : ∀ i : S,
      f.eval (Y i) = v i := by
    intro i
    rfl
  have hencoded := curveExtension_encodedEquation_iff v Y activeNode activePoint g Γ
    hΓ hpoly hΓnode ψ f hnode
  exact hencoded.mpr hx.1

end
end
end PCP.DFKRS
