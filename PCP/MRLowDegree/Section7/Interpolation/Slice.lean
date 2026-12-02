import PCP.MRLowDegree.Section7.Interpolation.Basic

/-!
# Polynomial-valued slice interpolation for large cliques

Lemma 7.3 of Moshkovitz–Raz (MR), *Sub-constant error low degree test of almost-linear size*,
constructs a global polynomial by interpolating local hyperplane polynomials in one transverse
coordinate. The first propagation step is univariate: for every fixed transverse fiber, the
interpolant and the target local polynomial are univariate polynomials of degree `≤ d` that
agree on the `d + 1` selected slices, hence agree everywhere.

This file proves that algebraic step; no geometry is involved.
-/

namespace PCP.MRLowDegree
section

noncomputable section

/--
For each transverse fiber `b`, interpolate the values supplied by the selected
parallel slices as a univariate polynomial in the slice coordinate.
-/
def sliceInterpolantSection
    {K ι β : Type*} [Field K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (values : ι → β → K) (b : β) : Polynomial K :=
  Lagrange.interpolate nodes coord (fun i => values i b)

/-- The slice interpolant has the prescribed value at each selected node. -/
theorem sliceInterpolantSection_eval_of_mem
    {K ι β : Type*} [Field K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → β → K)
    (hcoord : Set.InjOn coord nodes) {i : ι} (hi : i ∈ nodes) (b : β) :
    Polynomial.eval (coord i)
        (sliceInterpolantSection nodes coord values b) =
      values i b := by
  exact lagrangeInterpolate_eval_of_mem nodes coord (fun i => values i b)
    hcoord hi

/--
For `d + 1` selected slices, each fiberwise interpolant has univariate degree
at most `d`.
-/
theorem sliceInterpolantSection_natDegree_le_of_card_eq_succ
    {K ι β : Type*} [Field K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → β → K)
    {d : ℕ} (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1)
    (b : β) :
    (sliceInterpolantSection nodes coord values b).natDegree ≤ d := by
  exact lagrangeInterpolate_natDegree_le_of_card_eq_succ
    nodes coord (fun i => values i b) hcoord hcard

/--
MR Lemma 7.3 first propagation step in algebraic form. Let `nodes` have `d + 1` elements with
injective coordinates. If, for every transverse fiber `b`, a target polynomial of degree `≤ d`
takes the prescribed values at the `d + 1` selected slice coordinates, then the fiberwise
interpolant agrees with the target at every slice coordinate.
-/
theorem sliceInterpolantSection_eq_target_on_all_of_eq_at_nodes
    {K ι β : Type*} [Field K] [Fintype K] [DecidableEq K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K) (values : ι → β → K)
    (target : β → Polynomial K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1)
    (htarget_deg : ∀ b : β, (target b).natDegree ≤ d)
    (hagree :
      ∀ (b : β) (i : ι), i ∈ nodes →
        values i b = Polynomial.eval (coord i) (target b)) :
    ∀ (b : β) (x : K),
      Polynomial.eval x (sliceInterpolantSection nodes coord values b) =
        Polynomial.eval x (target b) := by
  intro b x
  apply polynomial_eval_eq_of_natDegree_le_of_eq_on_finset
    (p := sliceInterpolantSection nodes coord values b)
    (q := target b)
    (S := nodes.image coord)
    (d := d)
  · exact sliceInterpolantSection_natDegree_le_of_card_eq_succ
      nodes coord values hcoord hcard b
  · exact htarget_deg b
  · rw [Finset.card_image_of_injOn hcoord, hcard]
    exact Nat.lt_succ_self d
  · intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
    rw [sliceInterpolantSection_eval_of_mem nodes coord values hcoord hi b]
    exact hagree b i hi

/--
`sliceInterpolantSection_eq_target_on_all_of_eq_at_nodes` in the notation of MR Lemma 7.3: the
interpolant of the first-family slice values agrees everywhere with every transverse section of
degree `≤ d` that matches those values at the selected slices.
-/
theorem interpolated_parallel_family_agrees_with_transverse_sections
    {K ι β : Type*} [Field K] [Fintype K] [DecidableEq K] [DecidableEq ι]
    (nodes : Finset ι) (coord : ι → K)
    (firstFamilyValues : ι → β → K)
    (transverseSection : β → Polynomial K) {d : ℕ}
    (hcoord : Set.InjOn coord nodes) (hcard : nodes.card = d + 1)
    (htransverse_deg : ∀ b : β, (transverseSection b).natDegree ≤ d)
    (hclique_agreement :
      ∀ (b : β) (i : ι), i ∈ nodes →
        firstFamilyValues i b =
          Polynomial.eval (coord i) (transverseSection b)) :
    ∀ (b : β) (x : K),
      Polynomial.eval x
          (sliceInterpolantSection nodes coord firstFamilyValues b) =
        Polynomial.eval x (transverseSection b) :=
  sliceInterpolantSection_eq_target_on_all_of_eq_at_nodes
    nodes coord firstFamilyValues transverseSection
    hcoord hcard htransverse_deg hclique_agreement

end

end
end PCP.MRLowDegree
