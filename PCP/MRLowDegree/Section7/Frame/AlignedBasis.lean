import PCP.MRLowDegree.Section7.Frame.Geometry

/-!
# Dimensions for aligned bases in Lemma 7.3

The direction subspace of a represented hyperplane has `F`-dimension `n+1`.
For two distinct represented directions, their intersection has dimension `n`.
This is the codimension-two shared subspace spanned by `{R₁, …, Rₙ}` in the
aligned `y`-basis of Proposition 3.2 of Moshkovitz–Raz, *Sub-constant error low degree test
of almost-linear size*, as used in the proof of Lemma 7.3.
-/
namespace PCP.MRLowDegree
section

open DHK
open PCP.Graph
open Section8.FixedCore.FlatIndexed

noncomputable section

open scoped BigOperators
open PCP.MRLowDegree.ReedMuller

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n : ℕ}

/-! ## The shared codimension-two subspace -/

omit [Fintype K] [Fintype F] in
/-- The `F`-dimension of a represented direction (a codimension-one submodule of
`F^{n+2}`) is `n + 1`. -/
theorem dir_finrank_eq (d : RepresentedHyperplaneDirection K F (n + 1)) :
    Module.finrank F
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) = n + 1 := by
  have hquot := (RepresentedHyperplaneDirection.dir
    (K := K) (F := F) (k := n + 1) d).finrank_quotient_add_finrank
  rw [RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) d] at hquot
  have hamb : Module.finrank F (ManifoldAmbient F (n + 1 + 1)) = n + 2 := by
    simp [ManifoldAmbient]
  rw [hamb] at hquot
  omega

omit [Fintype K] [Fintype F] in
/-- **Dimension of the shared subspace.**  For two distinct represented
directions `d ≠ e`, the shared subspace `dir d ⊓ dir e` has `F`-dimension `n`
(codimension two in the ambient space).  It is the span of `{R₁..Rₙ}` in the aligned basis
of Proposition 3.2. -/
theorem dir_inf_finrank_eq
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e) :
    Module.finrank F
        (↥((RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e))) = n := by
  classical
  -- `dir d ≠ dir e` from injectivity of `dir`.
  have hdir_ne :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ≠
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e := by
    intro h
    exact hde (RepresentedHyperplaneDirection.dir_injective (K := K) (F := F) (k := n + 1) h)
  -- The two directions span the ambient space (codim-one + distinct).
  have hsup :
      RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d ⊔
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e = ⊤ :=
    codim_one_sup_eq_top_of_ne _ _
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) d)
      (RepresentedHyperplaneDirection.dir_codim_one (K := K) (F := F) (k := n + 1) e)
      hdir_ne
  -- `finrank (sup) + finrank (inf) = finrank d + finrank e = 2(n+1)`.
  have hsumeq := Submodule.finrank_sup_add_finrank_inf_eq
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d)
    (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e)
  rw [hsup, dir_finrank_eq (K := K) (F := F) d, dir_finrank_eq (K := K) (F := F) e] at hsumeq
  have htop : Module.finrank F (⊤ : Submodule F (ManifoldAmbient F (n + 1 + 1))) = n + 2 := by
    rw [finrank_top]
    simp [ManifoldAmbient]
  rw [htop] at hsumeq
  omega

end

end
end PCP.MRLowDegree
