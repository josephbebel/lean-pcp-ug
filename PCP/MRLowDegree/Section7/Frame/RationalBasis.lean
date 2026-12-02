import PCP.MRLowDegree.Section7.Frame.AlignedBasis

/-!
# The aligned `y`-basis over `F`: a complement line in `d.dir`

The aligned `y`-basis construction of Proposition 3.2, used in the proof of Lemma 7.3 of
Moshkovitz–Raz (*Sub-constant error low degree test of almost-linear size*), needs, for two
distinct represented directions `d ≠ e` of `F^{n+2}`, a common basis `{R₁,…,Rₙ, A, B}`
such that

* `span_F{R₁,…,Rₙ} = d.dir ⊓ e.dir`  (the shared codim-2 subspace),
* `span_F{R₁,…,Rₙ, B} = d.dir`,  `span_F{R₁,…,Rₙ, A} = e.dir`,
* `span_F{R₁,…,Rₙ, A, B} = ⊤`.

This file proves the `F`-vector-space part: `exists_Bcompl_of_directions_distinct`
gives, for `d ≠ e`, a complement `Bcompl` of the shared subspace `d.dir ⊓ e.dir`
inside `d.dir`, of `F`-dimension `1`, using the finranks `dir_finrank_eq` and
`dir_inf_finrank_eq`.

The `K`-rational version of the decomposition, in which the blocks are base changes
of `K`-submodules, is `exists_alignedKRationalBasis` in
`PCP.MRLowDegree.Section7.Frame.ChartAlignment`.
-/

namespace PCP.MRLowDegree
section

open DHK
open PCP.Graph
open Section8.FixedCore.FlatIndexed

noncomputable section

open scoped BigOperators

variable {K F : Type*} [Field K] [Field F] [Algebra K F]
variable [Fintype K] [Fintype F]
variable {n : ℕ}

/-! ## The complement line `B` inside `d.dir`

For two distinct represented directions `d ≠ e` of `F^{n+2}`, the three submodules
`dir d ⊓ dir e` (dim `n`), `dir d` (dim `n+1`), `dir e` (dim `n+1`) admit an
`IsCompl` decomposition realizing the `{R₁..Rₙ, A, B}` normal form: a codim-2
shared subspace `Rspan := dir d ⊓ dir e`, a `B`-line complementing it inside
`dir d`, an `A`-line complementing it inside `dir e`, with the `A,B` lines jointly
complementing `Rspan` to the whole ambient space. This file constructs the `B`-line; the
`A`-line is the same construction with `d` and `e` exchanged. -/

omit [Fintype K] [Fintype F] in
/-- For distinct represented directions `d ≠ e` there is a complement line `Bcompl` of
the shared subspace `d.dir ⊓ e.dir` inside `d.dir`, of `F`-dimension `1`. -/
theorem exists_Bcompl_of_directions_distinct
    {d e : RepresentedHyperplaneDirection K F (n + 1)} (hde : d ≠ e) :
    ∃ Bcompl :
        Submodule F (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d),
      IsCompl
        (((RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e)).comap
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d).subtype) Bcompl ∧
        Module.finrank F Bcompl = 1 := by
  classical
  obtain ⟨Bcompl, hcompl⟩ := Submodule.exists_isCompl
    (((RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e)).comap
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d).subtype)
  refine ⟨Bcompl, hcompl, ?_⟩
  -- finrank Bcompl = finrank d.dir - finrank (Rspan.comap) = (n+1) - n = 1.
  have hsum := Submodule.finrank_add_eq_of_isCompl hcompl
  have hdir : Module.finrank F
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) = n + 1 :=
    dir_finrank_eq (K := K) (F := F) d
  -- The comap of `Rspan` along the inclusion `d.dir ↪ ambient` has the same finrank
  -- as `Rspan ⊓ d.dir = Rspan`, namely `n` (`Rspan ≤ d.dir`).
  have hRle :
      (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
        (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e) ≤
        RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d := inf_le_left
  have hcomap : Module.finrank F
      (((RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d) ⊓
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) e)).comap
          (RepresentedHyperplaneDirection.dir (K := K) (F := F) (k := n + 1) d).subtype) = n := by
    rw [(Submodule.comapSubtypeEquivOfLe hRle).finrank_eq]
    exact dir_inf_finrank_eq (K := K) (F := F) hde
  omega

end

end
end PCP.MRLowDegree
