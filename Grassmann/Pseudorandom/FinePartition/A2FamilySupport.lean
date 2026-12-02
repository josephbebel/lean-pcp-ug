import Grassmann.Pseudorandom.FinePartition.A2BlockSupport

/-!
# The Lemma A.2 family-preservation law (TR18-006 §5.5 Step 1)

Lemma A.2 of Khot–Minzer–Safra, *Pseudorandom sets in Grassmann graph have near-perfect
expansion* (ECCC TR18-006), gives the seven blocks A₁, …, A₇ of basis (19) in the `a`, `y`, `z`
variables; "A2" in Lean names refers to that lemma.
`FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv`, its coordinate change, is

```text
a2ClearingShear ≫ threeWayCoordinateEquiv ≫ domLCongr threeWayIndexEquiv
```

and all three factors are family preserving:

* `a2ClearingShear` is the identity: §5.5 Step 1 absorbs
  `(v,p,u)` into the `y` pivots, `(v,q,w)` into the `z` pivots, `u` into the
  `p` pivots and `w` into the `q` pivots, and nothing into the `a` pivots,
  so the fourth block A₄ keeps its `σ(y_{Φ₁,Φ₅})` tail
  (`a2DisplayedCoordinateEquiv_block4`) rather than absorbing it;
* `threeWayCoordinateEquiv` is block diagonal: it applies the `a`-basis, the
  `y`-basis and the `z`-basis separately
  (`threeWayCoordinateEquiv_apply`);
* `threeWayIndexEquiv` is a pure index reassociation.

Hence the Lemma A.2 coordinate change preserves support in each complete
`a`, `y` or `z` family.  This law alone does not establish transport for the
equation-(26) `M1Block`, `M2Block` and `M3Block` predicates (the form-(18) variables read by
`M₁`, `M₂`, `M₃`), which distinguish sub-blocks within those families.
-/

noncomputable section

namespace Grassmann.Pseudorandom


open Boolean
open Grassmann.Pseudorandom.Fourier.NormalForm

variable {i l : ℕ} (A : Fin 4 → FullRowRankMap (Fin i) (Fin l))
  (hnormal : ∀ s : Fin 4, (A s).rowSpace ≤ FullRowRankMap.otherThreeRowSpaceSpan A s)
  {U : Submodule F2 (NormalForm.BlockCount.FirstThreeQuotientAmbient A)}
  {hPairDis :
    Disjoint
      (NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 0 ⊔
        NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 1) U}
  (hUsup :
    NormalForm.Assembly.generatedFactorFirstThreeForm18Core A ⊔ U =
      NormalForm.Assembly.generatedFactorFirstThreeTripleQuotientRowSpace A 2)

/-- Coordinatewise evaluation of the Lemma A.2 displayed coordinate change: read the
`a`, `y` and `z` bases separately and rename the index. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_apply_coord
    (S : FinePartition.SevenBlockData A hPairDis)
    (a : NormalForm.BlockCount.AIndex U →₀ F2)
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2)
    (c : CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) :
    S.a2DisplayedCoordinateEquiv A hnormal hUsup ((a, y), z) c =
      (((S.aCoordinateBasis A hnormal hUsup).repr a).sumElim
            ((S.yCoordinateBasis A hnormal hUsup).repr y)).sumElim
          ((S.zCoordinateBasis A hnormal hUsup).repr z)
        (S.threeWayIndexEquiv.symm c) := by
  rw [FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv,
    LinearEquiv.trans_apply, S.a2ClearingShear_apply_self A hnormal hUsup,
    LinearEquiv.trans_apply, S.threeWayCoordinateEquiv_apply A hnormal hUsup,
    Finsupp.domLCongr_apply, Finsupp.domCongr_apply, Finsupp.equivMapDomain_apply]

/-- The `a` family of the Lemma A.2 displayed index. -/
def FinePartition.SevenBlockData.a2AFamily
    (S : FinePartition.SevenBlockData A hPairDis) :
    Set (CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) :=
  Set.range fun k => S.threeWayIndexEquiv (Sum.inl (Sum.inl k))

/-- The `y` family of the Lemma A.2 displayed index. -/
def FinePartition.SevenBlockData.a2YFamily
    (S : FinePartition.SevenBlockData A hPairDis) :
    Set (CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) :=
  Set.range fun k => S.threeWayIndexEquiv (Sum.inl (Sum.inr k))

/-- The `z` family of the Lemma A.2 displayed index. -/
def FinePartition.SevenBlockData.a2ZFamily
    (S : FinePartition.SevenBlockData A hPairDis) :
    Set (CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7) :=
  Set.range fun k => S.threeWayIndexEquiv (Sum.inr k)

/-- **Lemma A.2 block law, `a` half.**  A pure `a` coefficient vector is read entirely
on the `a` family of the displayed index. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_pureA_support
    (S : FinePartition.SevenBlockData A hPairDis)
    (a : NormalForm.BlockCount.AIndex U →₀ F2) :
    ↑(S.a2DisplayedCoordinateEquiv A hnormal hUsup ((a, 0), 0)).support ⊆
      S.a2AFamily A := by
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hc
  rw [S.a2DisplayedCoordinateEquiv_apply_coord A hnormal hUsup] at hc
  rcases hsplit : S.threeWayIndexEquiv.symm c with (k | k) | k
  · exact ⟨k, by
      show S.threeWayIndexEquiv (Sum.inl (Sum.inl k)) = c
      rw [← hsplit, Equiv.apply_symm_apply]⟩
  · exact absurd (by rw [hsplit]; simp) hc
  · exact absurd (by rw [hsplit]; simp) hc

/-- **Lemma A.2 block law, `y` half.**  A pure `y` coefficient vector is read entirely on the
`y` family of the displayed index. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_pureY_support
    (S : FinePartition.SevenBlockData A hPairDis)
    (y : NormalForm.BlockCount.YIndex A →₀ F2) :
    ↑(S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, y), 0)).support ⊆
      S.a2YFamily A := by
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hc
  rw [S.a2DisplayedCoordinateEquiv_apply_coord A hnormal hUsup] at hc
  rcases hsplit : S.threeWayIndexEquiv.symm c with (k | k) | k
  · exact absurd (by rw [hsplit]; simp) hc
  · exact ⟨k, by
      show S.threeWayIndexEquiv (Sum.inl (Sum.inr k)) = c
      rw [← hsplit, Equiv.apply_symm_apply]⟩
  · exact absurd (by rw [hsplit]; simp) hc

/-- **Lemma A.2 block law, `z` half.**  A pure `z` coefficient vector is read entirely on the
`z` family of the displayed index. -/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_pureZ_support
    (S : FinePartition.SevenBlockData A hPairDis)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2) :
    ↑(S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, 0), z)).support ⊆
      S.a2ZFamily A := by
  intro c hc
  rw [Finset.mem_coe, Finsupp.mem_support_iff] at hc
  rw [S.a2DisplayedCoordinateEquiv_apply_coord A hnormal hUsup] at hc
  rcases hsplit : S.threeWayIndexEquiv.symm c with (k | k) | k
  · exact absurd (by rw [hsplit]; simp) hc
  · exact absurd (by rw [hsplit]; simp) hc
  · exact ⟨k, by
      show S.threeWayIndexEquiv (Sum.inr k) = c
      rw [← hsplit, Equiv.apply_symm_apply]⟩

/--
The Lemma A.2 family-preservation law (TR18-006 §5.5 Step 1).

For any target set `s` that contains the whole `a` family whenever the `a`
input is nonzero, and likewise for `y` and `z`, the Lemma A.2 coordinate
change keeps the coefficient mass inside `s`.  The law applies to target sets
that are unions of whole `a`, `y` and `z` families; as the module docstring
notes, it does not by itself handle sets that separate sub-blocks within a
family.

This is the Lemma A.2 counterpart of `fineA11AmbientShear_support_subset` (Step 3, the
identity) and of `a7MatchedCoordinateEquiv_support_subset` (Step 2, block
diagonal).
-/
theorem FinePartition.SevenBlockData.a2DisplayedCoordinateEquiv_support_subset
    (S : FinePartition.SevenBlockData A hPairDis)
    (a : NormalForm.BlockCount.AIndex U →₀ F2)
    (y : NormalForm.BlockCount.YIndex A →₀ F2)
    (z : NormalForm.BlockCount.ZIndex A →₀ F2)
    (s : Set (CleanKAYZCopiesIndex S.n1 S.n2 S.n3 S.n4 S.n5 S.n6 ⊕ Fin S.n7))
    (ha : a = 0 ∨ S.a2AFamily A ⊆ s)
    (hy : y = 0 ∨ S.a2YFamily A ⊆ s)
    (hz : z = 0 ∨ S.a2ZFamily A ⊆ s) :
    ↑(S.a2DisplayedCoordinateEquiv A hnormal hUsup ((a, y), z)).support ⊆ s := by
  classical
  have hsplit :
      S.a2DisplayedCoordinateEquiv A hnormal hUsup ((a, y), z) =
        S.a2DisplayedCoordinateEquiv A hnormal hUsup ((a, 0), 0) +
          (S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, y), 0) +
            S.a2DisplayedCoordinateEquiv A hnormal hUsup ((0, 0), z)) := by
    rw [← map_add, ← map_add]
    congr 1
    exact Prod.ext (Prod.ext (by simp) (by simp)) (by simp)
  have hzero :
      S.a2DisplayedCoordinateEquiv A hnormal hUsup
          ((0, 0), 0) = 0 :=
    map_zero _
  rw [hsplit]
  intro c hc
  simp only [Finset.mem_coe] at hc
  rcases Finset.mem_union.mp (Finsupp.support_add hc) with h | h
  · rcases ha with ha | ha
    · exact absurd h (by simp [ha, hzero])
    · exact ha (S.a2DisplayedCoordinateEquiv_pureA_support A hnormal hUsup a h)
  · rcases Finset.mem_union.mp (Finsupp.support_add h) with h | h
    · rcases hy with hy | hy
      · exact absurd h (by simp [hy, hzero])
      · exact hy (S.a2DisplayedCoordinateEquiv_pureY_support A hnormal hUsup y h)
    · rcases hz with hz | hz
      · exact absurd h (by simp [hz, hzero])
      · exact hz (S.a2DisplayedCoordinateEquiv_pureZ_support A hnormal hUsup z h)

end Grassmann.Pseudorandom
