import Grassmann.Pseudorandom.FinePartition.Step3.SingleCopyPQNamedCarrier
import Grassmann.Pseudorandom.Section7.BlockCoordinates
import Grassmann.Pseudorandom.NormalForm.Blocks.Count

/-!
# The `A,Y,Z` copies equivalence on matched atoms

The equivalence `cleanKAYZMatchedSourceToCopiesEquiv` regroups the matched `A`, `Y`, `Z`
atoms of the eq. (29) ambient renaming (Khot–Minzer–Safra §5.5) into the copy slots
`cleanKAYZ_{A,Y,Z}{j}Index`. Because `CleanKAYZIndex` (via `ThriceIndex`/`TwiceIndex`) and
`CleanKAYZCopiesIndex` are the same left-nested `Fin`-sum, these atom-by-atom
classifications hold by `rfl`. The file then computes
`NormalForm.BlockCount.matchedAYZCopies_withIntersections` on form-(18) variables of the
`Y`-, `Z`- and `Z₇`-blocks, and on each `A{j}`, `Y{j}`, `Z{j}` atom
(`matchedAYZCopies_apply_*`). The `Y` results match the `Y` part of `eq29ClearedK1Target`
(`Y{j} ↦ Sum.inl (cleanKAYZ_Y{j}Index …)`); the `Z₁, Z₃, Z₅` slots are values of
`eq29ClearedK2Target`.
-/

noncomputable section

namespace Grassmann.Pseudorandom

namespace Fourier.NormalForm

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `a₁` atom to `cleanKAYZ_A1Index a`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_a1
    (n1 n2 n3 n4 n5 n6 : ℕ) (a : Fin n1) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inl a))))) =
      cleanKAYZ_A1Index (sigma2 := n2) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) a :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `a₂` atom to `cleanKAYZ_A2Index a`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_a2
    (n1 n2 n3 n4 n5 n6 : ℕ) (a : Fin n2) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inl (Sum.inl (Sum.inl (Sum.inr a))))) =
      cleanKAYZ_A2Index (sigma1 := n1) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) a :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `a₃` atom to `cleanKAYZ_A3Index a`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_a3
    (n1 n2 n3 n4 n5 n6 : ℕ) (a : Fin n3) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inl (Sum.inl (Sum.inr a)))) =
      cleanKAYZ_A3Index (sigma1 := n1) (sigma2 := n2) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) a :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `a₄` atom to `cleanKAYZ_A4Index a`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_a4
    (n1 n2 n3 n4 n5 n6 : ℕ) (a : Fin n4) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inl (Sum.inr a))) =
      cleanKAYZ_A4Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (phi5 := n5) (phi6 := n6) a :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `y₁` atom to `cleanKAYZ_Y1Index y`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_y1
    (n1 n2 n3 n4 n5 n6 : ℕ) (y : Fin n1) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inl y))))) =
      cleanKAYZ_Y1Index (sigma2 := n2) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) y :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `y₂` atom to `cleanKAYZ_Y2Index y`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_y2
    (n1 n2 n3 n4 n5 n6 : ℕ) (y : Fin n2) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inr (Sum.inl (Sum.inl (Sum.inr y))))) =
      cleanKAYZ_Y2Index (sigma1 := n1) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) y :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `z₁` atom to `cleanKAYZ_Z1Index z`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_z1
    (n1 n2 n3 n4 n5 n6 : ℕ) (z : Fin n1) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inr (Sum.inl (Sum.inl z))) =
      cleanKAYZ_Z1Index (sigma2 := n2) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) z :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `y₅` atom to `cleanKAYZ_Y5Index y`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_y5
    (n1 n2 n3 n4 n5 n6 : ℕ) (y : Fin n5) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inr (Sum.inl (Sum.inr y)))) =
      cleanKAYZ_Y5Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (sigma4 := n4) (phi6 := n6) y :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `z₃` atom to `cleanKAYZ_Z3Index z`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_z3
    (n1 n2 n3 n4 n5 n6 : ℕ) (z : Fin n3) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inr (Sum.inl (Sum.inr z))) =
      cleanKAYZ_Z3Index (sigma1 := n1) (sigma2 := n2) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) z :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `y₆` atom to `cleanKAYZ_Y6Index y`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_y6
    (n1 n2 n3 n4 n5 n6 : ℕ) (y : Fin n6) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inl (Sum.inr (Sum.inr y))) =
      cleanKAYZ_Y6Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (sigma4 := n4) (phi5 := n5) y :=
  rfl

/-- `cleanKAYZMatchedSourceToCopiesEquiv` sends the matched `z₅` atom to `cleanKAYZ_Z5Index z`. -/
theorem cleanKAYZMatchedSourceToCopiesEquiv_z5
    (n1 n2 n3 n4 n5 n6 : ℕ) (z : Fin n5) :
    cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6
        (Sum.inr (Sum.inr z)) =
      cleanKAYZ_Z5Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (sigma4 := n4) (phi6 := n6) z :=
  rfl

/--
A form-(18) variable `x` that the named-block relabeling sends into the `Y`-block
(`namedBlockEquiv x = Sum.inr (Sum.inr (Sum.inl yatom))`) is sent by
`NormalForm.BlockCount.matchedAYZCopies_withIntersections` to the copy
`Sum.inr (matchedCopies (Sum.inl (Sum.inr yatom)))`. With the classifications
`cleanKAYZMatchedSourceToCopiesEquiv_y{1,2,5,6}` this places the variable in its `Y` copy slot,
a value of `eq29ClearedK1Target`.
-/
theorem matchedAYZCopies_withIntersections_apply_Yblock
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (x : X) (yatom : ((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6)
    (h : namedBlockEquiv x = Sum.inr (Sum.inr (Sum.inl yatom))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv matchedCopies
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (matchedCopies (Sum.inl (Sum.inr yatom))) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

/--
A form-(18) variable `x` that the named-block relabeling sends into the `Z`-block
is sent by `NormalForm.BlockCount.matchedAYZCopies_withIntersections` to the copy
`Sum.inr (matchedCopies (Sum.inr zatom))`.
-/
theorem matchedAYZCopies_withIntersections_apply_Zblock
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (x : X) (zatom : (Fin n1 ⊕ Fin n3) ⊕ Fin n5)
    (h : namedBlockEquiv x = Sum.inr (Sum.inr (Sum.inr (Sum.inl zatom)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv matchedCopies
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (matchedCopies (Sum.inr zatom)) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

/--
The `Z₇` tail is not one of the matched `A,Y,Z` copies:
`NormalForm.BlockCount.matchedAYZCopies_withIntersections` sends a variable classified as `Z₇`
to the residual value `Sum.inl (Sum.inl (Sum.inr z))`. The residual equivalence then splits it
according to `Ψ₇a ⊕ Ψ₇b`.
-/
theorem matchedAYZCopies_withIntersections_apply_Z7block
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (matchedCopies :
      cleanKAYZMatchedSourceIndex n1 n2 n3 n4 n5 n6 ≃
        CleanKAYZCopiesIndex n1 n2 n3 n4 n5 n6)
    (x : X) (z : Fin n7)
    (h : namedBlockEquiv x = Sum.inr (Sum.inr (Sum.inr (Sum.inr z)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv matchedCopies
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inl (Sum.inl (Sum.inr z)) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

/-!
### Matched-copies factor on `A`, `Y` and `Z` variables

With the matched-source classifications above: a form-(18) variable that `namedBlockEquiv`
sends to an `A{j}`, `Y{j}` or `Z{j}` atom is sent by the matched-copies equivalence to its copy
slot `Sum.inr (cleanKAYZ_{A,Y,Z}{j}Index …)`.
-/

theorem matchedAYZCopies_apply_A1
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (a : Fin n1)
    (h : namedBlockEquiv x = Sum.inl (Sum.inl (Sum.inl (Sum.inl a)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_A1Index (sigma2 := n2) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) a) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

theorem matchedAYZCopies_apply_A2
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (a : Fin n2)
    (h : namedBlockEquiv x = Sum.inl (Sum.inl (Sum.inl (Sum.inr a)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_A2Index (sigma1 := n1) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) a) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

theorem matchedAYZCopies_apply_A3
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (a : Fin n3)
    (h : namedBlockEquiv x = Sum.inl (Sum.inl (Sum.inr a))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_A3Index (sigma1 := n1) (sigma2 := n2) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) a) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

theorem matchedAYZCopies_apply_A4
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (a : Fin n4)
    (h : namedBlockEquiv x = Sum.inl (Sum.inr a)) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_A4Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (phi5 := n5) (phi6 := n6) a) := by
  unfold NormalForm.BlockCount.matchedAYZCopies_withIntersections
  simp only [Equiv.trans_apply, Equiv.sumCongr_apply, Equiv.coe_refl, Sum.map_inl]
  rw [h]
  rfl

theorem matchedAYZCopies_apply_Y1
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (y : Fin n1)
    (h : namedBlockEquiv x =
      Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inl y)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Y1Index (sigma2 := n2) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) y) := by
  rw [matchedAYZCopies_withIntersections_apply_Yblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (yatom := Sum.inl (Sum.inl (Sum.inl y))) h,
    cleanKAYZMatchedSourceToCopiesEquiv_y1]

theorem matchedAYZCopies_apply_Y2
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (y : Fin n2)
    (h : namedBlockEquiv x =
      Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl (Sum.inr y)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Y2Index (sigma1 := n1) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) y) := by
  rw [matchedAYZCopies_withIntersections_apply_Yblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (yatom := Sum.inl (Sum.inl (Sum.inr y))) h,
    cleanKAYZMatchedSourceToCopiesEquiv_y2]

theorem matchedAYZCopies_apply_Y5
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (y : Fin n5)
    (h : namedBlockEquiv x = Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr y))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Y5Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (sigma4 := n4) (phi6 := n6) y) := by
  rw [matchedAYZCopies_withIntersections_apply_Yblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (yatom := Sum.inl (Sum.inr y)) h,
    cleanKAYZMatchedSourceToCopiesEquiv_y5]

theorem matchedAYZCopies_apply_Y6
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (y : Fin n6)
    (h : namedBlockEquiv x = Sum.inr (Sum.inr (Sum.inl (Sum.inr y)))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Y6Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (sigma4 := n4) (phi5 := n5) y) := by
  rw [matchedAYZCopies_withIntersections_apply_Yblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (yatom := Sum.inr y) h,
    cleanKAYZMatchedSourceToCopiesEquiv_y6]

theorem matchedAYZCopies_apply_Z1
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (z : Fin n1)
    (h : namedBlockEquiv x =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inl z)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Z1Index (sigma2 := n2) (sigma3 := n3) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) z) := by
  rw [matchedAYZCopies_withIntersections_apply_Zblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (zatom := Sum.inl (Sum.inl z)) h,
    cleanKAYZMatchedSourceToCopiesEquiv_z1]

theorem matchedAYZCopies_apply_Z3
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (z : Fin n3)
    (h : namedBlockEquiv x =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inl (Sum.inr z)))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Z3Index (sigma1 := n1) (sigma2 := n2) (sigma4 := n4)
        (phi5 := n5) (phi6 := n6) z) := by
  rw [matchedAYZCopies_withIntersections_apply_Zblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (zatom := Sum.inl (Sum.inr z)) h,
    cleanKAYZMatchedSourceToCopiesEquiv_z3]

theorem matchedAYZCopies_apply_Z5
    {X V F3 F4 : Type*} {n1 n2 n3 n4 n5 n6 n7 : ℕ}
    (namedBlockEquiv :
      X ≃
        ((((Fin n1 ⊕ Fin n2) ⊕ Fin n3) ⊕ Fin n4) ⊕
          (V ⊕
            ((((Fin n1 ⊕ Fin n2) ⊕ Fin n5) ⊕ Fin n6) ⊕
              (((Fin n1 ⊕ Fin n3) ⊕ Fin n5) ⊕ Fin n7)))))
    (x : X) (z : Fin n5)
    (h : namedBlockEquiv x =
      Sum.inr (Sum.inr (Sum.inr (Sum.inl (Sum.inr z))))) :
    NormalForm.BlockCount.matchedAYZCopies_withIntersections namedBlockEquiv
        (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6)
        (Sum.inl (Sum.inl x) : (X ⊕ F3) ⊕ F4) =
      Sum.inr (cleanKAYZ_Z5Index (sigma1 := n1) (sigma2 := n2) (sigma3 := n3)
        (sigma4 := n4) (phi6 := n6) z) := by
  rw [matchedAYZCopies_withIntersections_apply_Zblock namedBlockEquiv
    (cleanKAYZMatchedSourceToCopiesEquiv n1 n2 n3 n4 n5 n6) x
    (zatom := Sum.inr z) h,
    cleanKAYZMatchedSourceToCopiesEquiv_z5]

end Fourier.NormalForm

end Grassmann.Pseudorandom
