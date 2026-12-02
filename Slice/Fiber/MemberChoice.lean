import Slice.Fiber.Choices
import Slice.Fiber.Member

/-!
# Fiber members from attached choices

`fiberMemberOfChoice` is `fiberMember` applied to an attached element of `fiberChoices F`,
with the non-membership proof supplied automatically.
-/

namespace Slice

variable {n m : ℕ} [DecidableEq (Fin n)]

/-- The member `F ∪ {x}` of the fiber over `F` determined by an attached choice
`x ∈ fiberChoices F`, i.e. `fiberMember` with the non-membership proof
`fiberChoices_witness F x`. -/
def fiberMemberOfChoice (hm : 0 < m) (F : Slice n (m - 1))
    (x : {x // x ∈ fiberChoices F}) : Slice n m :=
  fiberMember hm F x.1 (fiberChoices_witness F x)

@[simp]
lemma fiberMemberOfChoice_eq (hm : 0 < m) (F : Slice n (m - 1))
    (x : {x // x ∈ fiberChoices F}) :
    fiberMemberOfChoice hm F x = fiberMember hm F x.1 (fiberChoices_witness F x) :=
  rfl

/-- Any proof of `x.1 ∉ F.1` gives the same slice as `fiberMemberOfChoice`. -/
lemma fiberMember_eq_fiberMemberOfChoice (hm : 0 < m) (F : Slice n (m - 1))
    (x : {x // x ∈ fiberChoices F}) (hx : x.1 ∉ F.1) :
    fiberMember hm F x.1 hx = fiberMemberOfChoice hm F x := by
  exact fiberMember_proof_irrelevance hm F x.1 hx (fiberChoices_witness F x)

end Slice
