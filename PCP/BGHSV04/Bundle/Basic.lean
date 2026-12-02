import PCP.BGHSV04.Transform.ErrorReduction

/-!
# §8.2: bundled local tests

The paper's bundling step changes the alphabet of a common local view from `F` to a tuple
`I → F`: a bundled symbol records all component answers at one local-view position.  Changing one
component at a position therefore changes the whole bundled symbol there, so the distance of a
bundled word to the bundled code is at least the distance of each component word to its component
code (`distanceToCode_bundled_ge_coordinate`), with no division by `|I|`.
-/

namespace PCP.BGHSV04
section

open PCP.RobustLTC
open PCP.RobustLTC.Proximity

noncomputable section

/-- The accepting bundled words obtained by packing a family of component codes into one alphabet:
the words `w : B → I → F` whose `i`-th component `b ↦ w b i` lies in `componentCode i` for every
`i`. The component index is part of the alphabet; `B` indexes the local-view positions. -/
def bundledCode {I B F : Type*} (componentCode : I → Set (B → F)) : Set (B → I → F) :=
  {w | ∀ i, (fun b => w b i) ∈ componentCode i}

theorem bundledCode_nonempty
    {I B F : Type*} [Fintype I] [Fintype B] [Fintype F]
    (componentCode : I → Set (B → F))
    (hcode : ∀ i, (componentCode i).Nonempty) :
    (bundledCode componentCode).Nonempty := by
  choose c hc using hcode
  exact ⟨fun b i => c i b, by
    intro i
    simpa using hc i⟩

/-- **§8.2 bundling.** A bundled local word is at least as far from the bundled accepting code
as any one of its component words is from that component's accepting code.

The proof keeps the common local-view coordinate `b` intact.  For every bundled codeword, a
mismatch in the selected component gives a mismatch of bundled symbols at the same coordinate;
the finite minimum therefore preserves the component lower bound instead of dividing it by the
number of bundled tests. -/
theorem distanceToCode_bundled_ge_coordinate
    {I B F : Type*} [Fintype I] [Fintype B] [Fintype F] [Fintype (I → F)]
    [DecidableEq B] [DecidableEq F] [DecidableEq (I → F)] [Nonempty B]
    (componentCode : I → Set (B → F))
    (hcode : ∀ i, (componentCode i).Nonempty)
    (w : B → I → F) (i : I) :
    distanceToCode (bundledCode componentCode) w ≥
      distanceToCode (componentCode i) (fun b => w b i) := by
  classical
  obtain ⟨c, hc, hmin⟩ :=
    exists_closest_word (C := bundledCode componentCode) (r := w)
      (bundledCode_nonempty componentCode hcode)
  have hcomponent :
      distanceToCode (componentCode i) (fun b => w b i) ≤
        relativeDistance (fun b => w b i) (fun b => c b i) := by
    exact distanceToCode_le (hc i)
  have hham :
      hammingDistance (fun b => w b i) (fun b => c b i) ≤
        hammingDistance w c := by
    unfold hammingDistance
    apply Finset.card_le_card
    intro b hb
    have hneq : w b i ≠ c b i := (Finset.mem_filter.mp hb).2
    apply Finset.mem_filter.mpr
    refine ⟨Finset.mem_univ _, ?_⟩
    intro heq
    exact hneq (congrFun heq i)
  have hrelative :
      relativeDistance (fun b => w b i) (fun b => c b i) ≤
        relativeDistance w c := by
    unfold relativeDistance
    apply (div_le_div_iff_of_pos_right ?_).mpr
    · exact_mod_cast hham
    · exact_mod_cast (Fintype.card_pos_iff.mpr (show Nonempty B from inferInstance))
  rw [hmin]
  exact hcomponent.trans hrelative

end

end
end PCP.BGHSV04
