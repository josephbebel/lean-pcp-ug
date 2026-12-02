import Hardness.BhangaleKhot.GMR.Gadget
import Hardness.BhangaleKhot.GMR.Soundness

/-!
# Bhangale–Khot Theorem 1.4 (Maximum Acyclic Subgraph), unconditional

`Hardness.BhangaleKhot.MaxAcyclic.theorem_1_4` derives Theorem 1.4 of Bhangale–Khot from two
results of Guruswami–Manokaran–Raghavendra, *Beating the random ordering is hard* (GMR08), taken
as hypotheses. Both are proved in this component:

* `GMR.gmrGadgetExists` / `GMR.gmrGadgetExistsQ`: the gadget of Lemma 5.2 (module
  `Hardness.BhangaleKhot.GMR.Gadget`, built from the dyadic multiscale DAG of
  `Hardness.BhangaleKhot.GMR.Dyadic`);
* `GMR.gmrSoundness`: the soundness of the reduction (module `Hardness.BhangaleKhot.GMR.Soundness`).

`theorem_1_4_proved` is Theorem 1.4 without hypotheses.
-/

namespace Hardness.BhangaleKhot.MaxAcyclic

/-- **Bhangale–Khot Theorem 1.4**, with GMR08 gadget existence and soundness proved: for every
`ε' > 0` there are parameters `(ε, η, t, m, H, 𝒟, δ)` such that for every Unique Games instance
`G`, `sval(G) ≥ ½ - δ` implies `Val(𝒢) ≥ ¾ - ε'` and `val(G) ≤ δ` implies `Val(𝒢) ≤ ½ + ε'`. -/
theorem theorem_1_4_proved (ε' : ℝ) (hε' : 0 < ε') :
    ∃ (ε : Set.Icc (0 : ℝ) 1) (η : ℝ) (t m : ℕ) (g : GMRGadget m η t) (δ : ℝ), 0 < δ ∧
      ∀ (A B Ed : Type) (L : ℕ) (G : UGInstance A B Ed L),
        ((∃ c, 1 / 2 - δ ≤ G.sval c) → 3 / 4 - ε' ≤ (masGraph G g ε).masValue) ∧
        ((∀ c, G.val c ≤ δ) → (masGraph G g ε).masValue ≤ 1 / 2 + ε') :=
  theorem_1_4 GMR.gmrGadgetExists GMR.gmrSoundness ε' hε'

end Hardness.BhangaleKhot.MaxAcyclic
