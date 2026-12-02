import Probability.FDist.TotalVariation.DataProcessingFiber

/-!
# Chain rule for conditional laws

Conditioning a finite distribution first on `Fine = f` and then on `Base = b` gives the same law
as conditioning once on `(Fine, Base) = (f, b)`. The hypotheses are stated on fibers of positive
probability, since `condFst` returns an arbitrary fallback distribution on null fibers. The
result is used in the formalization of Rao's parallel repetition theorem.
-/

namespace Probability

noncomputable section

namespace FDist

variable {Ω F B Z : Type*}
variable [Fintype Ω] [Fintype F] [Fintype B] [Fintype Z]

/-- Chain rule for finite conditional fibers: if `Fine = f` has positive probability and
`Base = b` has positive probability given `Fine = f`, then conditioning the law of
`(Base, Zvar)` given `Fine = f` on `Base = b` gives the law of `Zvar` given
`(Fine, Base) = (f, b)`. -/
theorem condLawGiven_pair_condFst_eq_of_pos
    [DecidableEq F] [DecidableEq B] [DecidableEq Z]
    [Nonempty B] [Nonempty Z]
    (μ : FDist Ω) (Fine : Ω → F) (Base : Ω → B) (Zvar : Ω → Z)
    (f : F) (b : B)
    (hf : (μ.map Fine).p f ≠ 0)
    (hb : (FDist.condLawGiven μ Fine Base f).p b ≠ 0) :
    ((FDist.condLawGiven μ Fine (fun ω => (Base ω, Zvar ω)) f).condFst b) =
      FDist.condLawGiven μ (fun ω => (Fine ω, Base ω)) Zvar (f, b) := by
  classical
  unfold FDist.condLawGiven
  apply FDist.ext
  intro z
  let J : FDist (F × (B × Z)) := μ.map fun ω => (Fine ω, (Base ω, Zvar ω))
  let K : FDist ((F × B) × Z) := μ.map fun ω => ((Fine ω, Base ω), Zvar ω)
  let M : FDist (F × B) := μ.map fun ω => (Fine ω, Base ω)
  have hJfst : J.map Prod.fst = μ.map Fine := by
    dsimp [J]
    rw [FDist.map_map]
  have hMfst : M.map Prod.fst = μ.map Fine := by
    dsimp [M]
    rw [FDist.map_map]
  have hKfst : K.map Prod.fst = M := by
    dsimp [K, M]
    rw [FDist.map_map]
  have hJ : (J.map Prod.fst).p f ≠ 0 := by
    rw [hJfst]
    exact hf
  have hM : (M.map Prod.fst).p f ≠ 0 := by
    rw [hMfst]
    exact hf
  have hJcondBase : (J.condFst f).map Prod.fst = M.condFst f := by
    dsimp [J, M]
    rw [FDist.condFst_map_right_of_marginal_ne_zero
      (μ := μ) (Cvar := Fine) (Zvar := fun ω => (Base ω, Zvar ω))
      (f := Prod.fst) f hf]
  have hbM : (M.condFst f).p b ≠ 0 := by
    simpa [FDist.condLawGiven, M] using hb
  have hleftMarg : ((J.condFst f).map Prod.fst).p b ≠ 0 := by
    rw [hJcondBase]
    exact hbM
  have hMb : M.p (f, b) ≠ 0 := by
    intro hzero
    have hbzero : (M.condFst f).p b = 0 := by
      rw [FDist.condFst_apply_of_marginal_ne_zero M f hM b]
      rw [hzero]
      simp
    exact hbM hbzero
  have hK : (K.map Prod.fst).p (f, b) ≠ 0 := by
    rw [hKfst]
    exact hMb
  have hJK : J.p (f, (b, z)) = K.p ((f, b), z) := by
    dsimp [J, K]
    rw [FDist.map_apply, FDist.map_apply]
    apply FDist.probNNReal_congr
    intro ω
    constructor
    · intro h
      exact Prod.ext
        (Prod.ext (Prod.ext_iff.mp h).1 (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).1)
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).2).2
    · intro h
      exact Prod.ext
        (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).1
        (Prod.ext (Prod.ext_iff.mp (Prod.ext_iff.mp h).1).2 (Prod.ext_iff.mp h).2)
  rw [FDist.condFst_apply_of_marginal_ne_zero (J.condFst f) b hleftMarg z]
  rw [FDist.condFst_apply_of_marginal_ne_zero K (f, b) hK z]
  rw [FDist.condFst_apply_of_marginal_ne_zero J f hJ (b, z)]
  rw [hJcondBase]
  rw [FDist.condFst_apply_of_marginal_ne_zero M f hM b]
  rw [hJfst, hMfst, hKfst, hJK]
  field_simp [hf, hMb]

end FDist

end

end Probability
