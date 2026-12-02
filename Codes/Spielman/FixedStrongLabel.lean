import Codes.Spielman.StrongExpander

/-! A level-independent choice of fiber labels for the strong MGG family. -/

namespace Codes.Spielman

open PCP.DinurReingold PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.FiberSeparatedPower

/-- The MGG inverse letter map is independent of the modulus. Thus one choice of the
fiber labels can be reused at each modulus. -/
noncomputable def fixedStrongFiberLabel (m : ℕ) :
    FiberLabel StrongFiber (Word (Fin 8) strongFiberT) (wordInv (mggPP m)) :=
  Classical.choose (exists_strongFiberLabel 0)

/-- The existential proposition is definitionally independent of the modulus, and
proof irrelevance identifies the witnesses passed to choice. -/
theorem fixedStrongFiberLabel_eq (m : ℕ) :
    fixedStrongFiberLabel m = strongFiberLabel m :=
  rfl

theorem fixedStrongFiberLabel_card (m : ℕ) (w : Word (Fin 8) strongFiberT) :
    ((fixedStrongFiberLabel m).C w).card = strongFiberD :=
  (Classical.choose_spec (exists_strongFiberLabel 0)).1 w

theorem fixedStrongFiberLabel_eta (m : ℕ) (ψ : AddChar StrongFiber ℂ)
    (w : Word (Fin 8) strongFiberT) (hψ : ψ ≠ 1) :
    ‖FiberSpectralAssembly.eta (fixedStrongFiberLabel m) ψ w‖ ≤ strongBoundConst :=
  (Classical.choose_spec (exists_strongFiberLabel 0)).2 ψ w hψ

theorem fixedStrongFiberLabel_level_independent (m m' : ℕ)
    (w : Word (Fin 8) strongFiberT) :
    (fixedStrongFiberLabel m).C w = (fixedStrongFiberLabel m').C w :=
  rfl

/-- The word of a nonzero increment is one finite table shared by all graph sizes. -/
noncomputable def fixedStrongIncrementWord (h : {h : StrongFiber // h ≠ 0}) :
    Word (Fin 8) strongFiberT :=
  Classical.choose ((fixedStrongFiberLabel 0).existsUnique_mem h h.property)

theorem fixedStrongIncrementWord_mem (m : ℕ) (h : {h : StrongFiber // h ≠ 0}) :
    h.val ∈ (fixedStrongFiberLabel m).C (fixedStrongIncrementWord h) :=
  (Classical.choose_spec ((fixedStrongFiberLabel 0).existsUnique_mem h h.property)).1

theorem fixedStrongIncrementWord_eq (m : ℕ) (h : {h : StrongFiber // h ≠ 0})
    {w : Word (Fin 8) strongFiberT} (hw : h.val ∈ (fixedStrongFiberLabel m).C w) :
    w = fixedStrongIncrementWord h :=
  (Classical.choose_spec ((fixedStrongFiberLabel 0).existsUnique_mem h h.property)).2 w hw

theorem strongFiberGraph_adj_iff_fixedIncrement (m : ℕ) (x y : MGGLift.LVtx m × StrongFiber) :
    (fiberGraph (strongFiberLabel m)).Adj x y ↔
      ∃ h : {h : StrongFiber // h ≠ 0},
        y = (wordPerm (mggPP m) (fixedStrongIncrementWord h) x.1, x.2 + h.val) := by
  rw [← fixedStrongFiberLabel_eq m]
  constructor
  · rintro ⟨w, h, hh, rfl⟩
    let h' : {h : StrongFiber // h ≠ 0} := ⟨h, (fixedStrongFiberLabel m).ne_zero hh⟩
    exact ⟨h', by rw [← fixedStrongIncrementWord_eq m h' hh]⟩
  · rintro ⟨h, rfl⟩
    exact ⟨fixedStrongIncrementWord h, h.val, fixedStrongIncrementWord_mem m h, rfl⟩

end Codes.Spielman
