import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace PCP.HarshaSudan

/-- The embedding `i ↦ (i : ZMod q)` of `Fin k` into `ZMod q`, for `k ≤ q`. -/
def primeCubeGridEmbedding (q k : ℕ) (hcap : k ≤ q) : Fin k ↪ ZMod q where
  toFun i := (i.val : ZMod q)
  inj' := by
    intro i j h
    apply Fin.ext
    have hv := congrArg ZMod.val h
    simpa only [ZMod.val_natCast_of_lt (i.isLt.trans_le hcap),
      ZMod.val_natCast_of_lt (j.isLt.trans_le hcap)] using hv

/-- The grid `{0, …, k-1} ⊆ ZMod q`, for `k ≤ q`. -/
def primeCubeGrid (q k : ℕ) (hcap : k ≤ q) : Finset (ZMod q) :=
  Finset.univ.map (primeCubeGridEmbedding q k hcap)

theorem primeCubeGrid_card (q k : ℕ) (hcap : k ≤ q) :
    (primeCubeGrid q k hcap).card = k := by simp [primeCubeGrid]

/-- The equivalence `i ↦ (i : ZMod q)` between `Fin k` and `primeCubeGrid q k hcap`, with inverse
`ZMod.val`. -/
def primeCubeGridEquiv (q k : ℕ) (hcap : k ≤ q) : Fin k ≃ primeCubeGrid q k hcap where
  toFun i := ⟨primeCubeGridEmbedding q k hcap i,
    Finset.mem_map.mpr ⟨i, Finset.mem_univ _, rfl⟩⟩
  invFun x := ⟨x.val.val, by
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp x.property
    rw [← hi]
    change (i.val : ZMod q).val < k
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hcap)]
    exact i.isLt⟩
  left_inv i := by
    apply Fin.ext
    exact ZMod.val_natCast_of_lt (i.isLt.trans_le hcap)
  right_inv x := by
    apply Subtype.ext
    obtain ⟨i, _, hi⟩ := Finset.mem_map.mp x.property
    change ((x.val.val : ℕ) : ZMod q) = x.val
    rw [← hi]
    change (((i.val : ZMod q).val : ℕ) : ZMod q) = (i.val : ZMod q)
    rw [ZMod.val_natCast_of_lt (i.isLt.trans_le hcap)]

theorem primeCubeGridEquiv_value (q k : ℕ) (hcap : k ≤ q) (i : Fin k) :
    ((primeCubeGridEquiv q k hcap i).val).val = i.val :=
  ZMod.val_natCast_of_lt (i.isLt.trans_le hcap)

/-- The numbering of the addresses in `H^u` by their base-`k` digits through `e`. -/
def cubeRankEquiv {F : Type} {H : Finset F} {k : ℕ}
    (e : Fin k ≃ H) (u : ℕ) : (Fin u → H) ≃ Fin (k^u) where
  toFun x := finFunctionFinEquiv (fun i => e.symm (x i))
  invFun r i := e (finFunctionFinEquiv.symm r i)
  left_inv x := by funext i; simp
  right_inv r := by
    change finFunctionFinEquiv (fun i => e.symm (e (finFunctionFinEquiv.symm r i))) = r
    simp only [Equiv.symm_apply_apply, Equiv.apply_symm_apply]

end PCP.HarshaSudan
