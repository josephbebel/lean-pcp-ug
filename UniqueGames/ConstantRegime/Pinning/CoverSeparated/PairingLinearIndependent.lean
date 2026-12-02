import UniqueGames.ConstantRegime.Pinning.Near1.D4SliceMapComputations
import UniqueGames.ConstantRegime.Pinning.CoverKilledSet.LinearIndependentCover

/-!
# ConstantRegime: the `d = 4` local theorem for separated generators with canonical killed set

Assume the core generators are written in separated form

`ysCore i = q_i ⊗ t_i`.

Then for a prefix `p`, the natural killed set is the set of indices with vanishing head pairing
`⟪q_i,p⟫ = 0`. On the complementary set, the slice images are *exactly* the tail templates `t_i`.
Thus linear independence of the surviving tail family gives the local kernel-span criterion.

The main theorem here is:

* if the surviving tails are linearly independent,
* then the slice-kernel intersection is contained in the span of the zero-pairing generators.

-/

namespace UniqueGames.ConstantRegime
open Boolean

noncomputable section

local instance instAddCommGroupTensorD4SeparatedLI (dims : List ℕ) :
    AddCommGroup (Tensor dims) :=
  UniqueGames.instAddCommGroupTensor (dims := dims)

local instance instModuleTensorD4SeparatedLI (dims : List ℕ) : Module F2 (Tensor dims) :=
  UniqueGames.instModuleTensor (dims := dims)

local instance instFintypeTensorD4SeparatedLI (dims : List ℕ) : Fintype (Tensor dims) :=
  UniqueGames.instFintypeTensor (dims := dims)

local instance instDecidableEqTensorD4SeparatedLI (dims : List ℕ) :
    DecidableEq (Tensor dims) :=
  UniqueGames.instDecidableEqTensor (dims := dims)

namespace TailNear1CoverCore

variable (C : TailNear1CoverCore 4)

/-- For a separated head family `q_i`, the canonical killed set at prefix `p` is the set of
indices with vanishing head pairing `⟪q_i,p⟫ = 0`. -/
noncomputable def pairingKilledFinset
    {n2 : ℕ} (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) : Finset (Fin C.K) :=
  Finset.univ.filter fun i => tensorPairingDims [n2] (head i) p = 0

@[simp] theorem mem_pairingKilledFinset
    {n2 : ℕ} (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (i : Fin C.K) :
    i ∈ pairingKilledFinset (C := C) head p ↔ tensorPairingDims [n2] (head i) p = 0 := by
  classical
  simp [pairingKilledFinset]

@[simp] theorem not_mem_pairingKilledFinset
    {n2 : ℕ} (head : Fin C.K → Tensor [n2]) (p : Tensor [n2]) (i : Fin C.K) :
    i ∉ pairingKilledFinset (C := C) head p ↔ tensorPairingDims [n2] (head i) p ≠ 0 := by
  classical
  simp [pairingKilledFinset]

/-- For a separated core `ysCore i = q_i ⊗ t_i`, after removing the canonical zero-pairing
indices, the surviving slice-image family is literally the tail family `t_i`. -/
theorem coreRestFinsetSliceImageFamily_eq_tail_of_tensorConcat_pairingKilled
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i)) :
    coreRestFinsetSliceImageFamily
        (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
        p (pairingKilledFinset (C := C) head p)
      =
    (fun j : {j : Fin C.K // j ∉ pairingKilledFinset (C := C) head p} => tail j.1) := by
  funext j
  have hpair1 : tensorPairingDims [n2] (head j.1) p = 1 := by
    rcases zmod2_eq_zero_or_one (tensorPairingDims [n2] (head j.1) p) with h0 | h1
    · exfalso
      exact j.2 ((mem_pairingKilledFinset (C := C) (head := head) (p := p) (i := j.1)).2 h0)
    · exact h1
  simp [coreRestFinsetSliceImageFamily, hys j.1, hpair1]

/-- A separated core satisfies the local `d = 4` killed-set theorem once the surviving tail
family is linearly independent. The killed set is the canonical zero-pairing set. -/
theorem inter_sliceKer_le_span_pairingKilled_of_coreGenerators_of_tensorConcat_pairing_linearIndependent
    {n2 n3 n4 : ℕ}
    (p : Tensor [n2])
    (head : Fin C.K → Tensor [n2])
    (tail : Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ i : Fin C.K,
        C.ysCore [n2, n3, n4] i = tensorConcat [n2] [n3, n4] (head i) (tail i))
    (hLI :
      LinearIndependent F2
        (fun j : {j : Fin C.K // j ∉ pairingKilledFinset (C := C) head p} => tail j.1)) :
    (C.toTailForcingCore.Tcore [n2, n3, n4]
      ⊓ sliceKer (n2 := n2) (n3 := n3) (n4 := n4) p)
      ≤
    coreKilledSpan
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (pairingKilledFinset (C := C) head p) := by
  have hKill :
      ∀ i : Fin C.K,
        i ∈ pairingKilledFinset (C := C) head p →
          sliceMap (n2 := n2) (n3 := n3) (n4 := n4) p
            (C.ysCore [n2, n3, n4] i) = 0 := by
    intro i hi
    rw [hys i]
    exact sliceMap_tensorConcat_eq_zero_of_pairing_zero
      (n2 := n2) (n3 := n3) (n4 := n4) p (head i) (tail i)
      ((mem_pairingKilledFinset (C := C) (head := head) (p := p) (i := i)).1 hi)
  have hEq :
      coreRestFinsetSliceImageFamily
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          p (pairingKilledFinset (C := C) head p)
        =
      (fun j : {j : Fin C.K // j ∉ pairingKilledFinset (C := C) head p} => tail j.1) :=
    coreRestFinsetSliceImageFamily_eq_tail_of_tensorConcat_pairingKilled
      (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
      (p := p) (head := head) (tail := tail) hys
  have hLI' :
      LinearIndependent F2
        (coreRestFinsetSliceImageFamily
          (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
          p (pairingKilledFinset (C := C) head p)) := by
    simpa [hEq] using hLI
  exact inter_sliceKer_le_span_killed_of_coreGenerators_of_linearIndependent
    (C := C)
    (n2 := n2)
    (n3 := n3)
    (n4 := n4)
    (p := p)
    (S := pairingKilledFinset (C := C) head p)
    hKill hLI'

/-- Dimension-dependent local span-cover data for a separated core. The only remaining obligations
are now exactly the concrete ones one expects from the `d = 4` program:

* bound the number of zero-pairing indices for each good prefix, and
* prove linear independence of the surviving tail family.
-/
noncomputable def d4PrefixGeneratorFinsetChoiceData_of_tensorConcat_pairingKilled_linearIndependent
    (GoodPrefix : D4GoodPrefixFamily)
    (hGood : D4GoodPrefixWitness (C := C.toTailForcingCore) ((1 : ℝ) / 2) GoodPrefix)
    (M : ℕ × ℕ × ℕ → ℕ)
    (head : ∀ {n2 : ℕ}, Fin C.K → Tensor [n2])
    (tail : ∀ {n3 n4 : ℕ}, Fin C.K → Tensor [n3, n4])
    (hys :
      ∀ {n2 n3 n4 : ℕ} (i : Fin C.K),
        C.ysCore [n2, n3, n4] i =
          tensorConcat [n2] [n3, n4]
            (head (n2 := n2) i)
            (tail (n3 := n3) (n4 := n4) i))
    (hCard :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        (pairingKilledFinset
          (C := C)
          (head := head (n2 := n2))
          p.1).card ≤ M (n2, n3, n4))
    (hLI :
      ∀ {n2 n3 n4 : ℕ}
        (p : {p : Tensor [n2] // p ∈ GoodPrefix (n2, n3, n4)}),
        LinearIndependent F2
          (fun j :
            {j : Fin C.K //
              j ∉ pairingKilledFinset
                (C := C)
                (head := head (n2 := n2))
                p.1} =>
              tail (n3 := n3) (n4 := n4) j.1)) :
    D4PrefixGeneratorFinsetChoiceData C.toTailForcingCore := by
  classical
  refine d4PrefixGeneratorFinsetChoiceData_of_killedSetLinearIndependent
    (C := C)
    (GoodPrefix := GoodPrefix)
    (hGood := hGood)
    (M := M)
    (chooseKilled := ?_)
    (hCard := ?_)
    (hKill := ?_)
    (hLI := ?_)
  · intro n2 n3 n4 p
    exact pairingKilledFinset
      (C := C)
      (head := head (n2 := n2))
      p.1
  · intro n2 n3 n4 p
    simpa using hCard p
  · intro n2 n3 n4 p i hi
    rw [hys (n2 := n2) (n3 := n3) (n4 := n4) i]
    exact sliceMap_tensorConcat_eq_zero_of_pairing_zero
      (n2 := n2) (n3 := n3) (n4 := n4)
      p.1
      (head (n2 := n2) i)
      (tail (n3 := n3) (n4 := n4) i)
      ((mem_pairingKilledFinset
          (C := C)
          (head := head (n2 := n2))
          (p := p.1)
          (i := i)).1 hi)
  · intro n2 n3 n4 p
    have hEq :
        coreRestFinsetSliceImageFamily
            (C := C) (n2 := n2) (n3 := n3) (n4 := n4)
            p.1
            (pairingKilledFinset
              (C := C)
              (head := head (n2 := n2))
              p.1)
          =
        (fun j :
          {j : Fin C.K //
            j ∉ pairingKilledFinset
              (C := C)
              (head := head (n2 := n2))
              p.1} =>
            tail (n3 := n3) (n4 := n4) j.1) :=
      coreRestFinsetSliceImageFamily_eq_tail_of_tensorConcat_pairingKilled
        (C := C)
        (n2 := n2)
        (n3 := n3)
        (n4 := n4)
        (p := p.1)
        (head := head (n2 := n2))
        (tail := tail (n3 := n3) (n4 := n4))
        (hys := fun i => hys (n2 := n2) (n3 := n3) (n4 := n4) i)
    simpa [hEq] using hLI p

end TailNear1CoverCore

end

end UniqueGames.ConstantRegime
