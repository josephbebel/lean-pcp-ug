import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Finset.Defs

namespace PCP.HarshaSudan.AroraSafra

variable {F : Type} {H : Finset F}

/-- The global cube address of answer bit `(i,b)`: prover tag followed by the bit address. -/
def blockInputAddr {u p aa : ℕ} (tag : Fin p → H) (code : Fin aa → (Fin u → H))
    (i : Fin p) (b : Fin aa) : (Fin (u + 1) → H) :=
  Fin.cases (tag i) (code b)

/-- Distinct prover tags and distinct within-block codes give distinct flattened input
locations. -/
theorem injective_blockInputAddr_flatten {u p aa : ℕ} (tag : Fin p → H)
    (htag : Function.Injective tag) (code : Fin aa → (Fin u → H))
    (hcode : Function.Injective code) :
    Function.Injective fun z : Fin (p * aa) =>
      blockInputAddr tag code (finProdFinEquiv.symm z).1 (finProdFinEquiv.symm z).2 := by
  intro z z' h
  let ib := finProdFinEquiv.symm z
  let ib' := finProdFinEquiv.symm z'
  have htagEq : tag ib.1 = tag ib'.1 := by
    have h0 := congrFun h (0 : Fin (u + 1))
    simpa [ib, ib', blockInputAddr] using h0
  have hi : ib.1 = ib'.1 := htag htagEq
  have hcodeEq : code ib.2 = code ib'.2 := by
    funext t
    have ht := congrFun h (Fin.succ t)
    simpa [ib, ib', blockInputAddr] using ht
  have hb : ib.2 = ib'.2 := hcode hcodeEq
  apply finProdFinEquiv.symm.injective
  exact Prod.ext hi hb

end PCP.HarshaSudan.AroraSafra

namespace PCP.HarshaSudan

open AroraSafra

/-- The base-`k` digits of `v < T ≤ k^u`, as an address in `H^u` through `e : Fin k ≃ H`. The map
is injective. -/
def cubeTailCode {F : Type} {H : Finset F} {k u T : ℕ}
    (e : Fin k ≃ H) (hT : T ≤ k^u) : Fin T ↪ (Fin u → H) where
  toFun v i := e ((finFunctionFinEquiv.symm (Fin.castLE hT v)) i)
  inj' := by
    intro v w h
    apply Fin.ext
    have hdigits : finFunctionFinEquiv.symm (Fin.castLE hT v) =
        finFunctionFinEquiv.symm (Fin.castLE hT w) := by
      funext i
      exact e.injective (congrFun h i)
    exact congrArg (fun z : Fin (k^u) => z.val)
      (finFunctionFinEquiv.symm.injective hdigits)

/-- The cube address of wire `v` of a circuit with `p·aa` inputs: an input wire `v = i·aa + b`
(bit `b` of prover `i`) goes to `(e i, digits of b)`, and any other wire to `(e p, digits of v)`. -/
def cubeWireLocation {F : Type} {H : Finset F} {k u T p aa : ℕ}
    (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k^u) (hT : T ≤ k^u)
    (v : Fin T) : Fin (u+1) → H :=
  if hv : v.val < p*aa then
    let ib := finProdFinEquiv.symm (⟨v.val, hv⟩ : Fin (p*aa))
    Fin.cases (e ⟨ib.1.val, ib.1.isLt.trans hp⟩) (cubeTailCode e haa ib.2)
  else Fin.cases (e ⟨p, hp⟩) (cubeTailCode e hT v)

theorem cubeWireLocation_input {F : Type} {H : Finset F} {k u T p aa : ℕ}
    (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k^u) (hT : T ≤ k^u)
    (hn : p*aa ≤ T) (i : Fin p) (b : Fin aa) :
    cubeWireLocation e hp haa hT (Fin.castLE hn (finProdFinEquiv (i,b))) =
      blockInputAddr (fun i : Fin p => e ⟨i.val, i.isLt.trans hp⟩)
        (cubeTailCode e haa) i b := by
  have hv : (Fin.castLE hn (finProdFinEquiv (i,b))).val < p*aa :=
    (finProdFinEquiv (i,b)).isLt
  simp only [cubeWireLocation, hv, ↓reduceDIte]
  have hi : (⟨(Fin.castLE hn (finProdFinEquiv (i,b))).val, hv⟩ : Fin (p*aa)) =
      finProdFinEquiv (i,b) := rfl
  simp only [hi, Equiv.symm_apply_apply]
  rfl

theorem cubeWireLocation_aux {F : Type} {H : Finset F} {k u T p aa : ℕ}
    (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k^u) (hT : T ≤ k^u)
    (v : Fin T) (hv : p*aa ≤ v.val) :
    cubeWireLocation e hp haa hT v = Fin.cases (e ⟨p,hp⟩) (cubeTailCode e hT v) := by
  simp only [cubeWireLocation, not_lt.mpr hv, ↓reduceDIte]

theorem cubeWireLocation_injective {F : Type} {H : Finset F} {k u T p aa : ℕ}
    (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k^u) (hT : T ≤ k^u) :
    Function.Injective (cubeWireLocation e hp haa hT) := by
  intro v w h
  let tag : Fin p → H := fun i => e ⟨i.val, i.isLt.trans hp⟩
  have htag : Function.Injective tag := by
    intro i j h
    exact Fin.ext (congrArg (fun z : Fin k => z.val) (e.injective h))
  have hin := injective_blockInputAddr_flatten tag htag (cubeTailCode e haa)
    (cubeTailCode e haa).injective
  by_cases hv : v.val < p*aa
  · by_cases hw : w.val < p*aa
    · have hinput : (⟨v.val,hv⟩ : Fin (p*aa)) = ⟨w.val,hw⟩ := by
        apply hin
        simp only [cubeWireLocation, hv, hw, ↓reduceDIte] at h
        exact h
      exact Fin.ext (congrArg (fun z : Fin (p*aa) => z.val) hinput)
    · have hhead := congrFun h 0
      simp only [cubeWireLocation, hv, hw, ↓reduceDIte, Fin.cases_zero] at hhead
      have heq := congrArg Fin.val (e.injective hhead)
      change (finProdFinEquiv.symm (⟨v.val,hv⟩ : Fin (p*aa))).1.val = p at heq
      have hlt := (finProdFinEquiv.symm (⟨v.val,hv⟩ : Fin (p*aa))).1.isLt
      omega
  · by_cases hw : w.val < p*aa
    · have hhead := congrFun h 0
      simp only [cubeWireLocation, hv, hw, ↓reduceDIte, Fin.cases_zero] at hhead
      have heq := congrArg Fin.val (e.injective hhead)
      change p = (finProdFinEquiv.symm (⟨w.val,hw⟩ : Fin (p*aa))).1.val at heq
      have hlt := (finProdFinEquiv.symm (⟨w.val,hw⟩ : Fin (p*aa))).1.isLt
      omega
    · apply (cubeTailCode e hT).injective
      funext i
      have hi := congrFun h i.succ
      simpa only [cubeWireLocation, hv, hw, ↓reduceDIte, Fin.cases_succ] using hi

/-- The digits of the address of wire `v`: coordinate `0` is the prover tag (`v / aa` for an input
wire, `p` otherwise), and coordinate `i + 1` is the `i`-th base-`k` digit of the bit index
(`v % aa` for an input wire, `v` otherwise). -/
theorem cubeWireLocation_digit {F : Type} {H : Finset F} {k u T p aa : ℕ}
    (e : Fin k ≃ H) (hp : p < k) (haa : aa ≤ k^u) (hT : T ≤ k^u)
    (v : Fin T) (i : Fin (u+1)) :
    (e.symm (cubeWireLocation e hp haa hT v i)).val =
      if i.val = 0 then (if v.val < p*aa then v.val/aa else p)
      else ((if v.val < p*aa then v.val%aa else v.val) / k^(i.val-1)) % k := by
  refine Fin.cases ?_ (fun i => ?_) i
  · by_cases hv : v.val < p*aa
    · simp only [cubeWireLocation, hv, ↓reduceDIte, Fin.cases_zero,
        Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte]
      rfl
    · simp only [cubeWireLocation, hv, ↓reduceDIte, Fin.cases_zero,
        Equiv.symm_apply_apply, Fin.val_zero, ↓reduceIte]
  · by_cases hv : v.val < p*aa
    · simp only [cubeWireLocation, hv, ↓reduceDIte, Fin.cases_succ,
        Fin.val_succ, Nat.add_sub_cancel,
        Nat.add_one_ne_zero, ↓reduceIte]
      change (e.symm (e _)).val = _
      rw [Equiv.symm_apply_apply]
      rfl
    · simp only [cubeWireLocation, hv, ↓reduceDIte, Fin.cases_succ,
        Fin.val_succ, Nat.add_sub_cancel,
        Nat.add_one_ne_zero, ↓reduceIte]
      change (e.symm (e _)).val = _
      rw [Equiv.symm_apply_apply]
      rfl

end PCP.HarshaSudan
