import Grassmann.Affine.BLR.ApproxHomomorphism
import Grassmann.Affine.FiniteDifference.SemidirectGroup

/-!
# BLR stability for derivative cocycles

A family `Q : V → V → K` of candidate derivatives, with every `Q h` in a function code `C`, defines
the map `h ↦ (Q h, h)` into the semidirect product `SemidirectElement C` of
`Grassmann.Affine.Cocycle.CodeDistance`. This map is a homomorphism exactly when `Q` satisfies the
cocycle law `Q (h + k) = fun x => Q h (x + k) + Q k x`. Viewing the additive group `V`
multiplicatively, the Blum–Luby–Rubinfeld (BLR) stability theorem
`ApproxHomomorphism.exists_hom_close_of_homFailure_le` turns a small cocycle-failure probability
into an exact cocycle `Q'` with every `Q' h` in `C` and `Q h = Q' h` for most `h`
(`exists_exactFunctionalCocycle_close_of_functionalCocycleFailure_le`). Combined with the
code-distance bound, the same holds when only the pointwise failure probability over triples
`(h, k, x)` is small (`exists_exactFunctionalCocycle_close_of_pointCocycleFailure_le`).
-/

namespace Grassmann.Affine

noncomputable section

namespace FiniteDifference

variable {V K : Type*}

namespace FunctionCode

variable [Fintype V] [AddCommGroup V] [AddCommGroup K]

/-- The additive group `V` as its multiplicative copy. -/
def additiveMultiplicativeEquiv : V ≃ Multiplicative V where
  toFun := Multiplicative.ofAdd
  invFun := Multiplicative.toAdd
  left_inv x := by
    rfl
  right_inv x := by
    rfl

/-- The identification of `Multiplicative V × Multiplicative V` with direction pairs `V × V`. -/
def multiplicativeDerivativeCocycleViewEquiv :
    Multiplicative V × Multiplicative V ≃ DerivativeCocycleView V where
  toFun sample := (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2)
  invFun view := (Multiplicative.ofAdd view.1, Multiplicative.ofAdd view.2)
  left_inv sample := by
    ext <;> rfl
  right_inv view := by
    rfl

/-- The map `h ↦ (Q h, h)` from the multiplicative copy of `V` to the semidirect product. -/
def semidirectApproxMap (C : FunctionCode V K)
    (Q : V → V → K) (hQ : ∀ h : V, C.Code (Q h)) :
    Multiplicative V → SemidirectElement C :=
  fun h => semidirectOf C Q hQ (Multiplicative.toAdd h)

/-- The direction coordinate of a semidirect element, as an element of `Multiplicative V`. -/
def semidirectDirection (C : FunctionCode V K)
    (a : SemidirectElement C) : Multiplicative V :=
  Multiplicative.ofAdd a.2

theorem semidirectDirection_mul
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    (a b : SemidirectElement C) :
    semidirectDirection C (a * b) =
      semidirectDirection C a * semidirectDirection C b := by
  rfl

/--
The map `h ↦ (Q h, h)` fails the homomorphism test at `(h, k)` exactly when `Q` fails the cocycle
law `Q (h + k) = fun x => Q h (x + k) + Q k x` there.
-/
theorem semidirectApproxMap_homFailure_iff_functionalCocycleFailure
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    {Q : V → V → K} (hQ : ∀ h : V, C.Code (Q h))
    (sample : Multiplicative V × Multiplicative V) :
    ApproxHomomorphism.homFailure (semidirectApproxMap C Q hQ) sample ↔
      functionalCocycleFailure Q
        (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2) := by
  change semidirectHomFailure C Q hQ
      (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2) ↔
    functionalCocycleFailure Q
      (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2)
  exact semidirectHomFailure_iff_functionalCocycleFailure C hQ
    (Multiplicative.toAdd sample.1, Multiplicative.toAdd sample.2)

/--
Probability form of `semidirectApproxMap_homFailure_iff_functionalCocycleFailure`: semidirect
homomorphism-test failure has the same probability as functional cocycle failure.
-/
theorem semidirectApproxMap_homFailure_eventProb_eq_functionalCocycleFailure
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    {Q : V → V → K} (hQ : ∀ h : V, C.Code (Q h)) :
    Probability.eventProb
        (ApproxHomomorphism.homFailure (semidirectApproxMap C Q hQ)) =
      Probability.eventProb (functionalCocycleFailure Q) := by
  exact Probability.eventProb_equiv
    (multiplicativeDerivativeCocycleViewEquiv (V := V))
    (ApproxHomomorphism.homFailure (semidirectApproxMap C Q hQ))
    (functionalCocycleFailure Q)
    (fun sample =>
      semidirectApproxMap_homFailure_iff_functionalCocycleFailure C hQ sample)

/--
BLR stability for `h ↦ (Q h, h)`: if `Q` fails the cocycle law on at most an `ε` fraction of pairs
`(h, k)` and `6ε < 1`, then some homomorphism into the semidirect product agrees with
`h ↦ (Q h, h)` outside a set of directions of density at most `3ε`.
-/
theorem exists_semidirect_hom_close_of_functionalCocycleFailure_le
    [Nonempty V]
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    [Fintype (SemidirectElement C)] [DecidableEq (SemidirectElement C)]
    {Q : V → V → K} (hQ : ∀ h : V, C.Code (Q h)) {ε : ℝ}
    (hfunc : Probability.eventProb (functionalCocycleFailure Q) ≤ ε)
    (hsmall : 6 * ε < 1) :
    ∃ Phi : Multiplicative V → SemidirectElement C,
      (∀ h k : Multiplicative V, Phi (h * k) = Phi h * Phi k) ∧
        Probability.eventProb
          (fun h : Multiplicative V => semidirectApproxMap C Q hQ h ≠ Phi h) ≤
            3 * ε := by
  have : Nonempty (SemidirectElement C) := ⟨1⟩
  apply ApproxHomomorphism.exists_hom_close_of_homFailure_le
    (F := semidirectApproxMap C Q hQ)
  · rw [semidirectApproxMap_homFailure_eventProb_eq_functionalCocycleFailure C hQ]
    exact hfunc
  · exact hsmall

/--
If a homomorphism `Phi` into the semidirect product differs from `h ↦ (Q h, h)` on less than half
of the directions, then the direction coordinate of `Phi h` is `h` for every `h`.
-/
theorem semidirect_hom_direction_eq_id_of_close
    [Nonempty V]
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    (Q : V → V → K) (hQ : ∀ h : V, C.Code (Q h))
    (Phi : Multiplicative V → SemidirectElement C)
    (hhom : ∀ h k : Multiplicative V, Phi (h * k) = Phi h * Phi k)
    {ε : ℝ}
    (hclose :
      Probability.eventProb
        (fun h : Multiplicative V => semidirectApproxMap C Q hQ h ≠ Phi h) ≤ ε)
    (hsmall : ε < 1 / 2) :
    ∀ h : Multiplicative V, (Phi h).2 = Multiplicative.toAdd h := by
  classical
  let Psi : Multiplicative V → Multiplicative V :=
    fun h => semidirectDirection C (Phi h)
  have hPsi_hom : ∀ h k : Multiplicative V, Psi (h * k) = Psi h * Psi k := by
    intro h k
    unfold Psi
    rw [hhom h k]
    exact semidirectDirection_mul C (Phi h) (Phi k)
  have hmoved_le :
      Probability.eventProb (fun h : Multiplicative V => Psi h ≠ h) ≤
        Probability.eventProb
          (fun h : Multiplicative V => semidirectApproxMap C Q hQ h ≠ Phi h) := by
    apply Probability.eventProb_mono
    intro h hmove heq
    apply hmove
    have hdir : (Phi h).2 = Multiplicative.toAdd h := by
      have hsnd := congrArg Prod.snd heq
      simpa [semidirectApproxMap, semidirectOf] using hsnd.symm
    simp [Psi, semidirectDirection, hdir]
  have hmoved_lt :
      Probability.eventProb (fun h : Multiplicative V => Psi h ≠ h) < 1 / 2 :=
    lt_of_le_of_lt (hmoved_le.trans hclose) hsmall
  have hPsi_id :=
    ApproxHomomorphism.hom_eq_id_of_moved_eventProb_lt_half Psi hPsi_hom hmoved_lt
  intro h
  have hid := hPsi_id h
  simpa [Psi, semidirectDirection] using congrArg Multiplicative.toAdd hid

/-- The codeword coordinate of `Phi h`, as a function `V → K`; for a homomorphism `Phi` with
direction coordinate the identity it is an exact cocycle (`exactFunctionalCocycleOfHom_exact`). -/
def exactFunctionalCocycleOfHom
    (C : FunctionCode V K)
    (Phi : Multiplicative V → SemidirectElement C) (h : V) (x : V) : K :=
  (Phi (Multiplicative.ofAdd h)).1.1 x

theorem exactFunctionalCocycleOfHom_mem
    (C : FunctionCode V K)
    (Phi : Multiplicative V → SemidirectElement C) (h : V) :
    C.Code (exactFunctionalCocycleOfHom C Phi h) :=
  (Phi (Multiplicative.ofAdd h)).1.2

theorem exactFunctionalCocycleOfHom_exact
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    (Phi : Multiplicative V → SemidirectElement C)
    (hhom : ∀ h k : Multiplicative V, Phi (h * k) = Phi h * Phi k)
    (hdir : ∀ h : Multiplicative V, (Phi h).2 = Multiplicative.toAdd h) :
    ∀ h k : V,
      exactFunctionalCocycleOfHom C Phi (h + k) =
        fun x : V =>
          exactFunctionalCocycleOfHom C Phi h (x + k) +
            exactFunctionalCocycleOfHom C Phi k x := by
  intro h k
  funext x
  have hmul :
      Phi (Multiplicative.ofAdd (h + k)) =
        Phi (Multiplicative.ofAdd h) * Phi (Multiplicative.ofAdd k) := by
    simpa using hhom (Multiplicative.ofAdd h) (Multiplicative.ofAdd k)
  have hpoint := congrArg (fun a : SemidirectElement C => a.1.1 x) hmul
  simpa [exactFunctionalCocycleOfHom, semidirect_mul_eq, semidirectMul,
    hdir (Multiplicative.ofAdd k)] using hpoint

/--
Approximate cocycle exactification at the level of codewords: if `Q` fails the cocycle law on at
most an `ε` fraction of direction pairs and `6ε < 1`, then there is an exact cocycle `Q'` with every
`Q' h` in the code and `Q h ≠ Q' h` for at most a `3ε` fraction of directions `h`.
-/
theorem exists_exactFunctionalCocycle_close_of_functionalCocycleFailure_le
    [Nonempty V]
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    [Fintype (SemidirectElement C)] [DecidableEq (SemidirectElement C)]
    {Q : V → V → K} (hQ : ∀ h : V, C.Code (Q h)) {ε : ℝ}
    (hfunc : Probability.eventProb (functionalCocycleFailure Q) ≤ ε)
    (hsmall : 6 * ε < 1) :
    ∃ Q' : V → V → K,
      (∀ h : V, C.Code (Q' h)) ∧
        (∀ h k : V, Q' (h + k) = fun x : V => Q' h (x + k) + Q' k x) ∧
          Probability.eventProb (fun h : V => Q h ≠ Q' h) ≤ 3 * ε := by
  rcases exists_semidirect_hom_close_of_functionalCocycleFailure_le
      (C := C) hQ hfunc hsmall with
    ⟨Phi, hPhi_hom, hPhi_close⟩
  let Q' : V → V → K := exactFunctionalCocycleOfHom C Phi
  have hdir : ∀ h : Multiplicative V, (Phi h).2 = Multiplicative.toAdd h := by
    apply semidirect_hom_direction_eq_id_of_close C Q hQ Phi hPhi_hom hPhi_close
    nlinarith
  have hclose_mul :
      Probability.eventProb
          (fun h : V => semidirectApproxMap C Q hQ (Multiplicative.ofAdd h) ≠
            Phi (Multiplicative.ofAdd h)) ≤
        3 * ε := by
    have heq :
        Probability.eventProb
            (fun h : V => semidirectApproxMap C Q hQ (Multiplicative.ofAdd h) ≠
              Phi (Multiplicative.ofAdd h)) =
          Probability.eventProb
            (fun h : Multiplicative V => semidirectApproxMap C Q hQ h ≠ Phi h) := by
      exact Probability.eventProb_equiv
        (additiveMultiplicativeEquiv (V := V))
        (fun h : V => semidirectApproxMap C Q hQ (Multiplicative.ofAdd h) ≠
          Phi (Multiplicative.ofAdd h))
        (fun h : Multiplicative V => semidirectApproxMap C Q hQ h ≠ Phi h)
        (fun _ => Iff.rfl)
    rw [heq]
    exact hPhi_close
  refine ⟨Q', ?_, ?_, ?_⟩
  · intro h
    exact exactFunctionalCocycleOfHom_mem C Phi h
  · exact exactFunctionalCocycleOfHom_exact C Phi hPhi_hom hdir
  · have hsubset :
        ∀ h : V,
          Q h ≠ Q' h →
            semidirectApproxMap C Q hQ (Multiplicative.ofAdd h) ≠
              Phi (Multiplicative.ofAdd h) := by
      intro h hneq heq
      apply hneq
      have hfirst := congrArg Prod.fst heq
      exact congrArg Subtype.val hfirst
    exact (Probability.eventProb_mono hsubset).trans hclose_mul

/--
Approximate cocycle exactification from pointwise samples. If the pointwise cocycle law
`Q (h + k) x = Q h (x + k) + Q k x` fails with probability at most `ζ` over uniform triples and
`6 (ζ / δ) < 1`, where `δ = C.distanceLower`, then there is an exact cocycle `Q'` in the code with
`Q h ≠ Q' h` for at most a `3 ζ / δ` fraction of `h`, and `Q h x ≠ Q' h x` for at most a
`3 ζ / δ` fraction of pairs `(h, x)`. The proof combines
`functionalCocycleFailure_eventProb_le_pointFailure_div_distance` with
`exists_exactFunctionalCocycle_close_of_functionalCocycleFailure_le`.
-/
theorem exists_exactFunctionalCocycle_close_of_pointCocycleFailure_le
    [Nonempty V]
    (C : FunctionCode V K) [C.AdditiveGroupClosure]
    [Fintype (SemidirectElement C)] [DecidableEq (SemidirectElement C)]
    {Q : V → V → K} (hQ : ∀ h : V, C.Code (Q h)) {ζ : ℝ}
    (hpoint : Probability.eventProb (derivativeCocycleSampleFailure Q) ≤ ζ)
    (hsmall : 6 * (ζ / C.distanceLower) < 1) :
    ∃ Q' : V → V → K,
      (∀ h : V, C.Code (Q' h)) ∧
        (∀ h k : V, Q' (h + k) = fun x : V => Q' h (x + k) + Q' k x) ∧
          Probability.eventProb (fun h : V => Q h ≠ Q' h) ≤
            3 * (ζ / C.distanceLower) ∧
            Probability.eventProb
              (fun sample : V × V => Q sample.1 sample.2 ≠ Q' sample.1 sample.2) ≤
                3 * (ζ / C.distanceLower) := by
  have hfunc :
      Probability.eventProb (functionalCocycleFailure Q) ≤ ζ / C.distanceLower :=
    C.functionalCocycleFailure_eventProb_le_pointFailure_div_distance hQ hpoint
  rcases exists_exactFunctionalCocycle_close_of_functionalCocycleFailure_le
      (C := C) hQ hfunc hsmall with
    ⟨Q', hQ', hexact, hclose_code⟩
  have hclose_point :
      Probability.eventProb
          (fun sample : V × V => Q sample.1 sample.2 ≠ Q' sample.1 sample.2) ≤
        3 * (ζ / C.distanceLower) := by
    have hsubset :
        ∀ sample : V × V,
          Q sample.1 sample.2 ≠ Q' sample.1 sample.2 →
            Q sample.1 ≠ Q' sample.1 := by
      intro sample hval heq
      exact hval (congrFun heq sample.2)
    calc
      Probability.eventProb
          (fun sample : V × V => Q sample.1 sample.2 ≠ Q' sample.1 sample.2)
          ≤ Probability.eventProb (fun sample : V × V => Q sample.1 ≠ Q' sample.1) :=
            Probability.eventProb_mono hsubset
      _ = Probability.eventProb (fun h : V => Q h ≠ Q' h) :=
            ApproxHomomorphism.eventProb_prod_fst_eq (fun h : V => Q h ≠ Q' h)
      _ ≤ 3 * (ζ / C.distanceLower) :=
            hclose_code
  exact ⟨Q', hQ', hexact, hclose_code, hclose_point⟩

end FunctionCode

end FiniteDifference

end

end Grassmann.Affine
