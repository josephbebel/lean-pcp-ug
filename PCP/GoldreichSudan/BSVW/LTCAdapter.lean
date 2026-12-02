import PCP.GoldreichSudan.Codes.BinaryBlockTransport
import PCP.BSVW03.LocallyTestableCodes

/-!
# Linear codeword testers as `Fin`-indexed testers

A `LinearCodewordTester` uses an arbitrary finite randomness type and reads its local view as one
flat vector, whereas `PCP.BSVW03.LTCFamily` (the locally testable code families of Lemma 5.1 of
Ben-Sasson, Sudan, Vadhan and Wigderson) uses `Fin`-indexed coins and a view indexed by query and
then by position in the block. This file reindexes a linear tester along an equivalence
`Rand ≃ Fin |Rand|` (`finQuery`, `finAccept`) and proves that the rejection probability is
unchanged (`finRejectionProb_eq_tester_rejProb`). It also shows that expanding a block code over
the binary basis of `F` keeps its encoder injective.
-/

namespace PCP.GoldreichSudan
section

open PCP.BSVW03

noncomputable section

variable {F : Type*} [Field F] [Algebra (ZMod 2) F]
variable {k ell K N n q : ℕ} {Rand : Type*} [Fintype Rand]

/-- If the encoder of `C` is injective, so is the encoder of its binary expansion. -/
theorem binaryBlockCode_encode_injective
    (b : Module.Basis (Fin k) (ZMod 2) F) (C : BlockCode F ell K N)
    (hC : Function.Injective C.encode) :
    Function.Injective (binaryBlockCode b C).encode := by
  intro x y hxy
  apply basisDecodeVector_injective b
  apply hC
  funext i
  have hi := congrFun hxy i
  exact basisEncodeVector_injective b hi

/-- The query map of a tester `T`, with random tapes indexed by `Fin |Rand|` through `e`. -/
def finQuery (T : LinearCodewordTester F n ell q Rand)
    (e : Rand ≃ Fin (Fintype.card Rand)) :
    Fin (Fintype.card Rand) → Fin q → Fin n :=
  fun R i => T.query (e.symm R) i

/-- Flattens a query-indexed tuple of block symbols to a vector indexed by `Fin (q * ell)`, in the
order of `LinearCodewordTester.view`. -/
def flattenView (v : PCP.RobustLTC.Word (Fin q) (Sym F ell)) : Fin (q * ell) → F :=
  fun i => v (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2

/-- The acceptance sets of a tester `T`, with random tapes indexed by `Fin |Rand|` through `e`:
a local view is accepted when its flattening satisfies `T`'s linear condition. -/
def finAccept (T : LinearCodewordTester F n ell q Rand)
    (e : Rand ≃ Fin (Fintype.card Rand)) :
    Fin (Fintype.card Rand) → Set (PCP.RobustLTC.Word (Fin q) (Sym F ell)) :=
  fun R => {v | (T.cond (e.symm R)).Sat (flattenView v)}

omit [Algebra (ZMod 2) F] in
/-- Flattening the `PCP.BSVW03.localView` of `finQuery T e` gives the view of `T`. -/
theorem flattenView_localView_eq_view (T : LinearCodewordTester F n ell q Rand)
    (e : Rand ≃ Fin (Fintype.card Rand))
    (R : Fin (Fintype.card Rand)) (w : Fin n → Sym F ell) :
    flattenView (PCP.BSVW03.localView (finQuery T e R) w) = T.view w (e.symm R) := by
  funext i
  simp [flattenView, PCP.BSVW03.localView, finQuery, LinearCodewordTester.view]

omit [Algebra (ZMod 2) F] in
/-- At the tape index `e R`, the reindexed tester accepts `w` iff `T` accepts `w` on tape `R`. -/
theorem finAccept_mem_iff_accepts (T : LinearCodewordTester F n ell q Rand)
    (e : Rand ≃ Fin (Fintype.card Rand))
    (R : Rand) (w : Fin n → Sym F ell) :
    PCP.BSVW03.localView (finQuery T e (e R)) w ∈ finAccept T e (e R) ↔
      T.accepts w R := by
  unfold finAccept
  change (T.cond (e.symm (e R))).Sat
      (flattenView (PCP.BSVW03.localView (finQuery T e (e R)) w)) ↔ _
  rw [flattenView_localView_eq_view]
  simp [LinearCodewordTester.accepts]

omit [Algebra (ZMod 2) F] in
/-- At the tape index `R`, the reindexed tester accepts `w` iff `T` accepts `w` on tape
`e.symm R`. -/
theorem finAccept_localView_mem_iff (T : LinearCodewordTester F n ell q Rand)
    (e : Rand ≃ Fin (Fintype.card Rand))
    (R : Fin (Fintype.card Rand)) (w : Fin n → Sym F ell) :
    PCP.BSVW03.localView (finQuery T e R) w ∈ finAccept T e R ↔
      T.accepts w (e.symm R) := by
  unfold finAccept
  change (T.cond (e.symm R)).Sat
      (flattenView (PCP.BSVW03.localView (finQuery T e R) w)) ↔ _
  rw [flattenView_localView_eq_view]
  rfl

omit [Algebra (ZMod 2) F] in
/-- The reindexed tester rejects each word with the same probability as `T`. -/
theorem finRejectionProb_eq_tester_rejProb
    (T : LinearCodewordTester F n ell q Rand)
    (e : Rand ≃ Fin (Fintype.card Rand))
    (w : Fin n → Sym F ell) :
    PCP.BSVW03.rejectionProb (finQuery T e) (finAccept T e) w = T.rejProb w := by
  classical
  unfold PCP.BSVW03.rejectionProb
  have hfin := Probability.eventProb_eq_filter_card_div
    (fun R : Fin (Fintype.card Rand) =>
      PCP.BSVW03.localView (finQuery T e R) w ∉ finAccept T e R)
  calc
    (((Finset.univ : Finset (Fin (Fintype.card Rand))).filter
        (fun R => PCP.BSVW03.localView (finQuery T e R) w ∉ finAccept T e R)).card : ℝ) /
        (Fintype.card Rand : ℝ) =
        Probability.eventProb (fun R : Fin (Fintype.card Rand) =>
          PCP.BSVW03.localView (finQuery T e R) w ∉ finAccept T e R) := by
            rw [hfin]
            have hcard : Fintype.card (Fin (Fintype.card Rand)) =
                Fintype.card Rand := by simp
            rw [hcard]
            congr 1
            norm_cast
            apply congrArg Finset.card
            apply Finset.ext
            intro R
            simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    _ = Probability.eventProb (fun R : Rand => ¬ T.accepts w R) := by
      symm
      apply Probability.eventProb_equiv e
      intro R
      exact (not_congr (finAccept_mem_iff_accepts T e R w)).symm
    _ = T.rejProb w := rfl

end
end
end PCP.GoldreichSudan
