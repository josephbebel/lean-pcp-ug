import PCP.BGHSV05.Circuit.Conjunction
import PCP.BGHSV05.Theorem26.BudgetChain

/-!
# Decision circuits for hitter repetition

Hitter repetition (`PCP.BGHSV04.PCPPVerifier.hitterRepeat`), the error-reduction step of
Lemma 2.11 of Ben-Sasson, Goldreich, Harsha, Sudan and Vadhan, *Robust PCPs of Proximity, Shorter
PCPs and Applications to Coding*, preserves a decision-circuit presentation of the local
predicate, by conjoining one disjoint copy of the base circuit per hitter query
(`exists_hitterRepeatCircuitPresentation`, `DecisionPresentedWithin.hitterRepeat`), and preserves
nonempty local accepting sets (`hitterRepeat_acceptLocal_nonempty`).
-/

namespace PCP.BGHSV05

open PCP.BGHSV04

section

noncomputable section

/-- Transport a presentation across numerical equalities in its input and gate counts. -/
def CircuitPresentation.castSizes {X : Type} {K K' gates gates' : ℕ}
    {L : PairLanguage X K 1}
    (P : CircuitPresentation X K gates L) (hK : K = K') (hg : gates = gates') :
    CircuitPresentation X K' gates'
      (fun x y => L x (fun i => y (Fin.cast hK i))) := by
  subst K'
  subst gates'
  simpa using P

theorem finProdFinEquiv_zero {q : ℕ} (k : Fin q) :
    finProdFinEquiv ((0 : Fin 1), k) =
      Fin.cast (Nat.one_mul q).symm k := by
  apply Fin.ext
  simp [finProdFinEquiv_apply_val]

theorem finProdFinEquiv_castSucc {t q : ℕ} (j : Fin t) (k : Fin q) :
    Fin.cast (Nat.succ_mul t q).symm
        (Fin.castAdd q (finProdFinEquiv (j, k))) =
      finProdFinEquiv (Fin.castSucc j, k) := by
  apply Fin.ext
  simp [finProdFinEquiv_apply_val]

theorem finProdFinEquiv_last {t q : ℕ} (k : Fin q) :
    Fin.cast (Nat.succ_mul t q).symm (Fin.natAdd (t * q) k) =
      finProdFinEquiv (Fin.last t, k) := by
  apply Fin.ext
  simp [finProdFinEquiv_apply_val, Nat.mul_comm, Nat.add_comm]

/-- Conjoin `t > 0` uniformly sized circuit presentations on the consecutive blocks selected by
`finProdFinEquiv`. The construction has exactly `t * gates + (t - 1)` gates. -/
theorem exists_finBlockConjunctionCircuitPresentation {t q gates : ℕ} {X : Type}
    (ht : 0 < t) (L : Fin t → PairLanguage X q 1)
    (P : ∀ j, CircuitPresentation X q gates (L j)) :
    Nonempty (CircuitPresentation X (t * q) (t * gates + (t - 1))
      (fun x y => ∀ j, L j x (fun k => y (finProdFinEquiv (j, k))))) := by
  induction t with
  | zero => omega
  | succ t ih =>
      by_cases ht0 : t = 0
      · subst t
        let P0 := P (Fin.last 0)
        let Pcast := CircuitPresentation.castSizes
          (K' := 1 * q) (gates' := 1 * gates + (1 - 1)) P0
          (Nat.one_mul q).symm (by omega)
        refine ⟨{
          circuit := Pcast.circuit
          numVars_eq := Pcast.numVars_eq
          decides := ?_
        }⟩
        intro x y
        rw [← Pcast.decides]
        constructor
        · intro h
          simpa [Pcast, P0, finProdFinEquiv_zero] using h (0 : Fin 1)
        · intro h j
          have hj : j = 0 := Fin.eq_zero j
          subst j
          simpa [Pcast, P0, finProdFinEquiv_zero] using h
      · have htpos : 0 < t := Nat.pos_of_ne_zero ht0
        let Lprev : Fin t → PairLanguage X q 1 := fun j => L (Fin.castSucc j)
        obtain ⟨Pprev⟩ := ih htpos Lprev (fun j => P (Fin.castSucc j))
        let Plast := P (Fin.last t)
        let Ppair := Pprev.andDisjoint Plast
        have hK : t * q + q = (t + 1) * q := (Nat.succ_mul t q).symm
        have hgates :
            (t * gates + (t - 1)) + gates + 1 =
              (t + 1) * gates + ((t + 1) - 1) := by
          rw [Nat.succ_mul]
          omega
        let Pcast := CircuitPresentation.castSizes Ppair hK hgates
        refine ⟨{
          circuit := Pcast.circuit
          numVars_eq := Pcast.numVars_eq
          decides := ?_
        }⟩
        intro x y
        rw [← Pcast.decides]
        constructor
        · intro h
          constructor
          · intro i
            simpa [Pcast, Ppair, Lprev, finProdFinEquiv_castSucc] using
              h (Fin.castSucc i)
          · simpa [Pcast, Ppair, Plast, finProdFinEquiv_last] using h (Fin.last t)
        · rintro ⟨hprev, hlast⟩ j
          refine Fin.lastCases ?_ (fun i => ?_) j
          · simpa [Pcast, Ppair, Plast, finProdFinEquiv_last] using hlast
          · simpa [Pcast, Ppair, Lprev, finProdFinEquiv_castSucc] using hprev i

/-- Hitter repetition preserves an explicit circuit presentation, using one disjoint copy of the
base decision circuit per hitter query and a final conjunction tree. -/
theorem exists_hitterRepeatCircuitPresentation
    {X : Type} {K proofLen queryCount gates : ℕ}
    {Rand Sample : Type} [Fintype Rand] [Fintype Sample]
    {L : PairLanguage X K 1} {δ s ε : ℝ} {t : ℕ}
    (V : PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε) (ht : 0 < t)
    (P : CircuitPresentation (X × Rand) queryCount gates (compositionInnerLang V)) :
    Nonempty (CircuitPresentation (X × Sample) (t * queryCount)
      (t * gates + (t - 1)) (compositionInnerLang (V.hitterRepeat H))) := by
  let Lj : Fin t → PairLanguage (X × Sample) queryCount 1 :=
    fun j (p : X × Sample) (y : ImplicitInput queryCount 1) =>
      compositionInnerLang V (p.1, H.queries p.2 j) y
  let Pj : ∀ j, CircuitPresentation (X × Sample) queryCount gates (Lj j) := fun j =>
    P.comp fun (p : X × Sample) => (p.1, H.queries p.2 j)
  obtain ⟨Pall⟩ := exists_finBlockConjunctionCircuitPresentation ht Lj Pj
  refine ⟨{
    circuit := Pall.circuit
    numVars_eq := Pall.numVars_eq
    decides := ?_
  }⟩
  intro p y
  rw [← Pall.decides]
  rfl

/-- **Hitter repetition preserves nonempty local accepting sets.**

The local predicate of `PCP.BGHSV04.PCPPVerifier.hitterRepeatQueryVerifier` is the conjunction,
over the `t` sampled base random strings, of the base local predicate on the corresponding block
of the local view.  So a choice of base witness at each sampled random string assembles, through
`finProdFinEquiv`, into a witness for the repetition. -/
theorem hitterRepeat_acceptLocal_nonempty
    {X : Type} {K proofLen queryCount : ℕ}
    {Rand Sample : Type} [Fintype Rand] [Fintype Sample]
    {L : PairLanguage X K 1} {δ s ε : ℝ} {t : ℕ}
    (V : PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hV : ∀ (x : X) (R : Rand), ∃ w, V.toQueryVerifier.acceptLocal x R w)
    (x : X) (ω : Sample) :
    ∃ w, (V.hitterRepeat H).toQueryVerifier.acceptLocal x ω w := by
  classical
  choose w hw using fun j : Fin t => hV x (H.queries ω j)
  refine ⟨fun i => w (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2, fun j => ?_⟩
  have hblock :
      (fun k : Fin queryCount =>
          w (finProdFinEquiv.symm (finProdFinEquiv (j, k))).1
            (finProdFinEquiv.symm (finProdFinEquiv (j, k))).2) = w j := by
    funext k
    simp
  rw [hblock]
  exact hw j

/-- `LangInhabited` of the inner language `compositionInnerLang` passes from `V` to
`V.hitterRepeat H`. -/
theorem hitterRepeat_langInhabited
    {X : Type} {K proofLen queryCount : ℕ}
    {Rand Sample : Type} [Fintype Rand] [Fintype Sample]
    {L : PairLanguage X K 1} {δ s ε : ℝ} {t : ℕ}
    (V : PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε)
    (hV : LangInhabited (compositionInnerLang V)) :
    LangInhabited (compositionInnerLang (V.hitterRepeat H)) :=
  (langInhabited_compositionInnerLang_iff _).2 fun x ω =>
    hitterRepeat_acceptLocal_nonempty V H
      ((langInhabited_compositionInnerLang_iff _).1 hV) x ω

/-- For `0 < t`: if the local predicate of `V` has a decision circuit within the gate bound `B`,
and `t * B queryCount + (t - 1) ≤ B' (t * queryCount)`, then the local predicate of the hitter
repetition `V.hitterRepeat H` has one within `B'`. -/
theorem DecisionPresentedWithin.hitterRepeat
    {B B' : ℕ → ℕ} {X : Type} {K proofLen queryCount : ℕ}
    {Rand Sample : Type} [Fintype Rand] [Fintype Sample]
    {L : PairLanguage X K 1} {δ s ε : ℝ} {t : ℕ}
    (V : PCPPVerifier X K proofLen 1 queryCount Rand L δ s)
    (H : PCP.HitterSampler Rand Sample t s ε) (ht : 0 < t)
    (hV : DecisionPresentedWithin B V)
    (hbudget : t * B queryCount + (t - 1) ≤ B' (t * queryCount)) :
    DecisionPresentedWithin B' (V.hitterRepeat H) := by
  obtain ⟨gates, hqg, hgB, ⟨P⟩⟩ := hV
  refine ⟨t * gates + (t - 1), ?_, ?_, ?_⟩
  · exact (Nat.mul_le_mul_left t hqg).trans (Nat.le_add_right _ _)
  · exact (Nat.add_le_add_right (Nat.mul_le_mul_left t hgB) _).trans hbudget
  · exact exists_hitterRepeatCircuitPresentation V H ht P

end

end
end PCP.BGHSV05
