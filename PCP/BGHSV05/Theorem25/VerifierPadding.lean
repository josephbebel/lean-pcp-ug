import PCP.BGHSV05.Core
import PCP.BGHSV05.FieldCSP.RandomCarrier
import PCP.BGHSV05.FieldCSP.SharedSeed

/-! Proximity, proof-length, and query-count padding for PCPP verifiers. -/

namespace PCP.BGHSV05

noncomputable section

/-! ## Generic PCPP glue

Two structural transports of `PCP.BGHSV04.PCPPVerifier` used to move the construction's raw
parameters onto the family's canonical ones. -/

/-- A PCPP verifier at proximity `δ'` is a PCPP verifier at any larger proximity `δ`: a `δ`-far
implicit input is in particular `δ'`-far. -/
def Short.PCPPVerifier.ofProximityLe
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ δ' s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ' s)
    (hδ : δ' ≤ δ) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s where
  toQueryVerifier := V.toQueryVerifier
  completeness := V.completeness
  soundness := by
    intro x y hfar π
    refine V.soundness x y ?_ π
    intro y' hy'
    exact hδ.trans (hfar y' hy')

/-! ### Padding the proof length

The family pins the proof length at the paper's `2 ^ r * q`; the construction supplies some
smaller length.  Padding adds unread positions, so completeness extends the honest proof by
zeros and soundness restricts the adversarial proof. -/

/-- Reindexing the combined oracle along the proof-padding inclusion restricts the proof. -/
theorem combineProof_castLE {K proofLen proofLen' answerBits : ℕ}
    (h : K + proofLen ≤ K + proofLen')
    (y : PCP.BGHSV04.ImplicitInput K answerBits) (π : Fin proofLen' → Fin (2 ^ answerBits))
    (j : Fin (K + proofLen)) :
    PCP.BGHSV04.combineProof y π (Fin.castLE h j) =
      PCP.BGHSV04.combineProof y (fun i : Fin proofLen => π (Fin.castLE (by omega) i)) j := by
  induction j using Fin.addCases with
  | left i =>
      have hidx : Fin.castLE h (Fin.castAdd proofLen i) = Fin.castAdd proofLen' i := by
        apply Fin.ext; rfl
      rw [hidx]
      simp [PCP.BGHSV04.combineProof]
  | right i =>
      have hidx : Fin.castLE h (Fin.natAdd K i) =
          Fin.natAdd K (Fin.castLE (by omega : proofLen ≤ proofLen') i) := by
        apply Fin.ext; simp
      rw [hidx]
      simp [PCP.BGHSV04.combineProof]

/-- A PCPP verifier with proof length `proofLen` is one with any larger proof length. -/
def Short.PCPPVerifier.padProof
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (proofLen' : ℕ) (hp : proofLen ≤ proofLen') :
    PCP.BGHSV04.PCPPVerifier X K proofLen' answerBits queryCount Rand L δ s := by
  classical
  have hK : K + proofLen ≤ K + proofLen' := by omega
  refine
    { toQueryVerifier :=
        { query := fun x R i => Fin.castLE hK (V.toQueryVerifier.query x R i)
          acceptLocal := fun x R answers => V.toQueryVerifier.acceptLocal x R answers
          validProof := fun _ _ => True }
      completeness := ?_
      soundness := ?_ }
  · intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    refine ⟨fun i => if hi : i.val < proofLen then π ⟨i.val, hi⟩ else 0, ?_⟩
    intro R
    have hrestrict :
        (fun i : Fin proofLen =>
            (fun j : Fin proofLen' =>
              if hj : j.val < proofLen then π ⟨j.val, hj⟩ else 0)
              (Fin.castLE (by omega : proofLen ≤ proofLen') i)) = π := by
      funext i
      simp
    have hview :
        (fun i => PCP.BGHSV04.combineProof y
            (fun j : Fin proofLen' => if hj : j.val < proofLen then π ⟨j.val, hj⟩ else 0)
            (Fin.castLE hK (V.toQueryVerifier.query x R i))) =
          (fun i => PCP.BGHSV04.combineProof y π (V.toQueryVerifier.query x R i)) := by
      funext i
      rw [combineProof_castLE hK]
      rw [hrestrict]
    show V.toQueryVerifier.acceptLocal x R
      (fun i => PCP.BGHSV04.combineProof y
        (fun j : Fin proofLen' => if hj : j.val < proofLen then π ⟨j.val, hj⟩ else 0)
        (Fin.castLE hK (V.toQueryVerifier.query x R i)))
    rw [hview]
    exact hπ R
  · intro x y hfar π
    have hprob :
        PCP.QueryPCPVerifier.acceptanceProb
            { query := fun x R i => Fin.castLE hK (V.toQueryVerifier.query x R i)
              acceptLocal := fun x R answers => V.toQueryVerifier.acceptLocal x R answers
              validProof := fun _ _ => True } x (PCP.BGHSV04.combineProof y π) =
          V.toQueryVerifier.acceptanceProb x
            (PCP.BGHSV04.combineProof y (fun i : Fin proofLen => π (Fin.castLE (by omega) i))) := by
      unfold PCP.QueryPCPVerifier.acceptanceProb
      apply congrArg Probability.eventProb
      funext R
      have hview :
          (fun i => PCP.BGHSV04.combineProof y π (Fin.castLE hK (V.toQueryVerifier.query x R i))) =
            (fun i => PCP.BGHSV04.combineProof y
              (fun j : Fin proofLen => π (Fin.castLE hp j))
              (V.toQueryVerifier.query x R i)) := by
        funext i
        rw [combineProof_castLE hK]
      show V.toQueryVerifier.acceptLocal x R
          (fun i => PCP.BGHSV04.combineProof y π (Fin.castLE hK (V.toQueryVerifier.query x R i))) =
        V.toQueryVerifier.acceptLocal x R
          (fun i => PCP.BGHSV04.combineProof y (fun j : Fin proofLen => π (Fin.castLE hp j))
            (V.toQueryVerifier.query x R i))
      rw [hview]
    rw [hprob]
    exact V.soundness x y hfar _

/-! ### Padding the query count

The family pins the query count at one positive number `q`; the construction supplies some smaller
count.  Padding adds queries whose answers the local predicate discards, so acceptance — and hence
both completeness and soundness — is unchanged. -/

/-- A PCPP verifier making `queryCount` queries is one making any larger number of queries: the
extra positions read the oracle's first cell and the local predicate ignores their answers. -/
def Short.PCPPVerifier.padQuery
    {X : Type*} {K proofLen answerBits queryCount : ℕ} {Rand : Type*} [Fintype Rand]
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount Rand L δ s)
    (queryCount' : ℕ) (hq : queryCount ≤ queryCount') (hne : 0 < K + proofLen) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount' Rand L δ s := by
  classical
  let Vq : PCP.QueryPCPVerifier X (K + proofLen) answerBits queryCount' Rand :=
    { query := fun x R i =>
        if h : i.val < queryCount then V.toQueryVerifier.query x R ⟨i.val, h⟩
        else ⟨0, hne⟩
      acceptLocal := fun x R answers =>
        V.toQueryVerifier.acceptLocal x R (fun i => answers (Fin.castLE hq i))
      validProof := fun _ _ => True }
  have hlocal : ∀ (x : X) (proof : PCP.QueryProof (K + proofLen) answerBits) (R : Rand),
      Vq.accepts x proof R ↔ V.toQueryVerifier.accepts x proof R := by
    intro x proof R
    have hfun : (fun i : Fin queryCount =>
          proof (Vq.query x R (Fin.castLE hq i))) =
        (fun i : Fin queryCount => proof (V.toQueryVerifier.query x R i)) := by
      funext i
      have hi : (Fin.castLE hq i).val < queryCount := i.isLt
      show proof (dite ((Fin.castLE hq i).val < queryCount)
        (fun h => V.toQueryVerifier.query x R ⟨(Fin.castLE hq i).val, h⟩)
        (fun _ => ⟨0, hne⟩)) = _
      rw [dite_eq_left hi]
      rfl
    show V.toQueryVerifier.acceptLocal x R
        (fun i => proof (Vq.query x R (Fin.castLE hq i))) ↔ _
    rw [hfun]
    exact Iff.rfl
  refine { toQueryVerifier := Vq, completeness := ?_, soundness := ?_ }
  · intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    exact ⟨π, fun R => (hlocal x _ R).mpr (hπ R)⟩
  · intro x y hfar π
    have hprob : Vq.acceptanceProb x (PCP.BGHSV04.combineProof y π) =
        V.toQueryVerifier.acceptanceProb x (PCP.BGHSV04.combineProof y π) := by
      unfold PCP.QueryPCPVerifier.acceptanceProb
      apply congrArg Probability.eventProb
      funext R
      exact propext (hlocal x _ R)
    show Vq.acceptanceProb x (PCP.BGHSV04.combineProof y π) ≤ s
    rw [hprob]
    exact V.soundness x y hfar π

end

/-! ### Enlarging the canonical random carrier

The family pins the carrier at `Fin (2 ^ r m)` for one function `r`.  Enlarging the exponent along
a *balanced* map (`PCP.BGHSV05.exists_isBalanced_of_card_pow_two`) leaves every acceptance probability
unchanged, so it is sound; a general many-to-one map would not be. -/

/-- A PCPP verifier over `Fin (2 ^ a)` is a PCPP verifier over `Fin (2 ^ b)` for `a ≤ b`. -/
noncomputable def Short.PCPPVerifier.padRandom
    {X : Type*} {K proofLen answerBits queryCount a b : ℕ}
    {L : PCP.BGHSV04.PairLanguage X K answerBits} {δ s : ℝ}
    (V : PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount (Fin (2 ^ a)) L δ s)
    (hab : a ≤ b) :
    PCP.BGHSV04.PCPPVerifier X K proofLen answerBits queryCount (Fin (2 ^ b)) L δ s := by
  classical
  have hex := PCP.BGHSV05.exists_isBalanced_of_card_pow_two (A := Fin (2 ^ a)) (by simp) hab
  let p : Fin (2 ^ b) → Fin (2 ^ a) := hex.choose
  have hp : PCP.BGHSV05.IsBalanced p := hex.choose_spec
  have hne : Nonempty (Fin (2 ^ b)) := ⟨⟨0, Nat.two_pow_pos b⟩⟩
  refine
    { toQueryVerifier :=
        { query := fun x R i => V.toQueryVerifier.query x (p R) i
          acceptLocal := fun x R w => V.toQueryVerifier.acceptLocal x (p R) w
          validProof := V.toQueryVerifier.validProof }
      completeness := ?_
      soundness := ?_ }
  · intro x y hxy
    obtain ⟨π, hπ⟩ := V.completeness x y hxy
    exact ⟨π, fun R => hπ (p R)⟩
  · intro x y hfar π
    have heq :
        Probability.eventProb (fun R : Fin (2 ^ b) =>
            V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) (p R)) =
          Probability.eventProb (fun R : Fin (2 ^ a) =>
            V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) R) :=
      PCP.BGHSV05.eventProb_comp_of_isBalanced hp _
    show Probability.eventProb (fun R : Fin (2 ^ b) =>
      V.toQueryVerifier.accepts x (PCP.BGHSV04.combineProof y π) (p R)) ≤ s
    rw [heq]
    exact V.soundness x y hfar π

end PCP.BGHSV05
