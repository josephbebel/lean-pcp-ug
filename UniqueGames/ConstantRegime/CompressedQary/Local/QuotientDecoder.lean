import UniqueGames.LongCode.Soundness.LocalReduction
import UniqueGames.LongCode.Completeness

/-!
# UniqueGames.ConstantRegime.CompressedQary.Local.QuotientDecoder

Local quotient-table star tests for the compressed `q`-ary verifier.

The definitions here isolate the constant-size local test on a quotient label space `A`.
The strongest theorem currently proved from the existing folded-local-soundness package is the
quantitative endpoint-list propagation statement below.  A compatible-pair decoder statement
would require a stronger local ingredient than the generic cloud-candidate propagation lemma.
-/

namespace UniqueGames.ConstantRegime

open scoped BigOperators

noncomputable section

/-- Transport a quotient-label permutation on `A` to coordinates `Fin R`. -/
def localQuotientTransportFin
    {A : Type*} {R : ℕ} (ιA : A ≃ Fin R) (θ : Equiv.Perm A) :
    Equiv.Perm (Fin R) where
  toFun i := ιA (θ (ιA.symm i))
  invFun i := ιA (θ.symm (ιA.symm i))
  left_inv i := by
    simp
  right_inv i := by
    simp

@[simp]
theorem localQuotientTransportFin_apply
    {A : Type*} {R : ℕ} (ιA : A ≃ Fin R) (θ : Equiv.Perm A) (a : A) :
    localQuotientTransportFin ιA θ (ιA a) = ιA (θ a) := by
  simp [localQuotientTransportFin]

/-- The two-endpoint local star outer instance for quotient-table decoding. -/
def localQuotientStarOuter
    {A : Type*} [Fintype A] [DecidableEq A]
    {R : ℕ} (ιA : A ≃ Fin R) (θ : Equiv.Perm A) :
    LongCodeOuter R 2 where
  U := Unit
  V := Fin 2
  uFintype := inferInstance
  vFintype := inferInstance
  edgeVertex _ k := k
  edgePerm _ k :=
    if k = (0 : Fin 2) then Equiv.refl (Fin R) else localQuotientTransportFin ιA θ

@[simp]
theorem localQuotientStarOuter_edgeVertex
    {A : Type*} [Fintype A] [DecidableEq A]
    {R : ℕ} (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (k : Fin 2) :
    (localQuotientStarOuter ιA θ).edgeVertex () k = k := rfl

@[simp]
theorem localQuotientStarOuter_edgePerm_zero
    {A : Type*} [Fintype A] [DecidableEq A]
    {R : ℕ} (ιA : A ≃ Fin R) (θ : Equiv.Perm A) :
    (localQuotientStarOuter ιA θ).edgePerm () (0 : Fin 2) =
      Equiv.refl (Fin R) := by
  simp [localQuotientStarOuter]

@[simp]
theorem localQuotientStarOuter_edgePerm_one
    {A : Type*} [Fintype A] [DecidableEq A]
    {R : ℕ} (ιA : A ≃ Fin R) (θ : Equiv.Perm A) :
    (localQuotientStarOuter ιA θ).edgePerm () (1 : Fin 2) =
      localQuotientTransportFin ιA θ := by
  simp [localQuotientStarOuter]

/-- The proof family with endpoint tables `t0` and `t1`. -/
def localQuotientProofFamily
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t0 t1 : LongCodeFunc q R) :
    LongCodeProofFamily (q := q) (localQuotientStarOuter ιA θ) :=
  (fun v : Fin 2 => if v = (0 : Fin 2) then t0 else t1)

@[simp]
theorem localQuotientProofFamily_zero
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t0 t1 : LongCodeFunc q R) :
    localQuotientProofFamily ιA θ t0 t1 (0 : Fin 2) = t0 := by
  simp [localQuotientProofFamily]

@[simp]
theorem localQuotientProofFamily_one
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (t0 t1 : LongCodeFunc q R) :
    localQuotientProofFamily ιA θ t0 t1 (1 : Fin 2) = t1 := by
  simp [localQuotientProofFamily]

/-- Local quotient-table cloud acceptance for the two endpoint tables. -/
def localQuotientTableAcceptance
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R) : ℝ :=
  longCodeCloudAcceptance
    (q := q)
    (localQuotientStarOuter ιA θ)
    ρ
    (localQuotientProofFamily ιA θ t0 t1)
    ()

/-- Candidate decoder list for one quotient table, transported back to the label space `A`. -/
def localQuotientTableDecode
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (L : ℕ) (τ : ℝ)
    (t : LongCodeFunc q R) : Finset A :=
  (longCodeCandidateSet
      (q := q) (R := R)
      (fun i a =>
        longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i)
      (τ / 2)).map ιA.symm.toEmbedding

/-- Honest quotient-label dictator table. -/
def localQuotientDictator
    {q R : ℕ} [NeZero q]
    {A : Type*} (ιA : A ≃ Fin R) (a : A) :
    LongCodeFunc q R :=
  longCodeDictator (q := q) (R := R) (ιA a)

theorem localQuotientDictator_folded
    {q R : ℕ} [NeZero q]
    {A : Type*} (ιA : A ≃ Fin R) (a : A) :
    LongCodeFolded (q := q) (R := R) (localQuotientDictator (q := q) ιA a) := by
  exact longCodeDictator_folded (q := q) (R := R) (ιA a)

theorem mem_localQuotientTableDecode_iff
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (L : ℕ) (τ : ℝ)
    (t : LongCodeFunc q R) (a : A) :
    a ∈ localQuotientTableDecode (q := q) ιA L τ t ↔
      ιA a ∈ longCodeCandidateSet
        (q := q) (R := R)
        (fun i b =>
          longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t b) i)
        (τ / 2) := by
  constructor
  · intro ha
    rw [localQuotientTableDecode, Finset.mem_map] at ha
    rcases ha with ⟨i, hi, hia⟩
    change ιA.symm i = a at hia
    have hi_eq : i = ιA a := by
      calc
        i = ιA (ιA.symm i) := by simp
        _ = ιA a := by rw [hia]
    simpa [hi_eq] using hi
  · intro hi
    rw [localQuotientTableDecode, Finset.mem_map]
    refine ⟨ιA a, hi, ?_⟩
    simp

theorem localQuotientTableDecode_card_le
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (L : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (t : LongCodeFunc q R) (ht : LongCodeFolded t) :
    ((localQuotientTableDecode (q := q) ιA L τ t).card : ℝ)
      ≤ ((2 : ℝ) * L * (1 - 1 / q)) / τ := by
  have hcard :
      (localQuotientTableDecode (q := q) ιA L τ t).card =
        (longCodeCandidateSet
          (q := q) (R := R)
          (fun i a =>
            longCodeLowDegreeInfluence (q := q) (R := R) L (longCodeFiber t a) i)
          (τ / 2)).card := by
    simp [localQuotientTableDecode]
  rw [hcard]
  simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using
    longCodeLocalCandidate_card_le
      (q := q) (R := R) (L := L) (τ := τ / 2) (by positivity)
      (h := fun a => longCodeFiber t a)
      (fun a x => by
        change 0 ≤ (if t x = a then (1 : ℝ) else 0)
        split_ifs <;> positivity)
      (fun x => sum_longCodeFiber_eq_one (q := q) (R := R) t x)
      (fun a => avg_longCodeFiber_eq_inv (q := q) (R := R) ht a)

theorem localQuotientTableAcceptance_le_one
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ : ℝ) (t0 t1 : LongCodeFunc q R)
    (hρ : 0 ≤ ρ ∧ ρ ≤ 1) :
    localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1 ≤ 1 := by
  simpa [localQuotientTableAcceptance] using
    longCodeCloudAcceptance_le_one
      (q := q) (R := R) (D := 2)
      (localQuotientStarOuter ιA θ) ρ
      (localQuotientProofFamily ιA θ t0 t1) () hρ

/--
Honest compatible dictators achieve at least the standard noisy dictator acceptance.

This is the completeness form needed downstream: any local threshold strictly below
`1 / q + ρ * (1 - 1 / q)` accepts the honest pair.
-/
theorem localQuotientTableAcceptance_honest_dictators_ge
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (a : A) :
    (1 / q : ℝ) + ρ * (1 - 1 / q)
      ≤
    localQuotientTableAcceptance (q := q) ιA θ ρ
      (localQuotientDictator (q := q) ιA a)
      (localQuotientDictator (q := q) ιA (θ a)) := by
  classical
  let G := localQuotientStarOuter ιA θ
  let labU : G.U → Fin R := fun _ => ιA a
  let labV : G.V → Fin R := fun v : Fin 2 =>
    if v = (0 : Fin 2) then ιA a else ιA (θ a)
  have houter_eq : longCodeOuterValue G labU labV = 1 := by
    unfold longCodeOuterValue
    calc
      Probability.avg (fun uk : G.U × Fin 2 => longCodeOuterEdgeSatisfied G labU labV uk.1 uk.2)
          =
        Probability.avg (fun _ : G.U × Fin 2 => (1 : ℝ)) := by
          apply avg_congr
          intro uk
          rcases uk with ⟨u, k⟩
          cases u
          fin_cases k <;>
            simp [G, labU, labV, longCodeOuterEdgeSatisfied, localQuotientTransportFin]
      _ = 1 := by
        change Probability.avg (fun _ : Unit × Fin 2 => (1 : ℝ)) = 1
        exact avg_const (α := Unit × Fin 2) (c := (1 : ℝ))
  have houter : 1 - (0 : ℝ) ≤ longCodeOuterValue G labU labV := by
    rw [houter_eq]
    norm_num
  let : Nonempty G.U := ⟨()⟩
  have hge :=
    longCodeVerifierAcceptance_honest_ge_of_outerValue_ge
      (q := q) (R := R) (D := 2) (G := G) (ρ := ρ) (η := 0)
      labU labV (by norm_num) hρ houter
  have hacc_eq :
      longCodeVerifierAcceptance (q := q) G ρ (longCodeHonestFamily (q := q) G labV)
        =
      localQuotientTableAcceptance (q := q) ιA θ ρ
        (localQuotientDictator (q := q) ιA a)
        (localQuotientDictator (q := q) ιA (θ a)) := by
    have hfamily :
        longCodeHonestFamily (q := q) G labV =
          localQuotientProofFamily (q := q) ιA θ
            (localQuotientDictator (q := q) ιA a)
            (localQuotientDictator (q := q) ιA (θ a)) := by
      funext v x
      fin_cases v <;>
        simp [G, labV, localQuotientProofFamily, localQuotientDictator,
          longCodeHonestFamily]
    rw [longCodeVerifierAcceptance_eq_cloud]
    change
      Probability.avg (fun _ : Unit =>
        longCodeCloudAcceptance (q := q) G ρ
          (longCodeHonestFamily (q := q) G labV) ())
        =
      localQuotientTableAcceptance (q := q) ιA θ ρ
        (localQuotientDictator (q := q) ιA a)
        (localQuotientDictator (q := q) ιA (θ a))
    rw [show
      Probability.avg (fun _ : Unit =>
        longCodeCloudAcceptance (q := q) G ρ
          (longCodeHonestFamily (q := q) G labV) ())
        =
      longCodeCloudAcceptance (q := q) G ρ
        (longCodeHonestFamily (q := q) G labV) () by
        exact avg_const (α := Unit)
          (c := longCodeCloudAcceptance (q := q) G ρ
            (longCodeHonestFamily (q := q) G labV) ())]
    rw [hfamily]
    rfl
  have hleft :
      (1 / q : ℝ) + ρ * (1 - 1 / q) =
        (1 / q : ℝ) + ρ * (1 - 1 / q) * (1 - (0 : ℝ)) ^ 2 := by
    ring
  rw [hleft]
  exact le_trans hge (le_of_eq hacc_eq)

/--
The endpoint-list propagation that follows from the existing folded local-soundness package.

This is the precise consequence available from `longCodeCloudCandidate_propagates_to_rightLists`:
for some quotient label `a`, a positive fraction of the two star endpoints contain the transported
candidate in their decoded list.
-/
theorem endpointDecodeMass_of_localQuotientTableAcceptance_gt_of_foldedLocalSoundness
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ B δ : ℝ) (L : ℕ) (τ : ℝ)
    (hlocal :
      LongCodeFoldedLocalSoundness (q := q) (R := R) ρ B δ L τ)
    {t0 t1 : LongCodeFunc q R}
    (ht0 : LongCodeFolded t0) (ht1 : LongCodeFolded t1)
    (hacc : B + δ < localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1) :
    ∃ a : A,
      τ / 2 ≤ Probability.avg (fun k : Fin 2 =>
        if (if k = (0 : Fin 2)
            then a ∈ localQuotientTableDecode (q := q) ιA L τ t0
            else θ a ∈ localQuotientTableDecode (q := q) ιA L τ t1)
        then (1 : ℝ) else 0) := by
  classical
  let G := localQuotientStarOuter ιA θ
  let F := localQuotientProofFamily (q := q) ιA θ t0 t1
  have hF : ∀ v : G.V, LongCodeFolded (F v) := by
    intro v
    fin_cases v <;> simp [F, ht0, ht1]
  have hnonempty :
      (longCodeCandidateSet
        (q := q) (R := R)
        (fun i b =>
          longCodeLowDegreeInfluence (q := q) (R := R) L
            (longCodeCloudFiber (q := q) G F () b) i) τ).Nonempty := by
    exact longCodeCloudCandidate_nonempty_of_acceptance_gt_foldedLocal
      (q := q) (R := R) (D := 2) (G := G)
      (ρ := ρ) (B := B) (δ := δ) (L := L) (τ := τ)
      hlocal F hF (by simpa [G, F, localQuotientTableAcceptance] using hacc)
  rcases hnonempty with ⟨ell, hell⟩
  refine ⟨ιA.symm ell, ?_⟩
  have hprop :
      τ / 2 ≤ Probability.avg (fun k : Fin 2 =>
        if G.edgePerm () k ell ∈
            longCodeRightCandidateSet (q := q) G F (G.edgeVertex () k) L (τ / 2)
        then (1 : ℝ) else 0) := by
    exact longCodeCloudCandidate_propagates_to_rightLists
      (q := q) (R := R) (D := 2) G F () L τ ell hell
  refine le_trans hprop ?_
  apply Probability.avg_le_avg
  intro k
  by_cases hk : k = (0 : Fin 2)
  · subst hk
    have hiff :
        G.edgePerm () (0 : Fin 2) ell ∈
            longCodeRightCandidateSet (q := q) G F (G.edgeVertex () (0 : Fin 2)) L (τ / 2)
          ↔
        ιA.symm ell ∈ localQuotientTableDecode (q := q) ιA L τ t0 := by
      simp [G, F, longCodeRightCandidateSet, mem_localQuotientTableDecode_iff]
    by_cases hmem :
        G.edgePerm () (0 : Fin 2) ell ∈
          longCodeRightCandidateSet (q := q) G F (G.edgeVertex () (0 : Fin 2)) L (τ / 2)
    · simp [hmem, hiff.mp hmem]
    · have hnot : ¬ιA.symm ell ∈ localQuotientTableDecode (q := q) ιA L τ t0 := by
        exact fun h => hmem (hiff.mpr h)
      simp [hmem, hnot]
  · have hk_one : k = (1 : Fin 2) := by
      fin_cases k
      · contradiction
      · rfl
    subst hk_one
    have hiff :
        G.edgePerm () (1 : Fin 2) ell ∈
            longCodeRightCandidateSet (q := q) G F (G.edgeVertex () (1 : Fin 2)) L (τ / 2)
          ↔
        θ (ιA.symm ell) ∈ localQuotientTableDecode (q := q) ιA L τ t1 := by
      simp [G, F, longCodeRightCandidateSet, mem_localQuotientTableDecode_iff,
        localQuotientTransportFin]
    by_cases hmem :
        G.edgePerm () (1 : Fin 2) ell ∈
          longCodeRightCandidateSet (q := q) G F (G.edgeVertex () (1 : Fin 2)) L (τ / 2)
    · simp [hmem, hiff.mp hmem]
    · have hnot :
        ¬θ (ιA.symm ell) ∈ localQuotientTableDecode (q := q) ιA L τ t1 := by
        exact fun h => hmem (hiff.mpr h)
      simp [hmem, hnot]

theorem one_endpoint_decodes_of_localQuotientTableAcceptance_gt_of_foldedLocalSoundness
    {q R : ℕ} [NeZero q]
    {A : Type*} [Fintype A] [DecidableEq A]
    (ιA : A ≃ Fin R) (θ : Equiv.Perm A)
    (ρ B δ : ℝ) (L : ℕ) {τ : ℝ} (hτ : 0 < τ)
    (hlocal :
      LongCodeFoldedLocalSoundness (q := q) (R := R) ρ B δ L τ)
    {t0 t1 : LongCodeFunc q R}
    (ht0 : LongCodeFolded t0) (ht1 : LongCodeFolded t1)
    (hacc : B + δ < localQuotientTableAcceptance (q := q) ιA θ ρ t0 t1) :
    ∃ a : A,
      a ∈ localQuotientTableDecode (q := q) ιA L τ t0 ∨
        θ a ∈ localQuotientTableDecode (q := q) ιA L τ t1 := by
  classical
  rcases endpointDecodeMass_of_localQuotientTableAcceptance_gt_of_foldedLocalSoundness
      (q := q) ιA θ ρ B δ L τ hlocal ht0 ht1 hacc with
    ⟨a, ha⟩
  refine ⟨a, ?_⟩
  by_contra hnone
  push Not at hnone
  have hzero :
      Probability.avg (fun k : Fin 2 =>
        if (if k = (0 : Fin 2)
            then a ∈ localQuotientTableDecode (q := q) ιA L τ t0
            else θ a ∈ localQuotientTableDecode (q := q) ιA L τ t1)
        then (1 : ℝ) else 0) = 0 := by
    calc
      Probability.avg (fun k : Fin 2 =>
          if (if k = (0 : Fin 2)
              then a ∈ localQuotientTableDecode (q := q) ιA L τ t0
              else θ a ∈ localQuotientTableDecode (q := q) ιA L τ t1)
          then (1 : ℝ) else 0)
          =
        Probability.avg (fun _ : Fin 2 => (0 : ℝ)) := by
          apply avg_congr
          intro k
          by_cases hk : k = (0 : Fin 2)
          · simp [hk, hnone.1]
          · simp [hk, hnone.2]
      _ = 0 := by
        simp
  have hτ2 : 0 < τ / 2 := by positivity
  linarith

end

end UniqueGames.ConstantRegime
