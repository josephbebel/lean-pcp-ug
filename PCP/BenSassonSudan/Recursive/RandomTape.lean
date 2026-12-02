import PCP.BenSassonSudan.Recursive.Completeness
import PCP.Composition.Soundness

/-!
# A common finite random tape for one recursive RS step

The one-step verifier of `PCP.BenSassonSudan.Recursive.Verifier` samples a branch bit together
with both a row sample and a column sample, which is convenient for the local-view equations but
uses more random bits than needed. This file implements the paper's schedule on one common bit
tape: the branch bit selects whether a prefix of the tape is decoded as a row sample or as a column
sample, and the unused suffix is ignored. Rejection probabilities agree with those of the product
schedule (`structuredRecursiveBitTape_eventProb_eq_logical`); soundness on the common tape is
proved in `PCP.BenSassonSudan.Recursive.OneStepVerifier`.
-/

namespace PCP.BenSassonSudan
section

noncomputable section

/-- A contiguous prefix of a common binary tape. -/
def structuredRecursiveBitSlice {n m offset : ℕ} (h : offset + n ≤ m)
    (x : Fin m → ZMod 2) : Fin n → ZMod 2 :=
  fun i => x ⟨offset + i, by omega⟩

/-- The finite tape consisting of one branch bit and `m` binary coordinates. -/
abbrev structuredRecursiveBitTape (m : ℕ) : Type :=
  Bool × (Fin m → ZMod 2)

theorem structuredRecursiveBitTape_card (m : ℕ) :
    Fintype.card (structuredRecursiveBitTape m) = 2 ^ (m + 1) := by
  simp [structuredRecursiveBitTape, pow_succ]
  ring

/-- The restriction of a tape of width `M` to its first `m` coordinates, keeping the branch bit.
It runs a child verifier with a smaller tape on a common width;
`structuredRecursiveBitTape_prefix_eventProb` shows that it preserves event probabilities. -/
def structuredRecursiveBitTape_prefix {m M : ℕ} (h : m ≤ M) :
    structuredRecursiveBitTape M → structuredRecursiveBitTape m :=
  fun t =>
    (t.1, structuredRecursiveBitSlice (offset := 0) (by omega) t.2)

/-- The common tape has the paper's maximum-branch bit length when both child
samples use `r` bits. -/
theorem structuredRecursiveBitTape_max_bits (n1 n00 r : ℕ) :
    1 + max (n1 + r) (n00 + r) = 1 + max n1 n00 + r := by
  by_cases h : n1 ≤ n00
  · rw [max_eq_right h, max_eq_right (by omega)]
    omega
  · have h' : n00 ≤ n1 := by omega
    rw [max_eq_left (by omega), max_eq_left h']
    omega

/-- Split a common binary tape into two prefixes and the unused suffix. -/
def structuredRecursiveBitSplitEquiv {a b m : ℕ} (h : a + b ≤ m) :
    (Fin m → ZMod 2) ≃
      (Fin a → ZMod 2) × (Fin b → ZMod 2) ×
        (Fin (m - (a + b)) → ZMod 2) := by
  have hm : (a + b) + (m - (a + b)) = m := Nat.add_sub_of_le h
  let eCast : (Fin m → ZMod 2) ≃
      (Fin ((a + b) + (m - (a + b))) → ZMod 2) :=
    Equiv.piCongrLeft (fun _ : Fin ((a + b) + (m - (a + b))) => ZMod 2)
      (finCongr hm).symm
  let eTail : (Fin ((a + b) + (m - (a + b))) → ZMod 2) ≃
      (Fin (a + b) → ZMod 2) × (Fin (m - (a + b)) → ZMod 2) :=
    (Fin.appendEquiv (a + b) (m - (a + b))).symm
  let eHead : (Fin (a + b) → ZMod 2) ×
      (Fin (m - (a + b)) → ZMod 2) ≃
      ((Fin a → ZMod 2) × (Fin b → ZMod 2)) ×
        (Fin (m - (a + b)) → ZMod 2) :=
    Equiv.prodCongr (Fin.appendEquiv a b).symm (Equiv.refl _)
  exact eCast.trans (eTail.trans (eHead.trans
    (Equiv.prodAssoc (Fin a → ZMod 2) (Fin b → ZMod 2)
      (Fin (m - (a + b)) → ZMod 2))))

theorem structuredRecursiveBitSplitEquiv_apply_first
    {a b m : ℕ} (h : a + b ≤ m) (x : Fin m → ZMod 2) :
    (structuredRecursiveBitSplitEquiv h x).1 =
      structuredRecursiveBitSlice (offset := 0) (by omega) x := by
  funext i
  simp [structuredRecursiveBitSplitEquiv, structuredRecursiveBitSlice,
    Equiv.trans_apply, Equiv.piCongrLeft, Fin.appendEquiv,
    Equiv.prodCongr, Equiv.prodAssoc]
  apply congrArg x
  apply Fin.ext
  simp

theorem structuredRecursiveBitSplitEquiv_apply_second
    {a b m : ℕ} (h : a + b ≤ m) (x : Fin m → ZMod 2) :
    (structuredRecursiveBitSplitEquiv h x).2.1 =
      structuredRecursiveBitSlice (offset := a) h x := by
  funext i
  simp [structuredRecursiveBitSplitEquiv, structuredRecursiveBitSlice,
    Equiv.trans_apply, Equiv.piCongrLeft, Fin.appendEquiv,
    Equiv.prodCongr, Equiv.prodAssoc]
  apply congrArg x
  apply Fin.ext
  simp

/-- Decode two consecutive coordinate blocks from a common tape. -/
def structuredRecursiveBitPairDecode
    {A B : Type*} (nA nB m : ℕ)
    (eA : (Fin nA → ZMod 2) ≃ A)
    (eB : (Fin nB → ZMod 2) ≃ B)
    (h : nA + nB ≤ m) (x : Fin m → ZMod 2) : A × B :=
  (eA (structuredRecursiveBitSlice (offset := 0) (by omega) x),
    eB (structuredRecursiveBitSlice (offset := nA) h x))

/-- A decoded pair of prefixes is uniform over its logical product type. -/
theorem structuredRecursiveBitPairDecode_eventProb
    {A B : Type*} [Fintype A] [Fintype B]
    (nA nB m : ℕ)
    (eA : (Fin nA → ZMod 2) ≃ A)
    (eB : (Fin nB → ZMod 2) ≃ B)
    (h : nA + nB ≤ m)
    (E : A × B → Prop) :
    Probability.eventProb (fun x : Fin m → ZMod 2 =>
      E (structuredRecursiveBitPairDecode nA nB m eA eB h x)) =
      Probability.eventProb E := by
  let Ebits : (Fin nA → ZMod 2) × (Fin nB → ZMod 2) → Prop :=
    fun p => E (eA p.1, eB p.2)
  have hsplit :
      Probability.eventProb (fun x : Fin m → ZMod 2 =>
        Ebits (structuredRecursiveBitSlice (offset := 0) (by omega) x,
          structuredRecursiveBitSlice (offset := nA) h x)) =
        Probability.eventProb Ebits := by
    refine (Probability.eventProb_equiv (structuredRecursiveBitSplitEquiv h)
      (fun x : Fin m → ZMod 2 =>
        Ebits (structuredRecursiveBitSlice (offset := 0) (by omega) x,
          structuredRecursiveBitSlice (offset := nA) h x))
      (fun s : (Fin nA → ZMod 2) × (Fin nB → ZMod 2) ×
        (Fin (m - (nA + nB)) → ZMod 2) => Ebits (s.1, s.2.1)) ?_).trans ?_
    · intro x
      rw [structuredRecursiveBitSplitEquiv_apply_first,
        structuredRecursiveBitSplitEquiv_apply_second]
    · calc
        Probability.eventProb (fun s : (Fin nA → ZMod 2) × (Fin nB → ZMod 2) ×
            (Fin (m - (nA + nB)) → ZMod 2) => Ebits (s.1, s.2.1)) =
            Probability.avg (fun sA : Fin nA → ZMod 2 =>
              Probability.eventProb (fun sBC : (Fin nB → ZMod 2) ×
                (Fin (m - (nA + nB)) → ZMod 2) => Ebits (sA, sBC.1))) := by
              rw [Probability.eventProb_prod_eq_avg_right]
        _ = Probability.avg (fun sA : Fin nA → ZMod 2 =>
              Probability.eventProb (fun sB : Fin nB → ZMod 2 => Ebits (sA, sB))) := by
              apply Probability.avg_eq_of_const
              intro sA
              rw [Probability.eventProb_prod_eq_avg_right]
              apply congrArg Probability.avg
              funext sB
              change Probability.eventProb
                (fun _ : (Fin (m - (nA + nB)) → ZMod 2) => Ebits (sA, sB)) = _
              rw [Probability.eventProb_const]
              simp [Probability.propIndicator]
        _ = Probability.eventProb Ebits := by
              rw [← Probability.eventProb_prod_eq_avg_right]
  calc
    Probability.eventProb (fun x : Fin m → ZMod 2 =>
        E (structuredRecursiveBitPairDecode nA nB m eA eB h x)) =
        Probability.eventProb (fun x : Fin m → ZMod 2 =>
          Ebits (structuredRecursiveBitSlice (offset := 0) (by omega) x,
            structuredRecursiveBitSlice (offset := nA) h x)) := by
              rfl
    _ = Probability.eventProb Ebits := hsplit
    _ = Probability.eventProb E := by
      refine Probability.eventProb_equiv (Equiv.prodCongr eA eB) Ebits E ?_
      intro p
      rfl

/-- The first `m` coordinates of a uniform element of `Fin M → ZMod 2` are uniform. -/
theorem structuredRecursiveBitPrefix_eventProb
    {m M : ℕ} (h : m ≤ M) (E : (Fin m → ZMod 2) → Prop) :
    Probability.eventProb (fun x : Fin M → ZMod 2 =>
      E (structuredRecursiveBitSlice (offset := 0) (by omega) x)) =
      Probability.eventProb (fun x : Fin m → ZMod 2 => E x) := by
  have hsplit : m + (M - m) ≤ M := by omega
  have hpair := structuredRecursiveBitPairDecode_eventProb
    m (M - m) M (Equiv.refl _) (Equiv.refl _) hsplit
    (fun p : (Fin m → ZMod 2) × (Fin (M - m) → ZMod 2) => E p.1)
  calc
    Probability.eventProb (fun x : Fin M → ZMod 2 =>
        E (structuredRecursiveBitSlice (offset := 0) (by omega) x)) =
        Probability.eventProb (fun x : Fin M → ZMod 2 =>
          (fun p : (Fin m → ZMod 2) × (Fin (M - m) → ZMod 2) => E p.1)
            (structuredRecursiveBitPairDecode m (M - m) M
              (Equiv.refl _) (Equiv.refl _) hsplit x)) := by
          rfl
    _ = Probability.eventProb (fun p : (Fin m → ZMod 2) ×
        (Fin (M - m) → ZMod 2) => E p.1) := hpair
    _ = Probability.eventProb (fun x : Fin m → ZMod 2 => E x) := by
      rw [Probability.eventProb_prod_eq_avg_right]
      apply Probability.avg_eq_of_const
      intro x
      simpa [Probability.propIndicator] using (Probability.eventProb_const
        (Ω := Fin (M - m) → ZMod 2) (E x))

/-- `structuredRecursiveBitTape_prefix` preserves event probabilities under the uniform
distribution. -/
theorem structuredRecursiveBitTape_prefix_eventProb
    {m M : ℕ} (h : m ≤ M) (E : structuredRecursiveBitTape m → Prop) :
    Probability.eventProb (fun t : structuredRecursiveBitTape M =>
      E (structuredRecursiveBitTape_prefix h t)) = Probability.eventProb E := by
  calc
    Probability.eventProb (fun t : structuredRecursiveBitTape M =>
        E (structuredRecursiveBitTape_prefix h t)) =
        Probability.avg (fun b : Bool =>
          Probability.eventProb (fun x : Fin M → ZMod 2 =>
            E (b, structuredRecursiveBitSlice (offset := 0) (by omega) x))) := by
          rw [Probability.eventProb_prod_eq_avg_right]
          rfl
    _ = Probability.avg (fun b : Bool =>
          Probability.eventProb (fun x : Fin m → ZMod 2 => E (b, x))) := by
          apply congrArg Probability.avg
          funext b
          exact structuredRecursiveBitPrefix_eventProb h (fun x => E (b, x))
    _ = Probability.eventProb E := by
          exact (Probability.eventProb_prod_eq_avg_right E).symm

/-- A branch bit plus a common tape has the average of the two decoded branch
events.  This is the finite probability transport for one recursive step. -/
theorem structuredRecursiveBitTape_branch_eventProb
    {A B C D : Type*} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
    (nA nB nC nD m : ℕ)
    (eA : (Fin nA → ZMod 2) ≃ A)
    (eB : (Fin nB → ZMod 2) ≃ B)
    (eC : (Fin nC → ZMod 2) ≃ C)
    (eD : (Fin nD → ZMod 2) ≃ D)
    (hrow : nA + nB ≤ m) (hcol : nC + nD ≤ m)
    (Erow : A × B → Prop) (Ecol : C × D → Prop) :
    Probability.eventProb (fun t : structuredRecursiveBitTape m =>
      if t.1 then
        Erow (structuredRecursiveBitPairDecode nA nB m eA eB hrow t.2)
      else
        Ecol (structuredRecursiveBitPairDecode nC nD m eC eD hcol t.2)) =
      (Probability.eventProb Erow + Probability.eventProb Ecol) / 2 := by
  have hrow' :
      Probability.eventProb (fun x : Fin m → ZMod 2 =>
        Erow (structuredRecursiveBitPairDecode nA nB m eA eB hrow x)) =
        Probability.eventProb Erow :=
    structuredRecursiveBitPairDecode_eventProb nA nB m eA eB hrow Erow
  have hcol' :
      Probability.eventProb (fun x : Fin m → ZMod 2 =>
        Ecol (structuredRecursiveBitPairDecode nC nD m eC eD hcol x)) =
        Probability.eventProb Ecol :=
    structuredRecursiveBitPairDecode_eventProb nC nD m eC eD hcol Ecol
  calc
    Probability.eventProb (fun t : structuredRecursiveBitTape m =>
        if t.1 then
          Erow (structuredRecursiveBitPairDecode nA nB m eA eB hrow t.2)
        else
          Ecol (structuredRecursiveBitPairDecode nC nD m eC eD hcol t.2)) =
        Probability.avg (fun b : Bool =>
          Probability.eventProb (fun x : Fin m → ZMod 2 =>
            if b then
              Erow (structuredRecursiveBitPairDecode nA nB m eA eB hrow x)
            else
              Ecol (structuredRecursiveBitPairDecode nC nD m eC eD hcol x))) := by
          rw [Probability.eventProb_prod_eq_avg_right]
    _ = Probability.avg (fun b : Bool =>
          if b then Probability.eventProb Erow else Probability.eventProb Ecol) := by
          apply Probability.avg_eq_of_const
          intro b
          cases b
          · simpa using hcol'
          · simpa using hrow'
    _ = (Probability.eventProb Erow + Probability.eventProb Ecol) / 2 := by
          simp [Probability.avg]

/-- An event on the common tape that, according to the branch bit, tests the decoded row sample
with `Erow` or the decoded column sample with `Ecol` has the same probability as the corresponding
event on the product space `structuredRecursiveRandom L₁ L₀₀ Rand`, which also carries the
inactive sample. -/
theorem structuredRecursiveBitTape_eventProb_eq_logical
    {F Rand : Type*} [Field F] [CharP F 2]
    [Fintype Rand] [Nonempty Rand]
    (L1 L00 : AddSubgroup F) [Fintype L1] [Fintype L00]
    (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (Erow : L1 × Rand → Prop) (Ecol : L00 × Rand → Prop) :
    Probability.eventProb (fun t : structuredRecursiveBitTape m =>
      if t.1 then
        Erow (structuredRecursiveBitPairDecode n1 r m e1 er hr t.2)
      else
        Ecol (structuredRecursiveBitPairDecode n00 r m e00 er hc t.2)) =
      Probability.eventProb (fun z : structuredRecursiveRandom L1 L00 Rand =>
        if z.1 then Erow z.2.1 else Ecol z.2.2) := by
  have hbit := structuredRecursiveBitTape_branch_eventProb
    n1 r n00 r m e1 er e00 er hr hc Erow Ecol
  have hlogical :
      Probability.eventProb (fun z : structuredRecursiveRandom L1 L00 Rand =>
        if z.1 then Erow z.2.1 else Ecol z.2.2) =
        (Probability.eventProb Erow + Probability.eventProb Ecol) / 2 := by
    calc
      Probability.eventProb (fun z : structuredRecursiveRandom L1 L00 Rand =>
          if z.1 then Erow z.2.1 else Ecol z.2.2) =
          Probability.avg (fun b : Bool =>
            Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) =>
              if b then Erow z.1 else Ecol z.2)) := by
            rw [Probability.eventProb_prod_eq_avg_right]
      _ = Probability.avg (fun b : Bool =>
            if b then Probability.eventProb Erow else Probability.eventProb Ecol) := by
            apply Probability.avg_eq_of_const
            intro b
            cases b
            · calc
                Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) => Ecol z.2) =
                    Probability.avg (fun w : L00 × Rand =>
                      Probability.eventProb (fun z : L1 × Rand => Ecol w)) := by
                        rw [Probability.eventProb_prod_eq_avg_left]
                _ = Probability.avg (fun w : L00 × Rand =>
                    Probability.propIndicator (Ecol w)) := by
                        apply Probability.avg_eq_of_const
                        intro w
                        simpa using (Probability.eventProb_const
                          (Ω := L1 × Rand) (Ecol w))
                _ = Probability.eventProb Ecol := by
                        unfold Probability.eventProb
                        apply Probability.avg_eq_of_const
                        intro w
                        simp [Probability.propIndicator]
            · calc
                Probability.eventProb (fun z : (L1 × Rand) × (L00 × Rand) => Erow z.1) =
                    Probability.avg (fun w : L1 × Rand =>
                      Probability.eventProb (fun z : L00 × Rand => Erow w)) := by
                        rw [Probability.eventProb_prod_eq_avg_right]
                _ = Probability.avg (fun w : L1 × Rand =>
                    Probability.propIndicator (Erow w)) := by
                        apply Probability.avg_eq_of_const
                        intro w
                        simpa using (Probability.eventProb_const
                          (Ω := L00 × Rand) (Erow w))
                _ = Probability.eventProb Erow := by
                        unfold Probability.eventProb
                        apply Probability.avg_eq_of_const
                        intro w
                        simp [Probability.propIndicator]
      _ = (Probability.eventProb Erow + Probability.eventProb Ecol) / 2 := by
            simp [Probability.avg]
  rw [hbit, hlogical]

/-- Decode the selected row or column sample.  The inactive branch is filled
with fixed values because the query and acceptance maps inspect only the
selected branch. -/
def structuredRecursiveRandom_of_bitTape
    {F Rand : Type*} [Field F] [CharP F 2] [Nonempty Rand]
    (L1 L00 : AddSubgroup F) (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (t : structuredRecursiveBitTape m) :
    structuredRecursiveRandom L1 L00 Rand := by
  let r0 : Rand := Classical.choice (inferInstance : Nonempty Rand)
  let row := structuredRecursiveBitPairDecode n1 r m e1 er hr t.2
  let col := structuredRecursiveBitPairDecode n00 r m e00 er hc t.2
  exact if t.1 then (true, row, (0, r0)) else (false, (0, r0), col)

@[simp]
theorem structuredRecursiveRandom_of_bitTape_true
    {F Rand : Type*} [Field F] [CharP F 2] [Nonempty Rand]
    (L1 L00 : AddSubgroup F) (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (x : Fin m → ZMod 2) :
    (structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc
      (true, x)).2.1 =
      structuredRecursiveBitPairDecode n1 r m e1 er hr x := by
  simp [structuredRecursiveRandom_of_bitTape]

@[simp]
theorem structuredRecursiveRandom_of_bitTape_false
    {F Rand : Type*} [Field F] [CharP F 2] [Nonempty Rand]
    (L1 L00 : AddSubgroup F) (n1 n00 r m : ℕ)
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (x : Fin m → ZMod 2) :
    (structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc
      (false, x)).2.2 =
      structuredRecursiveBitPairDecode n00 r m e00 er hc x := by
  simp [structuredRecursiveRandom_of_bitTape]

/-- The queries of the one-step verifier on the common bit tape: those of
`structuredRecursiveQuery` at the decoded random sample. -/
def structuredRecursiveQuery_from_bitTape
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (hL0 : L0 ≤ L00) (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q : ℕ) (n1 n00 r m : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype) :
    structuredRecursiveBitTape m → Fin q →
      structuredParentQueryIndex L0 L1 L00 extra RowIndex ColumnIndex :=
  fun t i => structuredRecursiveQuery L0 L1 L00 extra hL0 RowIndex ColumnIndex
    q Rand s rowFintype columnFintype V
    (structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc t) i

/-- The acceptance predicate of the one-step verifier on the common bit tape: that of
`structuredRecursiveAccept` at the decoded random sample. -/
def structuredRecursiveAccept_from_bitTape
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0]
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q n1 n00 r m : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype) :
    structuredRecursiveBitTape m → (Fin q → F) → Prop :=
  fun t answers => structuredRecursiveAccept L0 L1 L00 extra RowIndex ColumnIndex
    q Rand s rowFintype columnFintype V
    (structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc t) answers

/-- Completeness on the common bit tape: if `P = Q(q(X))` for the vanishing polynomial `q` of
`L₀`, with coefficients of degree `< |L₀|` and `deg Q < |L₁| / 8`, then some structured proof makes
the bit-tape verifier accept the evaluation of `P` on every tape. -/
theorem structuredRecursiveCompleteness_honest_from_bitTape
    {F : Type*} [Field F] [Fintype F] [DecidableEq F] [CharP F 2]
    (L0 L1 L00 : AddSubgroup F) (extra : F) [Fintype L0] [Fintype L1]
    [Fintype L00] (hL0 : L0 ≤ L00) (hdisj : L0 ⊓ L1 = ⊥)
    (u v : F)
    (hL00 : L00 = L0 ⊔ AddSubgroup.closure ({u} : Set F) ⊔
      AddSubgroup.closure ({v} : Set F))
    (hu : u ∉ L0)
    (hv : v ∉ L0 ⊔ AddSubgroup.closure ({u} : Set F))
    (hextra : extra ∉ L00)
    (P : Polynomial F) (Q : Polynomial (Polynomial F))
    (hQeval : Polynomial.eval (additiveVanishingPolynomial L0) Q = P)
    (hQcoeff : ∀ i, (Q.coeff i).degree < (Fintype.card L0 : WithBot ℕ))
    (hQ : Q.natDegree < Fintype.card L1 / 8)
    (RowIndex : L1 → Type*) (ColumnIndex : L00 → Type*)
    (q n1 n00 r m : ℕ) (Rand : Type*) [Fintype Rand] [Nonempty Rand]
    (s : ℝ → ℝ)
    (rowFintype : ∀ β : L1, Fintype (RowIndex β))
    (columnFintype : ∀ α : L00, Fintype (ColumnIndex α))
    (e1 : (Fin n1 → ZMod 2) ≃ L1)
    (e00 : (Fin n00 → ZMod 2) ≃ L00)
    (er : (Fin r → ZMod 2) ≃ Rand)
    (hr : n1 + r ≤ m) (hc : n00 + r ≤ m)
    (V : StructuredChildVerifiers L0 L1 L00 extra RowIndex ColumnIndex q Rand s
      rowFintype columnFintype) :
    ∃ π : StructuredProof L0 L1 L00 extra RowIndex ColumnIndex,
      ∀ t : structuredRecursiveBitTape m,
        structuredRecursiveAccept_from_bitTape L0 L1 L00 extra RowIndex ColumnIndex
          q n1 n00 r m Rand s rowFintype columnFintype e1 e00 er hr hc V t
          (fun i => structuredParentOracle L0 L1 L00 extra RowIndex ColumnIndex
            (fun a => P.eval (a : F)) π
            (structuredRecursiveQuery_from_bitTape L0 L1 L00 extra hL0 RowIndex
              ColumnIndex q n1 n00 r m Rand s rowFintype columnFintype e1 e00 er
              hr hc V t i)) := by
  rcases structuredRecursiveCompleteness_honest
      L0 L1 L00 extra hL0 hdisj u v hL00 hu hv hextra P Q hQeval hQcoeff hQ
      RowIndex ColumnIndex q Rand s rowFintype columnFintype V with ⟨π, hπ⟩
  refine ⟨π, ?_⟩
  intro t
  exact hπ (structuredRecursiveRandom_of_bitTape L1 L00 n1 n00 r m e1 e00 er hr hc t)

end

end
end PCP.BenSassonSudan
