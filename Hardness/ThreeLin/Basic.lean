import UniqueGames.DKKMS.GameEncoding

/-!
# Raw 3-Lin equations and their bit encoding

Variables are natural-number indices. The encoding uses self-delimiting unary words and
preserves equation order and multiplicity.
-/

namespace Hardness.ThreeLin

open UniqueGames.DKKMS

/-- The identity encoding of bit strings. -/
def wordEncoding : InstanceEncoding (List Bool) where
  encode := id
  decode? := some
  decode?_encode := fun _ => rfl

/-! ## Raw `3`-Lin instances -/

/-- One raw equation `x_i + x_j + x_k = b` over `GF(2)`; the indices need not be distinct. -/
abbrev RawEq := ℕ × ℕ × ℕ × Bool

/-- A raw `3`-Lin instance: a list (multiset with order) of equations. -/
abbrev RawThreeLin := List RawEq

namespace RawThreeLin

/-- Whether the assignment `x` satisfies the equation `e`. -/
def Sat (x : ℕ → Bool) (e : RawEq) : Bool :=
  (x e.1 ^^ (x e.2.1 ^^ x e.2.2.1)) == e.2.2.2

/-- The fraction of equations satisfied by `x` (zero for the empty instance). -/
noncomputable def satFrac (J : RawThreeLin) (x : ℕ → Bool) : ℝ :=
  (J.countP (Sat x) : ℝ) / (J.length : ℝ)

theorem satFrac_nonneg (J : RawThreeLin) (x : ℕ → Bool) : 0 ≤ J.satFrac x := by
  unfold satFrac; positivity

theorem satFrac_le_one (J : RawThreeLin) (x : ℕ → Bool) : J.satFrac x ≤ 1 := by
  unfold satFrac
  rcases Nat.eq_zero_or_pos J.length with h | h
  · simp [h]
  · rw [div_le_one (by exact_mod_cast h)]
    exact_mod_cast List.countP_le_length

/-- YES side of raw `Gap3Lin(1-ε, ·)`: some assignment satisfies at least a `1 − ε` fraction. -/
def Yes (ε : ℝ) (J : RawThreeLin) : Prop := ∃ x, 1 - ε ≤ J.satFrac x

/-- NO side of raw `Gap3Lin(·, s)`: every assignment satisfies at most an `s` fraction. -/
def No (s : ℝ) (J : RawThreeLin) : Prop := ∀ x, J.satFrac x ≤ s

/-! ### The encoding -/

/-- Unary, self-delimiting code of a natural number. -/
def encNat (k : ℕ) : List Bool := List.replicate k true ++ [false]

theorem encNat_append_inj {a b : ℕ} {r r' : List Bool}
    (h : encNat a ++ r = encNat b ++ r') : a = b ∧ r = r' := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simpa [encNat] using h
    | succ b => simp [encNat, List.replicate_succ] at h
  | succ a ih =>
    cases b with
    | zero => simp [encNat, List.replicate_succ] at h
    | succ b =>
      simp only [encNat, List.replicate_succ, List.cons_append, List.append_assoc,
        List.cons.injEq, true_and] at h
      have := ih (b := b) (by simpa [encNat, List.append_assoc] using h)
      exact ⟨by omega, this.2⟩

/-- Concatenated unary codes of a list of naturals. -/
def encNats (l : List ℕ) : List Bool := l.flatMap encNat

theorem encNats_injective : Function.Injective encNats := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp [encNats, encNat] at h
  | cons a l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [encNats, encNat] at h
    | cons b l₂ =>
      simp only [encNats, List.flatMap_cons] at h
      obtain ⟨hab, hr⟩ := encNat_append_inj h
      rw [hab, ih hr]

/-- The naturals recording one equation. -/
def eqNats (e : RawEq) : List ℕ := [e.1, e.2.1, e.2.2.1, e.2.2.2.toNat]

/-- The naturals recording an instance. -/
def toNats (J : RawThreeLin) : List ℕ := J.flatMap eqNats

theorem toNats_injective : Function.Injective toNats := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ h
    cases l₂ with
    | nil => rfl
    | cons b l₂ => simp [toNats, eqNats] at h
  | cons a l₁ ih =>
    intro l₂ h
    cases l₂ with
    | nil => simp [toNats, eqNats] at h
    | cons b l₂ =>
      obtain ⟨i, j, k, c⟩ := a
      obtain ⟨i', j', k', c'⟩ := b
      simp only [toNats, eqNats, List.flatMap_cons, List.cons_append, List.nil_append,
        List.cons.injEq] at h
      obtain ⟨rfl, rfl, rfl, hc, hr⟩ := h
      have hc' : c = c' := by cases c <;> cases c' <;> simp_all
      rw [hc', ih hr]

/-- The bit encoding of a raw instance. -/
def encode (J : RawThreeLin) : List Bool := encNats (toNats J)

theorem encode_injective : Function.Injective encode :=
  encNats_injective.comp toNats_injective

open Turing.MultiTapeTM in
/-- Compile the raw 3-Lin writer from a list of equations with unary variable indices. -/
theorem encode_computableInPolyTime :
    ComputableInPolyTime encode
      (encList (encPair encUnary (encPair encUnary (encPair encUnary encBool)))) encBits := by
  let encEq := encPair encUnary (encPair encUnary (encPair encUnary encBool))
  let encInst := encList encEq
  have hnat : ComputableInPolyTime encNat encUnary encBits :=
    (ComputableInPolyTime.bitsAppend (ComputableInPolyTime.bitsReplicate true)
      (ComputableInPolyTime.const [false])).of_enc_eq (fun _ => rfl)
  have hsign : ComputableInPolyTime (fun b : Bool => encNat b.toNat) encBool encBits := by
    apply (ComputableInPolyTime.ite (encC := encBool) ComputableInPolyTime.id'
      (ComputableInPolyTime.const (encNat 1)) (ComputableInPolyTime.const (encNat 0))).of_enc_eq
    intro b
    cases b <;> rfl
  have htail := ComputableInPolyTime.snd encUnary (encPair encUnary encBool)
  have hlast := ComputableInPolyTime.snd encUnary encBool
  have h123 := ComputableInPolyTime.snd encUnary (encPair encUnary (encPair encUnary encBool))
  have hfirst := hnat.comp (ComputableInPolyTime.fst encUnary (encPair encUnary (encPair encUnary encBool)))
  have hsecond := hnat.comp ((ComputableInPolyTime.fst encUnary (encPair encUnary encBool)).comp h123)
  have hthird := hnat.comp ((ComputableInPolyTime.fst encUnary encBool).comp (htail.comp h123))
  have hfourth := hsign.comp (hlast.comp (htail.comp h123))
  have heq : ComputableInPolyTime (fun e => encNats (eqNats e)) encEq encBits := by
    apply (ComputableInPolyTime.bitsAppend hfirst
      (ComputableInPolyTime.bitsAppend hsecond
        (ComputableInPolyTime.bitsAppend hthird hfourth))).of_enc_eq
    intro e
    simp [encNats, eqNats, Function.comp_apply]
  apply (ComputableInPolyTime.flatMapToBitsWithInput
    (f := fun _ e => encNats (eqNats e)) (ComputableInPolyTime.id' (encIn := encInst))
    (heq.comp (ComputableInPolyTime.snd encInst encEq))).of_enc_eq
  intro J
  simp [encode, encNats, toNats, List.flatMap_assoc, Function.comp_apply]

end RawThreeLin

/-- The bit encoding `RawThreeLin.encode` of raw instances, as an `InstanceEncoding`. -/
noncomputable def rawEncoding : InstanceEncoding RawThreeLin :=
  InstanceEncoding.ofInjective RawThreeLin.encode RawThreeLin.encode_injective

@[simp] theorem rawEncoding_encode (J : RawThreeLin) :
    rawEncoding.encode J = RawThreeLin.encode J := rfl

end Hardness.ThreeLin
