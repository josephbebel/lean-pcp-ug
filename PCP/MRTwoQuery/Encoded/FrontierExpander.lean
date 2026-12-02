import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.RotationMap.Family
import CslibFrontier.Foundations.Combinatorics.Expander.Loops
import CslibFrontier.Foundations.Combinatorics.Expander.Walk
import CslibFrontier.Computability.Machines.Turing.MultiTape.Complexity.PolyTime.Nat.BinaryDiv

namespace PCP.MRTwoQuery

open Cslib.RotationMap

abbrev arithmeticLabel := AffinePlaneFamilyLabel (ZMod 257) 257

def arithmeticDegree : ℕ := 2 * 257 ^ 12

def arithmeticCoinWidth : ℕ := Nat.clog 2 arithmeticDegree

abbrev arithmeticLoopLabel := Fin (2 ^ arithmeticCoinWidth - arithmeticDegree)

theorem arithmeticDegree_le : arithmeticDegree ≤ 2 ^ arithmeticCoinWidth :=
  Nat.le_pow_clog (by decide) _

theorem card_arithmeticLabel : Fintype.card arithmeticLabel = arithmeticDegree := by
  exact card_affinePlaneFamilyLabel (ZMod.finEquiv 257).toEquiv.symm

theorem arithmeticDegree_pos : 0 < arithmeticDegree := by
  unfold arithmeticDegree
  positivity

attribute [local irreducible] arithmeticDegree arithmeticCoinWidth

/-- The arithmetic expander with a self-loop for each surplus bit pattern. -/
noncomputable def frontierDyadicExpander (n : ℕ) :
    Cslib.RotationMap (Fin n) (arithmeticLabel ⊕ arithmeticLoopLabel) :=
  (arithmeticExpander n).addLoops arithmeticLoopLabel

theorem card_sum_fin_sub (D : Type) [Fintype D] (d total : ℕ)
    (hd : Fintype.card D = d) (hle : d ≤ total) :
    Fintype.card (D ⊕ Fin (total - d)) = total := by
  rw [Fintype.card_sum, Fintype.card_fin, hd, Nat.add_sub_of_le hle]

theorem card_frontierDyadicLabels :
    Fintype.card (arithmeticLabel ⊕ arithmeticLoopLabel) = 2 ^ arithmeticCoinWidth :=
  card_sum_fin_sub arithmeticLabel arithmeticDegree _ card_arithmeticLabel arithmeticDegree_le

noncomputable def frontierDyadicLambda : ℝ :=
  ((arithmeticDegree : ℝ) * (1 - 9 / (400 * (257 : ℝ) ^ 16)) +
    (2 ^ arithmeticCoinWidth - arithmeticDegree : ℕ)) / (2 : ℝ) ^ arithmeticCoinWidth

theorem frontierDyadicExpander_spectral (n : ℕ) :
    (frontierDyadicExpander n).spectralExpansion ≤ frontierDyadicLambda := by
  have h := (arithmeticExpander n).spectralExpansion_addLoops_le (E := arithmeticLoopLabel)
  have hden : ((arithmeticDegree + (2 ^ arithmeticCoinWidth - arithmeticDegree) : ℕ) : ℝ) =
      (2 : ℝ) ^ arithmeticCoinWidth := by
    rw [Nat.add_sub_of_le arithmeticDegree_le]
    norm_cast
  rw [card_arithmeticLabel, Fintype.card_fin, ← Nat.cast_add, hden] at h
  refine h.trans ?_
  unfold frontierDyadicLambda
  gcongr
  exact spectralExpansion_arithmeticExpander_le n

theorem frontierDyadicLambda_lt_one : frontierDyadicLambda < 1 := by
  have hd : 0 < (arithmeticDegree : ℝ) := by exact_mod_cast arithmeticDegree_pos
  have hs : ((arithmeticDegree : ℝ) + (2 ^ arithmeticCoinWidth - arithmeticDegree : ℕ)) =
      (2 : ℝ) ^ arithmeticCoinWidth := by
    rw [← Nat.cast_add, Nat.add_sub_of_le arithmeticDegree_le, Nat.cast_pow, Nat.cast_ofNat]
  unfold frontierDyadicLambda
  apply (div_lt_iff₀ (by positivity)).2
  rw [one_mul]
  have hg : (1 - 9 / (400 * (257 : ℝ) ^ 16)) < 1 := by norm_num
  exact (add_lt_add_of_lt_of_le (mul_lt_of_lt_one_right hd hg) le_rfl).trans_eq hs

open Turing.MultiTapeTM

abbrev FrontierDyadicLabel := arithmeticLabel ⊕ arithmeticLoopLabel

/-- A walk retains the next vertex and uses fresh bits for the next edge label. -/
def frontierDyadicNext (p : ℕ × (ℕ × FrontierDyadicLabel)) : ℕ :=
  match p.2.2 with
  | .inl d => (arithmeticExpanderRotate (p.1, p.2.1, d)).1
  | .inr _ => p.2.1

theorem frontierDyadicNext_eq (n : ℕ) (v : Fin n) (d : FrontierDyadicLabel) :
    frontierDyadicNext (n, v.val, d) = ((frontierDyadicExpander n).neighbor v d).val := by
  cases d with
  | inl d =>
    exact congrArg Prod.fst (arithmeticExpanderRotate_eq n v d)
  | inr d => rfl

open ComputableInPolyTime in
theorem frontierDyadicNext_computableInPolyTime (label : FrontierDyadicLabel ↪ List Bool)
    (base : arithmeticLabel ↪ List Bool) :
    ComputableInPolyTime frontierDyadicNext
      (encPair encUnary (encPair encUnary label)) encUnary := by
  let fallback : arithmeticLabel := .inr 0
  let unpad : FrontierDyadicLabel → arithmeticLabel := fun d =>
    match d with
    | .inl a => a
    | .inr _ => fallback
  let isBase : FrontierDyadicLabel → Bool := fun d =>
    match d with
    | .inl _ => true
    | .inr _ => false
  have hn := fst encUnary (encPair encUnary label)
  have hv := (fst encUnary label).comp (snd encUnary (encPair encUnary label))
  have hd := (snd encUnary label).comp (snd encUnary (encPair encUnary label))
  have hu : ComputableInPolyTime unpad label base := of_finite _
  have hc : ComputableInPolyTime isBase label encBool := of_finite _
  have hquery := hn.prod (hv.prod (hu.comp hd))
  have hstep := (fst encUnary base).comp ((polytime_arithmeticExpanderRotate base).comp hquery)
  apply (ite' (hc.comp hd) hstep hv).of_enc_eq
  intro p
  rcases p with ⟨n,v,d⟩
  cases d <;> rfl

/-- Number the padded labels by the values of the fixed-width random words. -/
noncomputable def frontierDyadicLabelEquiv : FrontierDyadicLabel ≃ Fin (2 ^ arithmeticCoinWidth) :=
  Fintype.equivOfCardEq (card_frontierDyadicLabels.trans (Fintype.card_fin _).symm)

noncomputable def encFrontierDyadicLabel : FrontierDyadicLabel ↪ List Bool :=
  ⟨fun d => encNat (frontierDyadicLabelEquiv d).val,
    fun _ _ h => frontierDyadicLabelEquiv.injective (Fin.val_injective (encNat.injective h))⟩

noncomputable def frontierDyadicDecode (word : List Bool) : FrontierDyadicLabel :=
  frontierDyadicLabelEquiv.symm
    ⟨ofBits word % (2 ^ arithmeticCoinWidth), Nat.mod_lt _ (pow_pos (by decide) _)⟩

open ComputableInPolyTime in
theorem frontierDyadicDecode_computableInPolyTime :
    ComputableInPolyTime frontierDyadicDecode encBits encFrontierDyadicLabel := by
  apply (binary_mod' bitsToNat (const (2 ^ arithmeticCoinWidth))).of_enc_eq
  intro word
  simp [encFrontierDyadicLabel, frontierDyadicDecode]

/-- Follow the first `k` fixed-width edge choices from a start vertex. -/
noncomputable def frontierDyadicWalkVertex :
    ℕ → (ℕ × (ℕ × List Bool)) → ℕ
  | 0, p => p.2.1
  | k + 1, p => frontierDyadicNext (p.1, frontierDyadicWalkVertex k p,
      frontierDyadicDecode ((p.2.2.drop (k * arithmeticCoinWidth)).take arithmeticCoinWidth))

open ComputableInPolyTime in
theorem frontierDyadicWalkVertex_computableInPolyTime (k : ℕ) :
    ComputableInPolyTime (frontierDyadicWalkVertex k)
      (encPair encUnary (encPair encUnary encBits)) encUnary := by
  have hn := fst encUnary (encPair encUnary encBits)
  have hs := snd encUnary (encPair encUnary encBits)
  induction k with
  | zero => exact (fst encUnary encBits).comp hs
  | succ k ih =>
    have htape := (snd encUnary encBits).comp hs
    have hcoins := bitsTakeWithInput
      (bitsDropWithInput htape (const (k * arithmeticCoinWidth))) (const arithmeticCoinWidth)
    exact (frontierDyadicNext_computableInPolyTime encFrontierDyadicLabel
      (encFinite arithmeticLabel)).comp
        (hn.prod (ih.prod (frontierDyadicDecode_computableInPolyTime.comp hcoins)))

theorem frontierDyadicWalkVertex_eq (n : ℕ) (v : Fin n) (tape : List Bool) (steps : ℕ)
    (k : ℕ) (hk : k ≤ steps) :
    let choices := fun i : Fin steps =>
      frontierDyadicDecode ((tape.drop (i.val * arithmeticCoinWidth)).take arithmeticCoinWidth)
    frontierDyadicWalkVertex k (n,v.val,tape) =
      ((frontierDyadicExpander n).walkAt (v, choices) k).val := by
  intro choices
  induction k with
  | zero => rfl
  | succ k ih =>
    have hlt : k < steps := by omega
    rw [frontierDyadicWalkVertex, ih (by omega),
      (frontierDyadicExpander n).walkAt_succ_of_lt (v, choices) hlt]
    exact frontierDyadicNext_eq _ _ (choices ⟨k,hlt⟩)

theorem frontierDyadicNext_le (n v : ℕ) (d : FrontierDyadicLabel) :
    frontierDyadicNext (n, v, d) ≤ v + n := by
  cases d with
  | inr d => exact Nat.le_add_right _ _
  | inl d =>
    simp only [frontierDyadicNext, arithmeticExpanderRotate,
      Cslib.RotationMap.TowerTable.rotateFamily]
    split
    · cases d with
      | inr _ => exact Nat.le_add_right _ _
      | inl label =>
        dsimp only [Sum.elim, Cslib.RotationMap.TowerTable.contract]
        split
        · exact (Nat.mod_lt _ (by omega)).le.trans (Nat.le_add_left _ _)
        · exact Nat.le_add_right _ _
    · exact Nat.le_add_right _ _

theorem frontierDyadicWalkVertex_fold (k : ℕ) (p : ℕ × (ℕ × List Bool)) :
    (List.range k).foldl (fun v i => frontierDyadicNext (p.1, v,
      frontierDyadicDecode ((p.2.2.drop (i * arithmeticCoinWidth)).take arithmeticCoinWidth)))
      p.2.1 = frontierDyadicWalkVertex k p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [List.range_succ, List.foldl_append, frontierDyadicWalkVertex, ← ih]; rfl

open ComputableInPolyTime in
theorem frontierDyadicWalkVertex_runtime_computableInPolyTime :
    ComputableInPolyTime (fun p : (ℕ × (ℕ × List Bool)) × ℕ =>
      frontierDyadicWalkVertex p.2 p.1)
      (encPair (encPair encUnary (encPair encUnary encBits)) encUnary) encUnary := by
  let data := encPair encUnary (encPair encUnary encBits)
  have hp := fst data encUnary
  have hstate := fst (encPair data encUnary) encUnary
  have hd := hstate.fst'
  have hv := hstate.snd'
  have hi := snd (encPair data encUnary) encUnary
  have hcoins := bitsTakeWithInput (bitsDropWithInput hd.snd'.snd'
    (unary_mul' hi (const arithmeticCoinWidth))) (const arithmeticCoinWidth)
  have hstep := (frontierDyadicNext_computableInPolyTime encFrontierDyadicLabel
    (encFinite arithmeticLabel)).comp
      (hd.fst'.prod (hv.prod (frontierDyadicDecode_computableInPolyTime.comp hcoins)))
  have hfold := foldlWith_of_bounded_growth
    (step := fun (p : ℕ × (ℕ × List Bool)) v (i : ℕ) => frontierDyadicNext (p.1, v,
      frontierDyadicDecode ((p.2.2.drop (i * arithmeticCoinWidth)).take arithmeticCoinWidth)))
    hp (unary_range' (snd data encUnary))
    hp.snd'.fst' hstep hp.fst'.polyBounded (fun x v i _ => by
      simpa only [encUnary_apply, List.length_replicate] using
        frontierDyadicNext_le x.1.1 v
          (frontierDyadicDecode ((x.1.2.2.drop (i * arithmeticCoinWidth)).take arithmeticCoinWidth)))
  exact hfold.of_enc_eq (fun p => congrArg encUnary (frontierDyadicWalkVertex_fold p.2 p.1).symm)

end PCP.MRTwoQuery
