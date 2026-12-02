import Codes.Spielman.Systematic
import Codes.Spielman.Round

/-!
# Distance of the systematic local code

A Gilbert–Varshamov (GV) subspace is put in systematic form by an information set. This file
proves the distance fact needed by Spielman's local correction round: the Boolean word made of
the message coordinates followed by the complementary check coordinates is a coordinate
permutation of the original `ZMod 2` codeword, so it has the same Hamming weight
(`systematicLocalCode_distance`). With the GV code of `exists_strongGeneratorCode` this gives a
local code of relative distance at least `1/1024`
(`exists_strongSystematicLocalCode_with_distance`).
-/

namespace Codes.Spielman

open PCP
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly

noncomputable section

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

theorem hammingDistance_eq_hammingWeight_bitDiff
    {α : Type} [Fintype α] [DecidableEq α]
    (x y : α → Bool) :
    @PCP.DinurReingold.hammingDistance α inferInstance x y =
      CodeAssembly.hammingWeight (fun i => bitOfBool (x i) - bitOfBool (y i)) := by
  unfold PCP.DinurReingold.hammingDistance CodeAssembly.hammingWeight
  congr 1
  ext i
  by_cases h : x i = y i
  · simp [h]
  · have hbit : bitOfBool (x i) ≠ bitOfBool (y i) := by
      intro hxy
      exact h (bitOfBool_injective hxy)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    simpa [h] using (sub_ne_zero.mpr hbit)

theorem informationSetEquiv_apply
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hIrank : I.card = Module.finrank (ZMod 2) S)
    (hsep : SeparatesOn S I) (c : S) (i : {x // x ∈ I}) :
    informationSetEquiv S I hIrank hsep c i = c.val i.val := by
  rfl

theorem systematicLinear_apply_info
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (x : Fin degree → ZMod 2) (i : Fin degree) :
    (systematicLinear S I hdim hIcard hsep x).val
        ((Finset.equivFinOfCardEq hIcard).symm i).val = x i := by
  let eI : {x // x ∈ I} ≃ Fin degree := Finset.equivFinOfCardEq hIcard
  have hIrank : I.card = Module.finrank (ZMod 2) S := hIcard.trans hdim.symm
  let info : S ≃ₗ[ZMod 2] ({x // x ∈ I} → ZMod 2) :=
    informationSetEquiv S I hIrank hsep
  have h := congrFun (info.apply_symm_apply ((LinearEquiv.funCongrLeft
      (ZMod 2) (ZMod 2) eI) x)) (eI.symm i)
  have hgoal := informationSetEquiv_apply S I hIrank hsep
    (info.symm ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eI) x)) (eI.symm i)
  change info (info.symm ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eI) x))
      (eI.symm i) =
    (info.symm ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eI) x)).val
      (eI.symm i).val at hgoal
  rw [hgoal] at h
  change (info.symm ((LinearEquiv.funCongrLeft (ZMod 2) (ZMod 2) eI) x)).val
      (eI.symm i).val = x i
  simpa only [LinearEquiv.funCongrLeft_apply, LinearMap.funLeft_apply,
    Equiv.apply_symm_apply] using h

theorem systematicCheckLinear_apply_compl
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength)
    (x : Fin degree → Bool) (j : Fin checkLength) :
    systematicCheckLinear S I hdim hIcard hsep hJcard j
        (fun i => bitOfBool (x i)) =
      (systematicLinear S I hdim hIcard hsep (fun i => bitOfBool (x i))).val
        ((Finset.equivFinOfCardEq hJcard).symm j).val := by
  rfl

/-- The coordinate map `Fin degree ⊕ Fin checkLength → Fin (degree + checkLength)` sending the
message positions onto `I` and the check positions onto `Iᶜ`, each through the enumeration given
by `Finset.equivFinOfCardEq`. -/
noncomputable def systematicCoordinateMap
    {degree checkLength : ℕ}
    (I : Finset (Fin (degree + checkLength)))
    (hIcard : I.card = degree) (hJcard : Iᶜ.card = checkLength) :
    (Fin degree ⊕ Fin checkLength) → Fin (degree + checkLength)
  | Sum.inl i => (Finset.equivFinOfCardEq hIcard).symm i
  | Sum.inr j => (Finset.equivFinOfCardEq hJcard).symm j

theorem systematicCoordinateMap_bijective
    {degree checkLength : ℕ}
    (I : Finset (Fin (degree + checkLength)))
    (hIcard : I.card = degree) (hJcard : Iᶜ.card = checkLength) :
    Function.Bijective (systematicCoordinateMap I hIcard hJcard) := by
  classical
  constructor
  · intro a b hab
    cases a with
    | inl i =>
        cases b with
        | inl j =>
            have hsub : (Finset.equivFinOfCardEq hIcard).symm i =
                (Finset.equivFinOfCardEq hIcard).symm j := by
              apply Subtype.ext
              exact hab
            exact congrArg Sum.inl ((Finset.equivFinOfCardEq hIcard).symm.injective hsub)
        | inr j =>
            have hnot : ((Finset.equivFinOfCardEq hJcard).symm j).val ∉ I :=
              Finset.mem_compl.mp ((Finset.equivFinOfCardEq hJcard).symm j).property
            have hmem : ((Finset.equivFinOfCardEq hJcard).symm j).val ∈ I := by
              have hab' : ((Finset.equivFinOfCardEq hIcard).symm i).val =
                  ((Finset.equivFinOfCardEq hJcard).symm j).val := by
                simpa [systematicCoordinateMap] using hab
              rw [← hab']
              exact ((Finset.equivFinOfCardEq hIcard).symm i).property
            exact False.elim (hnot hmem)
    | inr i =>
        cases b with
        | inl j =>
            have hnot : ((Finset.equivFinOfCardEq hJcard).symm i).val ∉ I :=
              Finset.mem_compl.mp ((Finset.equivFinOfCardEq hJcard).symm i).property
            have hmem : ((Finset.equivFinOfCardEq hJcard).symm i).val ∈ I := by
              have hab' : ((Finset.equivFinOfCardEq hJcard).symm i).val =
                  ((Finset.equivFinOfCardEq hIcard).symm j).val := by
                simpa [systematicCoordinateMap] using hab
              rw [hab']
              exact ((Finset.equivFinOfCardEq hIcard).symm j).property
            exact False.elim (hnot hmem)
        | inr j =>
            have hsub : (Finset.equivFinOfCardEq hJcard).symm i =
                (Finset.equivFinOfCardEq hJcard).symm j := by
              apply Subtype.ext
              exact hab
            exact congrArg Sum.inr ((Finset.equivFinOfCardEq hJcard).symm.injective hsub)
  · intro k
    by_cases hk : k ∈ I
    · refine ⟨Sum.inl ((Finset.equivFinOfCardEq hIcard) ⟨k, hk⟩), ?_⟩
      simp [systematicCoordinateMap]
    · have hk' : k ∈ Iᶜ := Finset.mem_compl.mpr hk
      refine ⟨Sum.inr ((Finset.equivFinOfCardEq hJcard) ⟨k, hk'⟩), ?_⟩
      simp [systematicCoordinateMap]

/-- `systematicCoordinateMap` as an equivalence: (message, check) positions of the systematic
word correspond bijectively to coordinates of the ambient space. -/
noncomputable def systematicCoordinateEquiv
    {degree checkLength : ℕ}
    (I : Finset (Fin (degree + checkLength)))
    (hIcard : I.card = degree) (hJcard : Iᶜ.card = checkLength) :
    (Fin degree ⊕ Fin checkLength) ≃ Fin (degree + checkLength) :=
  Equiv.ofBijective (systematicCoordinateMap I hIcard hJcard)
    (systematicCoordinateMap_bijective I hIcard hJcard)

/-- If every nonzero vector of `S` has Hamming weight at least `eps * degree`, then any two
distinct messages have systematic local codewords at Hamming distance at least `eps * degree`. -/
theorem systematicLocalCode_distance
    {degree checkLength : ℕ}
    (S : Submodule (ZMod 2) (Fin (degree + checkLength) → ZMod 2))
    (I : Finset (Fin (degree + checkLength)))
    (hdim : Module.finrank (ZMod 2) S = degree)
    (hIcard : I.card = degree)
    (hsep : SeparatesOn S I)
    (hJcard : Iᶜ.card = checkLength)
    (eps : ℝ)
    (hSdist : ∀ z ∈ S, z ≠ 0 → eps * degree ≤
      (CodeAssembly.hammingWeight z : ℝ))
    (x y : Fin degree → Bool) (hxy : x ≠ y) :
    eps * degree ≤
      (PCP.DinurReingold.hammingDistance
        (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) x)
        (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) y) : ℝ) := by
  classical
  let zx : Fin (degree + checkLength) → ZMod 2 :=
    (systematicLinear S I hdim hIcard hsep (fun i => bitOfBool (x i))).val
  let zy : Fin (degree + checkLength) → ZMod 2 :=
    (systematicLinear S I hdim hIcard hsep (fun i => bitOfBool (y i))).val
  let z : Fin (degree + checkLength) → ZMod 2 := zx - zy
  have hzx : zx ∈ S := by
    exact systematicLinear_mem S I hdim hIcard hsep _
  have hzy : zy ∈ S := by
    exact systematicLinear_mem S I hdim hIcard hsep _
  have hzmem : z ∈ S := by
    exact S.sub_mem hzx hzy
  have hzne : z ≠ 0 := by
    intro hz
    apply hxy
    funext i
    have hcoord := congrFun hz
      ((Finset.equivFinOfCardEq hIcard).symm i).val
    have hxi : bitOfBool (x i) = bitOfBool (y i) := by
      have hcoord' : zx ((Finset.equivFinOfCardEq hIcard).symm i).val =
          zy ((Finset.equivFinOfCardEq hIcard).symm i).val := by
        simpa [z, sub_eq_zero] using hcoord
      simpa [zx, zy, systematicLinear_apply_info S I hdim hIcard hsep] using hcoord'
    exact bitOfBool_injective hxi
  have hweight :
      PCP.DinurReingold.hammingDistance
          (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) x)
          (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) y) =
        CodeAssembly.hammingWeight z := by
    rw [hammingDistance_eq_hammingWeight_bitDiff]
    rw [← hammingWeight_funEquiv
      (systematicCoordinateEquiv I hIcard hJcard) z]
    congr 1
    funext q
    cases q with
    | inl i =>
        simp [systematicCoordinateEquiv, systematicCoordinateMap, localCodeword,
          systematicLocalCode, zx, zy, z,

          systematicLinear_apply_info S I hdim hIcard hsep _ i]
    | inr j =>
        simp [systematicCoordinateEquiv, systematicCoordinateMap, localCodeword,
          systematicLocalCode, zx, zy, z,
          systematicCheckLinear_apply_compl S I hdim hIcard hsep hJcard x j,
          systematicCheckLinear_apply_compl S I hdim hIcard hsep hJcard y j]
  rw [hweight]
  exact hSdist z hzmem hzne

/-- There is a systematic local code with `strongFiberDegree = 1024 * n` message bits and
`256 * n - 1` check bits in which distinct messages have codewords at Hamming distance at least
`strongFiberDegree / 1024`. -/
theorem exists_strongSystematicLocalCode_with_distance :
    ∃ (n : ℕ)
      (S : Submodule (ZMod 2)
        (Fin (strongFiberDegree + (256 * n - 1)) → ZMod 2))
      (I : Finset (Fin (strongFiberDegree + (256 * n - 1))))
      (hdim : Module.finrank (ZMod 2) S = strongFiberDegree)
      (hIcard : I.card = strongFiberDegree)
      (hJcard : Iᶜ.card = 256 * n - 1)
      (hsep : SeparatesOn S I),
      strongFiberDegree = 1024 * n ∧
      1 ≤ n ∧
      (∀ x y : Fin strongFiberDegree → Bool, x ≠ y →
        (1 / 1024 : ℝ) * strongFiberDegree ≤
          (PCP.DinurReingold.hammingDistance
            (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) x)
            (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) y) : ℝ)) := by
  obtain ⟨n, S, hn, hn1, hdim, hdist⟩ := exists_strongGeneratorCode
  obtain ⟨I, hIcard, hIsep⟩ := exists_separatingFinset S
  have hdim' : Module.finrank (ZMod 2) S = strongFiberDegree := by
    rw [hdim, hn]
  have hIcard' : I.card = strongFiberDegree := hIcard.trans hdim'
  have hJcard : Iᶜ.card = 256 * n - 1 := by
    rw [Finset.card_compl, Fintype.card_fin, hIcard']
    omega
  refine ⟨n, S, I, hdim', hIcard', hJcard, hIsep, hn, hn1, ?_⟩
  intro x y hxy
  apply systematicLocalCode_distance S I hdim' hIcard' hIsep hJcard
    (eps := (1 / 1024 : ℝ)) ?_ x y hxy
  intro z hz hzne
  have hw := hdist z hz hzne
  have hw' : (n : ℝ) + 1 ≤ (CodeAssembly.hammingWeight z : ℝ) := by
    exact_mod_cast hw
  calc
    (1 / 1024 : ℝ) * strongFiberDegree = (n : ℝ) := by
      rw [hn]
      push_cast
      ring
    _ ≤ (CodeAssembly.hammingWeight z : ℝ) := le_trans (by linarith) hw'

end
end Codes.Spielman
