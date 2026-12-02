import PCP.ABSSW.Section7.FinalTheorem
import PCP.Verifier.InputPullback

/-!
# The corrected Section 7 verifier for all graph sizes

Pad to the explicit parameter cutoff with isolated vertices. Three-colourability
is preserved, so the same positive soundness gap and binary query bound apply
for every input size. Padding contributes a fixed term to the random tape bound
and a fixed factor to the polynomial proof-length bound.
-/

namespace PCP.ABSSW

noncomputable section

/-- An embedding of a graph into a larger vertex set, with the additional vertices
isolated, preserves three-colourability. -/
theorem section7_colorable_map_iff {n N : ℕ} (e : Fin n ↪ Fin N)
    (G : SimpleGraph (Fin n)) : (G.map e).Colorable 3 ↔ G.Colorable 3 := by
  exact ⟨fun h => h.of_hom (SimpleGraph.Embedding.map e G).toHom, fun h => h.map e⟩

theorem section7Height_padded_le (n : ℕ) :
    section7Height (max (2 ^ 2047) n) ≤ section7Height n + 2047 := by
  by_cases h : 2 ^ 2047 ≤ n
  · rw [max_eq_right h]
    omega
  · rw [max_eq_left (le_of_not_ge h), section7Height, Nat.log_pow (by decide : 1 < 2)]
    have hn := section7Height_pos n
    omega

/-- The corrected Section 7 construction gives a 251-query binary PCP for three-colourability
at every input size. Its gap is the fixed positive constant `section7SoundnessGap`.
The proof length is polynomial and the random tape length is logarithmic, with an explicit
constant overhead for padding below the parameter cutoff. -/
theorem section7CorrectedBarycentricPCP_all_sizes (n : ℕ) :
    ∃ (proofSize : ℕ) (Rand : Type) (randomFintype : Fintype Rand),
      letI : Fintype Rand := randomFintype
      ∃ V : QueryPCPVerifier (SimpleGraph (Fin n)) proofSize 1 251 Rand,
        Nonempty Rand ∧ (∀ G, V.HasValidProof G ↔ G.Colorable 3) ∧
        V.CompletenessOne ∧ V.Soundness (1 - section7SoundnessGap) ∧
        proofSize ≤ (2 * 2 ^ 2047) ^ 18851 * (max 1 n) ^ 18851 ∧
        Nat.clog 2 (Nat.card Rand) ≤ 666938 * (section7Height n + 2047) := by
  classical
  let N := max (2 ^ 2047) n
  have hN : 2 ^ 2047 ≤ N := le_max_left _ _
  have hn : n ≤ N := le_max_right _ _
  let F := GaloisField 2 (section7FieldExponent 100000 N)
  let : Fintype F := Fintype.ofFinite _
  let : DecidableEq F := Classical.decEq _
  obtain ⟨H, basis, zeta, omega, hcapacity, _, _, _, _, hc, hs, hp, hr⟩ :=
    section7CorrectedBarycentricPCP_uniform N hN
  let m := section7Dimension N
  let m1 := section7M1 (5 * section7GridCard N * m)
  let t := section7FieldExponent 100000 N
  let Rand := Algorithm8Sample (F := F) m m1 6 t
  let randomFintype : Fintype Rand := algorithm8SampleFintype m m1 6 t
  let proofSize := algorithm8CorrectedProofSize (F := F) m m1 6 t
  let V : letI : Fintype Rand := randomFintype
      QueryPCPVerifier (SimpleGraph (Fin N)) proofSize 1 251 Rand :=
    section7CorrectedGraphVerifier (m := m) (m1 := m1) (c := 6) (t := t) H basis zeta hcapacity
  let e := Fin.castLEEmb hn
  let f (G : SimpleGraph (Fin n)) : SimpleGraph (Fin N) := G.map e
  have hFcard : Fintype.card F = 2 ^ t := by
    simpa only [F, t] using section7_concreteField_card N
  have hroom : 6 + 1 < Fintype.card F := by
    rw [hFcard]
    exact (section7_fieldRoomBounds N).1
  have hRand : Nonempty Rand := algorithm8CorrectedSample_nonempty hroom
  let : Fintype Rand := randomFintype
  refine ⟨proofSize, Rand, randomFintype, V.comap f, hRand, ?_, ?_, ?_, ?_, ?_⟩
  · intro G
    rw [QueryPCPVerifier.comap_hasValidProof]
    exact (section7CorrectedGraphVerifier_hasValidProof_iff
      (m := m) (m1 := m1) (c := 6) (t := t) H basis zeta hcapacity (f G)).trans
      (section7_colorable_map_iff e G)
  · exact QueryPCPVerifier.CompletenessOne.comap (V := V) hc f
  · exact QueryPCPVerifier.Soundness.comap (V := V) hs f
  · have hcut : 1 ≤ (2 ^ 2047 : ℕ) := Nat.one_le_two_pow
    have hmax : N ≤ 2 ^ 2047 * max 1 n := by
      apply max_le
      · exact Nat.le_mul_of_pos_right _ (le_max_left 1 n)
      · exact (le_max_right 1 n).trans (by
          simpa only [one_mul] using Nat.mul_le_mul_right (max 1 n) hcut)
    calc
      proofSize ≤ (2 * N) ^ 18851 := hp
      _ ≤ ((2 * 2 ^ 2047) * max 1 n) ^ 18851 := by
        rw [mul_assoc]
        exact Nat.pow_le_pow_left (Nat.mul_le_mul_left 2 hmax) _
      _ = _ := mul_pow ..
  · exact hr.trans (Nat.mul_le_mul_left _ (section7Height_padded_le n))

end

end PCP.ABSSW
