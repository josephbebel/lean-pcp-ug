import Codes.Spielman.Parameters
import Codes.Spielman.Theorem19
import Codes.Spielman.RegularRound

/-!
# Error correction for a padded Tanner layer

A Tanner layer built on an edge-labelled expander, with its message zero-padded to the number of
edges, separates close messages: two messages at Hamming distance at most `gamma * M' / 2` with
equal check words are equal. This is the exact-check case of Definition 1 of Spielman,
*Linear-time encodable and decodable error-correcting codes*, transported
from the Tanner code on the expander (`exactTannerWord_separation`) to the padded layer circuit.
The file ends with a family of padded layers of linear circuit size with this property
(`exists_strong_padded_tanner_separation`), used in the distance proof for the recursive code.
-/

namespace Codes.Spielman

open PCP
open PCP.RobustLTC
open PCP.DinurReingold
open PCP.DinurReingold.CodeAssembly
open PCP.DinurReingold.TannerCode

noncomputable section

open scoped Classical

/-! ## Finite coordinate transport for a padded Tanner layer -/

/-- The message word of a padded layer, read through a supplied edge labelling. -/
def labelledGraphMessage
    {D n M M' : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M')
    (x : Fin M → Bool) : X.E → Bool :=
  fun e => zeroExtendWord x (Lab.edgeEquiv e)

/-- Zero-padding through an edge labelling preserves Hamming distance. -/
theorem hammingDistance_labelledGraphMessage
    {D n M M' : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M')
    (x y : Fin M → Bool) :
    PCP.DinurReingold.hammingDistance (labelledGraphMessage X Lab x)
        (labelledGraphMessage X Lab y) =
      PCP.DinurReingold.hammingDistance x y := by
  classical
  let source : Finset X.E :=
    Finset.univ.filter (fun e =>
      labelledGraphMessage X Lab x e ≠ labelledGraphMessage X Lab y e)
  let target : Finset (Fin M) :=
    Finset.univ.filter (fun i => x i ≠ y i)
  have hcard : source.card = target.card := by
    symm
    apply Finset.card_bij (s := target) (t := source)
      (fun i _ => Lab.edgeEquiv.symm (Fin.castLE hIn i))
    · intro i hi
      apply Finset.mem_filter.mpr
      refine ⟨Finset.mem_univ _, ?_⟩
      have hi' := (Finset.mem_filter.mp hi).2
      have hindex :
          Lab.edgeEquiv (Lab.edgeEquiv.symm (Fin.castLE hIn i)) =
            Fin.castLE hIn i :=
        Lab.edgeEquiv.apply_symm_apply _
      simp only [labelledGraphMessage, zeroExtendWord]
      rw [hindex]
      simpa [i.isLt] using hi'
    · intro i₁ hi₁ i₂ hi₂ heq
      apply Fin.ext
      simpa using congrArg Fin.val (Lab.edgeEquiv.symm.injective heq)
    · intro e he
      have he' := (Finset.mem_filter.mp he).2
      by_cases hi : (Lab.edgeEquiv e).val < M
      · let i : Fin M := ⟨(Lab.edgeEquiv e).val, hi⟩
        refine ⟨i, ?_, ?_⟩
        · apply Finset.mem_filter.mpr
          refine ⟨Finset.mem_univ _, ?_⟩
          simpa [i, labelledGraphMessage, zeroExtendWord, hi] using he'
        · apply Lab.edgeEquiv.injective
          rw [Lab.edgeEquiv.apply_symm_apply]
          rfl
      · simp [labelledGraphMessage, zeroExtendWord, hi] at he'
  exact hcard

/-- The message word of a padded layer on the edges of `X`, with edges enumerated by
`expanderEdgeFin`: the edge numbered `i` carries `x i` if `i < M` and `false` otherwise. -/
def paddedGraphMessage
    {D n M M' : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M')
    (x : Fin M → Bool) : X.E → Bool :=
  fun e => zeroExtendWord x (expanderEdgeFin X hE e)

/-- The `Fintype.equivFin` message word is the labelled one at `ExpanderLabelling.ofCard`. -/
theorem paddedGraphMessage_eq_labelled
    {D n M M' : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (x : Fin M → Bool) :
    paddedGraphMessage X hE x =
      labelledGraphMessage X (ExpanderLabelling.ofCard X hE) x := rfl

theorem hammingDistance_paddedGraphMessage
    {D n M M' : ℕ} {rho : ℝ} (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M')
    (x y : Fin M → Bool) :
    PCP.DinurReingold.hammingDistance (paddedGraphMessage X hE x)
        (paddedGraphMessage X hE y) =
      PCP.DinurReingold.hammingDistance x y :=
  hammingDistance_labelledGraphMessage X (ExpanderLabelling.ofCard X hE) hIn x y

/-! ## Separation for the padded layer circuit -/

/-- Exact-check separation for the labelled Tanner layer: if the local code `S` has relative
distance `eps`, the parameters satisfy `1/5 + 18 gamma / eps² + 3 theta / eps ≤ 1/4`, and two
messages at distance at most `gamma * M' / 2` have the same check word under
`labelledTannerCheckCircuit`, then they are equal. -/
theorem labelledTanner_exactCheck_separation
    {D n M M' k K : ℕ} {rho : ℝ}
    (X : ExpanderGraphAt D rho n)
    (Lab : ExpanderLabelling X M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    {theta eps gamma : ℝ}
    (hrho : rho = theta)
    (hD : 0 < D) (htheta : 0 ≤ theta) (heps : 0 < eps) (hgamma : 0 < gamma)
    (hparam : 1 / 5 + 18 * gamma / eps ^ 2 +
      3 * theta / eps ≤ 1 / 4)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x y : Fin M → Bool)
    (hmsg : PCP.DinurReingold.hammingDistance x y ≤ gamma * M' / 2)
    (hcheck : (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x =
      (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y) :
    x = y := by
  have hE : Fintype.card X.E = M' := by
    simpa using Fintype.card_congr Lab.edgeEquiv
  let G := X.graph
  let G' := regularGraphBipartiteGraph G
  let x' := labelledGraphMessage X Lab x
  let y' := labelledGraphMessage X Lab y
  have hW : SpectralWitness X.graph theta := by
    simpa [hrho] using X.witness
  have hhand := RegularGraph.card_mul_eq_two_mul_card X.graph
  have hhandR : (Fintype.card X.V : ℝ) * D = 2 * M' := by
    rw [hE] at hhand
    exact_mod_cast hhand
  have hscale : (D : ℝ) * Fintype.card X.V / 2 = M' := by
    nlinarith [hhandR]
  have hdist' : PCP.DinurReingold.hammingDistance y' x' =
      PCP.DinurReingold.hammingDistance x y := by
    calc
      PCP.DinurReingold.hammingDistance y' x' =
          PCP.DinurReingold.hammingDistance y x :=
        hammingDistance_labelledGraphMessage X Lab hIn y x
      _ = PCP.DinurReingold.hammingDistance x y := by
        simp only [PCP.DinurReingold.hammingDistance]
        congr 1
        ext i
        simp [ne_comm]
  have hmsg_card :
      (messageErrorSet G' (exactTannerWord G' S y') x').card =
        PCP.DinurReingold.hammingDistance y' x' := by
    change (Finset.univ.filter (fun e => y' e ≠ x' e)).card =
      (Finset.univ.filter (fun e => y' e ≠ x' e)).card
    rfl
  have hmsg' :
      (messageErrorSet G' (exactTannerWord G' S y') x').card ≤
        gamma * D * Fintype.card X.V / 2 := by
    rw [hmsg_card]
    calc
      (PCP.DinurReingold.hammingDistance y' x' : ℝ) =
          (PCP.DinurReingold.hammingDistance x y : ℝ) := by rw [hdist']
      _ ≤ gamma * M' / 2 := hmsg
      _ = gamma * D * Fintype.card X.V / 4 := by
        rw [← hscale]
        ring
      _ ≤ gamma * D * Fintype.card X.V / 2 := by
        have hnonneg : 0 ≤ gamma * (D : ℝ) * Fintype.card X.V := by positivity
        nlinarith
  have hcheckEq : ∀ v q,
      S.check (OrderedBipartiteGraph.view G' y' v) q =
        S.check (OrderedBipartiteGraph.view G' x' v) q := by
    intro v q
    let vfin : Fin n := Lab.vertexEquiv.symm v
    have hv : Lab.vertexEquiv vfin = v := Lab.vertexEquiv.apply_symm_apply v
    have hview (z : Fin M → Bool) (z' : X.E → Bool)
        (hz : z' = labelledGraphMessage X Lab z) :
        OrderedBipartiteGraph.view G' z' v =
          (fun i => z' ((X.graph.incident v i).1)) := by
      subst z'
      rfl
    have hview_x : OrderedBipartiteGraph.view G' x' v =
        (fun i => zeroExtendWord x
          ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) := by
      rw [hview x x' rfl]
      funext i
      simp only [x', labelledGraphMessage, labelledOrderedTannerGraph]
      rw [hv]
    have hview_y : OrderedBipartiteGraph.view G' y' v =
        (fun i => zeroExtendWord y
          ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) := by
      rw [hview y y' rfl]
      funext i
      simp only [y', labelledGraphMessage, labelledOrderedTannerGraph]
      rw [hv]
    let j : Fin K := Fin.cast (Nat.add_sub_of_le hOut)
      (Fin.castAdd (K - k * n) (parallelFixedOutputIndex vfin q))
    have hj := congrFun hcheck j
    have hx := labelledTannerCheckCircuit_evalOutputs_graph X Lab hIn hOut C x vfin q
    have hy := labelledTannerCheckCircuit_evalOutputs_graph X Lab hIn hOut C y vfin q
    calc
      S.check (OrderedBipartiteGraph.view G' y' v) q =
          C.evalOutputs (fun i => zeroExtendWord y
            ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) q := by
        rw [hview_y]
        exact (congrFun (hC _) q).symm
      _ = (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs y j := by
        exact hy.symm
      _ = (labelledTannerCheckCircuit X Lab hIn hOut C).evalOutputs x j := hj.symm
      _ = C.evalOutputs (fun i => zeroExtendWord x
            ((labelledOrderedTannerGraph X Lab).neighborhood vfin i)) q := hx
      _ = S.check (OrderedBipartiteGraph.view G' x' v) q := by
        rw [hview_x]
        exact congrFun (hC _) q
  have hcheck' : checkErrorSet G' S (exactTannerWord G' S y') x' = ∅ := by
    apply (Finset.eq_empty_iff_forall_notMem).2
    intro p hp
    rcases p with ⟨v, q⟩
    have hp' := (Finset.mem_filter.mp hp).2
    apply hp'
    simp only [exactTannerWord, Sum.elim_inr]
    exact hcheckEq v q
  have hsep := exactTannerWord_separation G hW hD htheta heps hparam S hSdist
    x' y' hcheckEq hmsg'
  funext i
  let e : X.E := Lab.edgeEquiv.symm (Fin.castLE hIn i)
  have heq := congrFun hsep e
  have hindex : Lab.edgeEquiv e = Fin.castLE hIn i :=
    Lab.edgeEquiv.apply_symm_apply _
  have heq' := heq
  dsimp [x', y', labelledGraphMessage] at heq'
  rw [hindex] at heq'
  simpa [zeroExtendWord, i.isLt] using heq'

/-- The `Fintype.equivFin` form of `labelledTanner_exactCheck_separation`. -/
theorem paddedTanner_exactCheck_separation
    {D n M M' k K : ℕ} {rho : ℝ}
    (X : ExpanderGraphAt D rho n)
    (hE : Fintype.card X.E = M') (hIn : M ≤ M') (hOut : k * n ≤ K)
    (S : LocalBinaryCode D k) (C : SharedBinaryEncoderCircuit D k)
    (hC : ∀ z, C.evalOutputs z = S.check z)
    {theta eps gamma : ℝ}
    (hrho : rho = theta)
    (hD : 0 < D) (htheta : 0 ≤ theta) (heps : 0 < eps) (hgamma : 0 < gamma)
    (hparam : 1 / 5 + 18 * gamma / eps ^ 2 +
      3 * theta / eps ≤ 1 / 4)
    (hSdist : ∀ u z : Fin D → Bool, u ≠ z →
      eps * D ≤ (PCP.DinurReingold.hammingDistance
        (localCodeword S u) (localCodeword S z) : ℝ))
    (x y : Fin M → Bool)
    (hmsg : PCP.DinurReingold.hammingDistance x y ≤ gamma * M' / 2)
    (hcheck : (paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs x =
      (paddedTannerCheckCircuit X hE hIn hOut C).evalOutputs y) :
    x = y :=
  labelledTanner_exactCheck_separation X (ExpanderLabelling.ofCard X hE) hIn hOut S C hC
    hrho hD htheta heps hgamma hparam hSdist x y hmsg hcheck

/-! ## A concrete family of separating padded layers -/

/-- For all large enough `M` and `K` with `2 * K = M` there is an error-reduction layer with `M`
message bits and `K` check bits, of circuit size at most `strongFiberDegree * M`, in which two
messages at distance at most `2⁻³² * M / 2` with equal check words are equal. -/
theorem exists_strong_padded_tanner_separation :
    ∃ M₀ : ℕ, ∀ M K : ℕ, M₀ ≤ M → 2 * K = M →
      ∃ (R : ErrorReductionLayer M K),
        R.circuit.size ≤ strongFiberDegree * M ∧
        ∀ x y : Fin M → Bool,
          PCP.DinurReingold.hammingDistance x y ≤
              (1 / (2 ^ 32) : ℝ) * M / 2 →
          R.check x = R.check y → x = y := by
  obtain ⟨n, S, I, hdim, hIcard, hJcard, hsep, hnD, hn, hdist⟩ :=
    exists_strongSystematicLocalCode_with_distance
  let C := systematicLocalCodeSharedCircuit S I hdim hIcard hsep hJcard
  have hCeval : ∀ z, C.evalOutputs z =
      (systematicLocalCode S I hdim hIcard hsep hJcard).check z := by
    intro z
    exact systematicLocalCodeSharedCircuit_eval
      S I hdim hIcard hsep hJcard z
  have hCsize : C.size ≤ (256 * n - 1) * strongFiberDegree := by
    exact systematicLocalCodeSharedCircuit_size_le S I hdim hIcard hsep hJcard
  let q : ℕ := 256 * n - 1
  have hq : 0 < q := by
    dsimp [q]
    omega
  have hD : 0 < strongFiberDegree := strongFiberDegree_pos
  have h4q : 4 * q < strongFiberDegree := by
    dsimp [q]
    exact strongLocalCheckLength_four_lt_degree n hnD hn
  obtain ⟨M₀, hM₀⟩ := exists_dense_expander_for_half_layer
    hD hq h4q denseSizes_strongExpanderGraphAt
  obtain ⟨heps, hgamma, hparam27, hparam18⟩ := by
    have hparams := strong_fixed_lemma18_parameters
    dsimp at hparams
    exact hparams
  refine ⟨M₀, ?_⟩
  intro M K hM hK
  obtain ⟨n', X, hMcard, hqK⟩ := hM₀ M K hM hK
  let M' : ℕ := Fintype.card X.E
  have hE : Fintype.card X.E = M' := rfl
  have hIn : M ≤ M' := hMcard
  have hOut : q * n' ≤ K := hqK
  let P : SharedBinaryEncoderCircuit M K :=
    paddedTannerCheckCircuit X hE hIn hOut C
  refine ⟨{ circuit := P }, ?_, ?_⟩
  · have hsize : P.size ≤ n' * C.size :=
      paddedTannerCheckCircuit_size_le X hE hIn hOut C
    have hsize' : P.size ≤ n' * (q * strongFiberDegree) := by
      have hCsize' : C.size ≤ q * strongFiberDegree := by
        simpa [q, Nat.mul_comm] using hCsize
      exact hsize.trans (Nat.mul_le_mul_left n' hCsize')
    have hqmul : n' * q ≤ K := by
      simpa [Nat.mul_comm] using hOut
    have hsize'' : P.size ≤ K * strongFiberDegree := by
      calc
        P.size ≤ n' * (q * strongFiberDegree) := hsize'
        _ = (n' * q) * strongFiberDegree := by ring
        _ ≤ K * strongFiberDegree := Nat.mul_le_mul_right strongFiberDegree hqmul
    have hKM : K ≤ M := by omega
    exact le_trans hsize'' (by simpa [Nat.mul_comm] using
      (Nat.mul_le_mul_right strongFiberDegree hKM))
  · intro x y hxy hcheck
    have hxy' : PCP.DinurReingold.hammingDistance x y ≤
        (1 / (2 ^ 32) : ℝ) * M' / 2 := by
      have hMM' : (M : ℝ) ≤ M' := by exact_mod_cast hMcard
      have hnonneg : 0 ≤ (1 / (2 ^ 32) : ℝ) := by positivity
      have hle := mul_le_mul_of_nonneg_left hMM' hnonneg
      nlinarith [hxy, hle]
    have hSdist : ∀ u z : Fin strongFiberDegree → Bool, u ≠ z →
        (1 / 1024 : ℝ) * strongFiberDegree ≤
          (PCP.DinurReingold.hammingDistance
            (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) u)
            (localCodeword (systematicLocalCode S I hdim hIcard hsep hJcard) z) : ℝ) :=
      hdist
    apply paddedTanner_exactCheck_separation X hE hIn hOut
      (systematicLocalCode S I hdim hIcard hsep hJcard) C hCeval
      (rho := strongFiberTheta) (theta := strongFiberTheta)
      (eps := (1 / 1024 : ℝ)) (gamma := (1 / (2 ^ 32) : ℝ))
      rfl hD (le_of_lt strongFiberTheta_pos) heps hgamma hparam18 hSdist x y hxy'
    exact hcheck

end

end Codes.Spielman
