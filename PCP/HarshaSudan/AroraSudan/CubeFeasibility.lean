import PCP.HarshaSudan.AroraSudan.Feasibility
import PCP.HarshaSudan.AroraSudan.CubeSchedule

/-!
# The cube of Lemma 31 in a feasible prime field

This file specializes `exists_feasible_schedule` and `exists_feasible_field_at_slack` (module
`PCP.HarshaSudan.AroraSudan.Feasibility`), which choose a Bertrand prime field satisfying all the
side conditions of Arora–Sudan §B.2, to the dimensions, honest-proof degree and error numerator
of the cube arithmetization of Lemma 31, and builds the cube of `cubeCapacity_schedule` inside
that same prime field (`exists_primeField_cube_factory_of_certificate`). It also bounds the prime's
bit length, the randomness and answer products (`cube_randomness_answer_le`), and the answer length
(`cube_composedAnswerBitBudget_le`) in terms of `M = ⌈log₂(aa+2)⌉`.
-/

namespace PCP.HarshaSudan
section
namespace AroraSudan

open PCP.HarshaSudan.AroraSafra

/-- There is a constant `K > 0`, depending only on `p`, such that for every `aa > 0` some scale
`M ≤ K·⌈log₂(aa+2)⌉` satisfies the hypotheses of `cubeCapacity_schedule`: `aa + 2 ≤ 2^M`,
`4 ≤ M`, `(⌈log₂ M⌉)² ≤ M` and `p ≤ M`. -/
theorem exists_cubeScaleFamily (p : ℕ) :
    ∃ K : ℕ, 0 < K ∧ ∀ aa : ℕ, 0 < aa →
      let L := Nat.clog 2 (aa + 2)
      ∃ M c : ℕ,
        aa + 2 ≤ 2 ^ M ∧
        Nat.clog 2 M = c ∧
        4 ≤ M ∧ c ^ 2 ≤ M ∧ p ≤ M ∧ M ≤ K * L := by
  obtain ⟨N, hN⟩ := exists_eventual_clogSquareBound 1 (by norm_num)
  let K₀ := max 4 (max p N)
  refine ⟨K₀ + 1, by positivity, ?_⟩
  intro aa haa
  let L := Nat.clog 2 (aa + 2)
  let M := max L K₀
  let c := Nat.clog 2 M
  have hLpos : 0 < L := by
    dsimp only [L]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hLM : L ≤ M := by simp only [M, le_max_left]
  have hK₀M : K₀ ≤ M := by simp only [M, le_max_right]
  have hAaL : aa + 2 ≤ 2 ^ L := by
    exact Nat.le_pow_clog (b := 2) (by norm_num) _
  have hAaM : aa + 2 ≤ 2 ^ M :=
    hAaL.trans (Nat.pow_le_pow_right (by norm_num) hLM)
  have hM4 : 4 ≤ M := (le_max_left 4 (max p N)).trans hK₀M
  have hpM : p ≤ M := (le_max_of_le_right (le_max_left p N)).trans hK₀M
  have hNM : N ≤ M := (le_max_of_le_right (le_max_right p N)).trans hK₀M
  have hsq : c ^ 2 ≤ M := by
    simpa only [c, one_mul] using hN M hNM
  have hMupper : M ≤ (K₀ + 1) * L := by
    have hmax : M ≤ L + K₀ := by
      dsimp only [M]
      omega
    nlinarith
  exact ⟨M, c, hAaM, rfl, hM4, hsq, hpM, hMupper⟩


/-- The natural-number argument of the bit-length bound for the prime, specialized to the cube
(oracle dimension `8·mv + 1`, honest proof degree `d`, Arora–Safra error numerator `E`), is at
most `(p + c₀ + 3000(z+8) + 10)·(M+1)³`, cubic in `M`. -/
theorem cubeFieldBase_le (p c₀ z M c : ℕ)
    (hM4 : 4 ≤ M) (hcdef : Nat.clog 2 M = c) :
    let mv := (z + 6) * (M / c) + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    let E := errorDegree (4 * mv * (k - 1)) d k
    p + (3 + 2) + (4 * mv + 4 * mv + 1) + d + c₀ + E + 3 ≤
      (p + c₀ + 3000 * (z + 8) + 10) * (M + 1) ^ 3 := by
  dsimp only
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  let E := errorDegree (4 * mv * (k - 1)) d k
  have hcpos : 0 < c := by
    rw [← hcdef]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hkM : k ≤ 4 * M := by
    have h := two_pow_clog_le M (by omega)
    rw [hcdef] at h
    dsimp [k]
    rw [pow_succ]
    nlinarith
  have hdiv : M / c ≤ M := Nat.div_le_self M c
  have hmvM : mv ≤ (z + 7) * M := by
    dsimp [mv]
    nlinarith
  have hmvM' : mv + 1 ≤ (z + 8) * M := by nlinarith
  have hkpos : 0 < k := by positivity
  have hdeg : d ≤ 100 * (z + 7) * M ^ 2 := by
    dsimp [d]
    have hkpred : k - 1 ≤ k := Nat.sub_le k 1
    have hmul :
        4 * mv * (k - 1) ≤ 4 * ((z + 7) * M) * (4 * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl hmvM) (hkpred.trans hkM)
    nlinarith
  have hE : E ≤ 150 * (mv + 1) * k ^ 2 := by
    have herr :=
      cubeCircuit_errorDegree_le mv k (mv * (k - 1)) hkpos le_rfl
    have hmax : max (4 * mv * (k - 1)) (mv * (k - 1)) =
        4 * mv * (k - 1) := max_eq_left (by nlinarith)
    dsimp [E, d]
    simpa only [hmax] using herr
  have hEbound : E ≤ 2400 * (z + 8) * M ^ 3 := by
    calc
      E ≤ 150 * (mv + 1) * k ^ 2 := hE
      _ ≤ 150 * ((z + 8) * M) * (4 * M) ^ 2 :=
        Nat.mul_le_mul
          (Nat.mul_le_mul le_rfl hmvM')
          (Nat.pow_le_pow_left hkM 2)
      _ = 2400 * (z + 8) * M ^ 3 := by ring
  have hambient : 4 * mv + 4 * mv + 1 ≤ 9 * (z + 8) * M ^ 3 := by
    have hM3 : M ≤ M ^ 3 := by nlinarith
    nlinarith
  have hdeg' : d ≤ 100 * (z + 8) * M ^ 3 := by
    have hM2 : M ^ 2 ≤ M ^ 3 := by nlinarith
    nlinarith
  have hY1 : 1 ≤ (M + 1) ^ 3 :=
    Nat.one_le_pow 3 (M + 1) (by omega)
  have hMY : M ^ 3 ≤ (M + 1) ^ 3 :=
    Nat.pow_le_pow_left (by omega) 3
  calc
    p + (3 + 2) + (4 * mv + 4 * mv + 1) + d + c₀ + E + 3
        ≤ p + c₀ + 2509 * (z + 8) * M ^ 3 + 8 := by
          nlinarith
    _ ≤ (p + c₀ + 10) * (M + 1) ^ 3 +
          3000 * (z + 8) * (M + 1) ^ 3 := by
          have hconst := Nat.mul_le_mul_left (p + c₀ + 10) hY1
          have hpoly := Nat.mul_le_mul_left (2509 * (z + 8)) hMY
          nlinarith
    _ = (p + c₀ + 3000 * (z + 8) + 10) * (M + 1) ^ 3 := by ring

/-- Taking `⌈log₂⌉` of `cubeFieldBase_le`: the bit length of the cube's parameter base is at most
`⌈log₂(p + c₀ + 3000(z+8) + 10)⌉ + 3(c + 1)`, linear in `c = ⌈log₂ M⌉`. -/
theorem clog_cubeFieldBase_le (p c₀ z M c : ℕ)
    (hM4 : 4 ≤ M) (hcdef : Nat.clog 2 M = c) :
    let mv := (z + 6) * (M / c) + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    let E := errorDegree (4 * mv * (k - 1)) d k
    Nat.clog 2
      (p + (3 + 2) + (4 * mv + 4 * mv + 1) + d + c₀ + E + 3) ≤
      Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10) + 3 * (c + 1) := by
  dsimp only
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  let E := errorDegree (4 * mv * (k - 1)) d k
  let C := p + c₀ + 3000 * (z + 8) + 10
  let X := p + (3 + 2) + (4 * mv + 4 * mv + 1) + d + c₀ + E + 3
  have hbase : X ≤ C * (M + 1) ^ 3 := by
    simpa only [X, C, mv, k, d, E] using
      cubeFieldBase_le p c₀ z M c hM4 hcdef
  have hMpow : M ≤ 2 ^ c := by
    rw [← hcdef]
    exact Nat.le_pow_clog (b := 2) (by norm_num) M
  have hMsucc : M + 1 ≤ 2 ^ (c + 1) := by
    rw [pow_succ]
    have hone : 1 ≤ 2 ^ c := Nat.one_le_two_pow
    omega
  have hclogM : Nat.clog 2 (M + 1) ≤ c + 1 := by
    apply Nat.clog_le_of_le_pow
    exact hMsucc
  calc
    Nat.clog 2 X ≤ Nat.clog 2 (C * (M + 1) ^ 3) :=
      Nat.clog_mono_right 2 hbase
    _ ≤ Nat.clog 2 C + Nat.clog 2 ((M + 1) ^ 3) :=
      clog_mul_le C ((M + 1) ^ 3)
    _ ≤ Nat.clog 2 C + 3 * Nat.clog 2 (M + 1) :=
      Nat.add_le_add_left (clog_pow_le (M + 1) 3) _
    _ ≤ Nat.clog 2 C + 3 * (c + 1) :=
      Nat.add_le_add_left (Nat.mul_le_mul_left 3 hclogM) _

/-- If the prime's bit length satisfies `cq ≤ A + B·c` with `c = ⌈log₂ M⌉`, then the two resource
products of Lemma 31 are polynomial in `M`: `(8·mv + 1)·cq ≤ (8(z+6) + 9)(A+B)·M` (the bits of an
evaluation point of the ambient space) and `d·cq ≤ 100(z+7)(A+B)·M³` (the bits of one degree-`d`
polynomial response). -/
theorem cube_randomness_answer_le (z M c A B cq : ℕ)
    (hM4 : 4 ≤ M) (hcdef : Nat.clog 2 M = c)
    (hcq : cq ≤ A + B * c) :
    let mv := (z + 6) * (M / c) + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    (8 * mv + 1) * cq ≤ (8 * (z + 6) + 9) * (A + B) * M ∧
      d * cq ≤ 100 * (z + 7) * (A + B) * M ^ 3 := by
  dsimp only
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  have hcpos : 0 < c := by
    rw [← hcdef]
    exact Nat.clog_pos (by norm_num) (by omega)
  have hcM : c ≤ M := by
    rw [← hcdef]
    exact Nat.clog_le_of_le_pow (Nat.lt_two_pow_self.le)
  have hdiv : M / c ≤ M := Nat.div_le_self M c
  have hdivmul : (M / c) * c ≤ M := Nat.div_mul_le_self M c
  have hMpos : 0 < M := by omega
  have hmvM : mv ≤ (z + 7) * M := by
    dsimp [mv]
    nlinarith
  have hambient :
      8 * mv + 1 ≤ (8 * (z + 6) + 9) * M := by
    dsimp [mv]
    have hmain := Nat.mul_le_mul_left (8 * (z + 6)) hdiv
    have hconst : 9 ≤ 9 * M := by nlinarith
    nlinarith
  have hambientc :
      (8 * mv + 1) * c ≤ (8 * (z + 6) + 9) * M := by
    dsimp [mv]
    have hmain := Nat.mul_le_mul_left (8 * (z + 6)) hdivmul
    have hconst := Nat.mul_le_mul_left 9 hcM
    nlinarith
  have hrandom :
      (8 * mv + 1) * cq ≤ (8 * (z + 6) + 9) * (A + B) * M := by
    calc
      (8 * mv + 1) * cq
          ≤ (8 * mv + 1) * (A + B * c) :=
        Nat.mul_le_mul_left _ hcq
      _ = (8 * mv + 1) * A + ((8 * mv + 1) * c) * B := by ring
      _ ≤ ((8 * (z + 6) + 9) * M) * A +
          ((8 * (z + 6) + 9) * M) * B :=
        Nat.add_le_add
          (Nat.mul_le_mul_right A hambient)
          (Nat.mul_le_mul_right B hambientc)
      _ = (8 * (z + 6) + 9) * (A + B) * M := by ring
  have hkM : k ≤ 4 * M := by
    have h := two_pow_clog_le M (by omega)
    rw [hcdef] at h
    dsimp [k]
    rw [pow_succ]
    nlinarith
  have hdeg : d ≤ 100 * (z + 7) * M ^ 2 := by
    dsimp [d]
    have hkpred : k - 1 ≤ k := Nat.sub_le k 1
    have hmul :
        4 * mv * (k - 1) ≤ 4 * ((z + 7) * M) * (4 * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl hmvM) (hkpred.trans hkM)
    nlinarith
  have hcqM : cq ≤ (A + B) * M := by
    calc
      cq ≤ A + B * c := hcq
      _ ≤ A * M + B * M := by
        exact Nat.add_le_add
          (Nat.le_mul_of_pos_right A hMpos)
          (Nat.mul_le_mul_left B hcM)
      _ = (A + B) * M := by ring
  refine ⟨hrandom, ?_⟩
  calc
    d * cq ≤ (100 * (z + 7) * M ^ 2) * ((A + B) * M) :=
      Nat.mul_le_mul hdeg hcqM
    _ = 100 * (z + 7) * (A + B) * M ^ 3 := by ring


/-- **The cube with the field and the subset `H` fixed in advance.** For a sampler exponent `t`
with `2^{-t} ≤ ρ²/2`, the prime field `ZMod q`, the subset `H`, the `p + 1` prover tags and the
answer-bit addresses are chosen before the decision function, with the resource bounds of
the field schedule. Every decision function `g` of size at most
`(aa+2)^z` then has Tseitin clause data on that same cube, with the soundness implication
(`harith`) and an honest proof whose block pullbacks are the answer polynomials. -/
theorem exists_primeField_cube_factory_of_certificate
    {p aa z M c c₀ c₁ : ℕ} [NeZero (p * aa)]
    (Certified : (Answer (p * aa) → Bool) → ℕ → Prop)
    (certificate : ∀ g s, Certified g s →
      ∃ (W : ℕ) (Φ : ThreeCNF (Fin W)) (_ : Nonempty Φ.Clause) (inp : Fin (p * aa) → Fin W),
        W ≤ tseitinBound (p * aa) s ∧ Fintype.card Φ.Clause ≤ tseitinBound (p * aa) s ∧
        Function.Injective inp ∧
        (∀ α : Fin W → Bool, Φ.Sat α → g (fun i => α (inp i)) = true) ∧
        (∀ x : Answer (p * aa), g x = true →
          ∃ α : Fin W → Bool, (∀ i, α (inp i) = x i) ∧ Φ.Sat α))
    (hAaM : aa + 2 ≤ 2 ^ M)
    (hcdef : Nat.clog 2 M = c)
    (hM4 : 4 ≤ M) (hsq : c ^ 2 ≤ M) (hpM : p ≤ M)
    (ε : ℝ) (hε : 0 < ε) (hε1 : ε ≤ 1) (t : ℕ)
    (ht : (1 : ℝ) / 2 ^ t ≤
      (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ 2 / 2) :
    let u := (z + 6) * (M / c)
    let mv := u + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    let E := errorDegree (4 * mv * (k - 1)) d k
    let Ceps := 1 + Nat.clog 2
      (⌈(42 + 16 * Real.exp 2) /
        (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ (c₁ + 4)⌉₊ + 1)
    let Cbase := Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10)
    let A := Ceps + (c₁ + 2) * (Cbase + 3)
    let B := 3 * (c₁ + 2)
    ∃ (q : ℕ) (hq : q.Prime),
      haveI := Fact.mk hq
      Fintype.card (ZMod q) = q ∧
      Nat.clog 2 q ≤ A + B * c ∧
      (8 * mv + 1) * Nat.clog 2 q ≤
        (8 * (z + 6) + 9) * (A + B) * M ∧
      d * Nat.clog 2 q ≤ 100 * (z + 7) * (A + B) * M ^ 3 ∧
      SideConditions (ZMod q) p (3 + 2) (4 * mv + 4 * mv + 1)
        d c₀ c₁ E t (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ∧
      ∃ (H : Finset (ZMod q)) (hH : H.Nonempty)
        (tagAll : Fin (p + 1) ↪ H) (code : Fin aa ↪ Cube.Addr H u),
        H.card = k ∧
        ∀ (g : Answer (p * aa) → Bool) (s : ℕ),
          Certified g s →
          s ≤ (aa + 2) ^ z →
          let tag : Fin p → H := fun i => tagAll i.castSucc
          ∃ (lit : Fin 3 → Cube.Addr H mv → Cube.Addr H mv)
            (polB : Fin 3 → Cube.Addr H mv → Bool),
            (∀ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) (ZMod q),
                (cubeCircuit H hH mv lit (fun j x => polVal (polB j x))).ValidProof P →
                g (answerFlatten p aa fun i b =>
                  boolOf (MvPolynomial.eval (blockBitLoc code b)
                    ((cubeBlockProjection tag).pullback i P))) = true) ∧
            ∀ answers : Fin p → Answer aa,
              g (answerFlatten p aa answers) = true →
              ∃ P : MvPolynomial (Fin (4 * mv + 4 * mv + 1)) (ZMod q),
                P.totalDegree ≤ d ∧
                (cubeCircuit H hH mv lit
                  (fun j x => polVal (polB j x))).ValidProof P ∧
                ∀ i, (cubeBlockProjection tag).pullback i P =
                  cubeBlockPolynomial H code (answers i) := by
  dsimp only
  let u := (z + 6) * (M / c)
  let mv := u + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  let E := errorDegree (4 * mv * (k - 1)) d k
  let Ceps := 1 + Nat.clog 2
    (⌈(42 + 16 * Real.exp 2) /
      (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2))) ^ (c₁ + 4)⌉₊ + 1)
  let Cbase := Nat.clog 2 (p + c₀ + 3000 * (z + 8) + 10)
  let A := Ceps + (c₁ + 2) * (Cbase + 3)
  let B := 3 * (c₁ + 2)
  have hmvpos : 0 < 4 * mv + 4 * mv + 1 := by positivity
  obtain ⟨q, hq, hcard, -, -, hqclog, hsc⟩ :=
    exists_feasible_field_at_slack p (3 + 2) (4 * mv + 4 * mv + 1)
      d c₀ c₁ E t hmvpos ε hε hε1 ht
  refine ⟨q, hq, ?_⟩
  have : Fact q.Prime := Fact.mk hq
  have hbaseClog :
      Nat.clog 2 (p + (3 + 2) + (4 * mv + 4 * mv + 1) + d + c₀ + E + 3) ≤
        Cbase + 3 * (c + 1) := by
    simpa only [Cbase, u, mv, k, d, E] using
      clog_cubeFieldBase_le p c₀ z M c hM4 hcdef
  have hqAffine : Nat.clog 2 q ≤ A + B * c := by
    calc
      Nat.clog 2 q ≤ Ceps + (c₁ + 2) *
          Nat.clog 2
            (p + (3 + 2) + (4 * mv + 4 * mv + 1) + d + c₀ + E + 3) := by
        simpa only [Ceps, u, mv, k, d, E] using hqclog
      _ ≤ Ceps + (c₁ + 2) * (Cbase + 3 * (c + 1)) :=
        Nat.add_le_add_left (Nat.mul_le_mul_left (c₁ + 2) hbaseClog) _
      _ = A + B * c := by simp only [A, B]; ring
  obtain ⟨hrandom, hanswer⟩ :=
    cube_randomness_answer_le z M c A B (Nat.clog 2 q) hM4 hcdef hqAffine
  have hdq : d + 1 ≤ Fintype.card (ZMod q) := by
    have hrhs :
        (ε ^ ((1 : ℝ) / (2 * (p : ℝ) + 2)) / 2) *
            (Fintype.card (ZMod q) : ℝ) ≤ Fintype.card (ZMod q) := by
      have hcard0 : (0 : ℝ) ≤ Fintype.card (ZMod q) := by positivity
      nlinarith [hsc.rho_le_one, hsc.rho_pos]
    have h4real : (4 : ℝ) * (d + 1) ≤ (Fintype.card (ZMod q) : ℝ) :=
      hsc.mean.trans hrhs
    have hdreal : ((d + 1 : ℕ) : ℝ) ≤ (Fintype.card (ZMod q) : ℝ) := by
      norm_num at h4real ⊢
      nlinarith
    exact_mod_cast hdreal
  have hkF : k ≤ Fintype.card (ZMod q) := by
    have hkd : k ≤ d + 1 := by
      have hkpos : 0 < k := by positivity
      have hmvpos' : 0 < mv := by dsimp [mv, u]; omega
      have hscale : k - 1 ≤ 4 * mv * (k - 1) := by nlinarith
      dsimp [d]
      omega
    exact hkd.trans hdq
  obtain ⟨htag, hcode, hgridPoly⟩ :=
    cubeCapacity_schedule p aa z M c hAaM hcdef hM4 hsq hpM
  obtain ⟨H, hH, hHcard, ⟨tagAll⟩, ⟨code⟩⟩ :=
    exists_cubeCarrier (F := ZMod q) k u (p + 1) aa
      (by positivity) hkF htag hcode
  have hseedField : (u + 1) * (H.card - 1) < Fintype.card (ZMod q) := by
    have hseedd : mv * (k - 1) < d + 1 := by
      dsimp [d]
      nlinarith
    have hseedq : mv * (k - 1) < Fintype.card (ZMod q) := hseedd.trans_le hdq
    simpa only [mv, hHcard] using hseedq
  refine ⟨hcard, hqAffine, hrandom, hanswer, hsc, H, hH, tagAll, code, hHcard, ?_⟩
  intro g s hs hsPoly
  have hgrid : tseitinBound (p * aa) s ≤ H.card ^ u := by
    calc
      tseitinBound (p * aa) s ≤ tseitinBound (p * aa) ((aa + 2) ^ z) := by
        unfold tseitinBound
        omega
      _ ≤ k ^ u := hgridPoly
      _ = H.card ^ u := by rw [hHcard]
  obtain ⟨W, Φ, hne, inp, hW, hκ, hinp, hsound, hcomplete⟩ := certificate g s hs
  obtain ⟨lit, polB, harith, honest⟩ :=
    exists_cubeCircuit_block_harith_honest_of_threeCNF g Φ inp hinp hsound hcomplete
      H hH tagAll code (hW.trans hgrid) (hκ.trans hgrid) hseedField
  refine ⟨lit, polB, by simpa only [mv] using harith, ?_⟩
  intro answers hg
  obtain ⟨P, hPdeg, hP, hpull⟩ := honest answers hg
  refine ⟨P, ?_, by simpa only [mv] using hP, by simpa only [mv] using hpull⟩
  simpa only [mv, k, hHcard] using hPdeg


/-- If `cq ≤ A + B·c`, the answer length `composedAnswerBitBudget cq d (d(5+p))` of the composed
verifier for the cube schedule is at most `(20200(p+6)(z+7)²(A+B) + 2)·M⁵`. The univariate
response degree `d(5+p)` is the paper's curve-composition degree. -/
theorem cube_composedAnswerBitBudget_le (p z M c A B cq : ℕ)
    (hM4 : 4 ≤ M) (hcdef : Nat.clog 2 M = c)
    (hcq : cq ≤ A + B * c) :
    let mv := (z + 6) * (M / c) + 1
    let k := 2 ^ (c + 1)
    let d := 6 * (4 * mv * (k - 1)) + 1
    composedAnswerBitBudget cq d (d * (5 + p)) ≤
      (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) * M ^ 5 := by
  dsimp only
  let mv := (z + 6) * (M / c) + 1
  let k := 2 ^ (c + 1)
  let d := 6 * (4 * mv * (k - 1)) + 1
  have hdiv : M / c ≤ M := Nat.div_le_self M c
  have hmvM : mv ≤ (z + 7) * M := by
    dsimp [mv]
    nlinarith
  have hkM : k ≤ 4 * M := by
    have h := two_pow_clog_le M (by omega)
    rw [hcdef] at h
    dsimp [k]
    rw [pow_succ]
    nlinarith
  have hdeg : d ≤ 100 * (z + 7) * M ^ 2 := by
    dsimp [d]
    have hkpred : k - 1 ≤ k := Nat.sub_le k 1
    have hmul :
        4 * mv * (k - 1) ≤ 4 * ((z + 7) * M) * (4 * M) :=
      Nat.mul_le_mul (Nat.mul_le_mul le_rfl hmvM) (hkpred.trans hkM)
    nlinarith
  obtain ⟨-, hdegreeBits⟩ :=
    cube_randomness_answer_le z M c A B cq hM4 hcdef hcq
  have hdpos : 0 < d := by dsimp [d]; omega
  have hcqDegree : cq ≤ d * cq := by
    exact Nat.le_mul_of_pos_left cq hdpos
  have hdegreeSucc : d + 1 ≤ 101 * (z + 7) * M ^ 2 := by
    have hM2 : 1 ≤ M ^ 2 := by nlinarith
    nlinarith
  have hcurveSlot : d * (5 + p) + 1 ≤ (p + 6) * (d + 1) ^ 2 := by
    have hlinear : d * (5 + p) + 1 ≤ (p + 6) * (d + 1) := by
      nlinarith
    have hsquare : d + 1 ≤ (d + 1) ^ 2 := by nlinarith
    exact hlinear.trans (Nat.mul_le_mul_left (p + 6) hsquare)
  have hslots :
      composedAnswerCoeffCount d (d * (5 + p)) ≤ (p + 6) * (d + 1) ^ 2 := by
    unfold composedAnswerCoeffCount
    simp only [max_le_iff]
    refine ⟨?_, ?_, hcurveSlot⟩
    · exact (by omega : 1 ≤ d * (5 + p) + 1).trans hcurveSlot
    · exact Nat.le_mul_of_pos_left _ (by omega)
  have hsuccBits :
      (d + 1) * cq ≤ 2 * (100 * (z + 7) * (A + B) * M ^ 3) := by
    calc
      (d + 1) * cq = d * cq + cq := by ring
      _ ≤ (100 * (z + 7) * (A + B) * M ^ 3) +
          (100 * (z + 7) * (A + B) * M ^ 3) :=
        Nat.add_le_add hdegreeBits (hcqDegree.trans hdegreeBits)
      _ = 2 * (100 * (z + 7) * (A + B) * M ^ 3) := by ring
  have hpayload :
      (p + 6) * (d + 1) ^ 2 * cq ≤
        20200 * (p + 6) * (z + 7) ^ 2 * (A + B) * M ^ 5 := by
    calc
      (p + 6) * (d + 1) ^ 2 * cq
          = (p + 6) * ((d + 1) * ((d + 1) * cq)) := by ring
      _ ≤ (p + 6) *
          ((101 * (z + 7) * M ^ 2) *
            (2 * (100 * (z + 7) * (A + B) * M ^ 3))) :=
        Nat.mul_le_mul_left (p + 6) (Nat.mul_le_mul hdegreeSucc hsuccBits)
      _ = 20200 * (p + 6) * (z + 7) ^ 2 * (A + B) * M ^ 5 := by ring
  have hbudget :
      composedAnswerBitBudget cq d (d * (5 + p)) ≤
        2 + 20200 * (p + 6) * (z + 7) ^ 2 * (A + B) * M ^ 5 := by
    unfold composedAnswerBitBudget
    exact Nat.add_le_add_left
      ((Nat.mul_le_mul_right cq hslots).trans hpayload) 2
  have hMpow : 1 ≤ M ^ 5 := Nat.one_le_pow 5 M (by omega)
  calc
    composedAnswerBitBudget cq d (d * (5 + p))
        ≤ 2 + 20200 * (p + 6) * (z + 7) ^ 2 * (A + B) * M ^ 5 := hbudget
    _ ≤ 2 * M ^ 5 + 20200 * (p + 6) * (z + 7) ^ 2 * (A + B) * M ^ 5 := by
      exact Nat.add_le_add_right (Nat.mul_le_mul_left 2 hMpow) _
    _ = (20200 * (p + 6) * (z + 7) ^ 2 * (A + B) + 2) * M ^ 5 := by ring


end AroraSudan
end
end PCP.HarshaSudan
