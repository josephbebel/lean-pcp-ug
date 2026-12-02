import PCP.MRTwoQuery.Section10.RMLPRConstruction
import PCP.MRTwoQuery.Section8Realizations
import PCP.MRTwoQuery.Section9.BinaryDomain
import PCP.MRTwoQuery.BipartiteExpanders
/-!
# Parameters for the Section 3.3 manifold reader

Parameter choices for the polynomial-size form of Theorem 5 of Moshkovitz–Raz (MR), *Two Query
PCP with Sub-Constant Error*. A field of characteristic two and size `2^(64·⌈log₂ b⌉)` makes the
reader threshold `rmLeftReaderDeltaMin` at most `1/b` (`theorem5Polynomial_readerThreshold`,
`theorem5Polynomial_readerProfile`), while the decoded alphabets and the constrained edges stay
polynomial in `b` and `L`. `theorem5Polynomial_readerSchedule` collects these bounds together
with, for every field of that size, the encoding of all `L`-bit strings by tensor-grid
interpolation and the decode-or-reject soundness of the reader `section10LeftPointReader` (which
rests on the list-decoding Theorem 18 for the low-degree test and on the restriction-mismatch
bound of §10). The reader itself is assembled in `PCP.MRTwoQuery.Theorem5.ManifoldReader`.
-/

namespace PCP.MRTwoQuery
section


/-- The Section 3.3 reader threshold `rmLeftReaderDeltaMin source |F| k` is at most `1 / b` when
`0 < m ≤ b` for the dimension `m`, `k + 1 ≤ b`, the decoding degree is at most `b ^ 3`, and the
field has size at least `b ^ 64`. -/
theorem theorem5Polynomial_readerThreshold (source : ReedMullerDomainProfile) (b k : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < source.dimension) (hm : source.dimension ≤ b)
    (hk : k + 1 ≤ b) (hd : source.decodingDegree ≤ b ^ 3)
    (hq : b ^ 64 ≤ source.fieldCard) :
    rmLeftReaderDeltaMin source source.fieldCard k ≤ 1 / (b : ℝ) := by
  have hb0 : 0 < b := by omega
  have hbR : (0 : ℝ) < b := by exact_mod_cast hb0
  have hmR : (0 : ℝ) < source.dimension := by exact_mod_cast hm0
  have hq0 : 0 < source.fieldCard := (pow_pos hb0 64).trans_le hq
  have hqR : (0 : ℝ) < source.fieldCard := by exact_mod_cast hq0
  have hb6 : b ≤ b ^ 6 := by
    calc b = b ^ 1 := by simp
         _ ≤ b ^ 6 := Nat.pow_le_pow_right hb0 (by omega)
  have hfirstNat : source.decodingDegree * (k + 1) * b ^ 2 ≤ source.fieldCard - k := by
    have hsmall : source.decodingDegree * (k + 1) * b ^ 2 ≤ b ^ 6 := by
      calc
        source.decodingDegree * (k + 1) * b ^ 2 ≤ b ^ 3 * b * b ^ 2 := by gcongr
        _ = b ^ 6 := by ring
    have hsum : k + b ^ 6 ≤ b ^ 64 := by
      calc k + b ^ 6 ≤ 2 * b ^ 6 := by omega
           _ ≤ b * b ^ 6 := Nat.mul_le_mul_right _ hb
           _ = b ^ 7 := by ring
           _ ≤ b ^ 64 := Nat.pow_le_pow_right hb0 (by omega)
    omega
  have hsubNat : (16 * source.dimension * b) ^ 8 ≤ source.fieldCard := by
    calc
      (16 * source.dimension * b) ^ 8 ≤ (16 * b * b) ^ 8 := by gcongr
      _ = (2:ℕ) ^ 32 * b ^ 16 := by ring
      _ ≤ b ^ 32 * b ^ 16 := by gcongr
      _ = b ^ 48 := by ring
      _ ≤ b ^ 64 := Nat.pow_le_pow_right hb0 (by omega)
      _ ≤ source.fieldCard := hq
  have hdegNat :
      (source.dimension * source.decodingDegree) * (16 * source.dimension * b) ^ 4 ≤
        source.fieldCard := by
    calc
      (source.dimension * source.decodingDegree) * (16 * source.dimension * b) ^ 4 ≤
          (b * b ^ 3) * (16 * b * b) ^ 4 := by gcongr
      _ = (2:ℕ) ^ 16 * b ^ 12 := by ring
      _ ≤ b ^ 16 * b ^ 12 := by gcongr
      _ = b ^ 28 := by ring
      _ ≤ b ^ 64 := Nat.pow_le_pow_right hb0 (by omega)
      _ ≤ source.fieldCard := hq
  apply rmLeftReaderDeltaMin_le_bound source source.fieldCard k (1 / (b:ℝ))
    (by positivity) hm0 ?_ hq0 ?_ ?_
  · calc
      ((source.decodingDegree * (k + 1) : ℕ) : ℝ) ≤
          ((source.fieldCard-k : ℕ) : ℝ) / (b:ℝ) ^ 2 := by
            apply (le_div_iff₀ (pow_pos hbR 2)).mpr
            exact_mod_cast hfirstNat
      _ = (1 / (b:ℝ)) ^ 2 * ((source.fieldCard-k : ℕ) : ℝ) := by ring
  · calc
      1 / (source.fieldCard : ℝ) ≤
          1 / ((16 * source.dimension * b : ℕ) : ℝ) ^ 8 := by
            apply one_div_le_one_div_of_le (by positivity)
            exact_mod_cast hsubNat
      _ = ((1 / (b:ℝ)) / (16 * (source.dimension:ℝ))) ^ 8 := by
        rw [div_div, div_pow, one_pow]
        congr 2
        push_cast
        ring
  · calc
      ((source.dimension * source.decodingDegree : ℕ) : ℝ) / (source.fieldCard:ℝ) ≤
          1 / ((16 * source.dimension * b : ℕ) : ℝ) ^ 4 := by
            apply (div_le_div_iff₀ hqR (by positivity)).mpr
            norm_num only [one_mul]
            exact_mod_cast hdegNat
      _ = ((1 / (b:ℝ)) / (16 * (source.dimension:ℝ))) ^ 4 := by
        rw [div_div, div_pow, one_pow]
        congr 2
        push_cast
        ring

/-- A Reed–Muller profile with field size `2 ^ (64·⌈log₂ b⌉)`, dimension `m`, encoding degree `d`
and decoding degree `(k+1)·d`, whose field size lies between `b ^ 64` and `b ^ 128`, satisfies the
field-size conditions `2 ^ 48 ≤ |F|` and `1048576·m·(k+1)·d ≤ |F|` of the low-degree test, and
makes the reader threshold at most `1 / b`. -/
theorem theorem5Polynomial_readerProfile (b m k d : ℕ)
    (hb : 2 ≤ b) (hm0 : 0 < m) (hm : m ≤ b)
    (hk : k + 1 ≤ b) (hd0 : 0 < d) (hd : d ≤ b ^ 2) :
    ∃ source : ReedMullerDomainProfile,
      source.fieldCard = 2 ^ (64 * Nat.clog 2 b) ∧
      source.dimension = m ∧ source.encodingDegree = d ∧
      source.decodingDegree = (k + 1) * d ∧
      b ^ 64 ≤ source.fieldCard ∧ source.fieldCard ≤ b ^ 128 ∧
      2 ^ 48 ≤ source.fieldCard ∧
      1048576 * m * source.decodingDegree ≤ source.fieldCard ∧
      rmLeftReaderDeltaMin source source.fieldCard k ≤ 1 / (b:ℝ) := by
  let q := 2 ^ (64 * Nat.clog 2 b)
  have hb0 : 0 < b := by omega
  have hlow : b ^ 64 ≤ q := by
    dsimp [q]
    rw [Nat.mul_comm 64, Nat.pow_mul]
    exact Nat.pow_le_pow_left (Nat.le_pow_clog (by decide) b) 64
  have hhigh : q ≤ b ^ 128 := by
    calc
      q = (2 ^ Nat.clog 2 b) ^ 64 := by dsimp [q]; rw [Nat.mul_comm 64, Nat.pow_mul]
      _ ≤ (2 * b) ^ 64 := Nat.pow_le_pow_left (pow_clog_le_mul_self (by decide) (by omega)) 64
      _ ≤ (b ^ 2) ^ 64 := by gcongr; nlinarith
      _ = b ^ 128 := by rw [← pow_mul]
  have hdegree : (k + 1) * d ≤ b ^ 3 := by
    calc (k + 1) * d ≤ b * b ^ 2 := by gcongr
         _ = b ^ 3 := by ring
  have hfloor : 2 ^ 48 ≤ q := by
    calc (2:ℕ) ^ 48 ≤ b ^ 48 := Nat.pow_le_pow_left hb 48
         _ ≤ b ^ 64 := Nat.pow_le_pow_right hb0 (by omega)
         _ ≤ q := hlow
  have hreg : 1048576 * m * ((k + 1) * d) ≤ q := by
    calc
      1048576 * m * ((k + 1) * d) ≤ (2:ℕ) ^ 20 * b * b ^ 3 := by norm_num; gcongr
      _ ≤ b ^ 20 * b * b ^ 3 := by gcongr
      _ = b ^ 24 := by ring
      _ ≤ b ^ 64 := Nat.pow_le_pow_right hb0 (by omega)
      _ ≤ q := hlow
  have hdegreeLt : (k + 1) * d < q := by
    have hpow : b ^ 3 < b ^ 64 := Nat.pow_lt_pow_right hb (by omega)
    exact hdegree.trans_lt (hpow.trans_le hlow)
  let source : ReedMullerDomainProfile := {
    fieldCard := q
    dimension := m
    encodingDegree := d
    decodingDegree := (k + 1) * d
    one_lt_fieldCard := by omega
    encodingDegree_pos := hd0
    encodingDegree_le_decodingDegree := Nat.le_mul_of_pos_left d (by omega)
    decodingDegree_lt_fieldCard := hdegreeLt }
  refine ⟨source, rfl, rfl, rfl, rfl, hlow, hhigh, hfloor, hreg, ?_⟩
  exact theorem5Polynomial_readerThreshold source b k hb hm0 hm hk hdegree hlow

/-- The polynomial-size reader parameters of Section 3.3, for `b ≥ 5`, `1 ≤ L`, `clog₂ L ≤ b` and
`k + 1 ≤ b`: a Reed–Muller profile with field size `2 ^ (64·⌈log₂ b⌉)`, dimension
`m = max 5 ⌈log_b L⌉` and encoding degree `m·(b-1)`, with uniform bounds on the message grid
(`L ≤ b^m ≤ b^5·L`), the field size and the constrained-edge count. For every field of that
size, it provides injective scalars, an encoding of all `L`-bit strings, the alphabet bounds
`2 ^ (64·b^513)` and `b ^ 128`, the graph-size bound `4·N·b^2432·L^384`, and decode-or-reject
soundness: for every right labeling and `1/b ≤ δ < 1` there is a list of at most `2/δ` messages,
independent of the left labeling, such that the probability that an edge is satisfied but reads
no listed message is at most `section10ExactSoundnessConstant · δ`. -/
theorem theorem5Polynomial_readerSchedule (b L k : ℕ) (hb : 5 ≤ b) (hL : 1 ≤ L)
    (hlog : Nat.clog 2 L ≤ b) (hk : k + 1 ≤ b) :
    ∃ source : ReedMullerDomainProfile,
      source.fieldCard = 2 ^ (64 * Nat.clog 2 b) ∧
      source.dimension = max 5 (Nat.clog b L) ∧
      source.encodingDegree = source.dimension * (b-1) ∧
      source.decodingDegree = (k + 1) * source.encodingDegree ∧
      L ≤ b ^ source.dimension ∧ b ^ source.dimension ≤ b ^ 5 * L ∧
      b ^ 64 ≤ source.fieldCard ∧ source.fieldCard ≤ b ^ 128 ∧
      2 ^ 48 ≤ source.fieldCard ∧
      1048576 * source.dimension * source.decodingDegree ≤ source.fieldCard ∧
      rmLeftReaderDeltaMin source source.fieldCard k ≤ 1 / (b:ℝ) ∧
      (∀ N : ℕ, N * source.fieldCard ^ (3 * source.dimension) * (3 + source.fieldCard ^ 4) ≤
        4 * N * b ^ 2432 * L ^ 384) ∧
      Nat.card (GaloisField 2 (64 * Nat.clog 2 b)) = source.fieldCard ∧
      (∀ (F : Type) [Field F] [Fintype F] [DecidableEq F],
        Fintype.card F = source.fieldCard →
        (∃ scalars : Fin (k + 1) → F, Function.Injective scalars) ∧
        Nonempty (BinaryAssociatedDomain
          (section10SourceDomain (F := F) source.dimension source.encodingDegree
            ((k + 1) * source.encodingDegree)
            (Nat.le_mul_of_pos_left source.encodingDegree (Nat.succ_pos k))) L) ∧
        Fintype.card (section10SigmaA (F := F) k source.encodingDegree
          ((k + 1) * source.encodingDegree) le_rfl).Decoded ≤ 2 ^ (64 * b ^ 513) ∧
        Fintype.card (section10Target (F := F)).Decoded ≤ b ^ 128 ∧
        ∀ N : ℕ, 0 < N → ∀ scalars : Fin (k + 1) → F,
          Fintype.card (Section10Left F source.dimension N) +
          Fintype.card (Section10Right F source.dimension) +
          Fintype.card (section10ConstrainedEdge (m := source.dimension) (N := N) scalars) ≤
            4 * N * b ^ 2432 * L ^ 384 ∧
          ∀ (hscalars : Function.Injective scalars)
            (tuple : Fin N → Fin k → (Fin source.dimension → F))
            (CB : Section10Right F source.dimension → (section10Target (F := F)).Decoded)
            (δ : ℝ), 1 / (b : ℝ) ≤ δ → δ < 1 →
            ∃ messages : List (section10SourceDomain (F := F) source.dimension
                source.encodingDegree ((k + 1) * source.encodingDegree)
                (le_trans (Nat.le_mul_of_pos_left source.encodingDegree (Nat.succ_pos k))
                  le_rfl)).Decoded,
              (messages.length : ℝ) ≤ 2 / δ ∧
              ∀ CA : Section10Left F source.dimension N →
                  (section10SigmaA (F := F) k source.encodingDegree
                    ((k + 1) * source.encodingDegree) le_rfl).Decoded,
                Probability.eventProb
                  (section10EdgeBadPred source.encodingDegree ((k + 1) * source.encodingDegree)
                    le_rfl scalars hscalars tuple CB messages CA) ≤
                  section10ExactSoundnessConstant * δ) := by
  let m := max 5 (Nat.clog b L)
  let d := m * (b-1)
  have hb0 : 0 < b := by omega
  have hm5 : 5 ≤ m := le_max_left _ _
  have hm : m ≤ b := max_le hb ((Nat.clog_anti_left (by omega) (by omega)).trans hlog)
  have hd0 : 0 < d := Nat.mul_pos (by omega) (by omega)
  have hd : d ≤ b ^ 2 := by
    dsimp [d]
    calc m * (b-1) ≤ b * b := Nat.mul_le_mul hm (by omega)
         _ = b ^ 2 := by ring
  have hcapacity : L ≤ b ^ m :=
    (Nat.le_pow_clog (by omega) L).trans
      (Nat.pow_le_pow_right hb0 (le_max_right _ _))
  have hgrid : b ^ m ≤ b ^ 5 * L := by
    rcases le_total (Nat.clog b L) 5 with hsmall | hlarge
    · dsimp [m]
      rw [max_eq_left hsmall]
      exact Nat.le_mul_of_pos_right _ hL
    · dsimp [m]
      rw [max_eq_right hlarge]
      calc b ^ Nat.clog b L ≤ b * L := pow_clog_le_mul_self (by omega) hL
           _ ≤ b ^ 5 * L := Nat.mul_le_mul_right L (by
             calc b = b ^ 1 := by simp
                  _ ≤ b ^ 5 := Nat.pow_le_pow_right hb0 (by omega))
  obtain ⟨source, hq, hdim, henc, hdec, hlow, hhigh, hfloor, hreg, hthreshold⟩ :=
    theorem5Polynomial_readerProfile b m k d (by omega) (by omega) hm hk hd0 hd
  have hcost : ∀ N : ℕ,
      N * source.fieldCard ^ (3 * source.dimension) * (3 + source.fieldCard ^ 4) ≤
        4 * N * b ^ 2432 * L ^ 384 := by
    intro N
    have hqpos : 0 < source.fieldCard := by have := source.one_lt_fieldCard; omega
    have hpref : 3 + source.fieldCard ^ 4 ≤ 4 * source.fieldCard ^ 4 := by
      have h := Nat.one_le_pow 4 source.fieldCard hqpos
      omega
    have hambient : source.fieldCard ^ (3 * source.dimension) ≤ b ^ 1920 * L ^ 384 := by
      calc
        source.fieldCard ^ (3 * source.dimension) ≤ (b ^ 128) ^ (3 * source.dimension) :=
          Nat.pow_le_pow_left hhigh _
        _ = (b ^ source.dimension) ^ 384 := by simp only [← pow_mul]; congr 1; omega
        _ ≤ (b ^ 5 * L) ^ 384 := by
          have hgridPow128 : (b ^ m) ^ 128 ≤ (b ^ 5 * L) ^ 128 :=
            Nat.pow_le_pow_left hgrid 128
          have hgridPow3 := Nat.pow_le_pow_left hgridPow128 3
          have hgridPow : (b ^ m) ^ 384 ≤ (b ^ 5 * L) ^ 384 := by
            simpa only [show 384 = 128 * 3 by norm_num, pow_mul] using hgridPow3
          rw [hdim]
          exact hgridPow
        _ = b ^ 1920 * L ^ 384 := by rw [mul_pow, ← pow_mul]
    have hqfour : source.fieldCard ^ 4 ≤ b ^ 512 := by
      calc source.fieldCard ^ 4 ≤ (b ^ 128) ^ 4 := Nat.pow_le_pow_left hhigh 4
           _ = b ^ 512 := by rw [← pow_mul]
    calc
      N * source.fieldCard ^ (3 * source.dimension) * (3 + source.fieldCard ^ 4) ≤
          N * (b ^ 1920 * L ^ 384) * (4 * b ^ 512) := by
            gcongr
            exact hpref.trans (Nat.mul_le_mul_left 4 hqfour)
      _ = 4 * N * b ^ 2432 * L ^ 384 := by ring
  refine ⟨source, hq, hdim, ?_, ?_, ?_, ?_, hlow, hhigh, hfloor, ?_, hthreshold, hcost, ?_, ?_⟩
  · rw [hdim, henc]
  · rw [hdec, henc]
  · rw [hdim]; exact hcapacity
  · rw [hdim]; exact hgrid
  · rw [hdim]; exact hreg
  · rw [hq]
    apply GaloisField.card
    have hpos : 0 < Nat.clog 2 b := Nat.clog_pos (by omega) (by omega)
    omega
  · intro F instField instFintype instDecEq hcard
    classical
    have hbF : b ≤ Fintype.card F := by
      rw [hcard]
      calc b = b ^ 1 := by simp
           _ ≤ b ^ 64 := Nat.pow_le_pow_right hb0 (by omega)
           _ ≤ source.fieldCard := hlow
    refine ⟨?_, ?_, ?_⟩
    · obtain ⟨e⟩ := Function.Embedding.nonempty_iff_card_le.mpr
        (show Fintype.card (Fin (k + 1)) ≤ Fintype.card F by
          rw [Fintype.card_fin]
          exact hk.trans hbF)
      exact ⟨e, e.injective⟩
    · obtain ⟨H, _, hH⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset F)) (n := b) (by
          rw [Finset.card_univ]
          exact hbF)
      obtain ⟨points, hmem, hinj⟩ :=
        ConcreteInnerRMHad.exists_gridPoints H source.dimension L (by
          rw [hH, hdim]
          exact hcapacity)
      let data := ConcreteInnerRMHad.rmInterpolationDataOfGrid H source.dimension points hmem hinj
      have hdegree : ∀ g, (data.interp g).totalDegree ≤ source.encodingDegree := by
        intro g
        apply (data.interp_deg g).trans
        rw [hH, hdim, henc]
      refine ⟨{
        embed := points
        binVal := fun v : F => decide (v = 1)
        binEncode := fun x =>
          ⟨fun p => MvPolynomial.eval p (data.interp (fun i => if x i then (1 : F) else 0)),
            ⟨data.interp (fun i => if x i then (1 : F) else 0), hdegree _, rfl⟩⟩
        binEncode_spec := ?_ }⟩
      intro x i
      change decide (MvPolynomial.eval (data.points i)
        (data.interp (fun j => if x j then (1 : F) else 0)) = 1) = x i
      rw [data.interp_eval]
      cases x i <;> simp
    have hleftCount :
        Fintype.card (section10SigmaA (F := F) k source.encodingDegree
          ((k + 1) * source.encodingDegree) le_rfl).Decoded ≤
          source.fieldCard ^ (source.fieldCard ^ 4) := by
      calc
        _ ≤ Fintype.card ((Fin 4 → F) → F) :=
          Fintype.card_le_of_injective
            (fun x : (section10SigmaA (F := F) k source.encodingDegree
              ((k + 1) * source.encodingDegree) le_rfl).Decoded => x.1) Subtype.val_injective
        _ = _ := by simp [hcard]
    have hrightCount :
        Fintype.card (section10Target (F := F)).Decoded ≤ source.fieldCard := by
      calc
        _ ≤ Fintype.card (PUnit → F) :=
          Fintype.card_le_of_injective
            (fun x : (section10Target (F := F)).Decoded => x.1) Subtype.val_injective
        _ = _ := by simp [hcard]
    refine ⟨hleftCount.trans ?_, hrightCount.trans hhigh, ?_⟩
    · rw [hq, ← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hclog : Nat.clog 2 b ≤ b :=
        (Nat.clog_le_iff_le_pow (by decide)).mpr (Nat.lt_two_pow_self.le)
      have hqfour : (2 ^ (64 * Nat.clog 2 b)) ^ 4 ≤ b ^ 512 := by
        calc
          (2 ^ (64 * Nat.clog 2 b)) ^ 4 ≤ (b ^ 128) ^ 4 := Nat.pow_le_pow_left (hq ▸ hhigh) 4
          _ = b ^ 512 := by rw [← pow_mul]
      calc
        (64 * Nat.clog 2 b) * (2 ^ (64 * Nat.clog 2 b)) ^ 4 ≤ (64 * b) * b ^ 512 := by gcongr
        _ = 64 * b ^ 513 := by ring
    intro N hN scalars
    have hqpos : 0 < source.fieldCard := by have := source.one_lt_fieldCard; omega
    have hright :
        Fintype.card (Section10Right F source.dimension) = source.fieldCard ^ source.dimension := by
      simp [Section10Right, hcard]
    have hleft :
        Fintype.card (Section10Left F source.dimension N) = N * source.fieldCard ^ (3 * source.dimension) := by
      rw [section10_left_card, hcard]
    have hedge :=
      section10_constrainedEdge_card_le_pow (F := F) (m := source.dimension)
        (k := k) (N := N) (scalars := scalars)
    rw [hcard] at hedge
    have hrightBound : source.fieldCard ^ source.dimension ≤ N * source.fieldCard ^ (3 * source.dimension) :=
      (Nat.pow_le_pow_right hqpos (show source.dimension ≤ 3 * source.dimension by omega)).trans
        (Nat.le_mul_of_pos_left _ hN)
    refine ⟨?_, ?_⟩
    · apply le_trans _ (hcost N)
      rw [hleft, hright]
      nlinarith
    intro hscalars tuple CB δ hδ hδlt
    let : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
    have hm3 : 3 ≤ source.dimension := by rw [hdim]; omega
    have hd' : source.decodingDegree = (k + 1) * source.encodingDegree := by
      rw [hdec, henc]
    have hd'pos : 1 ≤ (k + 1) * source.encodingDegree :=
      Nat.mul_pos (Nat.succ_pos k) source.encodingDegree_pos
    have hminpos : 0 < rmLeftPointReaderDeltaMin source k :=
      rmLeftPointReaderDeltaMin_pos source k (by omega)
    have hmin : rmLeftPointReaderDeltaMin source k ≤ δ :=
      (rmLeftPointReaderDeltaMin_le_rmLeftReaderDeltaMin source source.fieldCard k
        hqpos le_rfl).trans (hthreshold.trans hδ)
    have ldData : Section10ListDecodingData source.encodingDegree
        ((k + 1) * source.encodingDegree) le_rfl scalars hscalars tuple source
        section10ExactSoundnessConstant := {
      mismatchConstant := 4
      hm3 := hm3
      hd0 := hd'pos
      hK := by change 2 ^ 48 ≤ Fintype.card F; rw [hcard]; exact hfloor
      hFreg := by rw [hcard, ← hd', hdim]; exact hreg
      hPatchedStable := by
        intro q hq m' s B' A' hdeg hstable
        exact PCP.MRLowDegree.Section9.planePoint_hPatchedStable_unconditional hq s B' A' hdeg hstable
      hfield := PCP.MRLowDegree.formalMR21QuarticFieldBudget_of_pos
        (K := F) (F := F) Fintype.card_pos Fintype.card_pos (by omega) hd'pos
      hδ_dominates := by
        intro η hη
        apply le_trans _ hη
        rw [← hd']
        exact mrTheorem21DeltaLowerBound_le_rmLeftPointReaderDeltaMin source k hcard.symm
      hsound := le_rfl
      hsource_fieldCard := hcard.symm
      hsource_decodingDegree := hd'
      hmismatchConstant := le_rfl }
    let reader := section10LeftPointReader source.encodingDegree
      ((k + 1) * source.encodingDegree) le_rfl scalars hscalars source
      hminpos (hmin.trans_lt hδlt) section10ExactSoundnessConstant
      section10ExactSoundnessConstant_pos tuple ldData
    exact reader.listDecoding CB hmin hδlt
end
end PCP.MRTwoQuery
