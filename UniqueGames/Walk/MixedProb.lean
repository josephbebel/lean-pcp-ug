import UniqueGames.Walk.Mixed
import UniqueGames.Walk.Powering

/-!
# Probability normalization for the mixed walk components

The convolution of two probability distributions on a finite abelian group is a probability
distribution (`isProbDist_conv`). From this and the corresponding facts for products and
pushforwards, the component increment distributions `muP`, `muB` and `muCj` of the mixed walk
(defined in `UniqueGames.Walk.Mixed`) are probability distributions.
-/

namespace UniqueGames
section

open scoped BigOperators

noncomputable section

section Convolution

variable {G : Type*} [AddCommGroup G] [Fintype G]

/-- The convolution `μ * ν` of two probability distributions on a finite abelian group is a
probability distribution. -/
lemma isProbDist_conv {μ ν : G → NNReal}
    (hμ : IsProbDist (G := G) μ) (hν : IsProbDist (G := G) ν) :
    IsProbDist (G := G) (conv (G := G) μ ν) := by
  classical
  unfold IsProbDist at *
  -- Swap the sums, reindex the inner sum by `b ↦ b - a`, and factor.
  have hcoe : ∀ b : G, ((∑ a : G, μ a * ν (b - a) : NNReal) : ℝ) =
      ∑ a : G, (μ a : ℝ) * (ν (b - a) : ℝ) := by
    intro b
    simp
  calc
    (∑ b : G, (conv (G := G) μ ν b : ℝ))
        =
      ∑ b : G, ∑ a : G, (μ a : ℝ) * (ν (b - a) : ℝ) := by
        refine Finset.sum_congr rfl ?_
        intro b _hb
        simp [conv, hcoe]
    _ =
      ∑ a : G, ∑ b : G, (μ a : ℝ) * (ν (b - a) : ℝ) := by
        simpa using
          (Finset.sum_comm (s := (Finset.univ : Finset G)) (t := (Finset.univ : Finset G))
            (f := fun b a => (μ a : ℝ) * (ν (b - a) : ℝ)))
    _ =
      ∑ a : G, (μ a : ℝ) * (∑ b : G, (ν (b - a) : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- pull out the constant `μ a`
        simp [Finset.mul_sum]
    _ =
      ∑ a : G, (μ a : ℝ) * (∑ b : G, (ν b : ℝ)) := by
        refine Finset.sum_congr rfl ?_
        intro a _ha
        -- reindex `b ↦ b - a`
        have hreindex :
            (∑ b : G, (ν (b - a) : ℝ)) = ∑ t : G, (ν t : ℝ) := by
          have :=
            Fintype.sum_equiv (Equiv.addRight (-a))
              (fun b : G => (ν (b - a) : ℝ))
              (fun t : G => (ν t : ℝ))
              (fun b => by simp [sub_eq_add_neg])
          simpa using this
        simp [hreindex]
    _ =
      (∑ a : G, (μ a : ℝ)) * (∑ b : G, (ν b : ℝ)) := by
        -- Factor out the constant `∑ b, ν b`.
        simpa using
          (Finset.sum_mul (s := (Finset.univ : Finset G))
            (f := fun a : G => (μ a : ℝ)) (a := ∑ b : G, (ν b : ℝ))).symm
    _ = 1 := by
        simp [hμ, hν]

end Convolution

section Components

variable (n1 : ℕ) (tailDims : List ℕ)

local notation "V1T" => V1 n1
local notation "WT" => W tailDims
local notation "GT" => G n1 tailDims

lemma isProbDist_liftHead {ν : WT → NNReal}
    (hν : IsProbDist (G := WT) ν) :
    IsProbDist (G := GT) (liftHead (n1 := n1) (tailDims := tailDims) ν) := by
  classical
  -- `liftHead` is a `pushforward` of a product distribution.
  have hprod :
      IsProbDist (G := V1T × WT) (prodDist (μ := unif (A := V1T)) (ν := ν)) := by
    refine isProbDist_prodDist (A := V1T) (B := WT)
      (μ := unif (A := V1T)) (ν := ν) ?_ hν
    exact isProbDist_unif (A := V1T)
  simpa [liftHead] using
    (isProbDist_pushforward (A := V1T × WT) (B := GT)
      (μ := prodDist (μ := unif (A := V1T)) (ν := ν)) (hμ := hprod)
      (f := fun aw : V1T × WT => tensorHead (n := n1) (a := aw.1) (w := aw.2)))

lemma isProbDist_tailDistB :
    IsProbDist (G := WT) (tailDistB (tailDims := tailDims)) := by
  classical
  -- `tailDistB` is the pushforward of a product of two rank-one distributions under
  -- concatenation at position `tailDims.length - 2`.
  let k : ℕ := tailDims.length - 2
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  have hcat : prefDims ++ sufDims = tailDims := by
    simp [prefDims, sufDims, List.take_append_drop]
  let f : Tensor prefDims × Tensor sufDims → Tensor tailDims :=
    fun ps => castTensor hcat (tensorConcat prefDims sufDims ps.1 ps.2)
  have hprod :
      IsProbDist (G := Tensor prefDims × Tensor sufDims)
        (prodDist (μ := distRankOne (dims := prefDims)) (ν := distRankOne (dims := sufDims))) := by
    refine isProbDist_prodDist (A := Tensor prefDims) (B := Tensor sufDims)
      (μ := distRankOne (dims := prefDims)) (ν := distRankOne (dims := sufDims))
      (isProbDist_distRankOne (dims := prefDims)) (isProbDist_distRankOne (dims := sufDims))
  have := isProbDist_pushforward (A := Tensor prefDims × Tensor sufDims) (B := Tensor tailDims)
    (μ := prodDist (μ := distRankOne (dims := prefDims)) (ν := distRankOne (dims := sufDims)))
    (hμ := hprod) (f := f)
  simpa [tailDistB, k, prefDims, sufDims, f, hcat] using this

lemma isProbDist_tailDistC (j : ℕ) :
    IsProbDist (G := WT) (tailDistC (tailDims := tailDims) j) := by
  classical
  let k : ℕ := j - 1
  let prefDims : List ℕ := tailDims.take k
  let sufDims : List ℕ := tailDims.drop k
  have hcat : prefDims ++ sufDims = tailDims := by
    simp [prefDims, sufDims, List.take_append_drop]
  let suffixSum : Tensor sufDims → NNReal :=
    conv (G := Tensor sufDims) (distRankOne (dims := sufDims)) (distRankOne (dims := sufDims))
  have hsuffix :
      IsProbDist (G := Tensor sufDims) suffixSum := by
    refine isProbDist_conv (G := Tensor sufDims)
      (μ := distRankOne (dims := sufDims)) (ν := distRankOne (dims := sufDims))
      (isProbDist_distRankOne (dims := sufDims)) (isProbDist_distRankOne (dims := sufDims))
  let f : Tensor prefDims × Tensor sufDims → Tensor tailDims :=
    fun ps => castTensor hcat (tensorConcat prefDims sufDims ps.1 ps.2)
  have hprod :
      IsProbDist (G := Tensor prefDims × Tensor sufDims)
        (prodDist (μ := distRankOne (dims := prefDims)) (ν := suffixSum)) := by
    refine isProbDist_prodDist (A := Tensor prefDims) (B := Tensor sufDims)
      (μ := distRankOne (dims := prefDims)) (ν := suffixSum)
      (isProbDist_distRankOne (dims := prefDims)) hsuffix
  have := isProbDist_pushforward (A := Tensor prefDims × Tensor sufDims) (B := Tensor tailDims)
    (μ := prodDist (μ := distRankOne (dims := prefDims)) (ν := suffixSum))
    (hμ := hprod) (f := f)
  simpa [tailDistC, k, prefDims, sufDims, suffixSum, f, hcat] using this

lemma isProbDist_muP :
    IsProbDist (G := GT) (muP (n1 := n1) (tailDims := tailDims)) := by
  simpa [muP] using
    (isProbDist_liftHead (n1 := n1) (tailDims := tailDims)
      (ν := distRankOne (dims := tailDims)) (isProbDist_distRankOne (dims := tailDims)))

lemma isProbDist_muB :
    IsProbDist (G := GT) (muB (n1 := n1) (tailDims := tailDims)) := by
  classical
  have htail : IsProbDist (G := WT) (tailDistB (tailDims := tailDims)) :=
    isProbDist_tailDistB (tailDims := tailDims)
  simpa [muB] using
    (isProbDist_liftHead (n1 := n1) (tailDims := tailDims)
      (ν := tailDistB (tailDims := tailDims)) htail)

lemma isProbDist_muCj (j : ℕ) :
    IsProbDist (G := GT) (muCj (n1 := n1) (tailDims := tailDims) j) := by
  classical
  have htail : IsProbDist (G := WT) (tailDistC (tailDims := tailDims) j) :=
    isProbDist_tailDistC (tailDims := tailDims) (j := j)
  simpa [muCj] using
    (isProbDist_liftHead (n1 := n1) (tailDims := tailDims)
      (ν := tailDistC (tailDims := tailDims) j) htail)

end Components

end

end
end UniqueGames
