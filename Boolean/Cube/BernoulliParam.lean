import Mathlib.Tactic

namespace Boolean

/-!
# Bernoulli parameter data

`BernoulliPData p` is the proposition `0 < p < 1` for a Bernoulli or product-measure
parameter `p`. The dot-notation lemmas below give its standard consequences (`0 < 1 - p`,
`0 < p(1 - p)`, `BernoulliPData (1 - p)`, ...).
-/

/-- A Bernoulli/product-measure parameter with `0 < p < 1`. -/
structure BernoulliPData (p : ℝ) : Prop where
  /-- The parameter is positive. -/
  pos : 0 < p
  /-- The parameter is strictly below one. -/
  lt_one : p < 1

namespace BernoulliPData

variable {p : ℝ}

lemma of_pos_lt_one (hp_pos : 0 < p) (hp_lt_one : p < 1) :
    BernoulliPData p :=
  ⟨hp_pos, hp_lt_one⟩

lemma of_le_half (hp_pos : 0 < p) (hp_le_half : p ≤ 1 / 2) :
    BernoulliPData p :=
  ⟨hp_pos, lt_of_le_of_lt hp_le_half (by norm_num)⟩

lemma nonneg (hp : BernoulliPData p) : 0 ≤ p :=
  le_of_lt hp.pos

lemma ne_zero (hp : BernoulliPData p) : p ≠ 0 :=
  ne_of_gt hp.pos

lemma one_sub_pos (hp : BernoulliPData p) : 0 < 1 - p :=
  sub_pos.mpr hp.lt_one

lemma one_sub_nonneg (hp : BernoulliPData p) : 0 ≤ 1 - p :=
  le_of_lt hp.one_sub_pos

lemma one_sub_ne_zero (hp : BernoulliPData p) : 1 - p ≠ 0 :=
  ne_of_gt hp.one_sub_pos

lemma prod_pos (hp : BernoulliPData p) : 0 < p * (1 - p) :=
  mul_pos hp.pos hp.one_sub_pos

lemma prod_nonneg (hp : BernoulliPData p) : 0 ≤ p * (1 - p) :=
  le_of_lt hp.prod_pos

lemma prod_ne_zero (hp : BernoulliPData p) : p * (1 - p) ≠ 0 :=
  ne_of_gt hp.prod_pos

lemma one_sub_div_self_pos (hp : BernoulliPData p) :
    0 < (1 - p) / p :=
  div_pos hp.one_sub_pos hp.pos

lemma self_div_one_sub_pos (hp : BernoulliPData p) :
    0 < p / (1 - p) :=
  div_pos hp.pos hp.one_sub_pos

lemma mem_Ioo (hp : BernoulliPData p) : p ∈ Set.Ioo (0 : ℝ) 1 :=
  ⟨hp.pos, hp.lt_one⟩

lemma mem_Icc (hp : BernoulliPData p) : p ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨hp.nonneg, le_of_lt hp.lt_one⟩

lemma one_sub (hp : BernoulliPData p) : BernoulliPData (1 - p) :=
  ⟨hp.one_sub_pos, by linarith [hp.pos]⟩

end BernoulliPData

end Boolean
