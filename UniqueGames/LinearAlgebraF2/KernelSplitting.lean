import UniqueGames.LinearAlgebraF2.SubmoduleLineIntersection

/-!
# Generic kernel-splitting lemmas

This module re-exports the generic `F2` kernel-splitting lemmas of
`UniqueGames.LinearAlgebraF2.SubmoduleLineIntersection`, starting with
`UniqueGames.inter_le_span_singleton_of_le_sup_and_inf_eq_bot`.
-/

export UniqueGames
  ( inter_le_span_singleton_of_le_sup_and_inf_eq_bot
    inf_ker_eq_bot_of_injective_restrict
    inter_ker_le_span_singleton_of_le_sup_and_injective_restrict
    card_span_singleton_le_two
    card_inter_le_two_of_le_sup_and_inf_eq_bot
    card_inter_ker_le_two_of_le_sup_and_injective_restrict )
