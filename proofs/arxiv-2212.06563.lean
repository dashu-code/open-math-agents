import OMAStatements.S_arxiv_2212_06563

/-!
Problem: arXiv 2212.06563 — Cranston's odd-colouring conjecture fails for `c = 4`.
The counterexample is a single 5-cycle: its maximum average degree is `2 < 8/3`, and it
has no odd 4-colouring, because in `C₅` every two distinct vertices are at distance one
or two, so an odd 4-colouring would need five distinct colours.

Credit: @dashu-code
-/

open OMA.S_arxiv_2212_06563

set_option maxRecDepth 100000 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2212_06563.main := by
  intro h
  have hmad : MadLt (SimpleGraph.cycleGraph 5) (4 * (4 : ℚ) / ((4 : ℚ) + 2)) := by
    have hint : ∀ S : Finset (Fin 5), S.Nonempty →
        3 * ((S ×ˢ S).filter (fun p => (SimpleGraph.cycleGraph 5).Adj p.1 p.2)).card
          < 8 * S.card := by
      decide
    intro S hS
    unfold avgDegOn
    have hcard : 0 < S.card := Finset.card_pos.mpr hS
    have hi := hint S hS
    have hq : (3 : ℚ) *
        (((S ×ˢ S).filter (fun p => (SimpleGraph.cycleGraph 5).Adj p.1 p.2)).card : ℚ)
        < 8 * (S.card : ℚ) := by exact_mod_cast hi
    rw [show (4 * (4 : ℚ) / ((4 : ℚ) + 2)) = 8 / 3 by norm_num]
    have hd : (S.card : ℚ) ≠ 0 := by
      exact_mod_cast ne_of_gt hcard
    field_simp
    linarith
  obtain ⟨f, hf⟩ := h (Fin 5) (SimpleGraph.cycleGraph 5) hmad
  have hno : ¬ ∃ f : Fin 5 → Fin 4, IsOddColoring (SimpleGraph.cycleGraph 5) 4 f := by
    unfold IsOddColoring
    decide
  exact hno ⟨f, hf⟩
