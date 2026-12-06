import OMAStatements.S_mo_237308

-- Problem: MO 237308 (Möbius inversion for arithmetic functions)
-- Credit: @dashu-code

theorem OMA.solution : type_of% @OMA.S_mo_237308.main := by
  intro f g
  exact ArithmeticFunction.sum_eq_iff_sum_mul_moebius_eq
