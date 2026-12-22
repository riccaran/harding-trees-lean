import Prova_completa

/-!
# Automatic check of the final theorem

This file fails to compile unless `dr14_ii` has exactly the statement written below and depends on
no axioms other than the three standard ones of Lean and Mathlib.
-/

open DickeyRosenberg DickeyRosenberg.Forma

example : ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, T.storie z ≤ (harding n).storie z :=
  dr14_ii

/-- info: 'dr14_ii' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms dr14_ii
