import Mathlib

/-!
# Values of the Lean definitions, for comparison with Table 3 of Dickey and Rosenberg

The definitions below are copied verbatim from `Prova_completa.lean` (lines up to `harding`).
The `#eval` commands at the end print `(harding n).storie z` for `n ≤ 8` and `z < n`: the number of
tie-permitting labeled histories with exactly `z` events of the Harding tree with `n` leaves.
They coincide with Table 3 of E. H. Dickey and N. A. Rosenberg, Discrete Applied Mathematics 391
(2026) 192–203, arXiv:2511.16799. Expected output:
[[], [1], [0, 1], [0, 0, 1], [0, 0, 1, 2], [0, 0, 0, 2, 3], [0, 0, 0, 2, 9, 8], [0, 0, 0, 1, 12, 30, 20]]
[0, 0, 0, 1, 22, 102, 160, 80]
Evaluation takes a few minutes.
-/

set_option autoImplicit false

namespace DickeyRosenberg

/-- Rooted binary tree shapes. Children are ordered, so mirror images are different terms with
the same counts. -/
inductive Forma : Type
  | foglia : Forma
  | nodo : Forma → Forma → Forma
  deriving DecidableEq

namespace Forma

/-- Number of leaves. -/
def foglie : Forma → ℕ
  | foglia => 1
  | nodo a b => foglie a + foglie b

/-- Internal nodes, encoded by their paths from the root (`false` = left, `true` = right).
A node `p` is an ancestor of `q` exactly when `p` is a prefix of `q`. -/
def interni : Forma → Finset (List Bool)
  | foglia => ∅
  | nodo a b =>
      insert [] ((interni a).map ⟨List.cons false, List.cons_injective⟩ ∪
        (interni b).map ⟨List.cons true, List.cons_injective⟩)

/-- Tie-permitting labeled histories of `T` with exactly `z` events: maps from the internal
nodes onto `Fin z` that strictly increase from each node to its proper descendants. -/
def storie (T : Forma) (z : ℕ) : ℕ :=
  Fintype.card {f : {p // p ∈ T.interni} → Fin z //
    Function.Surjective f ∧ ∀ p q : {p // p ∈ T.interni}, p.1 <+: q.1 → p ≠ q → f p < f q}

/-- Every shape has at least one leaf. -/
theorem foglie_pos : ∀ T : Forma, 1 ≤ T.foglie
  | foglia => le_refl 1
  | nodo a b => by
      have ha := foglie_pos a
      simp only [foglie]
      omega

/-- A leaf has exactly one history with no events and none with one or more events. -/
theorem storie_foglia (z : ℕ) : foglia.storie z = if z = 0 then 1 else 0 := by
  have hE : IsEmpty {p // p ∈ foglia.interni} := ⟨fun p => by simpa [interni] using p.2⟩
  unfold storie
  split_ifs with hz
  · subst hz
    rw [Fintype.card_eq_one_iff]
    refine ⟨⟨fun p => (hE.false p).elim, fun y => y.elim0, fun p => (hE.false p).elim⟩,
      fun g => ?_⟩
    exact Subtype.ext (funext fun p => (hE.false p).elim)
  · rw [Fintype.card_eq_zero_iff]
    refine ⟨fun g => ?_⟩
    obtain ⟨p, -⟩ := g.2.1 ⟨0, Nat.pos_of_ne_zero hz⟩
    exact hE.false p

/-- The root needs an event, so a shape with a root has no history with zero events. -/
theorem storie_nodo_zero (A B : Forma) : (nodo A B).storie 0 = 0 := by
  unfold storie
  rw [Fintype.card_eq_zero_iff]
  refine ⟨fun g => ?_⟩
  have hr : ([] : List Bool) ∈ (nodo A B).interni := by simp [interni]
  exact (g.1 ⟨[], hr⟩).elim0

end Forma

open Forma

/-- Leaves in the left subtree of the optimal shape: `1` for `n ≤ 3`, otherwise
`2 ^ (⌊log₂ ((n - 1) / 3)⌋ + 1)`. -/
def taglio (n : ℕ) : ℕ := if n < 4 then 1 else 2 ^ (Nat.log 2 ((n - 1) / 3) + 1)

theorem taglio_pos (n : ℕ) : 0 < taglio n := by
  unfold taglio
  split_ifs <;> positivity

theorem taglio_lt {n : ℕ} (h : 2 ≤ n) : taglio n < n := by
  unfold taglio
  split_ifs with h4
  · omega
  · have hx : (n - 1) / 3 ≠ 0 := by omega
    have hp := Nat.pow_log_le_self 2 hx
    rw [pow_succ]
    generalize 2 ^ Nat.log 2 ((n - 1) / 3) = p at hp ⊢
    omega

/-- The shape of Harding and Hammersley–Grimmett with `n` leaves (`foglia` for `n ≤ 1`). -/
def harding (n : ℕ) : Forma :=
  if _h : n ≤ 1 then foglia
  else nodo (harding (taglio n)) (harding (n - taglio n))
termination_by n
decreasing_by
  · exact taglio_lt (by omega)
  · have := taglio_pos n
    omega

#eval (List.range 8).map fun n => ((List.range n).map fun z => (harding n).storie z)
#eval ((List.range 8).map fun z => (harding 8).storie z)

end DickeyRosenberg
