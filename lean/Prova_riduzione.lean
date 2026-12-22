import Mathlib

/-!
# Dickey–Rosenberg, Conjecture 14 (ii) — piece 3 of 4: the cut inequality implies the conjecture

Source: E. H. Dickey and N. A. Rosenberg, "Labeled histories and maximally probable labeled
topologies with multifurcation", Discrete Applied Mathematics 391 (2026) 192–203,
arXiv:2511.16799, Conjecture 14 (ii). It was still open in December 2026. The authors checked it
for 2 ≤ n ≤ 21; it has also been checked numerically for all n ≤ 250 with the reduction below.

A rooted binary tree shape (`Forma`) with `n` leaves has `n - 1` internal nodes. A tie-permitting
labeled history with exactly `z` events maps the internal nodes onto `Fin z` so that every node
gets a strictly smaller event than each of its proper descendants; several nodes may share an
event. `storie T z` counts these histories. `harding n` is the shape of Harding (1971) and
Hammersley–Grimmett (1974) that maximizes the number of labeled histories without ties
(`z = n - 1`). The conjecture says that for every `z` no shape with `n` leaves has more
histories with exactly `z` events than `harding n`:

    ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, T.storie z ≤ (harding n).storie z

It is split into four independent problems that share these definitions and proved lemmas:

1. `dr14_struttura`: `(nodo A B).storie (z + 1) = ∑ p ∈ coperture z, A.storie p.1.card * B.storie p.2.card`.
2. `dr14_conteggio`: `∑ p ∈ coperture z, f p.1.card * g p.2.card = fusione f g z`.
3. `dr14_riduzione`: the conjecture for every `s` that satisfies the recurrence of `storie`
   and the cut inequality of piece 4.
4. `dr14_tagli`: the cut inequality for every `s` that satisfies the recurrence of `storie`;
   this is the open core.

Pieces 1 and 2 give the recurrence `(nodo A B).storie (z + 1) = fusione A.storie B.storie z`.
With `storie_foglia` and `storie_nodo_zero`, pieces 3 and 4 applied to `s := Forma.storie` then
give the conjecture; this assembly has been checked in Lean. The statements were also checked by
computation on small cases: pieces 1 and 2 for subtrees with at most four leaves and at most four
events, piece 4 for every `n ≤ 30`.

## This problem

Prove that the cut inequality implies the conjecture, for any function `s` with the properties
of `storie`. The first three hypotheses mirror the proved lemmas `storie_foglia`,
`storie_nodo_zero` and the recurrence of pieces 1 and 2; the fourth is the cut inequality,
proved separately in piece 4. Route: induction on `T` generalizing `n`. For `T = foglia`,
`n = 1` and `harding_of_le_one` gives `harding 1 = foglia`. For `T = nodo A B` let
`i = A.foglie` and `j = B.foglie`, so `n = i + j` with `1 ≤ i` and `1 ≤ j` (`foglie_pos`). By
induction `s A ≤ s (harding i)` and `s B ≤ s (harding j)` pointwise; `fusione` is monotone in
both arguments because every coefficient is a natural number (`Finset.sum_le_sum`,
`Nat.mul_le_mul`, `split_ifs`), and `s (nodo _ _) 0 = 0` handles `z = 0`. This gives
`s (nodo A B) z ≤ s (nodo (harding i) (harding j)) z`; the cut inequality with this `n` and `i`
(where `n - i = j`) finishes.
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

theorem harding_of_le_one {n : ℕ} (h : n ≤ 1) : harding n = foglia := by
  rw [harding]
  simp [h]

theorem harding_of_two_le {n : ℕ} (h : 2 ≤ n) :
    harding n = nodo (harding (taglio n)) (harding (n - taglio n)) := by
  rw [harding]
  simp [show ¬n ≤ 1 by omega]

/-- `harding n` has `n` leaves. -/
theorem foglie_harding {n : ℕ} (h : 1 ≤ n) : (harding n).foglie = n := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases h1 : n ≤ 1
    · rw [harding_of_le_one h1]
      simp [foglie]
      omega
    · have ht := taglio_pos n
      have hlt := taglio_lt (n := n) (by omega)
      rw [harding_of_two_le (by omega)]
      simp only [foglie]
      rw [ih _ hlt ht, ih _ (by omega) (by omega)]
      omega

/-- Right-hand side of the recurrence for `nodo A B` with `z + 1` events: the root takes event
`0`, and the two subtrees use `a` and `b` of the other `z` events, together all of them. There are
`choose z a * choose a (a + b - z)` ways to choose the two sets of events when `z ≤ a + b`. -/
def fusione (f g : ℕ → ℕ) (z : ℕ) : ℕ :=
  ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z + 1),
    if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0

/-- Pairs `(S, T)` of sets of events that together cover all `z` events. -/
def coperture (z : ℕ) : Finset (Finset (Fin z) × Finset (Fin z)) :=
  Finset.univ.filter fun p => p.1 ∪ p.2 = Finset.univ

end DickeyRosenberg

open DickeyRosenberg DickeyRosenberg.Forma

theorem p3_lemma_2ce2492f52c94035b9872f3c53dd15c1 :
    harding 1 = foglia
  :=
  by
    simp [harding]

theorem p3_lemma_6a333c2de88e4183b936c0114799cddf :
    ∀ A B : Forma, (nodo A B).foglie = A.foglie + B.foglie
  :=
  by
    intro A B
    rfl

theorem p3_lemma_8cd2fb7ee109411bbf2c5668b9f6c2d7 :
    ∀ T : Forma, 1 ≤ T.foglie
  :=
  by
    intro T
    induction T with
    | foglia => simp [Forma.foglie]
    | nodo A B ihA ihB =>
        simp [Forma.foglie]
        omega

theorem p3_lemma_dbc4216580d04c1381a1db244d668148 :
    ∀ f f' g g' : ℕ → ℕ, (∀ a, f a ≤ f' a) → (∀ b, g b ≤ g' b) → ∀ z, fusione f g z ≤ fusione f' g' z
  :=
  by
    intro f f' g g' hf hg z
    unfold fusione
    apply Finset.sum_le_sum
    intro a ha
    apply Finset.sum_le_sum
    intro b hb
    split_ifs with hz
    · gcongr
      · exact hf a
      · exact hg b
    · rfl

theorem dr14_riduzione : ∀ s : Forma → ℕ → ℕ,
    (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
    (∀ A B : Forma, s (nodo A B) 0 = 0) →
    (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
    (∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z) →
    ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, s T z ≤ s (harding n) z :=
  by
    intro s hleaf hzero hrec hcut
    intro n T
    revert n
    induction T with
    | foglia =>
        intro n hn z
        have hn' : n = 1 := by simpa [Forma.foglie] using hn.symm
        subst n
        change s foglia z ≤ s (harding 1) z
        rw [p3_lemma_2ce2492f52c94035b9872f3c53dd15c1]
    | nodo A B ihA ihB =>
        intro n hn z
        have hn' : A.foglie + B.foglie = n := by simpa [Forma.foglie] using hn
        subst n
        cases z with
        | zero =>
            rw [hzero]
            exact Nat.zero_le _
        | succ z =>
            rw [hrec]
            have hA : ∀ x, s A x ≤ s (harding A.foglie) x := ihA A.foglie rfl
            have hB : ∀ x, s B x ≤ s (harding B.foglie) x := ihB B.foglie rfl
            have hmono := p3_lemma_dbc4216580d04c1381a1db244d668148 (s A) (s (harding A.foglie)) (s B) (s (harding B.foglie)) hA hB z
            have hcut' := hcut (A.foglie + B.foglie) A.foglie (z + 1)
              (by have := p3_lemma_8cd2fb7ee109411bbf2c5668b9f6c2d7 A; omega)
              (by have := p3_lemma_8cd2fb7ee109411bbf2c5668b9f6c2d7 B; omega)
            have heq : A.foglie + B.foglie - A.foglie = B.foglie := by omega
            rw [hrec] at hcut'
            exact le_trans hmono (by simpa [heq, Forma.foglie] using hcut')

#print axioms dr14_riduzione
#print axioms p3_lemma_2ce2492f52c94035b9872f3c53dd15c1
#print axioms p3_lemma_6a333c2de88e4183b936c0114799cddf
#print axioms p3_lemma_8cd2fb7ee109411bbf2c5668b9f6c2d7
#print axioms p3_lemma_dbc4216580d04c1381a1db244d668148
