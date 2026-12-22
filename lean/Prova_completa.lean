import Mathlib

/-!
# Dickey–Rosenberg, Conjecture 14 (ii): a complete formal proof

Source: E. H. Dickey and N. A. Rosenberg, "Labeled histories and maximally probable labeled
topologies with multifurcation", Discrete Applied Mathematics 391 (2026) 192–203,
arXiv:2511.16799, Conjecture 14 (ii).

A rooted binary tree shape (`Forma`) with `n` leaves has `n - 1` internal nodes. A tie-permitting
labeled history with exactly `z` events maps the internal nodes onto `Fin z` so that every node
gets a strictly smaller event than each of its proper descendants; several nodes may share an
event. `storie T z` counts these histories. `harding n` is the shape of Harding (1971) and
Hammersley–Grimmett (1974). The last theorem, `dr14_ii`, has the statement of the original
problem file, with the same definitions:

    ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, T.storie z ≤ (harding n).storie z

## Structure of this file

1. The definitions `Forma`, `foglie`, `interni`, `storie`, `taglio`, `harding`, identical to the
   original problem file, and the auxiliary definitions `fusione` and `coperture`.
2. The cut inequality `dr14_tagli_v` (21 December 2026) and the reduction
   `dr14_riduzione_stanze` (20 December 2026). Together they give `dr14_ii_dalla_ricorrenza`:
   the conjecture, assuming the recurrence of `storie`.
3. The recurrence `storie_nodo_succ`: `(nodo A B).storie (z + 1) = fusione A.storie B.storie z`
   (namespace `Ricorrenza`, 21 December 2026).
4. `dr14_ii`, without hypotheses.

The `#print axioms` lines at the end must list only `propext`, `Classical.choice` and
`Quot.sound`.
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


/-- `harding 1` is a single leaf. -/
theorem harding_one : harding 1 = foglia := by
  simp [harding]

/-- Leaves of a node: the leaves of the two subtrees. -/
theorem foglie_nodo (A B : Forma) : (nodo A B).foglie = A.foglie + B.foglie := rfl

/-- `fusione` is monotone in both arguments. -/
theorem fusione_mono (f f' g g' : ℕ → ℕ) (hf : ∀ a, f a ≤ f' a) (hg : ∀ b, g b ≤ g' b)
    (z : ℕ) : fusione f g z ≤ fusione f' g' z := by
  unfold fusione
  apply Finset.sum_le_sum
  intro a _
  apply Finset.sum_le_sum
  intro b _
  split_ifs with hz
  · gcongr
    · exact hf a
    · exact hg b
  · rfl

end DickeyRosenberg

open DickeyRosenberg DickeyRosenberg.Forma

set_option linter.all false in
/-- Board lemma `b1dc6f2c` of the run `seg-dr14-lunghe-1h-01` (agente-09). -/
theorem prec_b1dc6f2c :
    ∀ (f g : ℕ → ℕ) (u v z : ℕ), (∀ a : ℕ, u < a → f a = 0) → (∀ b : ℕ, v < b → g b = 0) → u + v < z → fusione f g z = 0 := by
  intro f g u v z hf hg huv
  unfold fusione
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  by_cases hab : z ≤ a + b
  · have hlarge : u < a ∨ v < b := by omega
    rcases hlarge with hfa | hgb
    · simp [hab, hf a hfa]
    · simp [hab, hg b hgb]
  · simp [hab]

set_option linter.all false in
/-- Board lemma `6b194e09` of the run `seg-dr14-lunghe-1h-01` (agente-18). -/
theorem prec_6b194e09 :
    ∀ (s : Forma → ℕ → ℕ), (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) 0 ≤ s (harding n) 0 := by
  intro s hleaf hzero hsucc n i hi hin
  rw [hzero]
  exact Nat.zero_le _

set_option linter.all false in
/-- Board lemma `3ce3f557` of the run `seg-dr14-lunghe-1h-01` (agente-05). -/
theorem prec_3ce3f557 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ T : Forma, ∀ z : ℕ, T.foglie ≤ z → s T z = 0 := by
  intro s hleaf hzero hrec T
  induction T with
  | foglia =>
      intro z hz
      rw [hleaf z]
      have hz0 : z ≠ 0 := by
        have : 1 ≤ z := by simpa [Forma.foglie] using hz
        omega
      simp [hz0]
  | nodo A B ihA ihB =>
      intro z hz
      have hsum : A.foglie + B.foglie ≤ z := by
        simpa [Forma.foglie] using hz
      have hApos := Forma.foglie_pos A
      have hBpos := Forma.foglie_pos B
      have hzpos : 0 < z := by omega
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hzpos)
      rw [hrec A B k]
      unfold fusione
      apply Finset.sum_eq_zero
      intro a ha
      apply Finset.sum_eq_zero
      intro b hb
      by_cases hab : k ≤ a + b
      · have ha_lt : a < k + 1 := Finset.mem_range.mp ha
        have hb_lt : b < k + 1 := Finset.mem_range.mp hb
        by_cases hA : A.foglie ≤ a
        · have hsa : s A a = 0 := ihA a hA
          simp [hab, hsa]
        · by_cases hB : B.foglie ≤ b
          · have hsb : s B b = 0 := ihB b hB
            simp [hab, hsb]
          · have hA' : a < A.foglie := Nat.lt_of_not_ge hA
            have hB' : b < B.foglie := Nat.lt_of_not_ge hB
            omega
      · simp [hab]

set_option linter.all false in
/-- Board lemma `2e26f6fc` of the run `seg-dr14-lunghe-1h-01` (agente-06). -/
theorem prec_2e26f6fc :
    harding 0 = foglia := by simp [harding]

set_option linter.all false in
/-- Board lemma `c91fb766` of the run `seg-dr14-lunghe-1h-01` (agente-05). -/
theorem prec_c91fb766 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i z : ℕ, 1 ≤ i → i < n → n ≤ z → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z := by
  intro s hleaf hzero hrec n i z hi hin hiz
  have hposR : 1 ≤ n - i := by omega
  have hsplit : (nodo (harding i) (harding (n - i))).foglie ≤ z := by
    rw [foglie_nodo, foglie_harding hi, foglie_harding hposR]
    omega
  have hright : (harding n).foglie ≤ z := by
    rw [foglie_harding (by omega)]
    exact hiz
  have hL : s (nodo (harding i) (harding (n - i))) z = 0 :=
    prec_3ce3f557 s hleaf hzero hrec
      (nodo (harding i) (harding (n - i))) z hsplit
  have hR : s (harding n) z = 0 :=
    prec_3ce3f557 s hleaf hzero hrec (harding n) z hright
  rw [hL, hR]

set_option linter.all false in
/-- Board lemma `b5512771` of the run `seg-dr14-lunghe-1h-01` (agente-08). -/
theorem prec_b5512771 :
    ∀ s : Forma → ℕ → ℕ,
        (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
        (∀ A B : Forma, s (nodo A B) 0 = 0) →
        (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
        ∀ i z : ℕ, 1 ≤ i → i < 2 → s (nodo (harding i) (harding (2 - i))) z ≤ s (harding 2) z := by
  intro s hleaf hzero hrec i z hi hiz
  have hii : i = 1 := by omega
  subst i
  have hsplit : harding 2 = nodo (harding 1) (harding 1) := by
    rw [harding_of_two_le (n := 2) (by omega)] <;> simp [taglio]
  have heq : nodo (harding 1) (harding (2 - 1)) = harding 2 := by
    rw [hsplit]
  simpa [heq]

set_option linter.all false in
/-- Board lemma `f8d2eb8c` of the run `seg-dr14-lunghe-1h-01` (agente-18). -/
theorem prec_f8d2eb8c :
    ∀ f g : ℕ → ℕ, fusione f g 0 = f 0 * g 0 := by
  intro f g
  simp [fusione]

set_option linter.all false in
/-- Board lemma `81b692b9` of the run `seg-dr14-lunghe-1h-01` (agente-06). -/
theorem prec_81b692b9 :
    harding 1 = foglia := by
  simp [harding] <;> rfl

set_option linter.all false in
/-- Board lemma `f2ef6df8` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_f2ef6df8 :
    ∀ z a b : ℕ, z ≤ a + b → Nat.choose z a * Nat.choose a (a + b - z) = Nat.choose z b * Nat.choose b (a + b - z) := by
  intro z a b hz
  by_cases haz : a ≤ z
  · by_cases hbz : b ≤ z
    · have hca : a + b - z ≤ a := by omega
      have hcb : a + b - z ≤ b := by omega
      have hleft : (Nat.choose z a * Nat.choose a (a + b - z)) *
          ((a + b - z).factorial * (z - a).factorial * (z - b).factorial) = z.factorial := by
        rw [show z - b = a - (a + b - z) by omega]
        calc
          (Nat.choose z a * Nat.choose a (a + b - z)) *
              ((a + b - z).factorial * (z - a).factorial * (a - (a + b - z)).factorial)
              = Nat.choose z a * (Nat.choose a (a + b - z) * (a + b - z).factorial *
                  (a - (a + b - z)).factorial) * (z - a).factorial := by ring
          _ = Nat.choose z a * a.factorial * (z - a).factorial := by
                rw [Nat.choose_mul_factorial_mul_factorial hca]
          _ = z.factorial := by rw [Nat.choose_mul_factorial_mul_factorial haz]
      have hright : (Nat.choose z b * Nat.choose b (a + b - z)) *
          ((a + b - z).factorial * (z - a).factorial * (z - b).factorial) = z.factorial := by
        calc
          (Nat.choose z b * Nat.choose b (a + b - z)) *
              ((a + b - z).factorial * (z - a).factorial * (z - b).factorial)
              = Nat.choose z b * (Nat.choose b (a + b - z) * (a + b - z).factorial *
                  (b - (a + b - z)).factorial) * (z - b).factorial := by
                    rw [show b - (a + b - z) = z - a by omega]
                    ring
          _ = Nat.choose z b * b.factorial * (z - b).factorial := by
                rw [Nat.choose_mul_factorial_mul_factorial hcb]
          _ = z.factorial := by rw [Nat.choose_mul_factorial_mul_factorial hbz]
      have hD : 0 < (a + b - z).factorial * (z - a).factorial * (z - b).factorial := by
        exact Nat.mul_pos (Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)) (Nat.factorial_pos _)
      exact Nat.mul_right_cancel hD (hleft.trans hright.symm)
    · have hzeroR : Nat.choose z b = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hzeroL : Nat.choose a (a + b - z) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [hzeroL, hzeroR]
  · have hzeroL : Nat.choose z a = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have hzeroR : Nat.choose b (a + b - z) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [hzeroL, hzeroR]

set_option linter.all false in
/-- Board lemma `1bb12715` of the run `seg-dr14-lunghe-1h-01` (agente-03). -/
theorem prec_1bb12715 :
    ∀ (z a b : ℕ), a ≤ z → b ≤ z → z ≤ a + b → Nat.choose z a * Nat.choose a (a + b - z) = Nat.choose z b * Nat.choose b (a + b - z) := by
  intro z a b haz hbz hsum
  let c := a + b - z
  have hca : c ≤ a := by dsimp [c]; omega
  have hcb : c ≤ b := by dsimp [c]; omega
  have hac : a - c = z - b := by dsimp [c]; omega
  have hbc : b - c = z - a := by dsimp [c]; omega
  have h1 : Nat.choose z a * a.factorial * (z - a).factorial = z.factorial := by
    exact Nat.choose_mul_factorial_mul_factorial haz
  have h2 : Nat.choose a c * c.factorial * (a - c).factorial = a.factorial := by
    exact Nat.choose_mul_factorial_mul_factorial hca
  have h3 : Nat.choose z b * b.factorial * (z - b).factorial = z.factorial := by
    exact Nat.choose_mul_factorial_mul_factorial hbz
  have h4 : Nat.choose b c * c.factorial * (b - c).factorial = b.factorial := by
    exact Nat.choose_mul_factorial_mul_factorial hcb
  let K := c.factorial * (z - b).factorial * (z - a).factorial
  have hL : (Nat.choose z a * Nat.choose a c) * K = z.factorial := by
    dsimp [K]
    calc
      (Nat.choose z a * Nat.choose a c) *
          (c.factorial * (z - b).factorial * (z - a).factorial) =
          (Nat.choose z a * (Nat.choose a c * c.factorial * (a - c).factorial)) *
            (z - a).factorial := by rw [← hac]; ring
      _ = (Nat.choose z a * a.factorial) * (z - a).factorial := by rw [h2]
      _ = z.factorial := h1
  have hR : (Nat.choose z b * Nat.choose b c) * K = z.factorial := by
    dsimp [K]
    calc
      (Nat.choose z b * Nat.choose b c) *
          (c.factorial * (z - b).factorial * (z - a).factorial) =
          (Nat.choose z b * (Nat.choose b c * c.factorial * (b - c).factorial)) *
            (z - b).factorial := by rw [← hbc]; ring
      _ = (Nat.choose z b * b.factorial) * (z - b).factorial := by rw [h4]
      _ = z.factorial := h3
  have hmul : (Nat.choose z a * Nat.choose a c) * K =
      (Nat.choose z b * Nat.choose b c) * K := hL.trans hR.symm
  have hK : 0 < K := by positivity
  have heq : Nat.choose z a * Nat.choose a c = Nat.choose z b * Nat.choose b c := by
    exact Nat.eq_of_mul_eq_mul_right hK hmul
  simpa [c] using heq

set_option linter.all false in
/-- Board lemma `fa51058b` of the run `seg-dr14-lunghe-1h-01` (agente-07). -/
theorem prec_fa51058b :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ T : Forma, ∀ z : ℕ, s T z = (Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k) T) z := by
  intro s hleaf hzero hsucc T
  let c : Forma → ℕ → ℕ :=
    Forma.rec (motive := fun _ => ℕ → ℕ)
      (fun z => if z = 0 then 1 else 0)
      (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k)
  change ∀ z, s T z = c T z
  induction T with
  | foglia =>
      intro z
      simpa [c] using hleaf z
  | nodo A B ihA ihB =>
      intro z
      cases z with
      | zero =>
          simpa [c] using hzero A B
      | succ k =>
          change s (nodo A B) (k + 1) = fusione (c A) (c B) k
          have hA : s A = c A := funext ihA
          have hB : s B = c B := funext ihB
          rw [hsucc A B k, ← hA, ← hB]

set_option linter.all false in
/-- Board lemma `429a7fe2` of the run `seg-dr14-lunghe-1h-01` (agente-21). -/
theorem prec_429a7fe2 :
    ∀ n : ℕ, 2 ≤ n → harding n = nodo (harding (taglio n)) (harding (n - taglio n)) := by
  intro n hn
  rw [harding_of_two_le (n := n) hn]

set_option linter.all false in
/-- Board lemma `a50ac728` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_a50ac728 :
    ∀ s : Forma → ℕ → ℕ,
      (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
      (∀ A B : Forma, s (nodo A B) 0 = 0) →
      (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
      ∀ n i : ℕ, 1 ≤ i → i < n →
      s (nodo (harding i) (harding (n - i))) 1 ≤ s (harding n) 1 := by
  intro s hleaf hzero hrec n i hi hin
  by_cases hn : n ≤ 2
  · have hn2 : n = 2 := by omega
    subst n
    have hi2 : i < 2 := by omega
    exact prec_b5512771 s hleaf hzero hrec i 1 hi hi2
  · have hn3 : 3 ≤ n := by omega
    have hlarge : ∀ k : ℕ, 2 ≤ k → s (harding k) 0 = 0 := by
      intro k hk
      rw [harding_of_two_le hk]
      exact hzero _ _
    have hnode1 (A B : Forma) : s (nodo A B) 1 = s A 0 * s B 0 := by
      calc
        s (nodo A B) 1 = fusione (s A) (s B) 0 := by simpa using hrec A B 0
        _ = s A 0 * s B 0 := prec_f8d2eb8c (s A) (s B)
    have hsplit : 2 ≤ i ∨ 2 ≤ n - i := by omega
    have hleft : s (nodo (harding i) (harding (n - i))) 1 = 0 := by
      rw [hnode1]
      rcases hsplit with hi2 | hr2
      · rw [hlarge i hi2]
        simp
      · rw [hlarge (n - i) hr2]
        simp
    have htag : 2 ≤ taglio n ∨ 2 ≤ n - taglio n := by
      have hp := taglio_pos n
      have ht := taglio_lt (by omega : 2 ≤ n)
      omega
    have hright : s (harding n) 1 = 0 := by
      rw [harding_of_two_le (by omega : 2 ≤ n), hnode1]
      rcases htag with htag2 | hrest2
      · rw [hlarge (taglio n) htag2]
        simp
      · rw [hlarge (n - taglio n) hrest2]
        simp
    rw [hleft, hright]

set_option linter.all false in
/-- Board lemma `2a942025` of the run `seg-dr14-lunghe-1h-01` (agente-07). -/
theorem prec_2a942025 :
    (∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ T : Forma, ∀ z : ℕ, s T z = (Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k) T) z) → (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) → (∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z) := by
  intro hcanon hsplit s hleaf hzero hsucc n i z hi hin
  have hleft := hcanon s hleaf hzero hsucc (nodo (harding i) (harding (n - i))) z
  have hright := hcanon s hleaf hzero hsucc (harding n) z
  rw [hleft, hright]
  exact hsplit n i z hi hin

set_option linter.all false in
/-- Board lemma `78d2b580` of the run `seg-dr14-lunghe-1h-01` (agente-13). -/
theorem prec_78d2b580 :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); (∀ z : ℕ, c foglia z = if z = 0 then 1 else 0) ∧ (∀ A B : Forma, c (nodo A B) 0 = 0) ∧ (∀ (A B : Forma) (z : ℕ), c (nodo A B) (z + 1) = fusione (c A) (c B) z) := by
  constructor
  · intro z
    rfl
  constructor
  · intro A B
    rfl
  · intro A B z
    rfl

set_option linter.all false in
/-- Board lemma `7cd2ed44` of the run `seg-dr14-lunghe-1h-01` (agente-18). -/
theorem prec_7cd2ed44 :
    ∀ (s : Forma → ℕ → ℕ), (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → ∀ T : Forma, s T 0 = if T = foglia then 1 else 0 := by
  intro s hleaf hzero T
  cases T with
  | foglia =>
      rw [hleaf 0]
      simp
  | nodo A B =>
      rw [hzero A B]
      simp

set_option linter.all false in
/-- Board lemma `5d1d17a1` of the run `seg-dr14-lunghe-1h-01` (agente-18). -/
theorem prec_5d1d17a1 :
    ∀ (s : Forma → ℕ → ℕ), (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ A B : Forma, s (nodo A B) 1 = if A = foglia ∧ B = foglia then 1 else 0 := by
  intro s hleaf hzero hsucc A B
  rw [hsucc A B 0, prec_f8d2eb8c]
  rw [prec_7cd2ed44 s hleaf hzero A]
  rw [prec_7cd2ed44 s hleaf hzero B]
  by_cases hA : A = foglia <;> by_cases hB : B = foglia <;> simp [hA, hB]

set_option linter.all false in
/-- Board lemma `ce5d8be8` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_ce5d8be8 :
    ∀ f g : ℕ → ℕ, ∀ z : ℕ, fusione f g z = fusione g f z := by
  intro f g z
  unfold fusione
  let R : Finset ℕ := Finset.range (z + 1)
  have hpoint (a b : ℕ) :
      (if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0) =
      (if z ≤ b + a then g b * f a * (Nat.choose z b * Nat.choose b (b + a - z)) else 0) := by
    by_cases h : z ≤ a + b
    · have h' : z ≤ b + a := by omega
      have hk := prec_f2ef6df8 z a b h
      have hab : b + a - z = a + b - z := by omega
      simp only [if_pos h, if_pos h']
      rw [hab, hk]
      ring
    · have h' : ¬ z ≤ b + a := by omega
      simp [h, h']
  calc
    (∑ a ∈ R, ∑ b ∈ R,
        if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0)
        = ∑ b ∈ R, ∑ a ∈ R,
          (if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0) := by
            rw [Finset.sum_comm]
    _ = ∑ b ∈ R, ∑ a ∈ R,
          (if z ≤ b + a then g b * f a * (Nat.choose z b * Nat.choose b (b + a - z)) else 0) := by
            apply Finset.sum_congr rfl
            intro b hb
            apply Finset.sum_congr rfl
            intro a ha
            exact hpoint a b
    _ = ∑ a ∈ R, ∑ b ∈ R,
          (if z ≤ a + b then g a * f b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0) := by
            rfl

set_option linter.all false in
/-- Board lemma `27589acc` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_27589acc :
    ∀ f g : ℕ → ℕ, fusione f g 1 = f 1 * g 0 + f 0 * g 1 + f 1 * g 1 := by
  intro f g
  simp [fusione, Finset.sum_range_succ]
  ring

set_option linter.all false in
/-- Board lemma `121d2f20` of the run `seg-dr14-lunghe-1h-01` (agente-03). -/
theorem prec_121d2f20 :
    ∀ (f g : ℕ → ℕ) (z : ℕ), fusione f g z = fusione g f z := by
  intro f g z
  unfold fusione
  let R := Finset.range (z + 1)
  have hterm (a b : ℕ) (ha : a ∈ R) (hb : b ∈ R) :
      (if z ≤ a + b then f a * g b *
        (Nat.choose z a * Nat.choose a (a + b - z)) else 0) =
      (if z ≤ b + a then g b * f a *
        (Nat.choose z b * Nat.choose b (b + a - z)) else 0) := by
    by_cases h : z ≤ a + b
    · have h' : z ≤ b + a := by omega
      have ha' : a ≤ z := by
        dsimp [R] at ha
        simp only [Finset.mem_range] at ha
        omega
      have hb' : b ≤ z := by
        dsimp [R] at hb
        simp only [Finset.mem_range] at hb
        omega
      have hk := prec_1bb12715 z a b ha' hb' h
      simp only [if_pos h, if_pos h']
      rw [hk]
      simp only [Nat.add_comm b a]
      ring
    · have h' : ¬ z ≤ b + a := by omega
      simp [h, h']
  calc
    (∑ a ∈ R, ∑ b ∈ R,
        if z ≤ a + b then f a * g b *
          (Nat.choose z a * Nat.choose a (a + b - z)) else 0) =
      ∑ b ∈ R, ∑ a ∈ R,
        if z ≤ a + b then f a * g b *
          (Nat.choose z a * Nat.choose a (a + b - z)) else 0 := by
        exact Finset.sum_comm
    _ = ∑ b ∈ R, ∑ a ∈ R,
        if z ≤ b + a then g b * f a *
          (Nat.choose z b * Nat.choose b (b + a - z)) else 0 := by
        refine Finset.sum_congr rfl ?_
        intro b hb
        refine Finset.sum_congr rfl ?_
        intro a ha
        exact hterm a b ha hb
    _ = ∑ a ∈ R, ∑ b ∈ R,
        if z ≤ a + b then g a * f b *
          (Nat.choose z a * Nat.choose a (a + b - z)) else 0 := by
        simpa only [Nat.add_comm] using (Finset.sum_comm)

set_option linter.all false in
/-- Board lemma `a9c050a6` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_a9c050a6 :
    ∀ s : Forma → ℕ → ℕ,
      (∀ A B : Forma, s (nodo A B) 0 = 0) →
      (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
      ∀ n : ℕ, 3 ≤ n → s (harding n) 0 = 0 ∧ s (harding n) 1 = 0 := by
  intro s hzero hrec n hn
  constructor
  · rw [harding_of_two_le (by omega)]
    exact hzero _ _
  · rw [harding_of_two_le (by omega : 2 ≤ n)]
    have hnode1 (A B : Forma) : s (nodo A B) 1 = s A 0 * s B 0 := by
      calc
        s (nodo A B) 1 = fusione (s A) (s B) 0 := by simpa using hrec A B 0
        _ = s A 0 * s B 0 := prec_f8d2eb8c (s A) (s B)
    rw [hnode1]
    have hsizes : 2 ≤ taglio n ∨ 2 ≤ n - taglio n := by
      have hp := taglio_pos n
      have ht := taglio_lt (by omega : 2 ≤ n)
      omega
    rcases hsizes with hleft | hright
    · rw [harding_of_two_le hleft]
      simp [hzero]
    · rw [harding_of_two_le hright]
      simp [hzero]

set_option linter.all false in
/-- Board lemma `a7083303` of the run `seg-dr14-lunghe-1h-01` (agente-11). -/
theorem prec_a7083303 :
    ∀ f g : ℕ → ℕ, fusione f g 1 = f 0 * g 1 + f 1 * g 0 + f 1 * g 1 := by
  intro f g
  simp [fusione, Finset.sum_range_succ, Nat.choose]
  ring

set_option linter.all false in
/-- Board lemma `a8e3230a` of the run `seg-dr14-lunghe-1h-01` (agente-21). -/
theorem prec_a8e3230a :
    ∀ n : ℕ, 2 ≤ n → taglio n < n := by
  intro n hn
  unfold taglio
  split_ifs with h
  · omega
  · have hx : 0 < (n - 1) / 3 := by omega
    have hpow : 2 ^ Nat.log 2 ((n - 1) / 3) ≤ (n - 1) / 3 := by
      exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)
    have hpow' : 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) ≤ 2 * ((n - 1) / 3) := by
      rw [pow_succ]
      nlinarith
    omega

set_option linter.all false in
/-- Board lemma `772b91d1` of the run `seg-dr14-lunghe-1h-01` (agente-22). -/
theorem prec_772b91d1 :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → (z = 0 ∨ z = 1 ∨ n ≤ z) → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z := by
  intro c n i z hi hn hbd
  rcases prec_78d2b580 with ⟨hc_leaf, hc_zero, hc_succ⟩
  rcases hbd with hz0 | hz1 | htail
  · subst z
    exact prec_6b194e09 c hc_leaf hc_zero hc_succ n i hi hn
  · subst z
    exact prec_a50ac728 c hc_leaf hc_zero hc_succ n i hi hn
  · exact prec_c91fb766 c hc_leaf hc_zero hc_succ n i z hi hn htail

set_option linter.all false in
/-- Board lemma `c50a0ee3` of the run `seg-dr14-lunghe-1h-01` (agente-21). -/
theorem prec_c50a0ee3 :
    ∀ n : ℕ, 2 ≤ n → 1 ≤ taglio n ∧ 1 ≤ n - taglio n := by
  intro n hn
  constructor
  · unfold taglio
    split_ifs with h
    · norm_num
    · have hp : 0 < 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) := pow_pos (by omega) _
      omega
  · have hlt : taglio n < n := prec_a8e3230a n hn
    omega

set_option linter.all false in
/-- Board lemma `69e6cf45` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_69e6cf45 :
    ∀ s : Forma → ℕ → ℕ, (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i : ℕ, 5 ≤ n → 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) 2 = 0 := by
  intro s hzero hrec n i hn hi hin
  have hroot : s (nodo (harding i) (harding (n - i))) 2 =
      fusione (s (harding i)) (s (harding (n - i))) 1 := by
    simpa using hrec (harding i) (harding (n - i)) 1
  have hform := prec_a7083303
      (s (harding i)) (s (harding (n - i)))
  by_cases hi3 : 3 ≤ i
  · have hchild := prec_a9c050a6 s hzero hrec i hi3
    rw [hroot, hform, hchild.1, hchild.2]
    simp
  · have hni3 : 3 ≤ n - i := by omega
    have hchild := prec_a9c050a6 s hzero hrec (n - i) hni3
    rw [hroot, hform, hchild.1, hchild.2]
    simp [Nat.mul_comm]

set_option linter.all false in
/-- Board lemma `f7d08437` of the run `seg-dr14-lunghe-1h-01` (agente-11). -/
theorem prec_f7d08437 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ T : Forma, 5 ≤ T.foglie → s T 2 = 0 := by
  intro s hleaf hzero hrec T hT
  cases T with
  | foglia => simp [foglie] at hT
  | nodo A B =>
      have hrec2 : s (nodo A B) 2 = fusione (s A) (s B) 1 := by
        simpa using hrec A B 1
      rw [hrec2, prec_a7083303]
      cases A with
      | foglia =>
          cases B with
          | foglia => simp [foglie] at hT
          | nodo C D =>
              have hNo : ¬ (C = foglia ∧ D = foglia) := by
                intro h
                rcases h with ⟨rfl, rfl⟩
                simp [foglie] at hT
              have hA0 : s foglia 0 = 1 := by simpa using hleaf 0
              have hA1 : s foglia 1 = 0 := by simp [hleaf]
              have hB0 : s (nodo C D) 0 = 0 := hzero C D
              have hB1 := prec_5d1d17a1 s hleaf hzero hrec C D
              simp [hA0, hA1, hB0, hB1, hNo]
      | nodo C D =>
          cases B with
          | foglia =>
              have hNo : ¬ (C = foglia ∧ D = foglia) := by
                intro h
                rcases h with ⟨rfl, rfl⟩
                simp [foglie] at hT
              have hA0 : s (nodo C D) 0 = 0 := hzero C D
              have hA1 := prec_5d1d17a1 s hleaf hzero hrec C D
              have hB0 : s foglia 0 = 1 := by simpa using hleaf 0
              have hB1 : s foglia 1 = 0 := by simp [hleaf]
              simp [hA0, hA1, hB0, hB1, hNo]
          | nodo E F =>
              have hA0 : s (nodo C D) 0 = 0 := hzero C D
              have hA1 := prec_5d1d17a1 s hleaf hzero hrec C D
              have hB0 : s (nodo E F) 0 = 0 := hzero E F
              have hB1 := prec_5d1d17a1 s hleaf hzero hrec E F
              by_cases hC : C = foglia ∧ D = foglia
              · by_cases hE : E = foglia ∧ F = foglia
                · rcases hC with ⟨rfl, rfl⟩
                  rcases hE with ⟨rfl, rfl⟩
                  simp [foglie] at hT
                · simp [hA0, hA1, hB0, hB1, hC, hE]
              · simp [hA0, hA1, hB0, hB1, hC]

set_option linter.all false in
/-- Board lemma `c9116a42` of the run `seg-dr14-lunghe-1h-01` (agente-21). -/
theorem prec_c9116a42 :
    ∀ n : ℕ, 2 ≤ n → taglio n < n ∧ n - taglio n < n := by
  intro n hn
  have hlt : taglio n < n := prec_a8e3230a n hn
  have hpos : 1 ≤ taglio n := (prec_c50a0ee3 n hn).1
  constructor
  · exact hlt
  · omega

set_option linter.all false in
/-- Board lemma `9e0327e0` of the run `seg-dr14-lunghe-1h-01` (agente-11). -/
theorem prec_9e0327e0 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i : ℕ, 5 ≤ n → 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) 2 = s (harding n) 2 := by
  intro s hleaf hzero hrec n i hn hi hin
  have hlefti : 1 ≤ i := hi
  have hrighti : 1 ≤ n - i := by omega
  have hleft : 5 ≤ (nodo (harding i) (harding (n - i))).foglie := by
    rw [foglie_nodo, foglie_harding hlefti, foglie_harding hrighti]
    omega
  have hright : 5 ≤ (harding n).foglie := by
    rw [foglie_harding (by omega)]
    exact hn
  rw [prec_f7d08437 s hleaf hzero hrec _ hleft,
    prec_f7d08437 s hleaf hzero hrec _ hright]

set_option linter.all false in
/-- Board lemma `740ccc83` of the run `seg-dr14-lunghe-1h-01` (agente-04). -/
theorem prec_740ccc83 :
    (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → (z = 0 ∨ z = 1 ∨ n ≤ z) → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) → (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → 2 ≤ z → z < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) → (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) := by
  intro hboundary hinterior c n i z hi hn
  by_cases h : z = 0 ∨ z = 1 ∨ n ≤ z
  · exact hboundary n i z hi hn h
  · have hz : 2 ≤ z := by omega
    have hzn : z < n := by omega
    exact hinterior n i z hi hn hz hzn

set_option linter.all false in
/-- Board lemma `848deca5` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_848deca5 :
    ∀ f g : ℕ → ℕ,
      fusione f g 2 = f 0 * g 2 + 2 * (f 1 * g 1) + 2 * (f 1 * g 2) + f 2 * g 0 + 2 * (f 2 * g 1) + f 2 * g 2 := by
  intro f g
  simp [fusione, Finset.sum_range_succ]
  ring

set_option linter.all false in
/-- Board lemma `1e21e4ed` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_1e21e4ed :
    ∀ s : Forma → ℕ → ℕ, (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n : ℕ, 5 ≤ n → s (harding n) 2 = 0 := by
  intro s hzero hrec n hn
  have hn2 : 2 ≤ n := by omega
  have hhard : harding n = nodo (harding (taglio n)) (harding (n - taglio n)) :=
    prec_429a7fe2 n hn2
  have htpos : 1 ≤ taglio n := by
    by_cases h : n < 4
    · simp [taglio, h]
    · have hp : 0 < 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) := by positivity
      simp only [taglio, if_neg h]
      omega
  have htlt : taglio n < n := prec_a8e3230a n hn2
  rw [hhard]
  exact prec_69e6cf45 s hzero hrec n (taglio n) hn htpos htlt

set_option linter.all false in
/-- Board lemma `898ed59b` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_898ed59b :
    ∀ s : Forma → ℕ → ℕ,
      (∀ A B : Forma, s (nodo A B) 0 = 0) →
      (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
      ∀ n : ℕ, 5 ≤ n →
        s (harding n) 0 = 0 ∧ s (harding n) 1 = 0 ∧ s (harding n) 2 = 0 := by
  intro s hzero hrec n hn
  have hsmall : ∀ k : ℕ, 3 ≤ k → s (harding k) 0 = 0 ∧ s (harding k) 1 = 0 :=
    prec_a9c050a6 s hzero hrec
  have hfusion1 := prec_27589acc
  have hzeroN : s (harding n) 0 = 0 := by
    rw [harding_of_two_le (by omega : 2 ≤ n)]
    exact hzero _ _
  have honeN : s (harding n) 1 = 0 := (hsmall n (by omega)).2
  have htwoN : s (harding n) 2 = 0 := by
    rw [harding_of_two_le (by omega : 2 ≤ n)]
    calc
      s (nodo (harding (taglio n)) (harding (n - taglio n))) 2 = fusione (s (harding (taglio n))) (s (harding (n - taglio n))) 1 := by simpa using hrec (harding (taglio n)) (harding (n - taglio n)) 1
      _ = s (harding (taglio n)) 1 * s (harding (n - taglio n)) 0 + s (harding (taglio n)) 0 * s (harding (n - taglio n)) 1 + s (harding (taglio n)) 1 * s (harding (n - taglio n)) 1 := hfusion1 _ _
      _ = 0 := by
        have hsizes : 3 ≤ taglio n ∨ 3 ≤ n - taglio n := by
          have hp := taglio_pos n
          have ht := taglio_lt (by omega : 2 ≤ n)
          omega
        rcases hsizes with hl | hr
        · obtain ⟨hl0, hl1⟩ := hsmall (taglio n) hl
          simp [hl0, hl1]
        · obtain ⟨hr0, hr1⟩ := hsmall (n - taglio n) hr
          simp [hr0, hr1]
  exact ⟨hzeroN, honeN, htwoN⟩

set_option linter.all false in
/-- Board lemma `db192107` of the run `seg-dr14-lunghe-1h-01` (agente-11). -/
theorem prec_db192107 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) 2 ≤ s (harding n) 2 := by
  intro s hleaf hzero hrec n i hi hin
  have hnode1 : ∀ A B : Forma, s (nodo A B) 1 = if A = foglia ∧ B = foglia then 1 else 0 :=
    prec_5d1d17a1 s hleaf hzero hrec
  by_cases hn : 5 ≤ n
  · have hEq := prec_9e0327e0 s hleaf hzero hrec n i hn hi hin
    omega
  · have hlt : n < 5 := by omega
    interval_cases n <;> interval_cases i <;>
      simp_all [harding, taglio, hrec, hleaf, hzero, hnode1, prec_a7083303]

set_option linter.all false in
/-- Board lemma `ecf13838` of the run `seg-dr14-lunghe-1h-01` (agente-10). -/
theorem prec_ecf13838 :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k);
    ∀ n i : ℕ, 1 ≤ i → i < n → c (nodo (harding i) (harding (n - i))) 2 ≤ c (harding n) 2 := by
  intro c n i hi hin
  have hprops := prec_78d2b580
  rcases hprops with ⟨h0, hN, hS⟩
  exact prec_db192107 c h0 hN hS n i hi hin

set_option linter.all false in
/-- Board lemma `765d7bba` of the run `seg-dr14-lunghe-1h-01` (agente-21). -/
theorem prec_765d7bba :
    ∀ n : ℕ, harding n = foglia ↔ n ≤ 1 := by
  intro n
  constructor
  · intro h
    by_contra hn
    have hn2 : 2 ≤ n := by omega
    rw [prec_429a7fe2 n hn2] at h
    cases h
  · intro hn
    have hcases : n = 0 ∨ n = 1 := by omega
    rcases hcases with h0 | h1
    · subst n
      exact prec_2e26f6fc
    · subst n
      exact prec_81b692b9

set_option linter.all false in
/-- Board lemma `77225e62` of the run `seg-dr14-lunghe-1h-01` (agente-10). -/
theorem prec_77225e62 :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k);
    (∀ n i z : ℕ, 1 ≤ i → i < n → 3 ≤ z → z < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) →
    ∀ n i z : ℕ, 1 ≤ i → i < n → 2 ≤ z → z < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z := by
  intro c hlarge n i z hi hin hz hzn
  by_cases hz2 : z = 2
  · subst z
    exact prec_ecf13838 n i hi hin
  · have hz3 : 3 ≤ z := by omega
    exact hlarge n i z hi hin hz3 hzn

set_option linter.all false in
/-- Board lemma `4ca002f5` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_4ca002f5 :
    ∀ f g : ℕ → ℕ, f 0 = 0 → f 1 = 0 → f 2 = 0 → fusione f g 2 = 0 := by
  intro f g h0 h1 h2
  unfold fusione
  simp [h0, h1, h2]
  intro a ha b hb hab
  interval_cases a <;> interval_cases b <;> simp_all [h0, h1, h2] <;> omega

set_option linter.all false in
/-- Board lemma `c07a79b8` of the run `seg-dr14-lunghe-1h-01` (agente-11). -/
theorem prec_c07a79b8 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ T : Forma, ∀ z : ℕ, (2 : ℕ) ^ z < T.foglie → s T z = 0 := by
  intro s hleaf hzero hrec T
  induction T with
  | foglia =>
      intro z hz
      have hp : 0 < (2 : ℕ) ^ z := by positivity
      simp only [foglie] at hz
      omega
  | nodo A B ihA ihB =>
      intro z hz
      cases z with
      | zero => simpa using hzero A B
      | succ k =>
          have hsize : (2 : ℕ) ^ (k + 1) < A.foglie + B.foglie := by
            simpa [foglie] using hz
          rw [hrec A B k]
          unfold fusione
          apply Finset.sum_eq_zero
          intro a ha
          apply Finset.sum_eq_zero
          intro b hb
          by_cases hcond : k ≤ a + b
          · by_cases hA : (2 : ℕ) ^ a < A.foglie
            · have hsa := ihA a hA
              simp [hcond, hsa]
            · by_cases hB : (2 : ℕ) ^ b < B.foglie
              · have hsb := ihB b hB
                simp [hcond, hsb]
              · have ha_le : a ≤ k := by have := Finset.mem_range.mp ha; omega
                have hb_le : b ≤ k := by have := Finset.mem_range.mp hb; omega
                have hpa : (2 : ℕ) ^ a ≤ (2 : ℕ) ^ k := by gcongr
                have hpb : (2 : ℕ) ^ b ≤ (2 : ℕ) ^ k := by gcongr
                have hA' : A.foglie ≤ (2 : ℕ) ^ a := by omega
                have hB' : B.foglie ≤ (2 : ℕ) ^ b := by omega
                have hsum : A.foglie + B.foglie ≤ (2 : ℕ) ^ (k + 1) := by
                  calc
                    A.foglie + B.foglie ≤ (2 : ℕ) ^ a + (2 : ℕ) ^ b := Nat.add_le_add hA' hB'
                    _ ≤ (2 : ℕ) ^ k + (2 : ℕ) ^ k := Nat.add_le_add hpa hpb
                    _ = (2 : ℕ) ^ (k + 1) := by rw [pow_succ]; ring
                omega
          · simp [hcond]

set_option linter.all false in
/-- Board lemma `79b1847c` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_79b1847c :
    ∀ s : Forma → ℕ → ℕ,
      (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
      (∀ A B : Forma, s (nodo A B) 0 = 0) →
      (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
      s (harding 1) 0 = 1 ∧ s (harding 1) 1 = 0 ∧ s (harding 1) 2 = 0 ∧
      s (harding 2) 0 = 0 ∧ s (harding 2) 1 = 1 ∧ s (harding 2) 2 = 0 ∧
      s (harding 3) 0 = 0 ∧ s (harding 3) 1 = 0 ∧ s (harding 3) 2 = 1 ∧
      s (harding 4) 0 = 0 ∧ s (harding 4) 1 = 0 ∧ s (harding 4) 2 = 1 := by
  intro s hleaf hzero hrec
  have hnode1 (A B : Forma) : s (nodo A B) 1 = s A 0 * s B 0 := by
    calc
      s (nodo A B) 1 = fusione (s A) (s B) 0 := by simpa using hrec A B 0
      _ = s A 0 * s B 0 := prec_f8d2eb8c (s A) (s B)
  have hfusion1 := prec_27589acc
  have h1zero : s (harding 1) 0 = 1 := by
    rw [harding_one]
    simpa using hleaf 0
  have h1one : s (harding 1) 1 = 0 := by
    rw [harding_one]
    simpa using hleaf 1
  have h1two : s (harding 1) 2 = 0 := by
    rw [harding_one]
    simpa using hleaf 2
  have h2shape : harding 2 = nodo (harding 1) (harding 1) := by
    rw [harding_of_two_le (by omega : 2 ≤ 2)]
    simp [taglio]
  have h3shape : harding 3 = nodo (harding 1) (harding 2) := by
    rw [harding_of_two_le (by omega : 2 ≤ 3)]
    simp [taglio]
  have h4shape : harding 4 = nodo (harding 2) (harding 2) := by
    rw [harding_of_two_le (by omega : 2 ≤ 4)]
    simp [taglio]
  have h2zero : s (harding 2) 0 = 0 := by
    rw [h2shape]
    exact hzero _ _
  have h2one : s (harding 2) 1 = 1 := by
    simpa [h2shape, h1zero] using hnode1 (harding 1) (harding 1)
  have h2two : s (harding 2) 2 = 0 := by
    rw [h2shape]
    calc
      s (nodo (harding 1) (harding 1)) 2 = fusione (s (harding 1)) (s (harding 1)) 1 := by simpa using hrec (harding 1) (harding 1) 1
      _ = s (harding 1) 1 * s (harding 1) 0 + s (harding 1) 0 * s (harding 1) 1 + s (harding 1) 1 * s (harding 1) 1 := hfusion1 _ _
      _ = 0 := by simp [h1one]
  have hlarge : ∀ k : ℕ, 3 ≤ k → s (harding k) 0 = 0 ∧ s (harding k) 1 = 0 :=
    prec_a9c050a6 s hzero hrec
  have h3two : s (harding 3) 2 = 1 := by
    rw [h3shape]
    calc
      s (nodo (harding 1) (harding 2)) 2 = fusione (s (harding 1)) (s (harding 2)) 1 := by simpa using hrec (harding 1) (harding 2) 1
      _ = s (harding 1) 1 * s (harding 2) 0 + s (harding 1) 0 * s (harding 2) 1 + s (harding 1) 1 * s (harding 2) 1 := hfusion1 _ _
      _ = 1 := by simp [h1zero, h1one, h2zero, h2one]
  have h4two : s (harding 4) 2 = 1 := by
    rw [h4shape]
    calc
      s (nodo (harding 2) (harding 2)) 2 = fusione (s (harding 2)) (s (harding 2)) 1 := by simpa using hrec (harding 2) (harding 2) 1
      _ = s (harding 2) 1 * s (harding 2) 0 + s (harding 2) 0 * s (harding 2) 1 + s (harding 2) 1 * s (harding 2) 1 := hfusion1 _ _
      _ = 1 := by simp [h2zero, h2one]
  exact ⟨h1zero, h1one, h1two, h2zero, h2one, h2two, (hlarge 3 (by omega)).1, (hlarge 3 (by omega)).2, h3two, (hlarge 4 (by omega)).1, (hlarge 4 (by omega)).2, h4two⟩

set_option linter.all false in
/-- Board lemma `99b7d7ae` of the run `seg-dr14-lunghe-1h-01` (agente-19). -/
theorem prec_99b7d7ae :
    ∀ n : ℕ, 1 ≤ n → (harding n).foglie = n := by
  intro n hn
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      cases n with
      | zero => omega
      | succ k =>
          by_cases hk : k = 0
          · subst k
            have h := congrArg Forma.foglie prec_81b692b9
            simpa [Forma.foglie] using h
          · have hn2 : 2 ≤ k + 1 := by omega
            have hroot := prec_429a7fe2 (k + 1) hn2
            have hc := prec_c50a0ee3 (k + 1) hn2
            have hlt := prec_a8e3230a (k + 1) hn2
            have hleftlt : taglio (k + 1) < k + 1 := hlt
            have hrightlt : k + 1 - taglio (k + 1) < k + 1 := by omega
            have hleftpos : 1 ≤ taglio (k + 1) := hc.1
            have hrightpos : 1 ≤ k + 1 - taglio (k + 1) := hc.2
            have hleft := ih (taglio (k + 1)) hleftlt hleftpos
            have hright := ih (k + 1 - taglio (k + 1)) hrightlt hrightpos
            rw [hroot, Forma.foglie, hleft, hright]
            omega

set_option linter.all false in
/-- Board lemma `c6142c7f` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_c6142c7f :
    ∀ s : Forma → ℕ → ℕ, (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i : ℕ, 9 ≤ n → 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) 3 ≤ s (harding n) 3 := by
  intro s hzero hrec n i hn hi hin
  have hlarge : 5 ≤ i ∨ 5 ≤ n - i := by omega
  have hsplit : s (nodo (harding i) (harding (n - i))) 3 =
      fusione (s (harding i)) (s (harding (n - i))) 2 := by
    simpa using hrec (harding i) (harding (n - i)) 2
  have hleftzero : fusione (s (harding i)) (s (harding (n - i))) 2 = 0 := by
    rcases hlarge with hi5 | hi5
    · have h01 := prec_a9c050a6 s hzero hrec i (by omega)
      have h2 := prec_1e21e4ed s hzero hrec i hi5
      exact prec_4ca002f5
        (s (harding i)) (s (harding (n - i))) h01.1 h01.2 h2
    · have h01 := prec_a9c050a6 s hzero hrec (n - i) (by omega)
      have h2 := prec_1e21e4ed s hzero hrec (n - i) hi5
      calc
        fusione (s (harding i)) (s (harding (n - i))) 2 =
            fusione (s (harding (n - i))) (s (harding i)) 2 :=
              prec_ce5d8be8 _ _ 2
        _ = 0 := prec_4ca002f5
              (s (harding (n - i))) (s (harding i)) h01.1 h01.2 h2
  have hn2 : 2 ≤ n := by omega
  have hhard : harding n = nodo (harding (taglio n)) (harding (n - taglio n)) :=
    prec_429a7fe2 n hn2
  have htpos : 1 ≤ taglio n := by
    by_cases h : n < 4
    · simp [taglio, h]
    · have hp : 0 < 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) := by positivity
      simp only [taglio, if_neg h]
      omega
  have htlt : taglio n < n := prec_a8e3230a n hn2
  have hlargeT : 5 ≤ taglio n ∨ 5 ≤ n - taglio n := by omega
  have hcanonical : s (harding n) 3 =
      fusione (s (harding (taglio n))) (s (harding (n - taglio n))) 2 := by
    rw [hhard]
    simpa using hrec (harding (taglio n)) (harding (n - taglio n)) 2
  have hrightzero : fusione (s (harding (taglio n))) (s (harding (n - taglio n))) 2 = 0 := by
    rcases hlargeT with ht5 | ht5
    · have h01 := prec_a9c050a6 s hzero hrec (taglio n) (by omega)
      have h2 := prec_1e21e4ed s hzero hrec (taglio n) ht5
      exact prec_4ca002f5
        (s (harding (taglio n))) (s (harding (n - taglio n))) h01.1 h01.2 h2
    · have h01 := prec_a9c050a6 s hzero hrec (n - taglio n) (by omega)
      have h2 := prec_1e21e4ed s hzero hrec (n - taglio n) ht5
      calc
        fusione (s (harding (taglio n))) (s (harding (n - taglio n))) 2 =
            fusione (s (harding (n - taglio n))) (s (harding (taglio n))) 2 :=
              prec_ce5d8be8 _ _ 2
        _ = 0 := prec_4ca002f5
              (s (harding (n - taglio n))) (s (harding (taglio n))) h01.1 h01.2 h2
  rw [hsplit, hleftzero, hcanonical, hrightzero]

set_option linter.all false in
/-- Board lemma `7d5a854e` of the run `seg-dr14-lunghe-1h-01` (agente-23). -/
theorem prec_7d5a854e :
    ∀ n : ℕ, 4 ≤ n → taglio n ≤ 2 * (n - taglio n) ∧ n - taglio n ≤ 2 * taglio n := by
  intro n hn
  have hcond : ¬ n < 4 := by omega
  simp only [taglio, if_neg hcond]
  let q : ℕ := (n - 1) / 3
  let p : ℕ := 2 ^ (Nat.log 2 q + 1)
  change p ≤ 2 * (n - p) ∧ n - p ≤ 2 * p
  have hqpos : 0 < q := by
    dsimp [q]
    omega
  have hpow : 2 ^ Nat.log 2 q ≤ q := by
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hqpos)
  have hpowlt : q < p := by
    dsimp [p]
    exact Nat.lt_pow_succ_log_self (by decide : 1 < 2) q
  have hpowle : p ≤ 2 * q := by
    dsimp [p]
    calc
      2 ^ (Nat.log 2 q + 1) = 2 ^ Nat.log 2 q * 2 := by rw [pow_succ]
      _ ≤ q * 2 := Nat.mul_le_mul_right 2 hpow
      _ = 2 * q := Nat.mul_comm q 2
  have hqlo : 3 * q ≤ n - 1 := by
    dsimp [q]
    omega
  have hqhi : n - 1 < 3 * (q + 1) := by
    dsimp [q]
    omega
  have hp_hi : 3 * p ≤ 2 * (n - 1) := by
    have hmul : 3 * p ≤ 3 * (2 * q) := Nat.mul_le_mul_left 3 hpowle
    omega
  have hp_lt : q + 1 ≤ p := Nat.succ_le_iff.mpr hpowlt
  constructor <;> omega

set_option linter.all false in
/-- Board lemma `ef68b4f0` of the run `seg-dr14-lunghe-1h-01` (agente-16). -/
theorem prec_ef68b4f0 :
    ∀ s : Forma → ℕ → ℕ,
      (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
      (∀ A B : Forma, s (nodo A B) 0 = 0) →
      (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
      ∀ n i : ℕ, 1 ≤ i → i < n → n ≤ 8 →
        s (nodo (harding i) (harding (n - i))) 3 ≤ s (harding n) 3 := by
  intro s hleaf hzero hrec n i hi hin hn
  have hroot (a b : ℕ) : s (nodo (harding a) (harding b)) 3 =
      s (harding a) 0 * s (harding b) 2 + 2 * (s (harding a) 1 * s (harding b) 1) +
      2 * (s (harding a) 1 * s (harding b) 2) + s (harding a) 2 * s (harding b) 0 +
      2 * (s (harding a) 2 * s (harding b) 1) + s (harding a) 2 * s (harding b) 2 := by
    calc
      s (nodo (harding a) (harding b)) 3 = fusione (s (harding a)) (s (harding b)) 2 := by simpa using hrec (harding a) (harding b) 2
      _ = _ := prec_848deca5 (s (harding a)) (s (harding b))
  have hrootHard (m : ℕ) (hm : 2 ≤ m) : s (harding m) 3 =
      s (harding (taglio m)) 0 * s (harding (m - taglio m)) 2 + 2 * (s (harding (taglio m)) 1 * s (harding (m - taglio m)) 1) +
      2 * (s (harding (taglio m)) 1 * s (harding (m - taglio m)) 2) + s (harding (taglio m)) 2 * s (harding (m - taglio m)) 0 +
      2 * (s (harding (taglio m)) 2 * s (harding (m - taglio m)) 1) + s (harding (taglio m)) 2 * s (harding (m - taglio m)) 2 := by
    rw [harding_of_two_le hm]
    exact hroot (taglio m) (m - taglio m)
  rcases prec_79b1847c s hleaf hzero hrec with
    ⟨h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42⟩
  have hlarge := prec_898ed59b s hzero hrec
  have hL0 : ∀ k : ℕ, 5 ≤ k → s (harding k) 0 = 0 := fun k hk => (hlarge k hk).1
  have hL1 : ∀ k : ℕ, 5 ≤ k → s (harding k) 1 = 0 := fun k hk => (hlarge k hk).2.1
  have hL2 : ∀ k : ℕ, 5 ≤ k → s (harding k) 2 = 0 := fun k hk => (hlarge k hk).2.2
  have hm : 2 ≤ n := by omega
  rw [hroot i (n - i), hrootHard n hm]
  interval_cases n <;> interval_cases i <;>
    norm_num [taglio, h10, h11, h12, h20, h21, h22, h30, h31, h32, h40, h41, h42, hL0, hL1, hL2]

set_option linter.all false in
/-- Board lemma `aa091577` of the run `seg-dr14-lunghe-1h-01` (agente-12). -/
theorem prec_aa091577 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) 3 ≤ s (harding n) 3 := by
  intro s hleaf hzero hrec n i hi hn
  by_cases hn8 : n ≤ 8
  · exact prec_ef68b4f0 s hleaf hzero hrec n i hi hn hn8
  · have hn9 : 9 ≤ n := by omega
    exact prec_c6142c7f s hzero hrec n i hn9 hi hn

set_option linter.all false in
/-- Board lemma `222ffb63` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_222ffb63 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ T : Forma, ∀ z : ℕ, 2 ^ z < T.foglie → s T z = 0 := by
  intro s hleaf hzero hrec T
  induction T with
  | foglia =>
      intro z hz
      have hp : 0 < 2 ^ z := by positivity
      have hz' : 1 > 2 ^ z := by simpa [Forma.foglie] using hz
      omega
  | nodo A B ihA ihB =>
      intro z hz
      cases z with
      | zero =>
          rw [hzero]
      | succ k =>
          have hbig : 2 ^ (k + 1) < A.foglie + B.foglie := by
            simpa [Forma.foglie] using hz
          rw [hrec A B k]
          unfold fusione
          apply Finset.sum_eq_zero
          intro a ha
          apply Finset.sum_eq_zero
          intro b hb
          by_cases hab : k ≤ a + b
          · have ha_lt : a < k + 1 := Finset.mem_range.mp ha
            have hb_lt : b < k + 1 := Finset.mem_range.mp hb
            by_cases hA : A.foglie > 2 ^ a
            · have hsa := ihA a hA
              simp [hab, hsa]
            · by_cases hB : B.foglie > 2 ^ b
              · have hsb := ihB b hB
                simp [hab, hsb]
              · have hA' : A.foglie ≤ 2 ^ a := by omega
                have hB' : B.foglie ≤ 2 ^ b := by omega
                have hpowA : 2 ^ a ≤ 2 ^ k := by gcongr; omega
                have hpowB : 2 ^ b ≤ 2 ^ k := by gcongr; omega
                have hpow : 2 ^ k + 2 ^ k = 2 ^ (k + 1) := by
                  calc
                    2 ^ k + 2 ^ k = 2 * 2 ^ k := by rw [Nat.two_mul]
                    _ = 2 ^ k * 2 := by rw [Nat.mul_comm]
                    _ = 2 ^ (k + 1) := by rw [pow_succ]
                have hsum : A.foglie + B.foglie ≤ 2 ^ (k + 1) := by
                  calc
                    A.foglie + B.foglie ≤ 2 ^ a + 2 ^ b := Nat.add_le_add hA' hB'
                    _ ≤ 2 ^ k + 2 ^ k := Nat.add_le_add hpowA hpowB
                    _ = 2 ^ (k + 1) := hpow
                omega
          · simp [hab]

set_option linter.all false in
/-- Board lemma `01260b7b` of the run `seg-dr14-lunghe-1h-01` (agente-14). -/
theorem prec_01260b7b :
    ∀ f g : ℕ → ℕ, ∀ z : ℕ, (∀ a : ℕ, a ≤ z → f a = 0) → fusione f g z = 0 := by
  intro f g z hf
  unfold fusione
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  by_cases h : z ≤ a + b
  · have haz : a ≤ z := by
      have := Finset.mem_range.mp ha
      omega
    simp [h, hf a haz]
  · simp [h]

set_option linter.all false in
/-- Board lemma `84f46d83` of the run `seg-dr14-lunghe-1h-01` (agente-13). -/
theorem prec_84f46d83 :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i : ℕ, 1 ≤ i → i < n → c (nodo (harding i) (harding (n - i))) 3 ≤ c (harding n) 3 := by
  dsimp only
  intro n i hi hin
  let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ)
    (fun z => if z = 0 then 1 else 0)
    (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k)
  have hc := prec_78d2b580
  rcases hc with ⟨cleaf, czero, cstep⟩
  exact prec_aa091577 c cleaf czero cstep n i hi hin

set_option linter.all false in
/-- Board lemma `cdfbc77e` of the run `seg-dr14-lunghe-1h-01` (agente-24). -/
theorem prec_cdfbc77e :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ A B z, s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ n i z : ℕ, 1 ≤ i → i < n → 2 ^ z < n → s (nodo (harding i) (harding (n - i))) z = 0 ∧ s (harding n) z = 0 := by
  intro s hleaf hzero hrec n i z hi hin hpow
  have hni : 1 ≤ n - i := by omega
  have hsplitLeaves : (nodo (harding i) (harding (n - i))).foglie = n := by
    simp [Forma.foglie,
      prec_99b7d7ae i hi,
      prec_99b7d7ae (n - i) hni]
    omega
  have hhardLeaves : (harding n).foglie = n :=
    prec_99b7d7ae n (by omega)
  constructor
  · exact prec_222ffb63 s hleaf hzero hrec
      (nodo (harding i) (harding (n - i))) z (by simpa [hsplitLeaves] using hpow)
  · exact prec_222ffb63 s hleaf hzero hrec
      (harding n) z (by simpa [hhardLeaves] using hpow)

set_option linter.all false in
/-- Board lemma `5e320c1c` of the run `seg-dr14-lunghe-1h-01` (agente-13). -/
theorem prec_5e320c1c :
    (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i : ℕ, 1 ≤ i → i < n → c (nodo (harding i) (harding (n - i))) 3 ≤ c (harding n) 3) → (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → 4 ≤ z → z < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) → (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun A B f g z => match z with | 0 => 0 | k + 1 => fusione f g k); ∀ n i z : ℕ, 1 ≤ i → i < n → 3 ≤ z → z < n → c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) := by
  dsimp only
  intro h3 h4 n i z hi hin hz hzn
  by_cases hz3 : z = 3
  · subst z
    exact h3 n i hi hin
  · have hz4 : 4 ≤ z := by omega
    exact h4 n i z hi hin hz4 hzn

set_option linter.all false in
/-- Board lemma `f22f51be` of the run `seg-dr14-lunghe-1h-01` (agente-07). -/
theorem prec_f22f51be :
    ∀ f g : ℕ → ℕ, fusione f g 2 = f 0 * g 2 + 2 * f 1 * g 1 + 2 * f 1 * g 2 + f 2 * g 0 + 2 * f 2 * g 1 + f 2 * g 2 := by
  intro f g
  norm_num [fusione, Finset.sum_range_succ]
  ring

set_option linter.all false in
/-- Board lemma `59824cc8` of the run `seg-dr14-lunghe-1h-01` (agente-11). -/
theorem prec_59824cc8 :
    ∀ f g : ℕ → ℕ, fusione f g 3 = f 0 * g 3 + 3 * (f 1 * g 2) + 3 * (f 1 * g 3) + 3 * (f 2 * g 1) + 6 * (f 2 * g 2) + 3 * (f 2 * g 3) + f 3 * g 0 + 3 * (f 3 * g 1) + 3 * (f 3 * g 2) + f 3 * g 3 := by
  intro f g
  simp [fusione, Finset.sum_range_succ]
  ring

/-- Assembly of the carried-over lemmas: the theorem of this file follows from the slice
`4 ≤ z < n` of the canonical profile `c`. This slice is the only missing piece. -/
theorem dr14_riduzione :
    (let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0)
        (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k);
      ∀ n i z : ℕ, 1 ≤ i → i < n → 4 ≤ z → z < n →
        c (nodo (harding i) (harding (n - i))) z ≤ c (harding n) z) →
    ∀ s : Forma → ℕ → ℕ,
      (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
      (∀ A B : Forma, s (nodo A B) 0 = 0) →
      (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
      ∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z :=
  fun h => prec_2a942025 prec_fa51058b
    (prec_740ccc83 prec_772b91d1 (prec_77225e62 (prec_5e320c1c prec_84f46d83 h)))

set_option linter.all false in
/-- Board lemma `fc29ecb1` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_fc29ecb1 :
    ∀ f g : ℕ → ℕ, ∀ a b z : ℕ, (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → a + b < z → fusione f g z = 0 := by
  intro f g a b z hf hg hab
  unfold fusione
  apply Finset.sum_eq_zero
  intro x hx
  apply Finset.sum_eq_zero
  intro y hy
  by_cases hxy : z ≤ x + y
  · have hbig : a < x ∨ b < y := by omega
    rcases hbig with hax | hby
    · simp [hxy, hf x hax]
    · simp [hxy, hg y hby]
  · simp [hxy]

set_option linter.all false in
/-- Board lemma `5997919e` of the run `seg-dr14-continua-01` (agente-15). -/
theorem prec_5997919e :
    ∀ (z : ℕ) (U V : Finset (Fin z)), U ∪ V = Finset.univ → V = (Finset.univ \ U) ∪ (U ∩ V) := by
  intro z U V h
  ext x
  simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and,
    Finset.mem_inter]
  constructor
  · intro hxV
    by_cases hxU : x ∈ U
    · exact Or.inr ⟨hxU, hxV⟩
    · exact Or.inl hxU
  · intro hx
    rcases hx with hxnotU | ⟨_, hxV⟩
    · have hxall : x ∈ U ∪ V := by rw [h]; simp
      rcases Finset.mem_union.mp hxall with hxU | hxV
      · exact (hxnotU hxU).elim
      · exact hxV
    · exact hxV

set_option linter.all false in
/-- Board lemma `cd51bf5a` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_cd51bf5a :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); ∀ T : Forma, ∀ z : ℕ, m T < z → c T z = 0 := by
  intro c m T
  induction T with
  | foglia =>
      intro z hz
      change (if z = 0 then 1 else 0) = 0
      have hz0 : z ≠ 0 := by
        change 0 < z at hz
        omega
      simp [hz0]
  | nodo A B ihA ihB =>
      intro z hz
      cases z with
      | zero => omega
      | succ z =>
          have hab : m A + m B < z := by
            change m A + m B + 1 < z + 1 at hz
            omega
          change fusione (c A) (c B) z = 0
          exact prec_fc29ecb1 (c A) (c B) (m A) (m B) z (fun x hx => ihA x hx) (fun y hy => ihB y hy) hab

set_option linter.all false in
/-- Board lemma `9e980841` of the run `seg-dr14-continua-01` (agente-15). -/
theorem prec_9e980841 :
    ∀ (z : ℕ) (U W : Finset (Fin z)), W ⊆ U → U ∪ ((Finset.univ \ U) ∪ W) = Finset.univ ∧ U ∩ ((Finset.univ \ U) ∪ W) = W := by
  intro z U W hWU
  constructor
  · ext x
    simp only [Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ, true_and]
    tauto
  · ext x
    simp only [Finset.mem_inter, Finset.mem_union, Finset.mem_sdiff, Finset.mem_univ,
      true_and]
    constructor
    · intro hx
      rcases hx with ⟨hxU, hxrest⟩
      rcases hxrest with hnotU | hxW
      · exact (hnotU hxU).elim
      · exact hxW
    · intro hxW
      exact ⟨hWU hxW, Or.inr hxW⟩

set_option linter.all false in
/-- Board lemma `7a9745a1` of the run `seg-dr14-continua-01` (agente-24). -/
theorem prec_7a9745a1 :
    ∀ n : ℕ, 1 < n → harding n = nodo (harding (taglio n)) (harding (n - taglio n)) := by
  intro n hn
  rw [harding]
  simp [hn]

set_option linter.all false in
/-- Board lemma `08961a70` of the run `seg-dr14-continua-01` (agente-21). -/
theorem prec_08961a70 :
    ∀ f g : ℕ → ℕ, ∀ k : ℕ, (∀ a : ℕ, a ≤ k → f a = 0) → fusione f g k = 0 := by
  intro f g k hf
  unfold fusione
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hfa : f a = 0 := hf a (by simpa using ha)
  simp [hfa]

set_option linter.all false in
/-- Board lemma `d03396a2` of the run `seg-dr14-continua-01` (agente-07). -/
theorem prec_d03396a2 :
    ∀ z : ℕ, ∀ U V : Finset (Fin z), U ∪ V = Finset.univ → U.card + V.card = z + (U ∩ V).card := by
  intro z U V h
  have hcard := Finset.card_union_add_card_inter U V
  rw [h] at hcard
  simpa using hcard.symm

set_option linter.all false in
/-- Board lemma `64985bfe` of the run `seg-dr14-continua-01` (agente-17). -/
theorem prec_64985bfe :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); ∀ T : Forma, ∀ z : ℕ, m T < z → c T z = 0 := by
  let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k)
  let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1)
  change ∀ T : Forma, ∀ z : ℕ, m T < z → c T z = 0
  intro T
  induction T with
  | foglia =>
      intro z hz
      have hz0 : z ≠ 0 := by omega
      simp [c, hz0]
  | nodo A B ihA ihB =>
      intro z hz
      cases z with
      | zero => simp [m] at hz
      | succ k =>
          have hk : m A + m B < k := by
            simp [m] at hz
            omega
          simpa [c] using
            (prec_fc29ecb1 (c A) (c B) (m A) (m B) k ihA ihB hk)

set_option linter.all false in
/-- Board lemma `c964d170` of the run `seg-dr14-continua-01` (agente-21). -/
theorem prec_c964d170 :
    ∀ f g : ℕ → ℕ, ∀ k : ℕ, (∀ b : ℕ, b ≤ k → g b = 0) → fusione f g k = 0 := by
  intro f g k hg
  unfold fusione
  apply Finset.sum_eq_zero
  intro a ha
  apply Finset.sum_eq_zero
  intro b hb
  have hgb : g b = 0 := hg b (by simpa using hb)
  simp [hgb]

set_option linter.all false in
/-- Board lemma `527b2ac5` of the run `seg-dr14-continua-01` (agente-04). -/
theorem prec_527b2ac5 :
    ∀ n : ℕ, 2 ≤ n → harding n = nodo (harding (taglio n)) (harding (n - taglio n)) := by
  intro n hn
  rw [harding]
  simp [hn]
  omega

set_option linter.all false in
/-- Board lemma `ae45efa5` of the run `seg-dr14-continua-01` (agente-11). -/
theorem prec_ae45efa5 :
    ∀ (α : Type) [DecidableEq α] (s : Finset α) (k : ℕ), (s.powersetCard k).card = Nat.choose s.card k := by
  intro α _ s k
  simpa using Finset.card_powersetCard k s

set_option linter.all false in
/-- Board lemma `628aceae` of the run `seg-dr14-continua-01` (agente-21). -/
theorem prec_628aceae :
    ∀ (c : Forma → ℕ → ℕ) (height : Forma → ℕ), (∀ A B : Forma, c (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), c (nodo A B) (z + 1) = fusione (c A) (c B) z) → height foglia = 0 → (∀ A B : Forma, height (nodo A B) = max (height A) (height B) + 1) → ∀ T : Forma, ∀ z : ℕ, z < height T → c T z = 0 := by
  intro c height hzero hsucc hleafHeight hnodeHeight T z hz
  induction T generalizing z with
  | foglia =>
      rw [hleafHeight] at hz
      omega
  | nodo A B ihA ihB =>
      have hz' := hz
      rw [hnodeHeight A B] at hz'
      have hzmax : z ≤ max (height A) (height B) := by omega
      by_cases hAB : height A ≤ height B
      · have hzB : z ≤ height B := by simpa [max_eq_right hAB] using hzmax
        cases z with
        | zero => exact hzero A B
        | succ k =>
            have hkB : k < height B := by omega
            rw [hsucc A B k]
            exact prec_c964d170 (c A) (c B) k
              (by
                intro b hb
                exact ihB b (by omega))
      · have hBA : height B ≤ height A := by omega
        have hzA : z ≤ height A := by simpa [max_eq_left hBA] using hzmax
        cases z with
        | zero => exact hzero A B
        | succ k =>
            have hkA : k < height A := by omega
            rw [hsucc A B k]
            exact prec_08961a70 (c A) (c B) k
              (by
                intro a ha
                exact ihA a (by omega))

set_option linter.all false in
/-- Board lemma `a06fc7e6` of the run `seg-dr14-continua-01` (agente-07). -/
theorem prec_a06fc7e6 :
    ∀ z a b : ℕ, ((coperture z).filter (fun p : Finset (Fin z) × Finset (Fin z) => p.1.card = a ∧ p.2.card = b)).card = Fintype.card {p : Finset (Fin z) × Finset (Fin z) // p.1 ∪ p.2 = Finset.univ ∧ p.1.card = a ∧ p.2.card = b} := by
  classical
  intro z a b
  let P : Finset (Fin z) × Finset (Fin z) → Prop := fun p => p.1 ∪ p.2 = Finset.univ ∧ p.1.card = a ∧ p.2.card = b
  let s : Finset (Finset (Fin z) × Finset (Fin z)) := (coperture z).filter (fun p => p.1.card = a ∧ p.2.card = b)
  have e : {p : Finset (Fin z) × Finset (Fin z) // p ∈ s} ≃ {p : Finset (Fin z) × Finset (Fin z) // P p} := {
    toFun := fun p => ⟨p.1, by
      have hp := p.2
      simp [s, coperture, P, Finset.mem_filter] at hp ⊢
      exact hp⟩
    invFun := fun p => ⟨p.1, by
      have hp := p.2
      simp [s, coperture, P, Finset.mem_filter] at hp ⊢
      exact hp⟩
    left_inv := by intro p; apply Subtype.ext; rfl
    right_inv := by intro p; apply Subtype.ext; rfl }
  calc
    s.card = Fintype.card {p : Finset (Fin z) × Finset (Fin z) // p ∈ s} := by simp
    _ = Fintype.card {p : Finset (Fin z) × Finset (Fin z) // P p} := Fintype.card_congr e
    _ = Fintype.card {p : Finset (Fin z) × Finset (Fin z) // p.1 ∪ p.2 = Finset.univ ∧ p.1.card = a ∧ p.2.card = b} := by rfl

set_option linter.all false in
/-- Board lemma `09c42fa5` of the run `seg-dr14-continua-01` (agente-01). -/
theorem prec_09c42fa5 :
    ∀ n : ℕ, harding n = foglia ↔ n ≤ 1 := by
  intro n
  constructor
  · intro hn
    rw [harding.eq_1 n] at hn
    by_cases h : n ≤ 1
    · exact h
    · simp only [dif_neg h] at hn
      cases hn
  · intro hn
    rw [harding.eq_1 n]
    simp only [dif_pos hn]

set_option linter.all false in
/-- Board lemma `8dc41c77` of the run `seg-dr14-continua-01` (agente-04). -/
theorem prec_8dc41c77 :
    ∀ n : ℕ, 2 ≤ n → 1 ≤ taglio n ∧ 1 ≤ n - taglio n := by
  intro n hn
  by_cases hlt : n < 4
  · constructor <;> simp [taglio, hlt] <;> omega
  · have hn4 : 4 ≤ n := by omega
    have h3 : 3 ≤ n - 1 := by omega
    have hx : 0 < (n - 1) / 3 := Nat.div_pos h3 (by norm_num)
    have hp : 2 ^ Nat.log 2 ((n - 1) / 3) ≤ (n - 1) / 3 :=
      Nat.pow_log_le_self 2 (Nat.ne_of_gt hx)
    have hdiv : ((n - 1) / 3) * 3 ≤ n - 1 := by
      simpa [Nat.mul_comm] using Nat.div_mul_le_self (n - 1) 3
    have hpow : 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) < n := by
      calc
        2 ^ (Nat.log 2 ((n - 1) / 3) + 1) = 2 ^ Nat.log 2 ((n - 1) / 3) * 2 := by rw [pow_succ]
        _ ≤ ((n - 1) / 3) * 2 := Nat.mul_le_mul_right 2 hp
        _ < n := by omega
    constructor
    · have hpos : 0 < 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) := pow_pos (by norm_num) _
      simpa [taglio, hlt] using (show 1 ≤ 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) by omega)
    · have hsub : 1 ≤ n - 2 ^ (Nat.log 2 ((n - 1) / 3) + 1) := by omega
      simpa [taglio, hlt] using hsub

set_option linter.all false in
/-- Board lemma `a5176280` of the run `seg-dr14-continua-01` (agente-03). -/
theorem prec_a5176280 :
    ∀ (z : ℕ) (U : Finset (Fin z)) (b : ℕ), z ≤ U.card + b → Fintype.card {V : Finset (Fin z) // U ∪ V = Finset.univ ∧ V.card = b} = Nat.choose U.card (U.card + b - z) := by
  intro z U b hz
  classical
  let k : ℕ := U.card + b - z
  let X : Type := {V : Finset (Fin z) // U ∪ V = Finset.univ ∧ V.card = b}
  let Y : Type := {W : Finset (Fin z) // W ⊆ U ∧ W.card = k}
  let E : X ≃ Y := {
    toFun := fun V => ⟨U ∩ V.1, Finset.inter_subset_left, by
      have hs := prec_d03396a2 z U V.1 V.2.1
      rw [V.2.2] at hs
      dsimp [k]
      omega⟩
    invFun := fun W => ⟨(Finset.univ \ U) ∪ W.1, by
      have hdec := prec_9e980841 z U W.1 W.2.1
      have hs := prec_d03396a2 z U ((Finset.univ \ U) ∪ W.1) hdec.1
      rw [hdec.2, W.2.2] at hs
      dsimp [k] at hs
      constructor
      · exact hdec.1
      · omega⟩
    left_inv := by
      intro V
      apply Subtype.ext
      exact (prec_5997919e z U V.1 V.2.1).symm
    right_inv := by
      intro W
      apply Subtype.ext
      exact (prec_9e980841 z U W.1 W.2.1).2 }
  have E2 : Y ≃ {W : Finset (Fin z) // W ∈ U.powersetCard k} := {
    toFun := fun W => ⟨W.1, Finset.mem_powersetCard.mpr W.2⟩
    invFun := fun W => ⟨W.1, Finset.mem_powersetCard.mp W.2⟩
    left_inv := by intro W; apply Subtype.ext; rfl
    right_inv := by intro W; apply Subtype.ext; rfl }
  have hY : Fintype.card Y = Nat.choose U.card k := by
    calc
      Fintype.card Y = Fintype.card {W : Finset (Fin z) // W ∈ U.powersetCard k} := Fintype.card_congr E2
      _ = (U.powersetCard k).card := by
        exact Fintype.card_coe (U.powersetCard k)
      _ = Nat.choose U.card k := prec_ae45efa5 (Fin z) U k
  calc
    Fintype.card X = Fintype.card Y := Fintype.card_congr E
    _ = Nat.choose U.card k := hY

set_option linter.all false in
/-- Board lemma `c803cb81` of the run `seg-dr14-continua-01` (agente-23). -/
theorem prec_c803cb81 :
    (∀ z a b : ℕ, ((coperture z).filter (fun p : Finset (Fin z) × Finset (Fin z) => p.1.card = a ∧ p.2.card = b)).card = if z ≤ a + b then Nat.choose z a * Nat.choose a (a + b - z) else 0) → ((∀ z a b : ℕ, ((coperture z).filter (fun p : Finset (Fin z) × Finset (Fin z) => p.1.card = a ∧ p.2.card = b)).card = if z ≤ a + b then Nat.choose z a * Nat.choose a (a + b - z) else 0) → ∀ f g : ℕ → ℕ, ∀ z : ℕ, (∑ p ∈ coperture z, f p.1.card * g p.2.card) = ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z + 1), (if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0)) → (∀ f g : ℕ → ℕ, ∀ z : ℕ, fusione f g z = ∑ p ∈ coperture z, f p.1.card * g p.2.card) := by
  intro hcard hsplit f g z
  simpa [fusione] using (hsplit hcard f g z).symm

set_option linter.all false in
/-- Board lemma `d0386340` of the run `seg-dr14-continua-01` (agente-02). -/
theorem prec_d0386340 :
    (∀ n : ℕ, 2 ≤ n → 1 ≤ taglio n ∧ 1 ≤ n - taglio n) → (let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); ∀ n : ℕ, m (harding n) = n - 1) := by
  intro hsplit m n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      by_cases hsmall : n ≤ 1
      · have hleaf : harding n = foglia :=
          (prec_09c42fa5 n).2 hsmall
        rw [hleaf]
        rcases (show n = 0 ∨ n = 1 by omega) with hn0 | hn1
        · subst n
          simp [m]
        · subst n
          simp [m]
      · have hn : 2 ≤ n := by omega
        rw [prec_527b2ac5 n hn]
        have hcuts := hsplit n hn
        have hleft : taglio n < n := by omega
        have hright : n - taglio n < n := by omega
        have hA := ih (taglio n) hleft
        have hB := ih (n - taglio n) hright
        change m (harding (taglio n)) + m (harding (n - taglio n)) + 1 = n - 1
        rw [hA, hB]
        omega

set_option linter.all false in
/-- Board lemma `ae25a9b9` of the run `seg-dr14-continua-01` (agente-17). -/
theorem prec_ae25a9b9 :
    let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); ∀ n : ℕ, m (harding n) = n - 1 := by
  exact prec_d0386340 prec_8dc41c77

set_option linter.all false in
/-- Board lemma `7c5caea5` of the run `seg-dr14-continua-01` (agente-20). -/
theorem prec_7c5caea5 :
    (∀ z a b : ℕ, ((coperture z).filter (fun p : Finset (Fin z) × Finset (Fin z) => p.1.card = a ∧ p.2.card = b)).card = if z ≤ a + b then Nat.choose z a * Nat.choose a (a + b - z) else 0) → ∀ f g : ℕ → ℕ, ∀ z : ℕ, (∑ p ∈ coperture z, f p.1.card * g p.2.card) = ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z + 1), (if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0) := by
  intro hcount f g z
  let A : Finset ℕ := Finset.range (z + 1)
  have hbound (p : Finset (Fin z) × Finset (Fin z)) (hp : p ∈ coperture z) :
      p.1.card ∈ A ∧ p.2.card ∈ A := by
    constructor
    · simp only [A, Finset.mem_range]
      have hle : p.1.card ≤ z := by
        calc
          p.1.card ≤ Fintype.card (Fin z) := Finset.card_le_univ _
          _ = z := by simp
      exact Nat.lt_succ_of_le hle
    · simp only [A, Finset.mem_range]
      have hle : p.2.card ≤ z := by
        calc
          p.2.card ≤ Fintype.card (Fin z) := Finset.card_le_univ _
          _ = z := by simp
      exact Nat.lt_succ_of_le hle
  have hpoint (p : Finset (Fin z) × Finset (Fin z)) (hp : p ∈ coperture z) :
      (∑ a ∈ A, ∑ b ∈ A,
        if p.1.card = a ∧ p.2.card = b then f a * g b else 0) =
        f p.1.card * g p.2.card := by
    rcases hbound p hp with ⟨ha, hb⟩
    calc
      (∑ a ∈ A, ∑ b ∈ A,
        if p.1.card = a ∧ p.2.card = b then f a * g b else 0) =
        ∑ a ∈ A, (if p.1.card = a then f a * g p.2.card else 0) := by
          apply Finset.sum_congr rfl
          intro a ha'
          by_cases h : p.1.card = a
          · simp [h, hb]
          · simp [h]
      _ = f p.1.card * g p.2.card := by simp [ha]
  calc
    (∑ p ∈ coperture z, f p.1.card * g p.2.card) =
        ∑ p ∈ coperture z, ∑ a ∈ A, ∑ b ∈ A,
          if p.1.card = a ∧ p.2.card = b then f a * g b else 0 := by
      apply Finset.sum_congr rfl
      intro p hp
      exact (hpoint p hp).symm
    _ = ∑ a ∈ A, ∑ p ∈ coperture z, ∑ b ∈ A,
          if p.1.card = a ∧ p.2.card = b then f a * g b else 0 := by
      exact Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A, ∑ p ∈ coperture z,
          if p.1.card = a ∧ p.2.card = b then f a * g b else 0 := by
      apply Finset.sum_congr rfl
      intro a ha
      exact Finset.sum_comm
    _ = ∑ a ∈ A, ∑ b ∈ A,
          ((coperture z).filter (fun p => p.1.card = a ∧ p.2.card = b)).card *
            (f a * g b) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      calc
        (∑ p ∈ coperture z,
          if p.1.card = a ∧ p.2.card = b then f a * g b else 0) =
          ∑ p ∈ (coperture z).filter (fun p => p.1.card = a ∧ p.2.card = b), f a * g b := by
            rw [← Finset.sum_filter]
        _ = ((coperture z).filter (fun p => p.1.card = a ∧ p.2.card = b)).card *
              (f a * g b) := by simp
    _ = ∑ a ∈ A, ∑ b ∈ A,
          (if z ≤ a + b then f a * g b *
            (Nat.choose z a * Nat.choose a (a + b - z)) else 0) := by
      apply Finset.sum_congr rfl
      intro a ha
      apply Finset.sum_congr rfl
      intro b hb
      rw [hcount z a b]
      by_cases h : z ≤ a + b
      · simp [h]
        ring
      · simp [h]

set_option linter.all false in
/-- Board lemma `26f176b8` of the run `seg-dr14-continua-01` (agente-15). -/
theorem prec_26f176b8 :
    ∀ z a b : ℕ, ((coperture z).filter (fun p : Finset (Fin z) × Finset (Fin z) => p.1.card = a ∧ p.2.card = b)).card = if z ≤ a + b then Nat.choose z a * Nat.choose a (a + b - z) else 0 := by
  classical
  intro z a b
  let X : Type := {p : Finset (Fin z) × Finset (Fin z) // p.1 ∪ p.2 = Finset.univ ∧ p.1.card = a ∧ p.2.card = b}
  let A : Type := {U : Finset (Fin z) // U.card = a}
  let Y : Type := Σ U : A, {V : Finset (Fin z) // U.1 ∪ V = Finset.univ ∧ V.card = b}
  have e : X ≃ Y := {
    toFun := fun p => ⟨⟨p.1.1, p.2.2.1⟩, ⟨p.1.2, p.2.1, p.2.2.2⟩⟩
    invFun := fun q => ⟨(q.1.1, q.2.1), ⟨q.2.2.1, q.1.2, q.2.2.2⟩⟩
    left_inv := by intro p; apply Subtype.ext; rfl
    right_inv := by intro q; cases q; rfl }
  have hsub :
      ((coperture z).filter (fun p : Finset (Fin z) × Finset (Fin z) => p.1.card = a ∧ p.2.card = b)).card = Fintype.card X :=
    prec_a06fc7e6 z a b
  by_cases h : z ≤ a + b
  · have hA : Fintype.card A = Nat.choose z a := by
      let P : Finset (Finset (Fin z)) := (Finset.univ : Finset (Fin z)).powersetCard a
      have eA : A ≃ {U : Finset (Fin z) // U ∈ P} := {
        toFun := fun U => ⟨U.1, by
          apply Finset.mem_powersetCard.mpr
          exact ⟨Finset.subset_univ _, U.2⟩⟩
        invFun := fun U => ⟨U.1, (Finset.mem_powersetCard.mp U.2).2⟩
        left_inv := by intro U; apply Subtype.ext; rfl
        right_inv := by intro U; apply Subtype.ext; rfl }
      calc
        Fintype.card A = Fintype.card {U : Finset (Fin z) // U ∈ P} := Fintype.card_congr eA
        _ = P.card := by
          change Fintype.card {U : Finset (Fin z) // U ∈ P} = P.card
          exact Fintype.card_coe P
        _ = Nat.choose z a := by
          change ((Finset.univ : Finset (Fin z)).powersetCard a).card = Nat.choose z a
          simpa using prec_ae45efa5 (Fin z) (Finset.univ : Finset (Fin z)) a
    have hfiber : ∀ U : A,
        Fintype.card {V : Finset (Fin z) // U.1 ∪ V = Finset.univ ∧ V.card = b} = Nat.choose a (a + b - z) := by
      intro U
      have hU : z ≤ U.1.card + b := by rw [U.2]; exact h
      have hfix := prec_a5176280 z U.1 b hU
      simpa [U.2] using hfix
    have hsigma : Fintype.card X = Nat.choose z a * Nat.choose a (a + b - z) := by
      calc
        Fintype.card X = Fintype.card Y := Fintype.card_congr e
        _ = ∑ U : A, Fintype.card {V : Finset (Fin z) // U.1 ∪ V = Finset.univ ∧ V.card = b} := by
          simp [Y]
        _ = ∑ _U : A, Nat.choose a (a + b - z) := by
          apply Finset.sum_congr rfl
          intro U hU
          exact hfiber U
        _ = Fintype.card A * Nat.choose a (a + b - z) := by simp
        _ = Nat.choose z a * Nat.choose a (a + b - z) := by rw [hA]
    rw [hsub, hsigma]
    simp [h]
  · have hX : IsEmpty X := ⟨fun p => by
      have hc := prec_d03396a2 z p.1.1 p.1.2 p.2.1
      have hab : z ≤ a + b := by omega
      exact h hab⟩
    have hcard : Fintype.card X = 0 := Fintype.card_eq_zero_iff.mpr hX
    rw [hsub, hcard]
    simp [h]

set_option linter.all false in
/-- Board lemma `79dc12f4` of the run `seg-dr14-continua-01` (agente-20). -/
theorem prec_79dc12f4 :
    ∀ f g : ℕ → ℕ, ∀ z : ℕ, fusione f g z = ∑ p ∈ coperture z, f p.1.card * g p.2.card := by
  intro f g z
  exact prec_c803cb81
    prec_26f176b8
    (fun h => prec_7c5caea5 h)
    f g z

set_option linter.all false in
/-- Board lemma `084f9c4e` of the run `seg-dr14-continua-01` (agente-06). -/
theorem prec_084f9c4e :
    ∀ f g : ℕ → ℕ, ∀ m n : ℕ, (∀ a : ℕ, m < a → f a = 0) → (∀ b : ℕ, n < b → g b = 0) → fusione f g (m + n) = f m * g n * Nat.choose (m + n) m := by
  intro f g m n hf hg
  classical
  unfold fusione
  rw [Finset.sum_eq_single m]
  · rw [Finset.sum_eq_single n]
    · simp
    · intro b hb hbn
      by_cases hgt : n < b
      · simp [hg b hgt]
      · have hble : b ≤ n := Nat.le_of_not_gt hgt
        have hblt : b < n := by omega
        have hbad : ¬ m + n ≤ m + b := by omega
        simp [hbad]
    · intro hnot
      have hnmem : n ∈ Finset.range (m + n + 1) := by
        simp only [Finset.mem_range]
        omega
      exact (hnot hnmem).elim
  · intro a ha hne
    apply Finset.sum_eq_zero
    intro b hb
    by_cases hgt : n < b
    · simp [hg b hgt]
    · have hble : b ≤ n := Nat.le_of_not_gt hgt
      by_cases hgt' : m < a
      · simp [hf a hgt']
      · have hale : a ≤ m := Nat.le_of_not_gt hgt'
        have halt : a < m := by omega
        have hbad : ¬ m + n ≤ a + b := by omega
        simp [hbad]
  · intro hnot
    have hmmem : m ∈ Finset.range (m + n + 1) := by
      simp only [Finset.mem_range]
      omega
    exact (hnot hmmem).elim

set_option linter.all false in
/-- Board lemma `7d24b190` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_7d24b190 :
    ∀ f g : ℕ → ℕ, ∀ a b : ℕ, (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → fusione f g (a + b) = Nat.choose (a + b) a * f a * g b := by
  intro f g a b hf hg
  let z := a + b
  let K : ℕ → ℕ → ℕ := fun x y =>
    if z ≤ x + y then f x * g y * (Nat.choose z x * Nat.choose x (x + y - z)) else 0
  have hmemA : a ∈ Finset.range (z + 1) := by simp [z]
  have hmemB : b ∈ Finset.range (z + 1) := by simp [z]
  have hinner : (∑ y ∈ Finset.range (z + 1), K a y) = K a b := by
    apply Finset.sum_eq_single b
    · intro y hy hyne
      by_cases hyb : y ≤ b
      · have hyb' : y < b := by omega
        have hfalse : ¬ z ≤ a + y := by simp [z]; omega
        simp [K, hfalse]
      · have hby : b < y := by omega
        simp [K, hg y hby]
    · intro hnot
      exact False.elim (hnot hmemB)
  have houter : (∑ x ∈ Finset.range (z + 1), (∑ y ∈ Finset.range (z + 1), K x y)) =
      (∑ y ∈ Finset.range (z + 1), K a y) := by
    apply Finset.sum_eq_single a
    · intro x hx hne
      by_cases hax : a < x
      · simp [K, hf x hax]
      · have hxa : x < a := by omega
        apply Finset.sum_eq_zero
        intro y hy
        by_cases hyb : y ≤ b
        · have hfalse : ¬ z ≤ x + y := by simp [z]; omega
          simp [K, hfalse]
        · have hby : b < y := by omega
          simp [K, hg y hby]
    · intro hnot
      exact False.elim (hnot hmemA)
  have hdouble :
      (∑ x ∈ Finset.range (z + 1), ∑ y ∈ Finset.range (z + 1),
        (if z ≤ x + y then f x * g y * (Nat.choose z x * Nat.choose x (x + y - z)) else 0)) =
      Nat.choose z a * f a * g b := by
    calc
      (∑ x ∈ Finset.range (z + 1), ∑ y ∈ Finset.range (z + 1),
        (if z ≤ x + y then f x * g y * (Nat.choose z x * Nat.choose x (x + y - z)) else 0))
          = ∑ x ∈ Finset.range (z + 1), ∑ y ∈ Finset.range (z + 1), K x y := by rfl
      _ = ∑ y ∈ Finset.range (z + 1), K a y := houter
      _ = K a b := hinner
      _ = Nat.choose z a * f a * g b := by
        simp [K, z, Nat.choose_zero_right]
        ring
  calc
    fusione f g z = ∑ p ∈ coperture z, f p.1.card * g p.2.card :=
      prec_79dc12f4 f g z
    _ = ∑ x ∈ Finset.range (z + 1), ∑ y ∈ Finset.range (z + 1),
        (if z ≤ x + y then f x * g y * (Nat.choose z x * Nat.choose x (x + y - z)) else 0) :=
      prec_7c5caea5
        (prec_26f176b8) f g z
    _ = Nat.choose z a * f a * g b := hdouble
    _ = Nat.choose (a + b) a * f a * g b := by rfl

set_option linter.all false in
/-- Board lemma `dbdad50b` of the run `seg-dr14-continua-01` (agente-23). -/
theorem prec_dbdad50b :
    ∀ f g : ℕ → ℕ, ∀ z : ℕ, fusione f g z = ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z + 1), (if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0) := by
  have hcard := prec_26f176b8
  have hreg := prec_7c5caea5 hcard
  intro f g z
  calc
    fusione f g z = ∑ p ∈ coperture z, f p.1.card * g p.2.card :=
      prec_79dc12f4 f g z
    _ = ∑ a ∈ Finset.range (z + 1), ∑ b ∈ Finset.range (z + 1),
        (if z ≤ a + b then f a * g b * (Nat.choose z a * Nat.choose a (a + b - z)) else 0) :=
      hreg f g z

set_option linter.all false in
/-- Board lemma `91788abb` of the run `seg-dr14-continua-01` (agente-03). -/
theorem prec_91788abb :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ T : Forma, c T (m T) * hook T = (m T).factorial := by
  intro c m hook T
  induction T with
  | foglia => simp [c, m, hook]
  | nodo A B ihA ihB =>
      change fusione (c A) (c B) (m A + m B) *
          ((m A + m B + 1) * hook A * hook B) =
        (m A + m B + 1).factorial
      have htop : fusione (c A) (c B) (m A + m B) =
          c A (m A) * c B (m B) * Nat.choose (m A + m B) (m A) := by
        apply prec_084f9c4e
        · intro a ha
          exact prec_64985bfe A a ha
        · intro b hb
          exact prec_64985bfe B b hb
      rw [htop]
      have hchoose : Nat.choose (m A + m B) (m A) * (m A).factorial * (m B).factorial =
          (m A + m B).factorial := by
        simpa [Nat.add_sub_cancel_left] using
          (Nat.choose_mul_factorial_mul_factorial (show m A ≤ m A + m B by omega))
      calc
        (c A (m A) * c B (m B) * Nat.choose (m A + m B) (m A)) *
              ((m A + m B + 1) * hook A * hook B) =
            (c A (m A) * hook A) * (c B (m B) * hook B) *
              (Nat.choose (m A + m B) (m A) * (m A + m B + 1)) := by ring
        _ = (m A).factorial * (m B).factorial *
              (Nat.choose (m A + m B) (m A) * (m A + m B + 1)) := by rw [ihA, ihB]
        _ = (m A + m B + 1).factorial := by
              rw [Nat.factorial_succ]
              rw [← hchoose]
              ring

set_option linter.all false in
/-- Board lemma `a63fb346` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_a63fb346 :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); ∀ A B : Forma, c (nodo A B) (m A + m B + 1) = Nat.choose (m A + m B) (m A) * c A (m A) * c B (m B) := by
  intro c m A B
  have hfa : ∀ x : ℕ, m A < x → c A x = 0 := by
    intro x hx
    exact prec_cd51bf5a A x hx
  have hfb : ∀ y : ℕ, m B < y → c B y = 0 := by
    intro y hy
    exact prec_cd51bf5a B y hy
  have hrec : c (nodo A B) (m A + m B + 1) = fusione (c A) (c B) (m A + m B) := rfl
  rw [hrec]
  exact prec_7d24b190 (c A) (c B) (m A) (m B) hfa hfb

set_option linter.all false in
/-- Board lemma `a536255d` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_a536255d :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); ∀ n i : ℕ, 1 ≤ i → i < n → c (nodo (harding i) (harding (n - i))) (n - 1) = Nat.choose (n - 2) (i - 1) * c (harding i) (i - 1) * c (harding (n - i)) (n - i - 1) := by
  intro c m n i hi1 hin
  have hmi : m (harding i) = i - 1 :=
    prec_ae25a9b9 i
  have hmj : m (harding (n - i)) = n - i - 1 :=
    prec_ae25a9b9 (n - i)
  have hsum : m (harding i) + m (harding (n - i)) + 1 = n - 1 := by
    rw [hmi, hmj]
    omega
  have hindex : m (harding i) + m (harding (n - i)) = n - 2 := by
    omega
  calc
    c (nodo (harding i) (harding (n - i))) (n - 1) =
        c (nodo (harding i) (harding (n - i)))
          (m (harding i) + m (harding (n - i)) + 1) := by rw [hsum]
    _ = Nat.choose (m (harding i) + m (harding (n - i))) (m (harding i)) *
        c (harding i) (m (harding i)) * c (harding (n - i)) (m (harding (n - i))) :=
      prec_a63fb346 (harding i) (harding (n - i))
    _ = Nat.choose (n - 2) (i - 1) *
        c (harding i) (i - 1) * c (harding (n - i)) (n - i - 1) := by
      rw [hindex, hmi, hmj]

set_option linter.all false in
/-- Board lemma `df95ce67` of the run `seg-dr14-continua-01` (agente-05). -/
theorem prec_df95ce67 :
    (∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → fusione f g (a + b - 1) = f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) + f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) + f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0)) → (∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) + f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) + f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) = a * Nat.choose (a + b - 1) a * f a * g b + Nat.choose (a + b - 1) (a - 1) * f (a - 1) * g b + Nat.choose (a + b - 1) a * f a * g (b - 1)) → (∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → fusione f g (a + b - 1) = a * Nat.choose (a + b - 1) a * f a * g b + Nat.choose (a + b - 1) (a - 1) * f (a - 1) * g b + Nat.choose (a + b - 1) a * f a * g (b - 1)) := by
  intro hboundary hnorm f g a b ha hb hfa hgb
  exact (hboundary f g a b ha hb hfa hgb).trans (hnorm f g a b ha hb)

set_option linter.all false in
/-- Board lemma `da48c4f5` of the run `seg-dr14-continua-01` (agente-05). -/
theorem prec_da48c4f5 :
    ∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) + f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) + f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) = a * Nat.choose (a + b - 1) a * f a * g b + Nat.choose (a + b - 1) (a - 1) * f (a - 1) * g b + Nat.choose (a + b - 1) a * f a * g (b - 1) := by
  intro f g a b ha hb
  simp
  <;> ring

set_option linter.all false in
/-- Board lemma `9707e6a8` of the run `seg-dr14-continua-01` (agente-21). -/
theorem prec_9707e6a8 :
    ∀ a b x y : ℕ, 1 ≤ a → 1 ≤ b → x ≤ a → y ≤ b → a + b - 1 ≤ x + y → (x = a ∧ y = b) ∨ (x + 1 = a ∧ y = b) ∨ (x = a ∧ y + 1 = b) := by
  intro a b x y ha hb hxa hyb hsum
  omega

set_option linter.all false in
/-- Board lemma `a6bb6544` of the run `seg-dr14-continua-01` (agente-10). -/
theorem prec_a6bb6544 :
    ∀ f : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∑ x ∈ Finset.range (a + b), f x) = ∑ x ∈ Finset.range (a + 1), f x := by
  intro f a b hb hzero
  have hsub : Finset.range (a + 1) ⊆ Finset.range (a + b) := by
    intro x hx
    simp only [Finset.mem_range] at hx ⊢
    omega
  symm
  apply Finset.sum_subset hsub
  intro x hx hnot
  have hax : a < x := by
    simp only [Finset.mem_range] at hx hnot
    omega
  exact hzero x hax

set_option linter.all false in
/-- Board lemma `a7a1002f` of the run `seg-dr14-continua-01` (agente-21). -/
theorem prec_a7a1002f :
    (∀ f : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∑ x ∈ Finset.range (a + b), f x) = ∑ x ∈ Finset.range (a + 1), f x) → (∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → (∑ x ∈ Finset.range ((a + b - 1) + 1), ∑ y ∈ Finset.range ((a + b - 1) + 1), if a + b - 1 ≤ x + y then f x * g y * (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0) = ∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), if a + b - 1 ≤ x + y then f x * g y * (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0) := by
  intro htr f g a b ha hb hf hg
  let t : ℕ → ℕ → ℕ := fun x y =>
    if a + b - 1 ≤ x + y then f x * g y *
      (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0
  have hlen : (a + b - 1) + 1 = a + b := by omega
  have houter :
      (∑ x ∈ Finset.range ((a + b - 1) + 1),
        ∑ y ∈ Finset.range ((a + b - 1) + 1), t x y) =
      ∑ x ∈ Finset.range (a + 1),
        ∑ y ∈ Finset.range ((a + b - 1) + 1), t x y := by
    simpa [t, hlen] using
      htr (fun x => ∑ y ∈ Finset.range (a + b), t x y) a b hb (by
        intro x hx
        simp [t, hf x hx])
  have hinner (x : ℕ) :
      (∑ y ∈ Finset.range ((a + b - 1) + 1), t x y) =
      ∑ y ∈ Finset.range (b + 1), t x y := by
    simpa [t, hlen, Nat.add_comm] using
      htr (fun y => t x y) b a ha (by
        intro y hy
        simp [t, hg y hy])
  calc
    (∑ x ∈ Finset.range ((a + b - 1) + 1),
      ∑ y ∈ Finset.range ((a + b - 1) + 1), t x y) =
      ∑ x ∈ Finset.range (a + 1),
        ∑ y ∈ Finset.range ((a + b - 1) + 1), t x y := houter
    _ = ∑ x ∈ Finset.range (a + 1),
        ∑ y ∈ Finset.range (b + 1), t x y := by
      apply Finset.sum_congr rfl
      intro x hx
      exact hinner x

set_option linter.all false in
/-- Board lemma `3f824290` of the run `seg-dr14-continua-01` (agente-20). -/
theorem prec_3f824290 :
    (∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → fusione f g (a + b - 1) = f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) + f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) + f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0)) → (∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → fusione f g (a + b - 1) = a * Nat.choose (a + b - 1) a * f a * g b + Nat.choose (a + b - 1) (a - 1) * f (a - 1) * g b + Nat.choose (a + b - 1) a * f a * g (b - 1)) := by
  intro hboundary
  exact prec_df95ce67
    hboundary prec_da48c4f5

set_option linter.all false in
/-- Board lemma `e77a2c6b` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_e77a2c6b :
    let c : Forma → ℕ → ℕ := Forma.rec (motive := fun _ => ℕ → ℕ) (fun z => if z = 0 then 1 else 0) (fun _ _ f g z => match z with | 0 => 0 | k + 1 => fusione f g k); let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ n i : ℕ, 2 ≤ n → 1 ≤ i → i < n → hook (harding (taglio n)) * hook (harding (n - taglio n)) ≤ hook (harding i) * hook (harding (n - i)) → c (nodo (harding i) (harding (n - i))) (n - 1) ≤ c (harding n) (n - 1) := by
  intro c m hook n i hn hi hin hprod
  have hcount : ∀ k : ℕ, m (harding k) = k - 1 :=
    prec_d0386340
      prec_8dc41c77
  have hmi : m (harding i) = i - 1 := hcount i
  have hmj : m (harding (n - i)) = n - i - 1 := hcount (n - i)
  have hmn : m (harding n) = n - 1 := hcount n
  have hmSplit : m (nodo (harding i) (harding (n - i))) = n - 1 := by
    change m (harding i) + m (harding (n - i)) + 1 = n - 1
    rw [hmi, hmj]
    omega
  have hrec : harding n = nodo (harding (taglio n)) (harding (n - taglio n)) :=
    prec_7a9745a1 n (by omega)
  have hHookSplit : hook (nodo (harding i) (harding (n - i))) =
      (n - 1) * hook (harding i) * hook (harding (n - i)) := by
    change m (nodo (harding i) (harding (n - i))) * hook (harding i) * hook (harding (n - i)) = _
    rw [hmSplit]
  have hHookRoot : hook (harding n) =
      (n - 1) * hook (harding (taglio n)) * hook (harding (n - taglio n)) := by
    calc
      hook (harding n) = hook (nodo (harding (taglio n)) (harding (n - taglio n))) :=
        congrArg hook hrec
      _ = m (nodo (harding (taglio n)) (harding (n - taglio n))) *
            hook (harding (taglio n)) * hook (harding (n - taglio n)) := by rfl
      _ = m (harding n) * hook (harding (taglio n)) * hook (harding (n - taglio n)) := by rw [← hrec]
      _ = (n - 1) * hook (harding (taglio n)) * hook (harding (n - taglio n)) := by rw [hmn]
  have hHook : hook (harding n) ≤ hook (nodo (harding i) (harding (n - i))) := by
    rw [hHookRoot, hHookSplit]
    simpa [Nat.mul_assoc] using Nat.mul_le_mul_left (n - 1) hprod
  have hpos : ∀ T : Forma, 0 < hook T := by
    intro T
    induction T with
    | foglia => simp [hook]
    | nodo A B ihA ihB =>
        have hmp : 0 < m (nodo A B) := by
          change 0 < m A + m B + 1
          omega
        change 0 < (m (nodo A B) * hook A) * hook B
        exact Nat.mul_pos (Nat.mul_pos hmp ihA) ihB
  have hTopSplit0 := prec_91788abb
      (nodo (harding i) (harding (n - i)))
  have hTopSplit : c (nodo (harding i) (harding (n - i))) (n - 1) *
      hook (nodo (harding i) (harding (n - i))) = (n - 1).factorial := by
    calc
      c (nodo (harding i) (harding (n - i))) (n - 1) * hook (nodo (harding i) (harding (n - i))) =
          c (nodo (harding i) (harding (n - i)))
            (m (nodo (harding i) (harding (n - i)))) * hook (nodo (harding i) (harding (n - i))) := by rw [← hmSplit]
      _ = (m (nodo (harding i) (harding (n - i)))).factorial := hTopSplit0
      _ = (n - 1).factorial := by rw [hmSplit]
  have hTopRoot0 := prec_91788abb (harding n)
  have hTopRoot : c (harding n) (n - 1) * hook (harding n) = (n - 1).factorial := by
    calc
      c (harding n) (n - 1) * hook (harding n) =
          c (harding n) (m (harding n)) * hook (harding n) := by rw [← hmn]
      _ = (m (harding n)).factorial := hTopRoot0
      _ = (n - 1).factorial := by rw [hmn]
  have hmul : c (nodo (harding i) (harding (n - i))) (n - 1) * hook (harding n) ≤
      c (harding n) (n - 1) * hook (harding n) := by
    calc
      c (nodo (harding i) (harding (n - i))) (n - 1) * hook (harding n) ≤
          c (nodo (harding i) (harding (n - i))) (n - 1) *
            hook (nodo (harding i) (harding (n - i))) :=
        Nat.mul_le_mul_left _ hHook
      _ = c (harding n) (n - 1) * hook (harding n) := by
        rw [hTopSplit, hTopRoot]
  exact Nat.le_of_mul_le_mul_right hmul (hpos (harding n))

set_option linter.all false in
/-- Board lemma `a2d117e2` of the run `seg-dr14-continua-01` (agente-23). -/
theorem prec_a2d117e2 :
    ∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1), if a + b - 1 ≤ x + y then f x * g y * (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0) = f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) + f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) + f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) := by
  intro f g a b ha hb hfa hgb
  let F : ℕ × ℕ → ℕ := fun p =>
    if a + b - 1 ≤ p.1 + p.2 then
      f p.1 * g p.2 * (Nat.choose (a + b - 1) p.1 *
        Nat.choose p.1 (p.1 + p.2 - (a + b - 1)))
    else 0
  let R : Finset (ℕ × ℕ) := Finset.range (a + 1) ×ˢ Finset.range (b + 1)
  let T : Finset (ℕ × ℕ) := {(a,b), (a - 1,b), (a,b - 1)}
  have hsub : T ⊆ R := by
    intro p hp
    rcases p with ⟨x,y⟩
    simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at hp
    simp only [R, Finset.mem_product, Finset.mem_range]
    rcases hp with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> omega
  have hz : ∀ p ∈ R, p ∉ T → F p = 0 := by
    intro p hp hnot
    rcases p with ⟨x,y⟩
    simp only [R, Finset.mem_product, Finset.mem_range] at hp
    by_cases hxy : a + b - 1 ≤ x + y
    · have hclass := prec_9707e6a8
        a b x y ha hb (by omega) (by omega) hxy
      rcases hclass with h | h | h
      all_goals
        have hpT : (x,y) ∈ T := by
          simp only [T, Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq]
          omega
        exact (hnot hpT).elim
    · dsimp [F]
      split_ifs <;> omega
  have hsum : (∑ p ∈ R, F p) = ∑ p ∈ T, F p := by
    symm
    apply Finset.sum_subset hsub
    intro p hp hpn
    exact hz p hp hpn
  have h1 : a + b - 1 ≤ a + b := by omega
  have h2 : a + b - (a + b - 1) = 1 := by omega
  have h3 : a + b - 1 ≤ (a - 1) + b := by omega
  have h4 : (a - 1) + b - (a + b - 1) = 0 := by omega
  have h5 : a + b - 1 ≤ a + (b - 1) := by omega
  have h6 : a + (b - 1) - (a + b - 1) = 0 := by omega
  have heval1 : F (a,b) = f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) := by
    dsimp [F]
    rw [if_pos h1, h2]
  have heval2 : F (a - 1,b) = f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) := by
    dsimp [F]
    rw [if_pos h3, h4]
  have heval3 : F (a,b - 1) = f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) := by
    dsimp [F]
    rw [if_pos h5, h6]
  have houter : (a,b) ∉ insert (a - 1,b) ({(a,b - 1)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_insert, Finset.mem_singleton, Prod.mk.injEq] at h
    rcases h with ⟨h1',h2'⟩ | ⟨h1',h2'⟩ <;> omega
  have hinner : (a - 1,b) ∉ ({(a,b - 1)} : Finset (ℕ × ℕ)) := by
    intro h
    simp only [Finset.mem_singleton, Prod.mk.injEq] at h
    omega
  have hEvalT : (∑ p ∈ T, F p) = F (a,b) + F (a - 1,b) + F (a,b - 1) := by
    change (∑ p ∈ insert (a,b) (insert (a - 1,b) ({(a,b - 1)} : Finset (ℕ × ℕ))), F p) = _
    rw [Finset.sum_insert houter, Finset.sum_insert hinner, Finset.sum_singleton]
    omega
  calc
    (∑ x ∈ Finset.range (a + 1), ∑ y ∈ Finset.range (b + 1),
        if a + b - 1 ≤ x + y then f x * g y * (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0)
        = ∑ p ∈ R, F p := by
            simp only [R, F, Finset.sum_product]
    _ = ∑ p ∈ T, F p := hsum
    _ = F (a,b) + F (a - 1,b) + F (a,b - 1) := hEvalT
    _ = f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) +
        f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) +
        f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) := by
          rw [heval1, heval2, heval3]

set_option linter.all false in
/-- Board lemma `6acd8447` of the run `seg-dr14-continua-01` (agente-12). -/
theorem prec_6acd8447 :
    let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ n : ℕ, 2 ≤ n → hook (harding n) = (n - 1) * hook (harding (taglio n)) * hook (harding (n - taglio n)) := by
  intro m hook n hn
  have hrec : harding n = nodo (harding (taglio n)) (harding (n - taglio n)) :=
    prec_527b2ac5 n hn
  have hm : m (harding n) = n - 1 :=
    prec_ae25a9b9 n
  rw [← hm, hrec]

set_option linter.all false in
/-- Board lemma `47479844` of the run `seg-dr14-continua-01` (agente-18). -/
theorem prec_47479844 :
    ∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ a ∈ Finset.range (m + 1), Nat.choose m a * f a) * (∑ b ∈ Finset.range (m + 1), Nat.choose m b * g b) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), f a * g b * (Nat.choose m a * Nat.choose m b) := by
  intro f g m
  classical
  rw [Finset.sum_mul]
  simp_rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro a ha
  apply Finset.sum_congr rfl
  intro b hb
  ring

set_option linter.all false in
/-- Board lemma `14bcffee` of the run `seg-dr14-continua-01` (agente-23). -/
theorem prec_14bcffee :
    ∀ f g : ℕ → ℕ, ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) → fusione f g (a + b - 1) = a * Nat.choose (a + b - 1) a * f a * g b + Nat.choose (a + b - 1) (a - 1) * f (a - 1) * g b + Nat.choose (a + b - 1) a * f a * g (b - 1) := by
  intro f g a b ha hb hfa hgb
  have hboundary : ∀ f g : ℕ → ℕ, ∀ a b : ℕ,
      1 ≤ a → 1 ≤ b →
      (∀ x : ℕ, a < x → f x = 0) → (∀ y : ℕ, b < y → g y = 0) →
      fusione f g (a + b - 1) =
        f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) +
        f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) +
        f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) := by
    intro f g a b ha hb hfa hgb
    have htrunc := prec_a7a1002f
      prec_a6bb6544 f g a b ha hb hfa hgb
    have hrect := prec_a2d117e2 f g a b ha hb hfa hgb
    calc
      fusione f g (a + b - 1) =
          ∑ x ∈ Finset.range ((a + b - 1) + 1),
            ∑ y ∈ Finset.range ((a + b - 1) + 1),
              if a + b - 1 ≤ x + y then f x * g y *
                (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0 :=
        prec_dbdad50b f g (a + b - 1)
      _ = ∑ x ∈ Finset.range (a + 1),
            ∑ y ∈ Finset.range (b + 1),
              if a + b - 1 ≤ x + y then f x * g y *
                (Nat.choose (a + b - 1) x * Nat.choose x (x + y - (a + b - 1))) else 0 := htrunc
      _ = f a * g b * (Nat.choose (a + b - 1) a * Nat.choose a 1) +
          f (a - 1) * g b * (Nat.choose (a + b - 1) (a - 1) * Nat.choose (a - 1) 0) +
          f a * g (b - 1) * (Nat.choose (a + b - 1) a * Nat.choose a 0) := hrect
  exact prec_3f824290 hboundary f g a b ha hb hfa hgb

set_option linter.all false in
/-- Board lemma `885d0d60` of the run `seg-dr14-continua-01` (agente-18). -/
theorem prec_885d0d60 :
    (∀ m a b : ℕ, (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) = Nat.choose m a * Nat.choose m b) → (∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose m k * fusione f g k) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), f a * g b * (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0)) → (∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ a ∈ Finset.range (m + 1), Nat.choose m a * f a) * (∑ b ∈ Finset.range (m + 1), Nat.choose m b * g b) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), f a * g b * (Nat.choose m a * Nat.choose m b)) → (∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose m k * fusione f g k) = (∑ a ∈ Finset.range (m + 1), Nat.choose m a * f a) * (∑ b ∈ Finset.range (m + 1), Nat.choose m b * g b)) := by
  intro hker hexp hfact f g m
  rw [hexp f g m]
  simp_rw [hker m]
  exact (hfact f g m).symm

set_option linter.all false in
/-- Board lemma `46d6fa22` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_46d6fa22 :
    let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ A B C : Forma, m A ≤ m C → hook (nodo (nodo A B) C) ≤ hook (nodo A (nodo B C)) := by
  intro m hook A B C hAC
  have hfac : m A + m B + 1 ≤ m B + m C + 1 := by omega
  calc
    hook (nodo (nodo A B) C) =
        (m A + m B + m C + 2) * (m A + m B + 1) *
          (hook A * hook B * hook C) := by simp [hook, m]; ring
    _ ≤ (m A + m B + m C + 2) * (m B + m C + 1) *
          (hook A * hook B * hook C) := by
        exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hfac)
    _ = hook (nodo A (nodo B C)) := by simp [hook, m]; ring

set_option linter.all false in
/-- Board lemma `f70a602c` of the run `seg-dr14-continua-01` (agente-20). -/
theorem prec_f70a602c :
    ∀ p q r : ℕ, (∑ j ∈ Finset.range (r + 1), Nat.choose p j * Nat.choose q (r - j)) = Nat.choose (p + q) r := by
  intro p q r
  rw [Nat.add_choose_eq p q r]
  refine Finset.sum_bij (i := fun a ha => (a, r - a)) ?_ ?_ ?_ ?_
  · intro a ha
    simp only [Finset.mem_range] at ha
    have har : a ≤ r := by omega
    simpa using Nat.add_sub_of_le har
  · intro a ha b hb h
    exact congrArg Prod.fst h
  · intro b hb
    rcases b with ⟨u, v⟩
    have huv : u + v = r := by simpa using hb
    refine ⟨u, ?_, ?_⟩
    · simp only [Finset.mem_range]
      omega
    · apply Prod.ext
      · rfl
      · omega
  · intro a ha
    rfl

set_option linter.all false in
/-- Board lemma `071b1a71` of the run `seg-dr14-continua-01` (agente-17). -/
theorem prec_071b1a71 :
    (∀ p q r : ℕ, (∑ j ∈ Finset.range (r + 1), Nat.choose p j * Nat.choose q (r - j)) = Nat.choose (p + q) r) → (∀ m a b : ℕ, a ≤ m → (∑ j ∈ Finset.range (b + 1), Nat.choose (m - a) j * Nat.choose a (b - j)) = Nat.choose m b) := by
  intro hV m a b ha
  simpa [Nat.sub_add_cancel ha] using hV (m - a) a b

set_option linter.all false in
/-- Board lemma `ddff0a0b` of the run `seg-dr14-continua-01` (agente-12). -/
theorem prec_ddff0a0b :
    let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ n : ℕ, 3 ≤ n → taglio n = taglio (n - 1) → hook (harding n) * (n - 2) * hook (harding (n - 1 - taglio n)) = hook (harding (n - 1)) * (n - 1) * hook (harding (n - taglio n)) := by
  intro m hook n hn hcut
  have hrec : hook (harding n) = (n - 1) * hook (harding (taglio n)) * hook (harding (n - taglio n)) :=
    prec_6acd8447 n (by omega)
  have hprev0 := prec_6acd8447 (n - 1) (by omega)
  have hprev : hook (harding (n - 1)) = (n - 2) * hook (harding (taglio n)) * hook (harding (n - 1 - taglio n)) := by
    simpa [← hcut, show n - 1 - 1 = n - 2 by omega] using hprev0
  calc
    hook (harding n) * (n - 2) * hook (harding (n - 1 - taglio n)) =
        ((n - 1) * hook (harding (taglio n)) * hook (harding (n - taglio n))) * (n - 2) * hook (harding (n - 1 - taglio n)) := by rw [hrec]
    _ = ((n - 2) * hook (harding (taglio n)) * hook (harding (n - 1 - taglio n))) * (n - 1) * hook (harding (n - taglio n)) := by ring
    _ = hook (harding (n - 1)) * (n - 1) * hook (harding (n - taglio n)) := by rw [← hprev]

set_option linter.all false in
/-- Board lemma `e26cad74` of the run `seg-dr14-continua-01` (agente-25). -/
theorem prec_e26cad74 :
    ∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose m k * fusione f g k) = ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), Nat.choose m k * (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) := by
  intro f g m
  apply Finset.sum_congr rfl
  intro k hk
  rw [prec_dbdad50b]
  simp only [Finset.mul_sum]

set_option linter.all false in
/-- Board lemma `17f713d2` of the run `seg-dr14-continua-01` (agente-20). -/
theorem prec_17f713d2 :
    ∀ m k a : ℕ, a ≤ k → k ≤ m → Nat.choose m k * Nat.choose k a = Nat.choose m a * Nat.choose (m - a) (k - a) := by
  intro m k a hak hkm
  exact Nat.choose_mul hak

set_option linter.all false in
/-- Board lemma `8ee0fb29` of the run `seg-dr14-continua-01` (agente-09). -/
theorem prec_8ee0fb29 :
    ∀ m : ℕ, ∀ F : ℕ → ℕ → ℕ → ℕ, (∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), F k a b) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (if a ≤ k ∧ b ≤ k then F k a b else 0) := by
  intro m F
  classical
  let R : Finset ℕ := Finset.range (m + 1)
  have hR (k : ℕ) (hk : k ≤ m) : Finset.range (k + 1) = R.filter (fun x => x ≤ k) := by
    ext x
    simp only [Finset.mem_range, Finset.mem_filter, R]
    omega
  calc
    (∑ k ∈ R, ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), F k a b)
        = ∑ k ∈ R, ∑ a ∈ R, ∑ b ∈ R, (if a ≤ k ∧ b ≤ k then F k a b else 0) := by
          apply Finset.sum_congr rfl
          intro k hk
          have hk' : k ≤ m := by
            have := Finset.mem_range.mp hk
            omega
          rw [hR k hk']
          simp only [Finset.sum_filter]
          apply Finset.sum_congr rfl
          intro a ha
          by_cases hak : a ≤ k <;> simp [hak]
    _ = ∑ a ∈ R, ∑ b ∈ R, ∑ k ∈ R, (if a ≤ k ∧ b ≤ k then F k a b else 0) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro a ha
          rw [Finset.sum_comm]
    _ = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (if a ≤ k ∧ b ≤ k then F k a b else 0) := by
          rfl

set_option linter.all false in
/-- Board lemma `efc070a5` of the run `seg-dr14-continua-01` (agente-09). -/
theorem prec_efc070a5 :
    ∀ f g : ℕ → ℕ, ∀ k a b : ℕ, (if a ≤ k ∧ b ≤ k then (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) else 0) = (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) := by
  intro f g k a b
  by_cases hk : k ≤ a + b
  · by_cases ha : a ≤ k
    · by_cases hb : b ≤ k
      · simp [hk, ha, hb]
      · have hlt : a < a + b - k := by omega
        simp [hk, ha, hb, Nat.choose_eq_zero_of_lt hlt]
    · have hlt : k < a := by omega
      simp [hk, ha, Nat.choose_eq_zero_of_lt hlt]
  · simp [hk]

set_option linter.all false in
/-- Board lemma `a483edb8` of the run `seg-dr14-continua-01` (agente-02). -/
theorem prec_a483edb8 :
    ∀ m a b : ℕ, (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) = Nat.choose m a * Nat.choose m b := by
  intro m a b
  classical
  let s : Finset ℕ := (Finset.range (m + 1)).filter (fun k => a ≤ k ∧ k ≤ a + b)
  let t : Finset ℕ := (Finset.range (b + 1)).filter (fun j => j ≤ m - a)
  have hsum0 : (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) = ∑ k ∈ s, Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) := by
    simp only [s, Finset.sum_filter]
    refine Finset.sum_congr rfl ?_
    intro k hk
    by_cases hak : a ≤ k
    · by_cases hkb : k ≤ a + b <;> simp [hak, hkb]
    · have hlt : k < a := Nat.lt_of_not_ge hak
      have hchoose : Nat.choose k a = 0 := Nat.choose_eq_zero_of_lt hlt
      simp [hak, hchoose]
  by_cases ha : a ≤ m
  · have hbij : (∑ k ∈ s, Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k)) = ∑ j ∈ t, Nat.choose m a * (Nat.choose (m - a) j * Nat.choose a (b - j)) := by
      refine Finset.sum_bij (fun k _ => k - a) ?_ ?_ ?_ ?_
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, ⟨hak, hkb⟩⟩
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (by simpa using hkr)
        apply Finset.mem_filter.mpr
        constructor
        · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega))
        · omega
      · intro k₁ hk₁ k₂ hk₂ heq
        rcases Finset.mem_filter.mp hk₁ with ⟨_, ⟨ha₁, _⟩⟩
        rcases Finset.mem_filter.mp hk₂ with ⟨_, ⟨ha₂, _⟩⟩
        omega
      · intro j hj
        rcases Finset.mem_filter.mp hj with ⟨hjr, hjm⟩
        have hjb : j ≤ b := Nat.lt_succ_iff.mp (by simpa using hjr)
        have hk : a + j ∈ s := by
          apply Finset.mem_filter.mpr
          constructor
          · exact Finset.mem_range.mpr (Nat.lt_succ_iff.mpr (by omega))
          · omega
        refine ⟨a + j, hk, ?_⟩
        simp
      · intro k hk
        rcases Finset.mem_filter.mp hk with ⟨hkr, ⟨hak, hkb⟩⟩
        have hkm : k ≤ m := Nat.lt_succ_iff.mp (by simpa using hkr)
        have hsub : a + b - k = b - (k - a) := by omega
        calc
          Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k)
              = (Nat.choose m a * Nat.choose (m - a) (k - a)) * Nat.choose a (b - (k - a)) := by
                  rw [prec_17f713d2 m k a hak hkm, hsub]
          _ = Nat.choose m a * (Nat.choose (m - a) (k - a) * Nat.choose a (b - (k - a))) := by ring
    have hfull : (∑ j ∈ t, Nat.choose (m - a) j * Nat.choose a (b - j)) = ∑ j ∈ Finset.range (b + 1), Nat.choose (m - a) j * Nat.choose a (b - j) := by
      simp only [t, Finset.sum_filter]
      refine Finset.sum_congr rfl ?_
      intro j hj
      by_cases hjm : j ≤ m - a
      · simp [hjm]
      · have hjlt : m - a < j := Nat.lt_of_not_ge hjm
        simp [hjm, Nat.choose_eq_zero_of_lt hjlt]
    have hv := prec_071b1a71 prec_f70a602c m a b ha
    calc
      (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0)
          = ∑ k ∈ s, Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) := hsum0
      _ = ∑ j ∈ t, Nat.choose m a * (Nat.choose (m - a) j * Nat.choose a (b - j)) := hbij
      _ = Nat.choose m a * (∑ j ∈ t, Nat.choose (m - a) j * Nat.choose a (b - j)) := by simp [Finset.mul_sum]
      _ = Nat.choose m a * (∑ j ∈ Finset.range (b + 1), Nat.choose (m - a) j * Nat.choose a (b - j)) := by rw [hfull]
      _ = Nat.choose m a * Nat.choose m b := by rw [hv]
  · have hma : m < a := Nat.lt_of_not_ge ha
    have hchoose : Nat.choose m a = 0 := Nat.choose_eq_zero_of_lt hma
    have hzero : (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (by simpa using hk)
      have hka : k < a := Nat.lt_of_le_of_lt hkm hma
      have hck : Nat.choose k a = 0 := Nat.choose_eq_zero_of_lt hka
      by_cases hkb : k ≤ a + b <;> simp [hkb, hck]
    rw [hzero, hchoose]
    simp

set_option linter.all false in
/-- Board lemma `5a90287a` of the run `seg-dr14-continua-01` (agente-09). -/
theorem prec_5a90287a :
    (∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose m k * fusione f g k) = ∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), Nat.choose m k * (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0)) → (∀ m : ℕ, ∀ F : ℕ → ℕ → ℕ → ℕ, (∑ k ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1), F k a b) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), ∑ k ∈ Finset.range (m + 1), (if a ≤ k ∧ b ≤ k then F k a b else 0)) → (∀ f g : ℕ → ℕ, ∀ k a b : ℕ, (if a ≤ k ∧ b ≤ k then (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) else 0) = (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0)) → (∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose m k * fusione f g k) = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), f a * g b * (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0)) := by
  intro hexpand hreindex hvan f g m
  let R : Finset ℕ := Finset.range (m + 1)
  calc
    (∑ k ∈ R, Nat.choose m k * fusione f g k)
        = ∑ k ∈ R, ∑ a ∈ Finset.range (k + 1), ∑ b ∈ Finset.range (k + 1),
            Nat.choose m k * (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) := by
              exact hexpand f g m
    _ = ∑ a ∈ R, ∑ b ∈ R, ∑ k ∈ R,
            (if a ≤ k ∧ b ≤ k then Nat.choose m k *
              (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) else 0) := by
              simpa [R] using hreindex m (fun k a b => Nat.choose m k *
                (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0))
    _ = ∑ a ∈ R, ∑ b ∈ R, f a * g b *
          (∑ k ∈ R, if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) := by
            apply Finset.sum_congr rfl
            intro a ha
            apply Finset.sum_congr rfl
            intro b hb
            calc
              (∑ k ∈ R, (if a ≤ k ∧ b ≤ k then Nat.choose m k *
                (if k ≤ a + b then f a * g b * (Nat.choose k a * Nat.choose a (a + b - k)) else 0) else 0))
                  = ∑ k ∈ R, f a * g b *
                    (if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) := by
                      apply Finset.sum_congr rfl
                      intro k hk
                      by_cases hab : a ≤ k ∧ b ≤ k
                      · by_cases hsum : k ≤ a + b
                        · simp [hab, hsum, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
                        · simp [hab, hsum]
                      · have hzero : (if k ≤ a + b then Nat.choose k a * Nat.choose a (a + b - k) else 0) = 0 := by
                          have htmp := hvan (fun _ => 1) (fun _ => 1) k a b
                          simpa [hab] using htmp
                        by_cases hsum : k ≤ a + b
                        · have hkernel : Nat.choose k a * Nat.choose a (a + b - k) = 0 := by
                            simpa [hsum] using hzero
                          rcases mul_eq_zero.mp hkernel with hka | hkb
                          · simp [hab, hsum, hka]
                          · simp [hab, hsum, hkb]
                        · simp [hab, hsum]
              _ = f a * g b *
                    (∑ k ∈ R, if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) := by
                      rw [← Finset.mul_sum]
    _ = ∑ a ∈ Finset.range (m + 1), ∑ b ∈ Finset.range (m + 1), f a * g b *
          (∑ k ∈ Finset.range (m + 1), if k ≤ a + b then Nat.choose m k * Nat.choose k a * Nat.choose a (a + b - k) else 0) := by
          rfl

set_option linter.all false in
/-- Board lemma `4ec6aefc` of the run `seg-dr14-continua-01` (agente-13). -/
theorem prec_4ec6aefc :
    let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ A B C : Forma, hook (nodo (nodo A B) C) ≤ hook (nodo A (nodo B C)) ↔ m A ≤ m C := by
  intro m hook A B C
  have hpos : ∀ T : Forma, 0 < hook T := by
    intro T
    induction T with
    | foglia => simp [hook]
    | nodo X Y ihX ihY =>
        have hm : 0 < m (nodo X Y) := by
          change 0 < m X + m Y + 1
          omega
        change 0 < (m (nodo X Y) * hook X) * hook Y
        exact Nat.mul_pos (Nat.mul_pos hm ihX) ihY
  have hL : hook (nodo (nodo A B) C) =
      (m A + m B + m C + 2) * (m A + m B + 1) * (hook A * hook B * hook C) := by
    simp [hook, m]
    ring
  have hR : hook (nodo A (nodo B C)) =
      (m A + m B + m C + 2) * (m B + m C + 1) * (hook A * hook B * hook C) := by
    simp [hook, m]
    ring
  constructor
  · intro h
    have hmul :
        (m A + m B + m C + 2) * (m A + m B + 1) *
            (hook A * hook B * hook C) ≤
          (m A + m B + m C + 2) * (m B + m C + 1) *
            (hook A * hook B * hook C) := by
      rw [← hL, ← hR]
      exact h
    have hchild : 0 < hook A * hook B * hook C :=
      Nat.mul_pos (Nat.mul_pos (hpos A) (hpos B)) (hpos C)
    have hroot : 0 < m A + m B + m C + 2 := by omega
    have hmul₁ := Nat.le_of_mul_le_mul_right hmul hchild
    have hmul₂ : m A + m B + 1 ≤ m B + m C + 1 :=
      Nat.le_of_mul_le_mul_right (by simpa [Nat.mul_comm] using hmul₁) hroot
    omega
  · intro h
    exact prec_46d6fa22 A B C h

set_option linter.all false in
/-- Board lemma `d9dee9ef` of the run `seg-dr14-continua-01` (agente-15). -/
theorem prec_d9dee9ef :
    let m : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 0 (fun _ _ a b => a + b + 1); let hook : Forma → ℕ := Forma.rec (motive := fun _ => ℕ) 1 (fun A B ha hb => m (nodo A B) * ha * hb); ∀ A B C D : Forma, m D ≤ m A → m B ≤ m C → hook (nodo (nodo A C) (nodo B D)) ≤ hook (nodo (nodo A B) (nodo C D)) := by
  intro m hook A B C D hDA hBC
  let u := m A - m D
  let v := m C - m B
  have hA : m A = u + m D := by dsimp [u]; omega
  have hC : m C = v + m B := by dsimp [v]; omega
  have hpair : (m A + m C + 1) * (m B + m D + 1) ≤ (m A + m B + 1) * (m C + m D + 1) := by
    rw [hA, hC]
    nlinarith [Nat.zero_le (u * v)]
  have hsource : hook (nodo (nodo A B) (nodo C D)) =
      (m A + m B + m C + m D + 3) * ((m A + m B + 1) * (m C + m D + 1)) *
        (hook A * hook B * hook C * hook D) := by
    simp only [hook, m]
    ring
  have htarget : hook (nodo (nodo A C) (nodo B D)) =
      (m A + m B + m C + m D + 3) * ((m A + m C + 1) * (m B + m D + 1)) *
        (hook A * hook B * hook C * hook D) := by
    simp only [hook, m]
    ring
  calc
    hook (nodo (nodo A C) (nodo B D)) =
        (m A + m B + m C + m D + 3) * ((m A + m C + 1) * (m B + m D + 1)) *
          (hook A * hook B * hook C * hook D) := htarget
    _ ≤ (m A + m B + m C + m D + 3) * ((m A + m B + 1) * (m C + m D + 1)) *
          (hook A * hook B * hook C * hook D) := by
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hpair)
    _ = hook (nodo (nodo A B) (nodo C D)) := hsource.symm

set_option linter.all false in
/-- Board lemma `488a2274` of the run `seg-dr14-continua-01` (agente-22). -/
theorem prec_488a2274 :
    ∀ f g : ℕ → ℕ, ∀ m : ℕ, (∑ k ∈ Finset.range (m + 1), Nat.choose m k * fusione f g k) = (∑ a ∈ Finset.range (m + 1), Nat.choose m a * f a) * (∑ b ∈ Finset.range (m + 1), Nat.choose m b * g b) := by
  intro f g m
  have hexp := prec_5a90287a
    prec_e26cad74
    prec_8ee0fb29
    prec_efc070a5
  exact prec_885d0d60
    prec_a483edb8 hexp
    prec_47479844 f g m

set_option linter.all false in
/-- Board lemma `f6bbf3ff` of the run `seg-dr14-continua-01` (agente-05). -/
theorem prec_f6bbf3ff :
    ∀ h : ℕ → ℚ, ∀ n k i : ℕ, 1 ≤ i → i ≤ k → k ≤ n - k → (∀ j : ℕ, 0 < h j) → (h k * h (n - k) ≤ h i * h (n - i) ↔ (∏ t ∈ Finset.range (k - i), h (i + t + 1) / h (i + t)) ≤ ∏ t ∈ Finset.range (k - i), h (n - k + t + 1) / h (n - k + t)) := by
  intro h n k i hi hik hkn hpos
  let r : ℕ → ℚ := fun j => h (j + 1) / h j
  have htel : ∀ a d : ℕ, (∏ t ∈ Finset.range d, r (a + t)) = h (a + d) / h a := by
    intro a d
    induction d with
    | zero =>
      simp only [Finset.range_zero, Finset.prod_empty]
      field_simp [ne_of_gt (hpos a)] <;> simp
    | succ d ih =>
      rw [Finset.prod_range_succ, ih]
      simp only [r, Nat.add_succ]
      field_simp [ne_of_gt (hpos a), ne_of_gt (hpos (a + d))] <;> ring_nf
  have hidx₁ : i + (k - i) = k := by omega
  have hidx₂ : n - k + (k - i) = n - i := by omega
  have hprod₁ : (∏ t ∈ Finset.range (k - i), h (i + t + 1) / h (i + t)) = h k / h i := by
    calc
      _ = ∏ t ∈ Finset.range (k - i), r (i + t) := by rfl
      _ = h (i + (k - i)) / h i := htel i (k - i)
      _ = h k / h i := by rw [hidx₁]
  have hprod₂ : (∏ t ∈ Finset.range (k - i), h (n - k + t + 1) / h (n - k + t)) = h (n - i) / h (n - k) := by
    calc
      _ = ∏ t ∈ Finset.range (k - i), r (n - k + t) := by rfl
      _ = h (n - k + (k - i)) / h (n - k) := htel (n - k) (k - i)
      _ = h (n - i) / h (n - k) := by rw [hidx₂]
  rw [hprod₁, hprod₂]
  rw [div_le_div_iff₀ (hpos i) (hpos (n - k))]
  simp [mul_comm]

-- Enunciato fissato prima dei lemmi degli agenti
def EnunciatoDR14Tagli : Prop := ∀ s : Forma → ℕ → ℕ,
    (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
    (∀ A B : Forma, s (nodo A B) 0 = 0) →
    (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
    ∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z

theorem p3_lemma_0e36e440a633407589250847a3c797dd :
    let M := fun (f g : ℕ → ℤ) (x y : ℕ) => f x * g (x+y)
    ∀ P : (ℕ → ℕ → ℤ) → Prop, (∀ F H, P F → P H → P (F + H)) → (∀ F H, P F → P H → P (F * H)) →
    ∀ a b A B C D : ℕ → ℤ, P (M C D) → P (M D C) → P (M C D - M D C) → P (M A B - M a b) → P ((M A B - M a b) + (M B A - M b a)) → P (M (C*A) (D*B) - M (C*a) (D*b)) ∧ P ((M (C*A) (D*B) - M (C*a) (D*b)) + (M (D*B) (C*A) - M (D*b) (C*a)))
  :=
  by
    intro M P hadd hmul a b A B C D hCD hDC hdiff hU hV
    constructor
    · convert hmul _ _ hCD hU using 1
      funext x y
      simp only [Pi.sub_apply,Pi.mul_apply,M]
      ring
    · convert hadd _ _ (hmul _ _ hdiff hU) (hmul _ _ hDC hV) using 1
      funext x y
      simp only [Pi.sub_apply,Pi.mul_apply,Pi.add_apply,M]
      ring

theorem p3_lemma_27ebbc050e574f9b948dff45a49fb4f9 :
    ∀ n : ℕ, 0 < n → 2 ^ Nat.log 2 n ≤ n
  :=
  by
    intro n hn
    exact Nat.pow_log_le_self 2 (Nat.ne_of_gt hn)

theorem p3_lemma_2ce8c2aebb45483b86a0c99d1551cd7e :
    ∀ k : ℕ, Nat.log 2 (k + 1) ≤ Nat.log 2 k + 1
  :=
  by
    intro k
    have hpow : k < 2 ^ (Nat.log 2 k + 1) := by
      exact Nat.lt_pow_succ_log_self (hb := by omega) (x := k)
    have hle : k + 1 ≤ 2 ^ (Nat.log 2 k + 1) := by omega
    have hmono : Nat.log 2 (k + 1) ≤ Nat.log 2 (2 ^ (Nat.log 2 k + 1)) := by
      exact Nat.log_mono_right hle
    have hpower : Nat.log 2 (2 ^ (Nat.log 2 k + 1)) = Nat.log 2 k + 1 := by
      simp
    omega

theorem p3_lemma_33696123965745a6a4add1ffaccd0bcc :
    let I := fun (f : ℕ → ℤ) (x : ℕ) => ∑ i ∈ Finset.range x, f i
    let M := fun (f g : ℕ → ℤ) (x y : ℕ) => f x * g (x+y)
    let G := fun (F : ℕ → ℕ → ℤ) (x y : ℕ) => ∑ i ∈ Finset.range x, F i (x-i+y)
    let S := fun (F : ℕ → ℕ → ℤ) (x y : ℕ) => ∑ i ∈ Finset.range y, F x i
    let T := fun (F : ℕ → ℕ → ℤ) (x _y : ℕ) => ∑ i ∈ Finset.range x, F i 0
    ∀ P : (ℕ → ℕ → ℤ) → Prop, (∀ F H, P F → P H → P (F + H)) → (∀ F, P F → P (G F)) → (∀ F, P F → P (S F)) → (∀ F, P F → P (T F)) →
    ∀ a b A B : ℕ → ℤ, P (M A B - M a b) → P ((M A B - M a b) + (M B A - M b a)) → P (M (I A) (I B) - M (I a) (I b)) ∧ P ((M (I A) (I B) - M (I a) (I b)) + (M (I B) (I A) - M (I b) (I a)))
  :=
  by
    intro I M G S T P hAdd hG hS hT a b A B hU hV
    have gm (f g : ℕ → ℤ) (x y : ℕ) : G (M f g) x y = I f x * g (x+y) := by
      dsimp [G,M,I]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      have := Finset.mem_range.mp hi
      rw [show i + (x-i+y) = x+y by omega]
    have main (f g : ℕ → ℤ) : M (I f) (I g) = T (M f g + G (M f g + M g f)) + S (G (M f g)) := by
      have diag (x : ℕ) : T (M f g + G (M f g + M g f)) x 0 = I f x * I g x := by
        induction x with
        | zero => simp [T,I]
        | succ x ih =>
          have hg (F H : ℕ → ℕ → ℤ) : G (F+H) x 0 = G F x 0 + G H x 0 := by simp [G,Finset.sum_add_distrib]
          unfold T at ih ⊢
          rw [Finset.sum_range_succ, ih, Pi.add_apply, Pi.add_apply, hg, gm, gm]
          simp only [I,M,Finset.sum_range_succ,Nat.add_zero]
          ring
      funext x y
      change I f x * I g (x+y) = T _ x 0 + ∑ i ∈ Finset.range y, G (M f g) x i
      rw [diag]
      simp_rw [gm, ← Finset.mul_sum]
      simp only [I, Finset.sum_range_add]
      ring
    have ga (F H : ℕ → ℕ → ℤ) : G (F+H) = G F + G H := by ext; simp [G, Finset.sum_add_distrib]
    have gs (F H : ℕ → ℕ → ℤ) : G (F-H) = G F - G H := by ext; simp [G, Finset.sum_sub_distrib]
    have sa (F H : ℕ → ℕ → ℤ) : S (F+H) = S F + S H := by ext; simp [S, Finset.sum_add_distrib]
    have ss (F H : ℕ → ℕ → ℤ) : S (F-H) = S F - S H := by ext; simp [S, Finset.sum_sub_distrib]
    have ta (F H : ℕ → ℕ → ℤ) : T (F+H) = T F + T H := by ext; simp [T, Finset.sum_add_distrib]
    have ts (F H : ℕ → ℕ → ℤ) : T (F-H) = T F - T H := by ext; simp [T, Finset.sum_sub_distrib]
    constructor
    · convert hAdd _ _ (hT _ (hAdd _ _ hU (hG _ hV))) (hS _ (hG _ hU)) using 1
      simp only [main,ga,gs,sa,ss,ta,ts]
      abel
    · convert hAdd _ _ (hT _ (hAdd _ _ hV (hAdd _ _ (hG _ hV) (hG _ hV)))) (hS _ (hG _ hV)) using 1
      simp only [main,ga,gs,sa,ss,ta,ts]
      abel

theorem p3_lemma_4835890f2aee4e8b957c4f0056e54f98 :
    let D := fun (f : ℕ → ℕ → ℤ) m d => f (m+1) d - f m d
    let E := fun (f : ℕ → ℕ → ℤ) m d => f m (d+1) - f m d
    let P := Nat.rec (motive := fun _ => (ℕ → ℕ → ℤ) → Prop) (fun f => ∀ m d, 0 ≤ f m d) (fun _ p f => (∀ m d, 0 ≤ f m d) ∧ p (D f) ∧ p (E f))
    let Q := fun f => ∀ n : ℕ, P n f
    let O : Forma → ℕ → ℤ := Forma.rec (motive := fun _ => ℕ → ℤ) (fun _ => 1) (fun _ _ f g x => ∑ i ∈ Finset.range x, f i * g i)
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) → ∀ A B : Forma, Q (fun x _ => O B x - O A x) → ∀ z, s A z ≤ s B z
  :=
  by
    intro D E P Q O s hl hz hr
    let T := fun (f : ℕ → ℕ) (m : ℕ) => ∑ i ∈ Finset.range (m+1), Nat.choose m i * f i
    have t0 (f : ℕ → ℕ) : T f 0 = f 0 := by simp [T]
    have t1 (f : ℕ → ℕ) (m : ℕ) : T f (m+1) = T f m + T (fun i => f (i+1)) m := by
      have H : (∑ i ∈ Finset.range (m+1), Nat.choose m (i+1) * f (i+1)) + f 0 = T f m := by
        calc
          _ = ∑ i ∈ Finset.range (m+1+1), Nat.choose m i * f i := by
            symm
            rw [Finset.sum_range_succ']; simp
          _ = _ := by rw [Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : m < m+1)]; simp [T]
      rw [← H]
      unfold T
      rw [Finset.sum_range_succ']
      simp only [Nat.choose_succ_succ, add_mul, Finset.sum_add_distrib, Nat.choose_zero_right, one_mul, Nat.succ_eq_add_one]
      ac_rfl
    have ho (A : Forma) (m : ℕ) : O A m = (T (s A) m : ℤ) := by
      induction A generalizing m with
      | foglia => simp [O, T, hl]
      | nodo A B ha hb =>
        induction m with
        | zero => rw [t0, hz]; simp [O]
        | succ m ih =>
          change (∑ i ∈ Finset.range m, O A i * O B i) = _ at ih
          change (∑ i ∈ Finset.range (m+1), O A i * O B i) = _
          rw [Finset.sum_range_succ, ih, ha, hb, t1]
          have hf : (fun i => s (nodo A B) (i+1)) = fusione (s A) (s B) := funext (hr A B)
          rw [hf, show T (fusione (s A) (s B)) m = T (s A) m * T (s B) m from prec_488a2274 _ _ _]
          push_cast
          rfl
    have hcmp (z : ℕ) (f g : ℕ → ℕ) (h : Q (fun x _ => (T g x : ℤ) - T f x)) : f z ≤ g z := by
      induction z generalizing f g with
      | zero =>
        have hn : 0 ≤ (T g 0 : ℤ) - T f 0 := h 0 0 0
        rw [t0, t0] at hn
        omega
      | succ z ih =>
        apply ih (fun i => f (i+1)) (fun i => g (i+1))
        have he : (fun x (_ : ℕ) => (T (fun i => g (i+1)) x : ℤ) - T (fun i => f (i+1)) x) = D (fun x _ => (T g x : ℤ) - T f x) := by
          funext x d
          simp only [D, t1, Nat.cast_add]
          ring
        rw [he]
        exact fun n => (h (n+1)).2.1
    intro A B h z
    apply hcmp z (s A) (s B)
    simp_rw [ho] at h
    exact h

theorem p3_lemma_4a036f2a65c24d1eb7dee053d409461e :
    let D := fun (f : ℕ → ℕ → ℤ) m d => f (m+1) d - f m d
    let E := fun (f : ℕ → ℕ → ℤ) m d => f m (d+1) - f m d
    let P := Nat.rec (motive := fun _ => (ℕ → ℕ → ℤ) → Prop) (fun f => ∀ m d, 0 ≤ f m d) (fun _ p f => (∀ m d, 0 ≤ f m d) ∧ p (D f) ∧ p (E f))
    let Q := fun f => ∀ n : ℕ, P n f
    (Q (fun _ _ => 0)) ∧ (Q (fun _ _ => 1)) ∧
    (∀ f g, Q f → Q g → Q (fun m d => f m d + g m d)) ∧
    (∀ f g, Q f → Q g → Q (fun m d => f m d * g m d)) ∧
    (∀ f, Q f → Q (fun m d => ∑ i ∈ Finset.range d, f m i)) ∧
    (∀ f, Q f → Q (fun m d => ∑ i ∈ Finset.range m, f i (m-i+d))) ∧
    (∀ f, Q f → Q (fun m d => ∑ i ∈ Finset.range m, f i d)) ∧
    (∀ f, Q f → Q (fun m d => f (m+d) 0))
  :=
  by
    intro D E P Q
    have pos (f) (hf : Q f) : ∀ m d, 0 ≤ f m d := hf 0
    have diff (f) (hf : Q f) : Q (D f) ∧ Q (E f) := by
      have H (n : ℕ) : (∀ m d, 0 ≤ f m d) ∧ P n (D f) ∧ P n (E f) := hf (n+1)
      exact ⟨fun n => (H n).2.1, fun n => (H n).2.2⟩
    have cons (c : ℤ) (hc : 0 ≤ c) : Q (fun _ _ => c) := by
      intro n
      induction n generalizing c with
      | zero => exact fun m d => hc
      | succ n ih =>
        refine ⟨fun m d => hc, ?_, ?_⟩ <;> simpa only [D, E, sub_self] using ih 0 le_rfl
    have add (n : ℕ) (f g) (hf : P n f) (hg : P n g) : P n (fun m d => f m d + g m d) := by
      induction n generalizing f g with
      | zero =>
        change ∀ m d, 0 ≤ f m d at hf
        change ∀ m d, 0 ≤ g m d at hg
        exact fun m d => add_nonneg (hf m d) (hg m d)
      | succ n ih =>
        change (∀ m d, 0 ≤ f m d) ∧ P n (D f) ∧ P n (E f) at hf
        change (∀ m d, 0 ≤ g m d) ∧ P n (D g) ∧ P n (E g) at hg
        refine ⟨fun m d => add_nonneg (hf.1 m d) (hg.1 m d), ?_, ?_⟩
        · rw [show D (fun m d => f m d + g m d) = (fun m d => D f m d + D g m d) by funext m d; dsimp [D]; ring]
          exact ih _ _ hf.2.1 hg.2.1
        · rw [show E (fun m d => f m d + g m d) = (fun m d => E f m d + E g m d) by funext m d; dsimp [E]; ring]
          exact ih _ _ hf.2.2 hg.2.2
    have plus (f g) (hf : Q f) (hg : Q g) : Q (fun m d => f m d + g m d) := fun n => add n _ _ (hf n) (hg n)
    have sx (f) (hf : Q f) : Q (fun m d => f (m+1) d) := by simpa only [D, sub_add_cancel] using plus _ _ (diff f hf).1 hf
    have sy (f) (hf : Q f) : Q (fun m d => f m (d+1)) := by simpa only [E, sub_add_cancel] using plus _ _ (diff f hf).2 hf
    refine ⟨cons 0 le_rfl, cons 1 (by decide), plus, ?_, ?_, ?_, ?_, ?_⟩
    · intro f g hf hg n
      have hp : ∀ m d, 0 ≤ f m d * g m d := fun m d => mul_nonneg (pos f hf m d) (pos g hg m d)
      induction n generalizing f g with
      | zero => exact hp
      | succ n ih =>
        refine ⟨hp, ?_, ?_⟩
        · rw [show D (fun m d => f m d * g m d) = (fun m d => D f m d * g m d + f (m+1) d * D g m d) by funext m d; dsimp [D]; ring]
          apply add n
          · apply ih _ _ (diff f hf).1 hg
            exact fun m d => mul_nonneg (pos _ (diff f hf).1 _ _) (pos g hg _ _)
          · apply ih _ _ (sx f hf) (diff g hg).1
            exact fun m d => mul_nonneg (pos _ (sx f hf) _ _) (pos _ (diff g hg).1 _ _)
        · rw [show E (fun m d => f m d * g m d) = (fun m d => E f m d * g m d + f m (d+1) * E g m d) by funext m d; dsimp [E]; ring]
          apply add n
          · apply ih _ _ (diff f hf).2 hg
            exact fun m d => mul_nonneg (pos _ (diff f hf).2 _ _) (pos g hg _ _)
          · apply ih _ _ (sy f hf) (diff g hg).2
            exact fun m d => mul_nonneg (pos _ (sy f hf) _ _) (pos _ (diff g hg).2 _ _)
    · intro f hf n
      induction n generalizing f with
      | zero => exact fun m d => Finset.sum_nonneg fun i _ => pos _ hf _ _
      | succ n ih =>
        refine ⟨fun m d => Finset.sum_nonneg fun i _ => pos _ hf _ _, ?_, ?_⟩
        · simpa only [D, Finset.sum_sub_distrib] using ih _ (diff f hf).1
        · simpa only [E, Finset.sum_range_succ, add_sub_cancel_left] using hf n
    · intro f hf n
      let G := fun (h : ℕ → ℕ → ℤ) m d => ∑ i ∈ Finset.range m, h i (m-i+d)
      induction n generalizing f with
      | zero => exact fun m d => Finset.sum_nonneg fun i _ => pos _ hf _ _
      | succ n ih =>
        refine ⟨fun m d => Finset.sum_nonneg fun i _ => pos _ hf _ _, ?_, ?_⟩
        · change P n (D (G f))
          have h : D (G f) = fun m d => G (E f) m d + f m (d+1) := by
            funext m d
            dsimp [D, G, E]
            rw [Finset.sum_range_succ, Finset.sum_sub_distrib, show m+1-m+d=d+1 by omega, add_sub_right_comm]
            congr 2
            apply Finset.sum_congr rfl
            intro i hi
            have := Finset.mem_range.mp hi
            rw [show m+1-i+d=m-i+d+1 by omega]
          rw [h]
          exact add n _ _ (ih _ (diff f hf).2) (sy _ hf n)
        · simpa only [E, Finset.sum_sub_distrib, Nat.add_assoc] using ih _ (diff f hf).2
    · intro f hf n
      induction n generalizing f with
      | zero => exact fun m d => Finset.sum_nonneg fun i _ => pos _ hf _ _
      | succ n ih =>
        refine ⟨fun m d => Finset.sum_nonneg fun i _ => pos _ hf _ _, ?_, ?_⟩
        · simpa only [D, Finset.sum_range_succ, add_sub_cancel_left] using hf n
        · simpa only [E, Finset.sum_sub_distrib] using ih _ (diff f hf).2
    · intro f hf n
      induction n generalizing f with
      | zero => exact fun m d => pos _ hf _ _
      | succ n ih =>
        refine ⟨fun m d => pos _ hf _ _, ?_, ?_⟩ <;> simpa only [D,E,Nat.add_right_comm _ 1, Nat.add_assoc,Nat.add_comm 1] using ih _ (diff f hf).1

theorem p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 :
    ∀ n k : ℕ, 3 * 2^k < 2*n → n ≤ 3 * 2^k → taglio n = 2^k
  :=
  by
    intro n k hl hu
    cases k with
    | zero =>
      simp only [pow_zero] at *
      simp [taglio, show n < 4 by omega]
    | succ k =>
      rw [pow_succ] at hl hu
      have hp : 0 < (2:ℕ)^k := by positivity
      have hlog : Nat.log 2 ((n-1)/3) = k := by
        apply Nat.log_eq_of_pow_le_of_lt_pow
        · omega
        · rw [pow_succ]
          omega
      simp only [taglio, if_neg (show ¬ n < 4 by omega), hlog]

theorem p3_lemma_6f3891fcb4ff49e494c21827b23e327e :
    (∀ (α : Type) (H : ℕ → α) (op : α → α → α) (C : α → α → Prop) (U : α → α → α → α → Prop),
     (∀ a b, op a b = op b a) →
     (∀ n, 2 ≤ n → H n = op (H (taglio n)) (H (n-taglio n))) →
     (∀ i, 1 ≤ i → C (H i) (H i)) →
     (∀ a b d, C a b → C b d → C a d) →
     (∀ a b A B, C a A → C b B → C (op a b) (op A B)) →
     (∀ x y, 1 ≤ x → x ≤ y → U (H y) (H x) (H x) (H y)) →
     (∀ x y a b A B, 1 ≤ x → x ≤ y → U a b A B → U (op (H x) a) (op (H y) b) (op (H x) A) (op (H y) B)) →
     (∀ a b A B, U a b A B → C (op a b) (op A B)) →
     (∀ a b A B, U a b A B → ∀ i, 1 ≤ i → C (op (op (H i) a) b) (op (op (H i) A) B)) →
     ∀ i j, 1 ≤ i → 1 ≤ j → C (op (H i) (H j)) (H (i+j))) → (∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
    ∃ R : Forma → Forma → Forma → Forma → Prop,
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → R (harding b) (harding a) (harding a) (harding b)) ∧
    (∀ a b A B : Forma, ∀ i j : ℕ, 1 ≤ i → i ≤ j → R a b A B → R (nodo (harding i) a) (nodo (harding j) b) (nodo (harding i) A) (nodo (harding j) B)) ∧
    (∀ a b A B : Forma, R a b A B → ∀ z, s (nodo a b) z ≤ s (nodo A B) z) ∧
    (∀ a b A B : Forma, R a b A B → ∀ C z, s (nodo (nodo C a) b) z ≤ s (nodo (nodo C A) B) z) ∧
    (∀ a b A B a' b' : Forma, s a = s a' → s b = s b' → R a b A B → R a' b' A B)) → (∀ s : Forma → ℕ → ℕ,
        (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
        (∀ A B : Forma, s (nodo A B) 0 = 0) →
        (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
        ∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z)
  :=
  by
    intro hgen hrel s hleaf hzero hsucc n i z hi hin
    obtain ⟨R,hr1,hr2,hr3,hr4,-⟩ := hrel s hleaf hzero hsucc
    let H := fun n => s (harding n)
    let op := fun (f g : ℕ → ℕ) (k : ℕ) => match k with | 0 => 0 | j+1 => fusione f g j
    let U := fun a b A B : ℕ → ℕ => ∃ i j I J, R i j I J ∧ a=s i ∧ b=s j ∧ A=s I ∧ B=s J
    have hn : ∀ a b, op (s a) (s b) = s (nodo a b) := by
      intro a b
      funext k
      cases k with
      | zero => exact (hzero a b).symm
      | succ k => exact (hsucc a b k).symm
    have main : ∀ i j, 1 ≤ i → 1 ≤ j → op (H i) (H j) ≤ H (i+j) := by
      apply hgen (ℕ → ℕ) H op (· ≤ ·) U
      · intro a b
        funext k
        cases k with
        | zero => rfl
        | succ k => exact prec_121d2f20 a b k
      · intro m hm
        unfold H
        rw [harding_of_two_le hm, hn]
      · exact fun _ _ => le_rfl
      · exact fun _ _ _ => le_trans
      · intro a b A B hA hB k
        cases k with
        | zero => exact le_rfl
        | succ k => exact fusione_mono a A b B hA hB k
      · intro x y hx hy
        exact ⟨_,_,_,_,hr1 x y hx hy,rfl,rfl,rfl,rfl⟩
      · rintro x y a b A B hx hy ⟨u,v,w,t,h,rfl,rfl,rfl,rfl⟩
        exact ⟨_,_,_,_,hr2 u v w t x y hx hy h,hn _ _,hn _ _,hn _ _,hn _ _⟩
      · rintro a b A B ⟨u,v,w,t,h,rfl,rfl,rfl,rfl⟩
        rw [hn,hn]
        exact hr3 u v w t h
      · rintro a b A B ⟨u,v,w,t,h,rfl,rfl,rfl,rfl⟩ k _
        unfold H
        rw [hn,hn,hn,hn]
        exact hr4 u v w t h (harding k)
    specialize main i (n-i) hi (by omega)
    unfold H at main
    rw [hn, Nat.add_sub_of_le hin.le] at main
    exact main z

theorem p3_lemma_90c67e9114a94282a4f253ca033ae04d :
    ∀ a b : ℕ, 1 ≤ a → a ≤ b → (a = taglio (a+b) ∨ b = taglio (a+b)) ∨ (∃ k : ℕ, 2^k < a ∧ b < 2^(k+1)) ∨ (∃ k : ℕ, a < 2^k ∧ 2^k < b)
  :=
  by
    intro a b ha hab
    let k := Nat.log 2 a
    have hl : 2 ^ k ≤ a := Nat.pow_log_le_self 2 (by omega)
    have hu : a < 2 ^ (k+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) a
    by_cases hb : 2^(k+1) < b
    · exact Or.inr (Or.inr ⟨k+1, hu, hb⟩)
    have hp : (2:ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
    by_cases he : a = 2^k
    · left; left
      exact he.trans (p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 (a+b) k (by omega) (by omega)).symm
    by_cases hf : b = 2^(k+1)
    · left; right
      exact hf.trans (p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 (a+b) (k+1) (by omega) (by omega)).symm
    exact Or.inr (Or.inl ⟨k, by omega, by omega⟩)

theorem p3_lemma_a15f971f406f4df2a82cbd572cc839f0 :
    ∀ n : ℕ, taglio n = (if n < 4 then 1 else 2 ^ (Nat.log 2 ((n - 1) / 3) + 1))
  :=
  by intro n; rfl

theorem p3_lemma_a87cb162646c4134963430a352f88192 :
    ∀ n : ℕ, 4 ≤ n → 0 < taglio n ∧ taglio n < n
  :=
  by
    intro n hn
    rw [p3_lemma_a15f971f406f4df2a82cbd572cc839f0 n]
    have hnot : ¬ n < 4 := by omega
    rw [if_neg hnot]
    let q := (n - 1) / 3
    have hq : 0 < q := by dsimp [q]; omega
    have hpow : 2 ^ Nat.log 2 q ≤ q :=
      p3_lemma_27ebbc050e574f9b948dff45a49fb4f9 q hq
    constructor
    · exact Nat.pow_pos (by omega)
    · calc
        2 ^ (Nat.log 2 q + 1) = 2 ^ Nat.log 2 q * 2 := by rw [pow_succ]
        _ ≤ q * 2 := Nat.mul_le_mul_right 2 hpow
        _ = 2 * q := by omega
        _ < n := by dsimp [q]; omega

theorem p3_lemma_b5cb1bfb587047028efefc0572406f22 :
    let D := fun (f : ℕ → ℕ → ℤ) m d => f (m+1) d - f m d
    let E := fun (f : ℕ → ℕ → ℤ) m d => f m (d+1) - f m d
    let P := Nat.rec (motive := fun _ => (ℕ → ℕ → ℤ) → Prop) (fun f => ∀ m d, 0 ≤ f m d) (fun _ p f => (∀ m d, 0 ≤ f m d) ∧ p (D f) ∧ p (E f))
    let Q := fun f => ∀ n : ℕ, P n f
    let O : Forma → ℕ → ℤ := Forma.rec (motive := fun _ => ℕ → ℤ) (fun _ => 1) (fun _ _ f g x => ∑ i ∈ Finset.range x, f i * g i)
    let M := fun (f g : ℕ → ℤ) (x y : ℕ) => f x * g (x+y)
    let R := fun a b A B : Forma => Q (M (O A) (O B) - M (O a) (O b)) ∧ Q ((M (O A) (O B) - M (O a) (O b)) + (M (O B) (O A) - M (O b) (O a)))
    (∀ a b : Forma, Q (M (O a) (O b) - M (O b) (O a)) → R b a a b) ∧
    (∀ a b A B C F : Forma, Q (M (O C) (O F) - M (O F) (O C)) → R a b A B → R (nodo C a) (nodo F b) (nodo C A) (nodo F B)) ∧
    (∀ a b A B : Forma, R a b A B → Q (fun x _ => O (nodo A B) x - O (nodo a b) x)) ∧
    (∀ a b A B : Forma, R a b A B → ∀ C, Q (fun x _ => O (nodo (nodo C A) B) x - O (nodo (nodo C a) b) x))
  :=
  by
    intro D E P Q O M R
    obtain ⟨h0,h1,ha,hm,hs,hg,hi,hd⟩ := p3_lemma_4a036f2a65c24d1eb7dee053d409461e
    have ax : ∀ F, Q F → Q (fun x _ => F x 0) := by
      intro F h n
      induction n generalizing F with
      | zero => exact fun m d => h 0 m 0
      | succ n ih =>
        refine ⟨fun m d => h 0 m 0, ih (D F) (fun k => (h (k+1)).2.1), ?_⟩
        change P n (E (fun x _ => F x 0))
        have he : E (fun x _ => F x 0) = (fun _ _ => 0) := by funext x d; simp [E]
        rw [he]
        exact h0 n
    have ht : ∀ F, Q F → Q (fun x _ => ∑ i ∈ Finset.range x, F i 0) := fun F h => hi _ (ax _ h)
    have ho : ∀ a : Forma, Q (fun x _ => O a x) := by
      intro a
      induction a with
      | foglia => exact h1
      | nodo a b ia ib => exact hi _ (hm _ _ ia ib)
    have hM : ∀ a b, Q (M (O a) (O b)) := fun a b => hm _ _ (ho a) (hd _ (ho b))
    refine ⟨?_,?_,?_,?_⟩
    · intro a b h
      refine ⟨h,?_⟩
      rw [sub_add_sub_cancel, sub_self]
      exact h0
    · intro a b A B C F hc hr
      obtain ⟨hu,hv⟩ := p3_lemma_0e36e440a633407589250847a3c797dd Q ha hm (O a) (O b) (O A) (O B) (O C) (O F) (hM C F) (hM F C) hc hr.1 hr.2
      exact p3_lemma_33696123965745a6a4add1ffaccd0bcc Q ha hg hs ht _ _ _ _ hu hv
    · intro a b A B h
      convert ht _ h.1 using 1
      funext x d
      simp only [O,M,Pi.sub_apply,Finset.sum_sub_distrib,Nat.add_zero]
    · intro a b A B h C
      convert ht _ (hg _ (hm _ _ (ho C) h.1)) using 1
      funext x d
      simp only [O,M,Pi.sub_apply,Nat.add_zero,← Finset.sum_sub_distrib,Finset.sum_mul]
      refine Finset.sum_congr rfl fun i hi => ?_
      refine Finset.sum_congr rfl fun j hj => ?_
      have := Finset.mem_range.mp hj
      rw [show j+(i-j)=i by omega]
      ring

theorem p3_lemma_cb78914fefd842b99e7738cdc2658bff :
    ∀ (α : Type) (H : ℕ → α) (op : α → α → α), (∀ a b, op a b = op b a) → (∀ n, 2 ≤ n → H n = op (H (taglio n)) (H (n-taglio n))) → ∀ k n : ℕ, 2*2^k ≤ n → n ≤ 4*2^k → ∃ x y : ℕ, 2^k ≤ x ∧ x ≤ y ∧ y ≤ 2*2^k ∧ x+y=n ∧ H n = op (H x) (H y)
  :=
  by
    intro α H op hc hr k n hl hu
    have hp : 0 < (2:ℕ)^k := by positivity
    have h := hr n (by omega)
    by_cases h3 : n ≤ 3 * 2^k
    · rw [p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 n k (by omega) h3] at h
      exact ⟨2^k, n-2^k, le_rfl, by omega, by omega, by omega, h⟩
    · have hs : (2:ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
      rw [p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 n (k+1) (by omega) (by omega), hc] at h
      exact ⟨n-2^(k+1), 2^(k+1), by omega, by omega, by omega, by omega, h⟩

theorem p3_lemma_c26f69428d294e3b9bb120bf747f8b9c :
    ∀ (α : Type) (H : ℕ → α) (op : α → α → α) (C : α → α → Prop) (U : α → α → α → α → Prop),
     (∀ a b, op a b = op b a) →
     (∀ n, 2 ≤ n → H n = op (H (taglio n)) (H (n-taglio n))) →
     (∀ i, 1 ≤ i → C (H i) (H i)) →
     (∀ a b d, C a b → C b d → C a d) →
     (∀ a b A B, C a A → C b B → C (op a b) (op A B)) →
     (∀ x y, 1 ≤ x → x ≤ y → U (H y) (H x) (H x) (H y)) →
     (∀ x y a b A B, 1 ≤ x → x ≤ y → U a b A B → U (op (H x) a) (op (H y) b) (op (H x) A) (op (H y) B)) →
     ∀ N : ℕ, (∀ i j, 1 ≤ i → 1 ≤ j → i+j < N → C (op (H i) (H j)) (H (i+j))) →
     ∀ k a b : ℕ, 2^k < a → a ≤ b → b < 2^(k+1) → a+b ≤ N →
     ∃ (u v : ℕ) (A B : α), 2^k ≤ u ∧ v ≤ 2^(k+1) ∧ u < a ∧ u+v=a+b ∧ U (H a) (H b) A B ∧ C A (H u) ∧ C B (H v)
  :=
  by
    intro α H op C U hc hr hrefl ht hm hs he N hN k
    induction k with
    | zero =>
      intro a b ha hab hb hsum
      norm_num at ha hb
      omega
    | succ k ih =>
      intro a b ha hab hb hsum
      have hp : 0 < (2:ℕ)^k := by positivity
      have hp1 : (2:ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
      have hp2 : (2:ℕ)^(k+1+1) = 2^(k+1) * 2 := pow_succ _ _
      obtain ⟨x,r,hx,hxr,hrb,hae,haH⟩ := p3_lemma_cb78914fefd842b99e7738cdc2658bff α H op hc hr k a (by omega) (by omega)
      obtain ⟨s,y,hsl,hsy,hy,hbe,hbH⟩ := p3_lemma_cb78914fefd842b99e7738cdc2658bff α H op hc hr k b (by omega) (by omega)
      have hinner : ∃ (u v : ℕ) (A B : α), 2^k ≤ u ∧ v ≤ 2^(k+1) ∧ u < r ∧ u+v=r+s ∧ U (H r) (H s) A B ∧ C A (H u) ∧ C B (H v) := by
        by_cases hrs : r ≤ s
        · exact ih r s (by omega) hrs (by omega) (by omega)
        · exact ⟨s,r,H s,H r,hsl,by omega,by omega,by omega,hs s r (by omega) (by omega),hrefl s (by omega),hrefl r (by omega)⟩
      obtain ⟨u,v,A,B,hu,hv,hur,huv,hU,hA,hB⟩ := hinner
      refine ⟨x+u,y+v,op (H x) A,op (H y) B,by omega,by omega,by omega,by omega,?_,?_,?_⟩
      · rw [haH,hbH,hc (H s) (H y)]
        exact he x y _ _ _ _ (by omega) (by omega) hU
      · exact ht _ _ _ (hm _ _ _ _ (hrefl x (by omega)) hA) (hN x u (by omega) (by omega) (by omega))
      · exact ht _ _ _ (hm _ _ _ _ (hrefl y (by omega)) hB) (hN y v (by omega) (by omega) (by omega))

theorem p3_lemma_95f85b0115b14d3396522f1ef86abf72 :
    ∀ (α : Type) (H : ℕ → α) (op : α → α → α) (C : α → α → Prop) (U : α → α → α → α → Prop),
     (∀ a b, op a b = op b a) →
     (∀ n, 2 ≤ n → H n = op (H (taglio n)) (H (n-taglio n))) →
     (∀ i, 1 ≤ i → C (H i) (H i)) →
     (∀ a b d, C a b → C b d → C a d) →
     (∀ a b A B, C a A → C b B → C (op a b) (op A B)) →
     (∀ x y, 1 ≤ x → x ≤ y → U (H y) (H x) (H x) (H y)) →
     (∀ x y a b A B, 1 ≤ x → x ≤ y → U a b A B → U (op (H x) a) (op (H y) b) (op (H x) A) (op (H y) B)) →
     (∀ a b A B, U a b A B → C (op a b) (op A B)) →
     (∀ a b A B, U a b A B → ∀ i, 1 ≤ i → C (op (op (H i) a) b) (op (op (H i) A) B)) →
     ∀ i j, 1 ≤ i → 1 ≤ j → C (op (H i) (H j)) (H (i+j))
  :=
  by
    intro α H op C U hc hr hrefl ht hm hs he hpair hrot
    have aux : ∀ N i j : ℕ, 1 ≤ i → 1 ≤ j → i+j=N → C (op (H i) (H j)) (H N) := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N ih =>
        have hN : ∀ i j : ℕ, 1 ≤ i → 1 ≤ j → i+j < N → C (op (H i) (H j)) (H (i+j)) :=
          fun i j hi hj hlt => ih (i+j) hlt i j hi hj rfl
        have exch := p3_lemma_c26f69428d294e3b9bb120bf747f8b9c α H op C U hc hr hrefl ht hm hs he N hN
        have hcan : ∀ a b : ℕ, 1 ≤ a → 1 ≤ b → a+b=N → (a = taglio (a+b) ∨ b = taglio (a+b)) → C (op (H a) (H b)) (H N) := by
          intro a b ha hb hsum hh
          rw [hsum] at hh
          have h := hr N (by omega)
          rcases hh with h1 | h2
          · rw [← h1, show N-a=b by omega] at h
            rw [← h]
            exact hrefl N (by omega)
          · rw [← h2, show N-b=a by omega, hc] at h
            rw [← h]
            exact hrefl N (by omega)
        have inside : ∀ k a b : ℕ, 2^k ≤ a → a ≤ b → b ≤ 2^(k+1) → a+b=N → C (op (H a) (H b)) (H N) := by
          intro k a
          induction a using Nat.strong_induction_on with
          | _ a ia =>
            intro b ha hab hb hsum
            have hp : 0 < (2:ℕ)^k := by positivity
            have hp1 : (2:ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
            by_cases h1 : a = 2^k
            · exact hcan a b (by omega) (by omega) hsum (Or.inl (h1.trans (p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 (a+b) k (by omega) (by omega)).symm))
            by_cases h2 : b = 2^(k+1)
            · exact hcan a b (by omega) (by omega) hsum (Or.inr (h2.trans (p3_lemma_5a7cda06a1df42aeb4210b0557fe5c89 (a+b) (k+1) (by omega) (by omega)).symm))
            obtain ⟨u,v,A,B,hu,hv,hua,huv,hU,hA,hB⟩ := exch k a b (by omega) hab (by omega) (by omega)
            exact ht _ _ _ (hpair _ _ _ _ hU) (ht _ _ _ (hm _ _ _ _ hA hB) (ia u hua v hu (by omega) hv (by omega)))
        have outer : ∀ d a b : ℕ, 1 ≤ a → 1 ≤ b → a ≤ d → b ≤ d → a+b=N → C (op (H a) (H b)) (H N) := by
          intro d
          induction d with
          | zero => intro a b ha hb had hbd; omega
          | succ d id =>
            have ordered : ∀ a b : ℕ, 1 ≤ a → a ≤ b → b ≤ d+1 → a+b=N → C (op (H a) (H b)) (H N) := by
              intro a b ha hab hbd hsum
              rcases p3_lemma_90c67e9114a94282a4f253ca033ae04d a b ha hab with h | ⟨k,hl,hu⟩ | ⟨k,hl,hu⟩
              · exact hcan a b ha (by omega) hsum h
              · exact inside k a b hl.le hab hu.le hsum
              cases k with
              | zero => norm_num at hl; omega
              | succ k =>
                have hp : 0 < (2:ℕ)^k := by positivity
                have hp1 : (2:ℕ)^(k+1) = 2^k * 2 := pow_succ _ _
                have spl : ∃ l r : ℕ, 1 ≤ l ∧ l ≤ r ∧ l+r=b ∧ (r ≤ a → 2^k ≤ l) ∧ H b = op (H l) (H r) := by
                  by_cases h4 : b ≤ 4*2^k
                  · obtain ⟨l,r,hpl,hlr,hrb,heq,hb⟩ := p3_lemma_cb78914fefd842b99e7738cdc2658bff α H op hc hr k b (by omega) h4
                    exact ⟨l,r,by omega,hlr,heq,fun _ => hpl,hb⟩
                  · have hpos := taglio_pos b
                    have hlt := taglio_lt (n:=b) (by omega)
                    have heq := hr b (by omega)
                    by_cases hle : taglio b ≤ b-taglio b
                    · exact ⟨taglio b,b-taglio b,by omega,hle,by omega,by omega,heq⟩
                    · rw [hc] at heq
                      exact ⟨b-taglio b,taglio b,by omega,by omega,by omega,by omega,heq⟩
                obtain ⟨l,r,hpl,hlr,heq,hlp,hb⟩ := spl
                rw [hc (H a) (H b),hb]
                by_cases hra : r ≤ a
                · obtain ⟨u,v,A,B,hu',hv,hua,huv,hU,hA,hB⟩ := exch k r a (by omega) hra hl (by omega)
                  have hl' := hlp hra
                  have hh := ht _ _ _ (hm _ _ _ _ (hrefl l hpl) hA) (hN l u hpl (by omega) (by omega))
                  exact ht _ _ _ (hrot _ _ _ _ hU l hpl) (ht _ _ _ (hm _ _ _ _ hh hB) (id (l+u) v (by omega) (by omega) (by omega) (by omega) (by omega)))
                · have hh := hN l a hpl ha (by omega)
                  exact ht _ _ _ (hrot _ _ _ _ (hs a r ha (by omega)) l hpl) (ht _ _ _ (hm _ _ _ _ hh (hrefl r (by omega))) (id (l+a) r (by omega) (by omega) (by omega) (by omega) (by omega)))
            intro a b ha hb had hbd hsum
            by_cases hab : a ≤ b
            · exact ordered a b ha hab hbd hsum
            · rw [hc]
              exact ordered b a hb (by omega) had (by omega)
        intro i j hi hj heq
        exact outer N i j hi hj (by omega) (by omega) heq
    exact fun i j hi hj => aux (i+j) i j hi hj rfl

theorem p3_lemma_edef0d9d7c2b435798aba5c08f27edd2 :
    ∀ n : ℕ, 4 ≤ n → n % 3 ≠ 0 → taglio (n + 1) = taglio n
  :=
  by
    intro n hn hmod
    rw [p3_lemma_a15f971f406f4df2a82cbd572cc839f0 (n + 1), p3_lemma_a15f971f406f4df2a82cbd572cc839f0 n]
    have hn1 : ¬ n + 1 < 4 := by omega
    have hn0 : ¬ n < 4 := by omega
    rw [if_neg hn1, if_neg hn0]
    have hd : (n + 1 - 1) / 3 = (n - 1) / 3 := by omega
    rw [hd]

theorem p3_lemma_92267a0a325b43cb881e15508ddd4fbc :
    ∀ n : ℕ, 4 ≤ n → taglio (n + 1) = taglio n ∨ (n = 3 * taglio n ∧ taglio (n + 1) = 2 * taglio n)
  :=
  by
    intro n hn
    by_cases hmod : n % 3 = 0
    · rw [p3_lemma_a15f971f406f4df2a82cbd572cc839f0 (n + 1), p3_lemma_a15f971f406f4df2a82cbd572cc839f0 n]
      have hnot1 : ¬ n + 1 < 4 := by omega
      have hnot0 : ¬ n < 4 := by omega
      rw [if_neg hnot1, if_neg hnot0]
      obtain ⟨p, hp⟩ : ∃ p, n = 3 * p := by
        refine ⟨n / 3, ?_⟩
        omega
      subst n
      have hp2 : 2 ≤ p := by omega
      have hq0 : (3 * p - 1) / 3 = p - 1 := by omega
      have hq1 : ((3 * p + 1) - 1) / 3 = p := by omega
      rw [hq1, hq0]
      have hmono : Nat.log 2 (p - 1) ≤ Nat.log 2 p := by
        apply Nat.log_mono_right
        omega
      have hsucc : Nat.log 2 p ≤ Nat.log 2 (p - 1) + 1 := by
        have hh := p3_lemma_2ce8c2aebb45483b86a0c99d1551cd7e (p - 1)
        simpa [Nat.sub_add_cancel (by omega : 1 ≤ p)] using hh
      have hcases : Nat.log 2 p = Nat.log 2 (p - 1) ∨ Nat.log 2 p = Nat.log 2 (p - 1) + 1 := by omega
      rcases hcases with heq | hjump
      · left
        rw [heq]
      · right
        have hlow : 2 ^ Nat.log 2 p ≤ p :=
          p3_lemma_27ebbc050e574f9b948dff45a49fb4f9 p (by omega)
        have hupp : p - 1 < 2 ^ (Nat.log 2 (p - 1) + 1) :=
          Nat.lt_pow_succ_log_self (hb := by omega) (x := p - 1)
        have hupp' : p - 1 < 2 ^ Nat.log 2 p := by
          simpa [← hjump] using hupp
        have hp_eq : p = 2 ^ Nat.log 2 p := by omega
        have hcut0 : 2 ^ (Nat.log 2 (p - 1) + 1) = p := by
          rw [← hjump]
          exact hp_eq.symm
        have hcut1 : 2 ^ (Nat.log 2 p + 1) = 2 * p := by
          calc
            2 ^ (Nat.log 2 p + 1) = 2 ^ Nat.log 2 p * 2 := by rw [pow_succ]
            _ = p * 2 := by rw [← hp_eq]
            _ = 2 * p := by omega
        constructor
        · rw [hcut0]
        · rw [hcut1, hcut0]
    · exact Or.inl (p3_lemma_edef0d9d7c2b435798aba5c08f27edd2 n hn hmod)

theorem p3_lemma_553a2be80e8b4a55935ebf01c92eccf7 :
    ∀ n : ℕ, 2 ≤ n → min (taglio n) (n - taglio n) ≤ min (taglio (n + 1)) (n + 1 - taglio (n + 1)) ∧ max (taglio n) (n - taglio n) ≤ max (taglio (n + 1)) (n + 1 - taglio (n + 1))
  :=
  by
    intro n hn
    by_cases hsmall : n < 4
    · interval_cases n <;> norm_num [taglio]
    · have hn4 : 4 ≤ n := by omega
      have hbounds := p3_lemma_a87cb162646c4134963430a352f88192 n hn4
      rcases p3_lemma_92267a0a325b43cb881e15508ddd4fbc n hn4 with hstable | ⟨hjump, hdouble⟩
      · let a : ℕ := taglio n
        let b : ℕ := n - taglio n
        have hrem : n + 1 - taglio n = b + 1 := by
          dsimp [b]
          omega
        by_cases hab : a ≤ b
        · have hab' : a ≤ b + 1 := by omega
          constructor
          · change min a b ≤ min (taglio (n + 1)) (n + 1 - taglio (n + 1))
            rw [hstable, hrem, min_eq_left hab, min_eq_left hab']
          · change max a b ≤ max (taglio (n + 1)) (n + 1 - taglio (n + 1))
            rw [hstable, hrem, max_eq_right hab, max_eq_right hab']
            omega
        · have hba : b < a := by omega
          have hba' : b + 1 ≤ a := by omega
          constructor
          · change min a b ≤ min (taglio (n + 1)) (n + 1 - taglio (n + 1))
            rw [hstable, hrem, min_eq_right (le_of_lt hba), min_eq_right hba']
            omega
          · change max a b ≤ max (taglio (n + 1)) (n + 1 - taglio (n + 1))
            rw [hstable, hrem, max_eq_left (le_of_lt hba), max_eq_left hba']
            all_goals omega
      · let a : ℕ := taglio n
        have hrem : n - taglio n = 2 * a := by
          dsimp [a]
          omega
        have hnext : n + 1 - 2 * taglio n = a + 1 := by
          dsimp [a]
          omega
        have ha : 1 ≤ a := by
          dsimp [a]
          omega
        have hle : a ≤ 2 * a := by omega
        have hle' : a + 1 ≤ 2 * a := by omega
        constructor
        · change min a (n - taglio n) ≤ min (taglio (n + 1)) (n + 1 - taglio (n + 1))
          rw [hrem, hdouble, hnext, min_eq_left hle, min_eq_right hle']
          omega
        · change max a (n - taglio n) ≤ max (taglio (n + 1)) (n + 1 - taglio (n + 1))
          rw [hrem, hdouble, hnext, max_eq_right hle, max_eq_left hle']
          all_goals omega

theorem p3_lemma_fb8810f8d0b246a0b82ce30fcef46b22 :
    let D := fun (f : ℕ → ℕ → ℤ) m d => f (m+1) d - f m d
    let E := fun (f : ℕ → ℕ → ℤ) m d => f m (d+1) - f m d
    let P := Nat.rec (motive := fun _ => (ℕ → ℕ → ℤ) → Prop) (fun f => ∀ m d, 0 ≤ f m d) (fun _ p f => (∀ m d, 0 ≤ f m d) ∧ p (D f) ∧ p (E f))
    let Q := fun f => ∀ n : ℕ, P n f
    ∀ O : ℕ → ℕ → ℤ, (∀ m, O 1 m = 1) → (∀ n m, 2 ≤ n → O n m = ∑ i ∈ Finset.range m, O (taglio n) i * O (n-taglio n) i) →
     (∀ a, 1 ≤ a → Q (fun m _ => O a m)) ∧ (∀ a b, 1 ≤ a → a ≤ b → Q (fun m d => O a m * O b (m+d) - O b m * O a (m+d)))
  :=
  by
    intro D E P Q O ho hr
    obtain ⟨zero,one,add,mul,integ,tri,first,sl⟩ := p3_lemma_4a036f2a65c24d1eb7dee053d409461e
    have pos (a : ℕ) (ha : 1 ≤ a) : Q (fun m _ => O a m) := by
      induction a using Nat.strong_induction_on with
      | _ a ih =>
        by_cases h : a = 1
        · subst a
          simp only [ho]
          exact one
        have ht := taglio_lt (n := a) (by omega)
        have hp := taglio_pos a
        simp only [hr a _ (by omega)]
        exact first _ (mul _ _ (ih _ ht hp) (ih (a-taglio a) (by omega) (by omega)))
    refine ⟨pos, ?_⟩
    let l := fun a => min (taglio a) (a-taglio a)
    let r := fun a => max (taglio a) (a-taglio a)
    have step (a) (ha : 2 ≤ a) : 1 ≤ l a ∧ l a < a ∧ 1 ≤ r a ∧ r a < a := by
      have := taglio_lt ha
      have := taglio_pos a
      dsimp [l,r]
      omega
    have mono (a b) (ha : 2 ≤ a) (hab : a ≤ b) : l a ≤ l b ∧ r a ≤ r b := by
      induction b, hab using Nat.le_induction with
      | base => exact ⟨le_rfl, le_rfl⟩
      | succ b hb ih =>
        have hh := p3_lemma_553a2be80e8b4a55935ebf01c92eccf7 b (by omega)
        exact ⟨ih.1.trans hh.1, ih.2.trans hh.2⟩
    let F := fun a i => O (l a) i * O (r a) i
    have splitO (a) (ha : 2 ≤ a) (m) : O a m = ∑ i ∈ Finset.range m, F a i := by
      rw [hr a m ha]
      rcases le_total (taglio a) (a-taglio a) with h | h
      · simp only [F,l,r,min_eq_left h,max_eq_right h]
      · simp only [F,l,r,min_eq_right h,max_eq_left h,mul_comm]
    intro a b ha hab
    induction b using Nat.strong_induction_on generalizing a with
    | _ b ih =>
      by_cases h : a = 1
      · subst a
        simp only [ho,one_mul,mul_one]
        have hb : Q (D (fun m _ => O b m)) := by
          intro n
          have hs : (∀ m d : ℕ, 0 ≤ O b m) ∧ P n (D (fun m _ => O b m)) ∧ P n (E (fun m _ => O b m)) := pos b hab (n+1)
          exact hs.2.1
        have H := integ _ (sl _ hb)
        have he : (fun m d => O b (m+d) - O b m) = (fun m d => ∑ i ∈ Finset.range d, D (fun j _ => O b j) (m+i) 0) := by
          funext m d
          induction d with
          | zero => simp
          | succ d ih =>
            rw [Finset.sum_range_succ, ← ih]
            dsimp [D]
            rw [Nat.add_succ]
            ring
        rw [he]
        exact H
      obtain ⟨hal,_,har,_⟩ := step a (by omega)
      obtain ⟨hbl,hbl',hbr,hbr'⟩ := step b (by omega)
      obtain ⟨ml,mr⟩ := mono a b (by omega) hab
      have q : Q (fun m d => F a m * F b (m+d) - F b m * F a (m+d)) := by
        have t := add _ _ (mul _ _ (ih _ hbl' _ hal ml) (mul _ _ (pos _ har) (sl _ (pos _ hbr)))) (mul _ _ (ih _ hbr' _ har mr) (mul _ _ (pos _ hbl) (sl _ (pos _ hal))))
        convert t using 1
        funext m d
        dsimp [F]
        ring
      have H := integ _ (tri _ q)
      have he : (fun m d => O a m * O b (m+d) - O b m * O a (m+d)) = (fun m d => ∑ i ∈ Finset.range d, ∑ j ∈ Finset.range m, (F a j * F b (j+(m-j+i)) - F b j * F a (j+(m-j+i)))) := by
        funext m d
        simp only [splitO a (by omega), splitO b (by omega), Finset.sum_range_add]
        have eq : (∑ i ∈ Finset.range d, ∑ j ∈ Finset.range m, (F a j * F b (j+(m-j+i)) - F b j * F a (j+(m-j+i)))) = (∑ i ∈ Finset.range d, ((∑ j ∈ Finset.range m, F a j) * F b (m+i) - (∑ j ∈ Finset.range m, F b j) * F a (m+i))) := by
          apply Finset.sum_congr rfl
          intro i _
          rw [Finset.sum_mul,Finset.sum_mul,← Finset.sum_sub_distrib]
          apply Finset.sum_congr rfl
          intro j hj
          have := Finset.mem_range.mp hj
          rw [show j+(m-j+i)=m+i by omega]
        rw [eq, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        ring
      rw [he]
      exact H

theorem p3_lemma_367e42d515cf4650a1dd301e0f48ffb3 :
    ∀ s : Forma → ℕ → ℕ, (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) → (∀ A B : Forma, s (nodo A B) 0 = 0) → (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
    ∃ R : Forma → Forma → Forma → Forma → Prop,
    (∀ a b : ℕ, 1 ≤ a → a ≤ b → R (harding b) (harding a) (harding a) (harding b)) ∧
    (∀ a b A B : Forma, ∀ i j : ℕ, 1 ≤ i → i ≤ j → R a b A B → R (nodo (harding i) a) (nodo (harding j) b) (nodo (harding i) A) (nodo (harding j) B)) ∧
    (∀ a b A B : Forma, R a b A B → ∀ z, s (nodo a b) z ≤ s (nodo A B) z) ∧
    (∀ a b A B : Forma, R a b A B → ∀ C z, s (nodo (nodo C a) b) z ≤ s (nodo (nodo C A) B) z) ∧
    (∀ a b A B a' b' : Forma, s a = s a' → s b = s b' → R a b A B → R a' b' A B)
  :=
  by
    intro s hleaf hzero hsucc
    let D := fun (f : ℕ → ℕ → ℤ) m d => f (m+1) d - f m d
    let E := fun (f : ℕ → ℕ → ℤ) m d => f m (d+1) - f m d
    let P := Nat.rec (motive := fun _ => (ℕ → ℕ → ℤ) → Prop) (fun f => ∀ m d, 0 ≤ f m d) (fun _ p f => (∀ m d, 0 ≤ f m d) ∧ p (D f) ∧ p (E f))
    let Q := fun f => ∀ n : ℕ, P n f
    let O : Forma → ℕ → ℤ := Forma.rec (motive := fun _ => ℕ → ℤ) (fun _ => 1) (fun _ _ f g x => ∑ i ∈ Finset.range x, f i * g i)
    let M := fun (f g : ℕ → ℤ) (x y : ℕ) => f x * g (x+y)
    let U := fun a b A B : Forma => Q (M (O A) (O B) - M (O a) (O b)) ∧ Q ((M (O A) (O B) - M (O a) (O b)) + (M (O B) (O A) - M (O b) (O a)))
    let R := fun a b A B : Forma => ∃ c d : Forma, s a = s c ∧ s b = s d ∧ U c d A B
    have hn : ∀ a b c d : Forma, s a = s c → s b = s d → s (nodo a b) = s (nodo c d) := by
      intro a b c d hac hbd
      funext z
      cases z with
      | zero => rw [hzero,hzero]
      | succ k => rw [hsucc,hsucc,hac,hbd]
    have tp := (p3_lemma_fb8810f8d0b246a0b82ce30fcef46b22 (fun n => O (harding n)) (by intro m; rw [harding_one]) (by intro n m h; rw [harding_of_two_le h])).2
    obtain ⟨hb,hp,hq,hr⟩ := p3_lemma_b5cb1bfb587047028efefc0572406f22
    have ext := p3_lemma_4835890f2aee4e8b957c4f0056e54f98 s hleaf hzero hsucc
    refine ⟨R,?_,?_,?_,?_,?_⟩
    · intro a b ha hab
      exact ⟨_,_,rfl,rfl,hb _ _ (tp a b ha hab)⟩
    · rintro a b A B i j hi hij ⟨c,d,hc,hd,h⟩
      exact ⟨_,_,hn _ _ _ _ rfl hc,hn _ _ _ _ rfl hd,hp c d A B _ _ (tp i j hi hij) h⟩
    · rintro a b A B ⟨c,d,hc,hd,h⟩
      rw [hn _ _ _ _ hc hd]
      exact ext _ _ (hq c d A B h)
    · rintro a b A B ⟨c,d,hc,hd,h⟩ C
      rw [hn _ _ _ _ (hn C a C c rfl hc) hd]
      exact ext _ _ (hr c d A B h C)
    · rintro a b A B x y hx hy ⟨c,d,hc,hd,h⟩
      exact ⟨c,d,hx.symm.trans hc,hy.symm.trans hd,h⟩


-- Lo stesso enunciato riletto dopo i lemmi: deve essere identico
theorem enunciato_invariato : EnunciatoDR14Tagli = (∀ s : Forma → ℕ → ℕ,
    (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
    (∀ A B : Forma, s (nodo A B) 0 = 0) →
    (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
    ∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z) := rfl

theorem dr14_tagli_controllo : EnunciatoDR14Tagli := p3_lemma_6f3891fcb4ff49e494c21827b23e327e p3_lemma_95f85b0115b14d3396522f1ef86abf72 p3_lemma_367e42d515cf4650a1dd301e0f48ffb3

#print axioms dr14_tagli_controllo
#print axioms enunciato_invariato

-- Il nucleo con il suo enunciato originale
theorem dr14_tagli_v : ∀ s : Forma → ℕ → ℕ,
    (∀ z : ℕ, s foglia z = if z = 0 then 1 else 0) →
    (∀ A B : Forma, s (nodo A B) 0 = 0) →
    (∀ (A B : Forma) (z : ℕ), s (nodo A B) (z + 1) = fusione (s A) (s B) z) →
    ∀ n i z : ℕ, 1 ≤ i → i < n → s (nodo (harding i) (harding (n - i))) z ≤ s (harding n) z :=
  dr14_tagli_controllo

-- Riduzione della seconda campagna (rinominata) e sue dipendenze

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

theorem dr14_riduzione_stanze : ∀ s : Forma → ℕ → ℕ,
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

-- Congettura 14 (ii), con l'enunciato del file originale, a partire dalla sola ricorrenza
theorem dr14_ii_dalla_ricorrenza
    (ric : ∀ (A B : Forma) (z : ℕ), (nodo A B).storie (z + 1) = fusione (Forma.storie A) (Forma.storie B) z) :
    ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, T.storie z ≤ (harding n).storie z :=
  dr14_riduzione_stanze Forma.storie Forma.storie_foglia Forma.storie_nodo_zero ric
    (dr14_tagli_v Forma.storie Forma.storie_foglia Forma.storie_nodo_zero ric)

#print axioms dr14_tagli_v
#print axioms dr14_riduzione_stanze
#print axioms dr14_ii_dalla_ricorrenza

/-! # The recurrence for tie-permitting labeled histories

`(nodo A B).storie (z + 1) = ∑ c ∈ coperture z, A.storie c.1.card * B.storie c.2.card`:
the root takes event `0`; the remaining events `1, …, z` split into the set used by the left
subtree and the set used by the right subtree, which together cover all of them; renumbering
each set increasingly gives a history of each subtree. -/

namespace Ricorrenza

/-- `f` increases strictly along `R`: related distinct points get increasing values. -/
def Str {X β : Type*} [LT β] (R : X → X → Prop) (f : X → β) : Prop :=
  ∀ p q, R p q → p ≠ q → f p < f q

/-- Transport along a bijection of the domain. -/
theorem natCard_trasporta {X Y β : Type*} [LT β] (e : X ≃ Y) (R : Y → Y → Prop) :
    Nat.card {f : Y → β // Function.Surjective f ∧ Str R f} =
      Nat.card {g : X → β // Function.Surjective g ∧ Str (fun x y => R (e x) (e y)) g} := by
  refine Nat.card_congr
    { toFun := fun f => ⟨f.1 ∘ e, f.2.1.comp e.surjective,
        fun x y hR hne => f.2.2 (e x) (e y) hR (fun h => hne (e.injective h))⟩
      invFun := fun g => ⟨g.1 ∘ e.symm, g.2.1.comp e.symm.surjective, fun p q hR hne => by
        have h1 : R (e (e.symm p)) (e (e.symm q)) := by simpa using hR
        exact g.2.2 (e.symm p) (e.symm q) h1 (fun h => hne (e.symm.injective h))⟩
      left_inv := fun f => Subtype.ext (funext fun y => by simp)
      right_inv := fun g => Subtype.ext (funext fun x => by simp) }

/-- Renumbering: strict maps onto `Fin S.card` correspond to strict maps with image `S`. -/
theorem natCard_rinumera {X : Type*} [Fintype X] (R : X → X → Prop) {z : ℕ}
    (S : Finset (Fin z)) :
    Nat.card {g : X → Fin S.card // Function.Surjective g ∧ Str R g} =
      Nat.card {f : X → Fin z // Finset.univ.image f = S ∧ Str R f} := by
  have e : Fin S.card ≃o {x // x ∈ S} := S.orderIsoOfFin rfl
  have h1 : Nat.card {g : X → Fin S.card // Function.Surjective g ∧ Str R g} =
      Nat.card {h : X → {x // x ∈ S} // Function.Surjective h ∧ Str R h} :=
    Nat.card_congr
      { toFun := fun g => ⟨fun x => e (g.1 x), e.surjective.comp g.2.1,
          fun p q hR hne => e.lt_iff_lt.mpr (g.2.2 p q hR hne)⟩
        invFun := fun h => ⟨fun x => e.symm (h.1 x), e.symm.surjective.comp h.2.1,
          fun p q hR hne => e.symm.lt_iff_lt.mpr (h.2.2 p q hR hne)⟩
        left_inv := fun g => Subtype.ext (funext fun x => e.symm_apply_apply (g.1 x))
        right_inv := fun h => Subtype.ext (funext fun x => e.apply_symm_apply (h.1 x)) }
  have h2 : Nat.card {h : X → {x // x ∈ S} // Function.Surjective h ∧ Str R h} =
      Nat.card {f : X → Fin z // Finset.univ.image f = S ∧ Str R f} :=
    Nat.card_congr
      { toFun := fun h => ⟨fun x => (h.1 x).1, by
            ext y
            simp only [Finset.mem_image, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, rfl⟩
              exact (h.1 x).2
            · intro hy
              obtain ⟨x, hx⟩ := h.2.1 ⟨y, hy⟩
              exact ⟨x, by rw [hx]⟩,
          fun p q hR hne => Subtype.coe_lt_coe.mpr (h.2.2 p q hR hne)⟩
        invFun := fun f => ⟨fun x => ⟨f.1 x, by
              have hx := Finset.mem_image_of_mem f.1 (Finset.mem_univ x)
              rwa [f.2.1] at hx⟩, by
            rintro ⟨y, hy⟩
            have hy' := hy
            rw [← f.2.1] at hy'
            obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hy'
            exact ⟨x, Subtype.ext hx⟩,
          fun p q hR hne => Subtype.coe_lt_coe.mp (f.2.2 p q hR hne)⟩
        left_inv := fun h => Subtype.ext (funext fun x => Subtype.ext rfl)
        right_inv := fun f => Subtype.ext (funext fun x => rfl) }
  exact h1.trans h2

/-- Counting pairs of maps by their pair of images, which must cover `Fin z`. -/
theorem natCard_fibre {α β : Type*} [Fintype α] [Fintype β] {z : ℕ}
    (P : (α → Fin z) → Prop) (Q : (β → Fin z) → Prop) :
    Nat.card {q : (α → Fin z) × (β → Fin z) //
        P q.1 ∧ Q q.2 ∧ Finset.univ.image q.1 ∪ Finset.univ.image q.2 = Finset.univ} =
      ∑ c ∈ coperture z, Nat.card {u : α → Fin z // Finset.univ.image u = c.1 ∧ P u} *
        Nat.card {v : β → Fin z // Finset.univ.image v = c.2 ∧ Q v} := by
  classical
  simp only [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [Finset.card_eq_sum_card_fiberwise
    (f := fun q : (α → Fin z) × (β → Fin z) => (Finset.univ.image q.1, Finset.univ.image q.2))
    (t := coperture z)]
  · refine Finset.sum_congr rfl fun c hc => ?_
    have hc' : c.1 ∪ c.2 = Finset.univ := by
      simpa [coperture] using hc
    rw [← Finset.card_product]
    congr 1
    ext ⟨u, v⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, Prod.ext_iff]
    constructor
    · rintro ⟨⟨hP, hQ, -⟩, h1, h2⟩
      exact ⟨⟨h1, hP⟩, h2, hQ⟩
    · rintro ⟨⟨h1, hP⟩, h2, hQ⟩
      exact ⟨⟨hP, hQ, by rw [h1, h2]; exact hc'⟩, h1, h2⟩
  · intro q hq
    simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hq
    simp only [coperture, Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and]
    exact hq.2.2

variable (A B : Forma)

/-- The internal nodes of `nodo A B`: the root, then those of `A`, then those of `B`. -/
def radice :
    Option ({p // p ∈ A.interni} ⊕ {p // p ∈ B.interni}) → {p // p ∈ (nodo A B).interni}
  | none => ⟨[], by simp [Forma.interni]⟩
  | some (Sum.inl a) => ⟨false :: a.1, by simp [Forma.interni, a.2]⟩
  | some (Sum.inr b) => ⟨true :: b.1, by simp [Forma.interni, b.2]⟩

@[simp] theorem radice_none : (radice A B none).1 = [] := rfl

@[simp] theorem radice_inl (a : {p // p ∈ A.interni}) :
    (radice A B (some (Sum.inl a))).1 = false :: a.1 := rfl

@[simp] theorem radice_inr (b : {p // p ∈ B.interni}) :
    (radice A B (some (Sum.inr b))).1 = true :: b.1 := rfl

theorem radice_inj : Function.Injective (radice A B) := by
  intro x y h
  have h' : (radice A B x).1 = (radice A B y).1 := congrArg Subtype.val h
  rcases x with _ | (a | b) <;> rcases y with _ | (a' | b')
  · rfl
  · exact absurd h' (by simp)
  · exact absurd h' (by simp)
  · exact absurd h' (by simp)
  · rw [radice_inl, radice_inl, List.cons.injEq] at h'
    rw [Subtype.ext h'.2]
  · exact absurd h' (by simp)
  · exact absurd h' (by simp)
  · exact absurd h' (by simp)
  · rw [radice_inr, radice_inr, List.cons.injEq] at h'
    rw [Subtype.ext h'.2]

theorem radice_surj : Function.Surjective (radice A B) := by
  rintro ⟨p, hp⟩
  simp only [Forma.interni, Finset.mem_insert, Finset.mem_union, Finset.mem_map,
    Function.Embedding.coeFn_mk] at hp
  rcases hp with rfl | ⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩
  · exact ⟨none, rfl⟩
  · exact ⟨some (Sum.inl ⟨a, ha⟩), rfl⟩
  · exact ⟨some (Sum.inr ⟨b, hb⟩), rfl⟩

/-- A history of `nodo A B`: the root at event `0`, then `u` and `v` shifted by one. -/
def unisci {α β : Type*} {z : ℕ} (u : α → Fin z) (v : β → Fin z) : Option (α ⊕ β) → Fin (z + 1)
  | none => 0
  | some (Sum.inl a) => (u a).succ
  | some (Sum.inr b) => (v b).succ

theorem unisci_surj {α β : Type*} [Fintype α] [Fintype β] {z : ℕ} (u : α → Fin z)
    (v : β → Fin z) (h : Finset.univ.image u ∪ Finset.univ.image v = Finset.univ) :
    Function.Surjective (unisci u v) := by
  intro y
  rcases Fin.eq_zero_or_eq_succ y with rfl | ⟨j, rfl⟩
  · exact ⟨none, rfl⟩
  · have hj : j ∈ Finset.univ.image u ∪ Finset.univ.image v := by
      rw [h]; exact Finset.mem_univ j
    rcases Finset.mem_union.mp hj with hj | hj
    · obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨some (Sum.inl a), rfl⟩
    · obtain ⟨b, -, rfl⟩ := Finset.mem_image.mp hj
      exact ⟨some (Sum.inr b), rfl⟩

theorem unisci_str {z : ℕ} (u : {p // p ∈ A.interni} → Fin z) (v : {p // p ∈ B.interni} → Fin z)
    (hu : Str (fun p q : {p // p ∈ A.interni} => p.1 <+: q.1) u)
    (hv : Str (fun p q : {p // p ∈ B.interni} => p.1 <+: q.1) v) :
    Str (fun x y => (radice A B x).1 <+: (radice A B y).1) (unisci u v) := by
  rintro (_ | (a | b)) (_ | (a' | b')) hR hne
  · exact absurd rfl hne
  · exact Fin.succ_pos _
  · exact Fin.succ_pos _
  · simp at hR
  · have hR' : a.1 <+: a'.1 := by simpa using hR
    have hne' : a ≠ a' := fun h => hne (by rw [h])
    exact Fin.succ_lt_succ_iff.mpr (hu a a' hR' hne')
  · simp at hR
  · simp at hR
  · simp at hR
  · have hR' : b.1 <+: b'.1 := by simpa using hR
    have hne' : b ≠ b' := fun h => hne (by rw [h])
    exact Fin.succ_lt_succ_iff.mpr (hv b b' hR' hne')

theorem unisci_inj {α β : Type*} {z : ℕ} {u u' : α → Fin z} {v v' : β → Fin z}
    (h : unisci u v = unisci u' v') : u = u' ∧ v = v' := by
  constructor
  · funext a
    exact Fin.succ_injective _ (congrFun h (some (Sum.inl a)))
  · funext b
    exact Fin.succ_injective _ (congrFun h (some (Sum.inr b)))

theorem unisci_inv {z : ℕ}
    (g : Option ({p // p ∈ A.interni} ⊕ {p // p ∈ B.interni}) → Fin (z + 1))
    (hs : Function.Surjective g)
    (hst : Str (fun x y => (radice A B x).1 <+: (radice A B y).1) g) :
    ∃ u v, Str (fun p q : {p // p ∈ A.interni} => p.1 <+: q.1) u ∧
      Str (fun p q : {p // p ∈ B.interni} => p.1 <+: q.1) v ∧
      Finset.univ.image u ∪ Finset.univ.image v = Finset.univ ∧ unisci u v = g := by
  have hlt : ∀ s, g none < g (some s) := fun s => hst none (some s) (by simp) (by simp)
  have hne : ∀ s, g (some s) ≠ 0 := fun s h =>
    absurd (lt_of_lt_of_eq (hlt s) h) (Fin.not_lt_zero _)
  have h0 : g none = 0 := by
    obtain ⟨x, hx⟩ := hs 0
    rcases x with _ | s
    · exact hx
    · exact absurd hx (hne s)
  refine ⟨fun a => (g (some (Sum.inl a))).pred (hne _),
    fun b => (g (some (Sum.inr b))).pred (hne _), ?_, ?_, ?_, ?_⟩
  · intro a a' hR hne'
    simp only [Fin.pred_lt_pred_iff]
    exact hst (some (Sum.inl a)) (some (Sum.inl a')) (by simpa using hR) (by simpa using hne')
  · intro b b' hR hne'
    simp only [Fin.pred_lt_pred_iff]
    exact hst (some (Sum.inr b)) (some (Sum.inr b')) (by simpa using hR) (by simpa using hne')
  · ext y
    simp only [Finset.mem_union, Finset.mem_image, Finset.mem_univ, true_and, iff_true]
    obtain ⟨x, hx⟩ := hs y.succ
    rcases x with _ | (a | b)
    · exact absurd (h0.symm.trans hx) (Fin.succ_ne_zero y).symm
    · exact Or.inl ⟨a, (Fin.pred_eq_iff_eq_succ _).mpr hx⟩
    · exact Or.inr ⟨b, (Fin.pred_eq_iff_eq_succ _).mpr hx⟩
  · funext x
    rcases x with _ | (a | b)
    · exact h0.symm
    · exact Fin.succ_pred _ (hne _)
    · exact Fin.succ_pred _ (hne _)

theorem natCard_nucleo (z : ℕ) :
    Nat.card {q : ({p // p ∈ A.interni} → Fin z) × ({p // p ∈ B.interni} → Fin z) //
        Str (fun p q : {p // p ∈ A.interni} => p.1 <+: q.1) q.1 ∧
        Str (fun p q : {p // p ∈ B.interni} => p.1 <+: q.1) q.2 ∧
        Finset.univ.image q.1 ∪ Finset.univ.image q.2 = Finset.univ} =
      Nat.card {g : Option ({p // p ∈ A.interni} ⊕ {p // p ∈ B.interni}) → Fin (z + 1) //
        Function.Surjective g ∧ Str (fun x y => (radice A B x).1 <+: (radice A B y).1) g} := by
  refine Nat.card_eq_of_bijective
    (fun q => ⟨unisci q.1.1 q.1.2, unisci_surj _ _ q.2.2.2, unisci_str A B _ _ q.2.1 q.2.2.1⟩)
    ⟨?_, ?_⟩
  · intro q q' h
    obtain ⟨h1, h2⟩ := unisci_inj (congrArg Subtype.val h)
    exact Subtype.ext (Prod.ext h1 h2)
  · intro g
    obtain ⟨u, v, hu, hv, huv, hg⟩ := unisci_inv A B g.1 g.2.1 g.2.2
    exact ⟨⟨(u, v), hu, hv, huv⟩, Subtype.ext hg⟩

theorem storie_eq_natCard (T : Forma) (k : ℕ) :
    T.storie k = Nat.card {f : {p // p ∈ T.interni} → Fin k //
      Function.Surjective f ∧ Str (fun p q : {p // p ∈ T.interni} => p.1 <+: q.1) f} := by
  unfold Forma.storie
  exact (Nat.card_eq_fintype_card).symm

/-- The recurrence, summed over the pairs of event sets that cover `Fin z`. -/
theorem storie_nodo_succ_cop (z : ℕ) :
    (nodo A B).storie (z + 1) = ∑ c ∈ coperture z, A.storie c.1.card * B.storie c.2.card := by
  rw [storie_eq_natCard]
  refine (natCard_trasporta (Equiv.ofBijective (radice A B) ⟨radice_inj A B, radice_surj A B⟩)
    _).trans ?_
  refine (natCard_nucleo A B z).symm.trans ?_
  refine (natCard_fibre (Str (fun p q : {p // p ∈ A.interni} => p.1 <+: q.1))
    (Str (fun p q : {p // p ∈ B.interni} => p.1 <+: q.1))).trans ?_
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [storie_eq_natCard, storie_eq_natCard, natCard_rinumera, natCard_rinumera]

end Ricorrenza

/-- The recurrence for tie-permitting labeled histories: the root takes the first event. -/
theorem storie_nodo_succ (A B : Forma) (z : ℕ) :
    (nodo A B).storie (z + 1) = fusione (Forma.storie A) (Forma.storie B) z := by
  rw [prec_79dc12f4]
  exact Ricorrenza.storie_nodo_succ_cop A B z

/-- Dickey–Rosenberg, Conjecture 14 (ii), with the statement of the original file. -/
theorem dr14_ii :
    ∀ (n : ℕ) (T : Forma), T.foglie = n → ∀ z : ℕ, T.storie z ≤ (harding n).storie z :=
  dr14_ii_dalla_ricorrenza storie_nodo_succ

#print axioms storie_nodo_succ
#print axioms dr14_ii
