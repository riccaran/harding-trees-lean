import Mathlib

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

#print axioms Ricorrenza.storie_nodo_succ_cop
