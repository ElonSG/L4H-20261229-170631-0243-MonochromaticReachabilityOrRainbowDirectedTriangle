import TournamentTarget
import Mathlib

open Function Relation
open scoped BigOperators

namespace TransitiveTournament

variable {V : Type}

/-- A color-preserving automorphism of the arcs of a directed graph. -/
structure PreservesColor (D : Digraph V) (c : V → V → Fin 3) (e : Equiv.Perm V) : Prop where
  adj_iff : ∀ x y, D.Adj (e x) (e y) ↔ D.Adj x y
  color_eq : ∀ x y, D.Adj x y → c (e x) (e y) = c x y

def ColorTransitive (D : Digraph V) (c : V → V → Fin 3) : Prop :=
  ∀ x y, ∃ e : Equiv.Perm V, PreservesColor D c e ∧ e x = y

def Step (D : Digraph V) (c : V → V → Fin 3) (i : Fin 3) (x y : V) : Prop :=
  D.Adj x y ∧ c x y = i

abbrev Reach (D : Digraph V) (c : V → V → Fin 3) (i : Fin 3) :=
  ReflTransGen (Step D c i)

variable {D : Digraph V} {c : V → V → Fin 3}

private theorem PreservesColor.step_iff {e : Equiv.Perm V} (h : PreservesColor D c e)
    (i : Fin 3) (x y : V) : Step D c i (e x) (e y) ↔ Step D c i x y := by
  constructor
  · rintro ⟨ha, hc⟩
    have hxy := (h.adj_iff x y).mp ha
    exact ⟨hxy, (h.color_eq x y hxy).symm.trans hc⟩
  · rintro ⟨ha, hc⟩
    exact ⟨(h.adj_iff x y).mpr ha, (h.color_eq x y ha).trans hc⟩

private theorem PreservesColor.reach_iff {e : Equiv.Perm V} (h : PreservesColor D c e)
    (i : Fin 3) (x y : V) : Reach D c i (e x) (e y) ↔ Reach D c i x y := by
  constructor
  · intro hp
    have hm := hp.lift e.symm fun u v huv =>
      (h.step_iff i (e.symm u) (e.symm v)).mp (by simpa using huv)
    change Reach D c i (e.symm (e x)) (e.symm (e y)) at hm
    simpa using hm
  · intro hp
    exact hp.lift e fun u v huv => (h.step_iff i u v).mpr huv

private theorem reach_symm [Fintype V] (h : ColorTransitive D c) (i : Fin 3)
    {x y : V} (hxy : Reach D c i x y) : Reach D c i y x := by
  obtain ⟨e, he, hxe⟩ := h x y
  have hstep : ∀ k : ℕ, Reach D c i (e^[k] x) (e^[k + 1] x) := by
    intro k
    induction k with
    | zero => simpa [hxe] using hxy
    | succ k ih =>
      simpa only [iterate_succ_apply'] using
        (he.reach_iff i (e^[k] x) (e^[k + 1] x)).mpr ih
  have hchain : ∀ k : ℕ, Reach D c i y (e^[k + 1] x) := by
    intro k
    induction k with
    | zero =>
      simpa [hxe] using (ReflTransGen.refl : Reach D c i y y)
    | succ k ih => exact ih.trans (hstep (k + 1))
  obtain ⟨k, hk, hpow⟩ := isOfFinOrder_of_finite e
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hk)
  have hreturn : e^[m + 1] x = x := by
    have hp := (isPeriodicPt_mul_iff_pow_eq_one e).mp hpow
    change ((e : V → V)^[m + 1]) x = x
    rw [← Equiv.Perm.coe_pow, hp]
    rfl
  simpa [hreturn] using hchain m

private theorem odd_card [Fintype V] [Nonempty V] (ht : tournamentOn D)
    (h : ColorTransitive D c) : Odd (Fintype.card V) := by
  classical
  let sumOut (x : V) : ℕ := ∑ y : V, if D.Adj x y then 1 else 0
  let sumIn (x : V) : ℕ := ∑ y : V, if D.Adj y x then 1 else 0
  have ho (x y : V) : sumOut x = sumOut y := by
    obtain ⟨e, he, hxe⟩ := h x y
    calc
      sumOut x = ∑ z : V, (if D.Adj (e x) (e z) then 1 else 0) := by
        simp [sumOut, he.adj_iff]
      _ = sumOut y := by
        rw [Equiv.sum_comp e (fun z : V => if D.Adj (e x) z then (1 : ℕ) else 0)]
        simp [sumOut, hxe]
  have hi (x y : V) : sumIn x = sumIn y := by
    obtain ⟨e, he, hxe⟩ := h x y
    calc
      sumIn x = ∑ z : V, (if D.Adj (e z) (e x) then 1 else 0) := by
        simp [sumIn, he.adj_iff]
      _ = sumIn y := by
        rw [Equiv.sum_comp e (fun z : V => if D.Adj z (e x) then (1 : ℕ) else 0)]
        simp [sumIn, hxe]
  let x : V := Classical.choice inferInstance
  have hsum : (∑ y, sumOut y) = ∑ y, sumIn y := Finset.sum_comm
  have heq : sumOut x = sumIn x := by
    have hmul : Fintype.card V * sumOut x = Fintype.card V * sumIn x := by
      simpa only [fun y => ho y x, fun y => hi y x, Finset.sum_const, Finset.card_univ, smul_eq_mul] using hsum
    exact Nat.eq_of_mul_eq_mul_left Fintype.card_pos hmul
  have hterm (y : V) :
      (if D.Adj x y then (1 : ℕ) else 0) + (if D.Adj y x then 1 else 0) +
        (if x = y then 1 else 0) = 1 := by
    by_cases hxy : x = y
    · subst y
      simp [ht.1 x]
    · by_cases ha : D.Adj y x <;> simp [hxy, ha, (ht.2 x y hxy)]
  have hn : sumOut x + sumIn x + 1 = Fintype.card V := by
    simpa [sumOut, sumIn, Finset.sum_add_distrib] using
      (Finset.sum_congr rfl fun y (_ : y ∈ Finset.univ) => hterm y)
  exact ⟨sumOut x, by omega⟩

private theorem class_count [Fintype V] (h : ColorTransitive D c) (i : Fin 3) (x : V) :
    ∃ n : ℕ, Fintype.card V = n * Nat.card {y // Reach D c i x y} ∧
      (n = 1 → ∀ y, Reach D c i x y) := by
  classical
  let s : Setoid V :=
    ⟨Reach D c i, ⟨fun _ => .refl, fun hxy => reach_symm h i hxy, fun hxy hyz => hxy.trans hyz⟩⟩
  let q : V → Quotient s := Quotient.mk s
  let : Fintype (Quotient s) := Fintype.ofFinite _
  have hfiber (j : Quotient s) :
      Fintype.card {y // q y = j} = Nat.card {y // Reach D c i x y} := by
    obtain ⟨v, rfl⟩ : ∃ v, q v = j := Quotient.exists_rep j
    obtain ⟨e, he, hxe⟩ := h x v
    let iso : {y // Reach D c i x y} ≃ {y // q y = q v} :=
      (Equiv.subtypeEquiv e fun z => by
        change Reach D c i x z ↔ q (e z) = q v
        rw [← hxe]
        exact ((he.reach_iff i x z).symm).trans
          ⟨fun hreach => Quotient.sound (reach_symm h i hreach),
            fun hquot => reach_symm h i (Quotient.exact hquot)⟩)
    simpa only [Nat.card_eq_fintype_card] using (Fintype.card_congr iso).symm
  refine ⟨Fintype.card (Quotient s), ?_, ?_⟩
  · rw [← Fintype.card_congr (Equiv.sigmaFiberEquiv q), Fintype.card_sigma]
    simp [hfiber]
  · intro hcard y
    have hsub : Subsingleton (Quotient s) := Fintype.card_le_one_iff_subsingleton.mp hcard.le
    exact Quotient.exact (hsub.allEq (q x) (q y))

private theorem all_colors_cover [Fintype V] (ht : tournamentOn D)
    (h : ColorTransitive D c) (x y : V) : ∃ i, Reach D c i x y := by
  by_cases hxy : x = y
  · subst y
    exact ⟨0, .refl⟩
  by_cases hforward : D.Adj x y
  · exact ⟨c x y, .single ⟨hforward, rfl⟩⟩
  · have hback : D.Adj y x := by
      by_contra hyx
      exact hforward ((ht.2 x y hxy).mpr hyx)
    exact ⟨c y x, reach_symm h _ (.single ⟨hback, rfl⟩)⟩

theorem one_color_connects [Fintype V] [Nonempty V] (ht : tournamentOn D)
    (h : ColorTransitive D c) : ∃ i, ∀ x y, Reach D c i x y := by
  classical
  let x : V := Classical.choice inferInstance
  suffices ∃ i, ∀ y, Reach D c i x y by
    obtain ⟨i, hi⟩ := this
    exact ⟨i, fun u v => (reach_symm h i (hi u)).trans (hi v)⟩
  by_contra! hproper
  let shell (i : Fin 3) := Finset.univ.filter fun y : V => y ≠ x ∧ Reach D c i x y
  have hsmall (i : Fin 3) : 3 * ((shell i).card + 1) ≤ Fintype.card V := by
    obtain ⟨k, hfactor, hfull⟩ := class_count h i x
    have hk1 : k ≠ 1 := fun hk => (hproper i).choose_spec (hfull hk _)
    have hodd : Odd (Fintype.card V) := odd_card ht h
    rw [hfactor, Nat.odd_mul] at hodd
    have hk : 3 ≤ k := by
      obtain ⟨m, hm⟩ := hodd.1
      omega
    have hshell :
        Nat.card {y // Reach D c i x y} = (shell i).card + 1 := by
      rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
      rw [show (Finset.univ.filter (Reach D c i x)) = insert x (shell i) from by
        ext y
        by_cases hy : y = x
        · subst y
          simp [Reach, ReflTransGen.refl]
        · simp [shell, hy]]
      rw [Finset.card_insert_of_notMem (by simp [shell])]
    rw [hfactor, hshell]
    exact Nat.mul_le_mul_right _ hk
  have hcover : Finset.univ.erase x ⊆ shell 0 ∪ shell 1 ∪ shell 2 := by
    intro y hy
    have hne := (Finset.mem_erase.mp hy).1
    obtain ⟨i, hi⟩ := all_colors_cover ht h x y
    simp only [Finset.mem_union, shell, Finset.mem_filter, Finset.mem_univ, true_and]
    fin_cases i
    · exact Or.inl (Or.inl ⟨hne, hi⟩)
    · exact Or.inl (Or.inr ⟨hne, hi⟩)
    · exact Or.inr ⟨hne, hi⟩
  have hbound : Fintype.card V - 1 ≤ (shell 0).card + (shell 1).card + (shell 2).card := by
    have hfirst := Finset.card_le_card hcover
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ] at hfirst
    exact hfirst.trans ((Finset.card_union_le _ _).trans
      (Nat.add_le_add_right (Finset.card_union_le (shell 0) (shell 1)) _))
  have hn : 0 < Fintype.card V := Fintype.card_pos
  have h0 := hsmall 0
  have h1 := hsmall 1
  have h2 := hsmall 2
  omega

theorem frozen_disjunction_of_colorTransitive [Fintype V] [Nonempty V]
    (ht : tournamentOn D) (h : ColorTransitive D c) :
    rainbowTriangle D c ∨ monoSource D c := by
  obtain ⟨i, hi⟩ := one_color_connects ht h
  right
  let x : V := Classical.choice inferInstance
  refine ⟨x, fun y hne => ⟨Step D c i, fun _ _ hp => hp.1, ?_, ?_⟩⟩
  · intro e f
    exact e.property.2.trans f.property.2.symm
  · exact (reflTransGen_iff_eq_or_transGen.mp (hi x y)).resolve_left hne

end TransitiveTournament

#print axioms TransitiveTournament.one_color_connects
#print axioms TransitiveTournament.frozen_disjunction_of_colorTransitive
