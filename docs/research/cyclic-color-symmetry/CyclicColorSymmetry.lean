-- SPDX-License-Identifier: CC-BY-4.0
import TournamentTarget
import Mathlib.Algebra.Group.Fin.Basic
import Mathlib.Dynamics.PeriodicPts.Lemmas
import Mathlib.GroupTheory.Perm.Cycle.Type
import Mathlib.Tactic

namespace CyclicColorSymmetry
open Function

variable {V : Type} {D : Digraph V} {c : V → V → Fin 3}

/-- The graph symmetry simultaneously increments all colors modulo three. -/
def RotatesColors (T : Digraph V) (colors : V → V → Fin 3) (g : V → V) : Prop :=
  (∀ x y, T.Adj (g x) (g y) ↔ T.Adj x y) ∧
  (∀ x y, T.Adj x y → colors (g x) (g y) = colors x y + 1)

def colorIncrement (j : ℕ) : Fin 3 := ⟨j % 3, Nat.mod_lt _ (by decide)⟩

private theorem colorIncrement_succ (j : ℕ) : colorIncrement (j + 1) = colorIncrement j + 1 := by
  apply Fin.ext
  simp only [colorIncrement, Fin.val_add]
  change (j + 1) % 3 = (j % 3 + 1) % 3
  omega

theorem iterate_preserves {g : V → V} (hg : RotatesColors D c g) (j : ℕ) (x y : V) :
    D.Adj (g^[j] x) (g^[j] y) ↔ D.Adj x y := by
  induction j with
  | zero => rfl
  | succ j ih => simpa only [iterate_succ_apply', hg.1] using ih

theorem iterate_rotates {g : V → V} (hg : RotatesColors D c g) (j : ℕ) (x y : V)
    (hxy : D.Adj x y) :
    c (g^[j] x) (g^[j] y) = c x y + colorIncrement j := by
  induction j with
  | zero => simp [colorIncrement]
  | succ j ih =>
    rw [iterate_succ_apply', iterate_succ_apply', hg.2 _ _ ((iterate_preserves hg j x y).2 hxy),
      ih, colorIncrement_succ, add_assoc]

private theorem additiveCast_eq_zero (j : ℕ) :
    colorIncrement j = 0 ↔ 3 ∣ j := by
  rw [Fin.ext_iff]
  exact Nat.dvd_iff_mod_eq_zero.symm

private theorem rainbow_from_increment {a r : Fin 3} (hr : r ≠ 0) :
    rainbow (fun i : Fin 3 => if i = 0 then a else if i = 1 then a + r else a + r + r) := by
  unfold rainbow Function.Injective
  revert hr a r
  decide +kernel

private theorem rainbow_from_reverse_increment {a r : Fin 3} (hr : r ≠ 0) :
    rainbow (fun i : Fin 3 => if i = 0 then a + r + r else if i = 1 then a + r else a) := by
  unfold rainbow Function.Injective
  revert hr a r
  decide +kernel

/-- A cyclic action on three distinct vertices induces a rainbow triangle if its color
increment is nonzero. -/
theorem orbit_triple_rainbow {g : V → V} (hg : RotatesColors D c g)
    (ht : tournamentOn D) (j : ℕ) (hj : ¬ 3 ∣ j) {x : V}
    (hxy : x ≠ g^[j] x) (hcycle : g^[j] (g^[j] (g^[j] x)) = x) :
    rainbowTriangle D c := by
  let y := g^[j] x
  let z := g^[j] y
  have step₁ : g^[j] x = y := rfl
  have step₂ : g^[j] y = z := rfl
  have step₃ : g^[j] z = x := hcycle
  have hr : colorIncrement j ≠ 0 := fun h => hj ((additiveCast_eq_zero j).1 h)
  by_cases harc : D.Adj x y
  · have h₁ := (iterate_preserves hg j x y).2 harc
    rw [step₁, step₂] at h₁
    have h₂ := (iterate_preserves hg j y z).2 h₁
    rw [step₂, step₃] at h₂
    have hc₁ := iterate_rotates hg j x y harc
    rw [step₁, step₂] at hc₁
    have hc₂ := iterate_rotates hg j y z h₁
    rw [step₂, step₃] at hc₂
    exact ⟨x, y, z, harc, h₁, h₂, by rw [hc₂, hc₁]; exact rainbow_from_increment hr⟩
  · have harc' := (ht.2 y x hxy.symm).2 harc
    have h₁ := (iterate_preserves hg j y x).2 harc'
    rw [step₂, step₁] at h₁
    have h₂ := (iterate_preserves hg j z y).2 h₁
    rw [step₃, step₂] at h₂
    have hc₁ := iterate_rotates hg j y x harc'
    rw [step₂, step₁] at hc₁
    have hc₂ := iterate_rotates hg j z y h₁
    rw [step₃, step₂] at hc₂
    refine ⟨x, z, y, h₂, h₁, harc', ?_⟩
    rw [hc₂, hc₁]
    exact rainbow_from_reverse_increment hr

/-- Nonfixed vertex orbits have length divisible by nine. -/
theorem nine_dvd_period {g : V → V} (hg : RotatesColors D c g)
    (ht : tournamentOn D) (hfree : ¬ rainbowTriangle D c) {x : V} (hx : g x ≠ x) :
    9 ∣ minimalPeriod g x := by
  let L := minimalPeriod g x
  have hperiod : g^[L] x = x := iterate_minimalPeriod
  have hperiod' : g^[L] (g x) = g x := by
    rw [← iterate_succ_apply, iterate_succ_apply', hperiod]
  have hcolor {u v : V} (ha : D.Adj u v)
      (hu : g^[L] u = u) (hv : g^[L] v = v) : 3 ∣ L := by
    have h := iterate_rotates hg L u v ha
    rw [hu, hv] at h
    apply (additiveCast_eq_zero L).1
    exact add_left_cancel (h.symm.trans (add_zero _).symm)
  have hdvd : 3 ∣ L := by
    by_cases h : D.Adj x (g x)
    · exact hcolor h hperiod hperiod'
    · exact hcolor ((ht.2 (g x) x hx).2 h) hperiod' hperiod
  obtain ⟨k, hk⟩ := hdvd
  by_contra h9
  have hk3 : ¬ 3 ∣ k := by
    rintro ⟨j, rfl⟩
    exact h9 ⟨j, by dsimp [L] at hk; omega⟩
  have hpositive : 0 < k := by
    by_contra h
    exact hk3 (by simp [show k = 0 by omega])
  have hdistinct : x ≠ g^[k] x := by
    intro eq
    have hp : IsPeriodicPt g k x := eq.symm
    have hdk : L ∣ k := hp.minimalPeriod_dvd
    have hle := Nat.le_of_dvd hpositive hdk
    omega
  have hcycle : g^[k] (g^[k] (g^[k] x)) = x := by
    rw [← iterate_add_apply, ← iterate_add_apply, show k + k + k = L by omega, hperiod]
  exact hfree (orbit_triple_rainbow hg ht k hk3 hdistinct hcycle)

/-- Two distinct fixed vertices would fix an edge, in conflict with its changed color. -/
theorem fixed_vertices_subsingleton {g : V → V} (hg : RotatesColors D c g)
    (ht : tournamentOn D) {x y : V} (hx : g x = x) (hy : g y = y) : x = y := by
  by_contra h
  have no_edge {u v : V} (hu : g u = u) (hv : g v = v) : ¬ D.Adj u v := by
    intro h
    have hc := hg.2 u v h
    rw [hu, hv] at hc
    have hbad : ∀ a : Fin 3, a ≠ a + 1 := by decide
    exact hbad _ hc
  exact no_edge hy hx ((ht.2 y x (Ne.symm h)).2 (no_edge hx hy))

/-- A tournament automorphism cannot have an even vertex orbit. -/
theorem period_is_odd [Finite V] {g : Equiv.Perm V}
    (hpres : ∀ a b, D.Adj (g a) (g b) ↔ D.Adj a b) (ht : tournamentOn D) (x : V) :
    Odd (minimalPeriod g x) := by
  let n := minimalPeriod g x
  have hperiodic : x ∈ periodicPts g := by
    rw [injective_iff_periodicPts_eq_univ.mp g.injective]
    exact Set.mem_univ x
  have hn : 0 < n := minimalPeriod_pos_of_mem_periodicPts hperiodic
  rw [Nat.odd_iff]
  by_contra hp
  have heven : 2 * (n / 2) = n := by
    change ¬ n % 2 = 1 at hp
    omega
  let k := n / 2
  let y := (⇑g)^[k] x
  have hxy : x ≠ y := by
    intro h
    have hd : n ∣ k := IsPeriodicPt.minimalPeriod_dvd (show IsPeriodicPt (⇑g) k x from h.symm)
    have hk : 0 < k := by dsimp [k]; omega
    have hle := Nat.le_of_dvd hk hd
    dsimp [k] at hle
    omega
  have hswap : (⇑g)^[k] y = x := by
    dsimp only [y]
    rw [← iterate_add_apply, show k + k = n by dsimp [k]; omega]
    exact iterate_minimalPeriod
  have hpresI (j : ℕ) (a b : V) :
      D.Adj ((⇑g)^[j] a) ((⇑g)^[j] b) ↔ D.Adj a b := by
    induction j with
    | zero => rfl
    | succ j ih => simpa only [iterate_succ_apply', hpres] using ih
  have hflip : D.Adj y x ↔ D.Adj x y := by
    simpa only [hswap] using hpresI k x y
  exact (by tauto : (D.Adj x y ↔ ¬ D.Adj y x) → (D.Adj y x ↔ D.Adj x y) → False)
    (ht.2 x y hxy) hflip

/-- A nonfixed orbit's cardinality is its least period. -/
private theorem period_eq_cycle_card [Fintype V] [DecidableEq V] (g : Equiv.Perm V)
    (x : V) (hx : g x ≠ x) :
    minimalPeriod g x = (g.cycleOf x).support.card := by
  have hcycle := Equiv.Perm.isCycle_cycleOf g hx
  have hcyx : (g.cycleOf x) x ≠ x := by
    rw [Equiv.Perm.cycleOf_apply_self]
    exact hx
  have hcySupp : x ∈ (g.cycleOf x).support := Equiv.Perm.mem_support.mpr hcyx
  have hcycleOn : (g.cycleOf x).IsCycleOn ((g.cycleOf x).support : Set V) := by
    rw [Equiv.Perm.coe_support_eq_set_support]
    exact hcycle.isCycleOn
  have hb (n : ℕ) : (g ^ n) x = x ↔ orderOf (g.cycleOf x) ∣ n := by
    rw [hcycle.orderOf, ← Equiv.Perm.cycleOf_pow_apply_self]
    exact hcycleOn.pow_apply_eq hcySupp
  have heq : minimalPeriod g x = orderOf (g.cycleOf x) := by
    rw [hcycle.orderOf] at hb ⊢
    apply Nat.dvd_antisymm
    · apply IsPeriodicPt.minimalPeriod_dvd
      exact (hb _).2 dvd_rfl
    · exact (hb _).1 iterate_minimalPeriod
  rw [heq, hcycle.orderOf]

/-- The order is zero or one modulo nine. -/
theorem cardinality_mod_nine [Fintype V] [DecidableEq V]
    {g : Equiv.Perm V} (hg : RotatesColors D c g) (ht : tournamentOn D)
    (hfree : ¬ rainbowTriangle D c) : Fintype.card V % 9 = 0 ∨ Fintype.card V % 9 = 1 := by
  classical
  have hsum : 9 ∣ g.cycleType.sum := Multiset.dvd_sum (by
    intro k hk
    obtain ⟨a,b,heq,hab,ha,rfl⟩ := Equiv.Perm.mem_cycleType_iff.mp hk
    have hap := ha
    obtain ⟨x,hx,_⟩ := hap
    have hbx : b x = x := by
      exact (hab x).resolve_left hx
    have hgx : g x ≠ x := by simpa [heq, hbx] using hx
    have hcy : g.cycleOf x = a := by
      rw [heq, Equiv.Perm.cycleOf_mul_of_apply_right_eq_self hab.commute x hbx, ha.cycleOf_eq hx]
    simpa [period_eq_cycle_card g x hgx, hcy] using nine_dvd_period hg ht hfree hgx)
  rw [Equiv.Perm.sum_cycleType] at hsum
  have hfixed : g.supportᶜ.card ≤ 1 := by
    apply Finset.card_le_one.2
    intro x hx y hy
    exact fixed_vertices_subsingleton hg ht
      (by simpa [Equiv.Perm.mem_support] using hx) (by simpa [Equiv.Perm.mem_support] using hy)
  rw [Finset.card_compl] at hfixed
  have hle := Finset.card_le_univ g.support
  omega

def exampleTournament : Digraph (Fin 9) :=
  ⟨fun x y => 1 ≤ (y - x).val ∧ (y - x).val ≤ 4⟩

def exampleColor (x y : Fin 9) : Fin 3 :=
  colorIncrement (x.val + if (y - x).val = 1 then 1 else 0)

def exampleShift (x : Fin 9) : Fin 9 := x + 1

set_option maxRecDepth 14000 in
/-- Nine vertices can attain the nontrivial orbit bound without a rainbow triangle. -/
theorem nine_vertex_example :
    tournamentOn exampleTournament ∧
    RotatesColors exampleTournament exampleColor exampleShift ∧
    ¬ rainbowTriangle exampleTournament exampleColor ∧
    (∀ x, exampleShift x ≠ x) := by
  unfold tournamentOn RotatesColors rainbowTriangle rainbow Function.Injective
    exampleTournament exampleColor exampleShift
  decide +kernel

#print axioms orbit_triple_rainbow
#print axioms nine_dvd_period
#print axioms fixed_vertices_subsingleton
#print axioms period_is_odd
#print axioms cardinality_mod_nine
#print axioms nine_vertex_example

end CyclicColorSymmetry
