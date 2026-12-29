import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Fintype.Card

def tournamentOn {V : Type} (D : Digraph V) : Prop :=
  (∀ x, ¬ D.Adj x x) ∧ ∀ x y, x ≠ y → (D.Adj x y ↔ ¬ D.Adj y x)

def rainbow {E C : Type} (label : E → C) : Prop :=
  Function.Injective label

def monochromatic {E C : Type} (label : E → C) : Prop :=
  ∀ e f : E, label e = label f

def monoSource {V : Type} (D : Digraph V) {q : ℕ} (c : V → V → Fin q) : Prop :=
  ∃ s : V, ∀ t : V, t ≠ s → ∃ R : V → V → Prop,
    (∀ x y, R x y → D.Adj x y) ∧
    monochromatic (fun e : {p : V × V // R p.1 p.2} => c e.val.1 e.val.2) ∧
    Relation.TransGen R s t

def rainbowTriangle {V : Type} (D : Digraph V) {q : ℕ} (c : V → V → Fin q) : Prop :=
  ∃ x y z : V, D.Adj x y ∧ D.Adj y z ∧ D.Adj z x ∧
    rainbow (fun i : Fin 3 => if i = 0 then c x y else if i = 1 then c y z else c z x)

def wishpool_target_prop : Prop :=
  ∀ (V : Type) [Fintype V] [Nonempty V] (D : Digraph V) (c : V → V → Fin 3),
    tournamentOn D → rainbowTriangle D c ∨ monoSource D c
