import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Union

open SimpleGraph

abbrev CompleteGlove.Side (A : Type*) := A × Bool

def CompleteGlove.flip {A : Type*} (a : CompleteGlove.Side A) : CompleteGlove.Side A :=
  (a.1, !a.2)

/-- The named sides of worn gloves are the inside sides. -/
inductive CompleteGlove.Move (P A : Type*)
  | one (x y : P) (a : CompleteGlove.Side A)
  | two (x y : P) (a b : CompleteGlove.Side A) (distinct : a ≠ b)

def CompleteGlove.Move.edge {P A : Type*} : CompleteGlove.Move P A → Sym2 P
  | .one x y _ | .two x y _ _ _ => s(x, y)

def CompleteGlove.Move.touches {P A : Type*} :
    CompleteGlove.Move P A → CompleteGlove.Side A → P → Prop
  | .one x y a, s, p => (s = a ∧ p = x) ∨ (s = CompleteGlove.flip a ∧ p = y)
  | .two x y a b _, s, p => (s = a ∧ p = x) ∨ (s = b ∧ p = y)

noncomputable def CompleteGlove.Move.gloves {P A : Type*}
    (move : CompleteGlove.Move P A) : Finset A := by
  classical
  exact match move with
  | .one _ _ a => {a.1}
  | .two _ _ a b _ => {a.1, b.1}

/-- The equations describe simultaneous updates using labels from before the move. -/
def CompleteGlove.Move.Transition {P A : Type*} :
    CompleteGlove.Move P A → (CompleteGlove.Side A → Set P) →
      (CompleteGlove.Side A → Set P) → Prop
  | .one x y a, before, after =>
    after a = before a ∪ {x} ∧
    after (CompleteGlove.flip a) = before (CompleteGlove.flip a) ∪ {y} ∧
    (∀ s, s ≠ a → s ≠ CompleteGlove.flip a → after s = before s)
  | .two x y a b _, before, after =>
    after a = before a ∪ {x} ∧
    after b = before b ∪ {y} ∧
    after (CompleteGlove.flip a) = before (CompleteGlove.flip a) ∪ before (CompleteGlove.flip b) ∧
    after (CompleteGlove.flip b) = before (CompleteGlove.flip a) ∪ before (CompleteGlove.flip b) ∧
    (∀ s, s ≠ a → s ≠ b → s ≠ CompleteGlove.flip a → s ≠ CompleteGlove.flip b →
      after s = before s)

/-- Each prescribed unordered edge occurs at exactly one time. -/
structure CompleteGlove.Schedule {P : Type*} (G : SimpleGraph P)
    [Fintype G.edgeSet] (A : Type*) where
  move : Fin (Fintype.card G.edgeSet) → CompleteGlove.Move P A
  covers : ∀ e : G.edgeSet, ∃! i, (move i).edge = e.val

structure CompleteGlove.Schedule.CleanTrace {P A : Type*} {G : SimpleGraph P}
    [Fintype G.edgeSet] (S : CompleteGlove.Schedule G A) where
  labels : Fin (Fintype.card G.edgeSet + 1) → CompleteGlove.Side A → Set P
  initial : labels 0 = fun _ => ∅
  step : ∀ i, (S.move i).Transition (labels i.castSucc) (labels i.succ)
  clean : ∀ i s p, (S.move i).touches s p → ∀ {q}, q ∈ labels i.castSucc s → q = p

noncomputable def CompleteGlove.Schedule.used {P A : Type*} {G : SimpleGraph P}
    [Fintype G.edgeSet] (S : CompleteGlove.Schedule G A) : Finset A := by
  classical
  exact Finset.univ.biUnion (fun i => (S.move i).gloves)

noncomputable def CompleteGlove.Schedule.cost {P A : Type*} {G : SimpleGraph P}
    [Fintype G.edgeSet] (S : CompleteGlove.Schedule G A) : ℕ :=
  S.used.card

def CompleteGlove.costs (n : ℕ) : Set ℕ :=
  {k | ∃ (A : Type) (S : CompleteGlove.Schedule (⊤ : SimpleGraph (Fin n)) A),
    Nonempty S.CleanTrace ∧ S.cost = k}

/-- Byrne, Sherwood and Wilmarth, Conjecture 2. -/
def wishpool_target_prop : Prop :=
  ∀ n : ℕ, 0 < n → IsLeast (CompleteGlove.costs n) (n - 1)
