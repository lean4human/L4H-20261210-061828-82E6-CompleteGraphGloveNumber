-- trureturing-ref: 60e05b8f00446405fcf3d4251896a4c004852ef7
import Target
import D5.S3.Combinatorics.CleanHandshake.Complete

open SimpleGraph
open D5.S3.Combinatorics.CleanHandshake

private def toUpstreamMove {P A : Type} : CompleteGlove.Move P A → Move P A
  | .one x y a => .one x y a
  | .two x y a b distinct => .two x y a b distinct

private def toTargetMove {P A : Type} : Move P A → CompleteGlove.Move P A
  | .one x y a => .one x y a
  | .two x y a b distinct => .two x y a b distinct

private theorem upstreamEdge {P A : Type} (m : CompleteGlove.Move P A) :
    (toUpstreamMove m).edge = m.edge := by
  cases m <;> rfl

private theorem targetEdge {P A : Type} (m : Move P A) :
    (toTargetMove m).edge = m.edge := by
  cases m <;> rfl

private theorem upstreamRoundTrip {P A : Type} (m : Move P A) :
    toUpstreamMove (toTargetMove m) = m := by
  cases m <;> rfl

private theorem upstreamFlip {A : Type} (a : CompleteGlove.Side A) :
    D5.S3.Combinatorics.CleanHandshake.flip a = CompleteGlove.flip a := by
  obtain ⟨g, b⟩ := a
  cases b <;> rfl

private theorem upstreamTouches {P A : Type} (m : CompleteGlove.Move P A)
    (s : CompleteGlove.Side A) (p : P) :
    (toUpstreamMove m).touches s p ↔ m.touches s p := by
  cases m <;>
    simp only [toUpstreamMove, Move.touches, CompleteGlove.Move.touches, upstreamFlip]

private theorem upstreamTransition {P A : Type} (m : CompleteGlove.Move P A)
    (before after : CompleteGlove.Side A → Set P) :
    (toUpstreamMove m).Transition before after ↔ m.Transition before after := by
  cases m <;>
    simp only [toUpstreamMove, Move.Transition, CompleteGlove.Move.Transition, upstreamFlip]

private def toUpstreamSchedule {n : ℕ} {A : Type}
    (S : CompleteGlove.Schedule (⊤ : SimpleGraph (Fin n)) A) :
    Schedule (⊤ : SimpleGraph (Fin n)) A where
  move i := toUpstreamMove (S.move i)
  covers e := by simpa only [upstreamEdge] using S.covers e

private def toTargetSchedule {n : ℕ} {A : Type}
    (S : Schedule (⊤ : SimpleGraph (Fin n)) A) :
    CompleteGlove.Schedule (⊤ : SimpleGraph (Fin n)) A where
  move i := toTargetMove (S.move i)
  covers e := by simpa only [targetEdge] using S.covers e

private theorem cleanTrace_iff {n : ℕ} {A : Type}
    (S : CompleteGlove.Schedule (⊤ : SimpleGraph (Fin n)) A)
    (U : Schedule (⊤ : SimpleGraph (Fin n)) A)
    (moves : ∀ i, toUpstreamMove (S.move i) = U.move i) :
    Nonempty S.CleanTrace ↔ Nonempty U.CleanTrace := by
  constructor
  · rintro ⟨trace⟩
    refine ⟨{ labels := trace.labels, initial := trace.initial, step := ?_, clean := ?_ }⟩
    · intro i
      simpa only [← moves i, upstreamTransition] using trace.step i
    · intro i s p ht q hq
      have touch : (S.move i).touches s p := by
        simpa only [← moves i, upstreamTouches] using ht
      exact trace.clean i s p touch hq
  · rintro ⟨trace⟩
    refine ⟨{ labels := trace.labels, initial := trace.initial, step := ?_, clean := ?_ }⟩
    · intro i
      simpa only [← moves i, upstreamTransition] using trace.step i
    · intro i s p ht q hq
      have touch : (U.move i).touches s p := by
        simpa only [← moves i, upstreamTouches] using ht
      exact trace.clean i s p touch hq

private theorem target_mem_gloves_iff {P A : Type} (m : CompleteGlove.Move P A) (g : A) :
    g ∈ m.gloves ↔ ∃ s : CompleteGlove.Side A, ∃ p : P, s.1 = g ∧ m.touches s p := by
  classical
  cases m with
  | one x y a =>
    constructor
    · intro h
      exact ⟨a, x, (Finset.mem_singleton.mp h).symm, Or.inl ⟨rfl, rfl⟩⟩
    · rintro ⟨s, p, hs, ht⟩
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> exact Finset.mem_singleton.mpr hs.symm
  | two x y a b distinct =>
    constructor
    · intro h
      rcases Finset.mem_insert.mp h with ha | hb
      · exact ⟨a, x, ha.symm, Or.inl ⟨rfl, rfl⟩⟩
      · exact ⟨b, y, (Finset.mem_singleton.mp hb).symm, Or.inr ⟨rfl, rfl⟩⟩
    · rintro ⟨s, p, hs, ht⟩
      rcases ht with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact Finset.mem_insert.mpr (Or.inl hs.symm)
      · exact Finset.mem_insert.mpr (Or.inr (Finset.mem_singleton.mpr hs.symm))

private theorem schedule_cost_eq {n : ℕ} {A : Type}
    (S : CompleteGlove.Schedule (⊤ : SimpleGraph (Fin n)) A)
    (U : Schedule (⊤ : SimpleGraph (Fin n)) A)
    (moves : ∀ i, toUpstreamMove (S.move i) = U.move i) :
    S.cost = U.cost := by
  classical
  have used_eq : S.used = U.used := by
    ext g
    rw [U.mem_used_iff g]
    simp only [CompleteGlove.Schedule.used, Finset.mem_biUnion, Finset.mem_univ, true_and]
    apply exists_congr
    intro i
    simp only [← moves i, upstreamTouches, target_mem_gloves_iff]
  exact congrArg Finset.card used_eq

private theorem costs_eq (n : ℕ) : CompleteGlove.costs n = completeCosts n := by
  ext k
  change
    (∃ (A : Type) (S : CompleteGlove.Schedule (⊤ : SimpleGraph (Fin n)) A),
      Nonempty S.CleanTrace ∧ S.cost = k) ↔
    (∃ (A : Type) (U : Schedule (⊤ : SimpleGraph (Fin n)) A),
      Nonempty U.CleanTrace ∧ U.cost = k)
  constructor
  · rintro ⟨A, S, hclean, hcost⟩
    let U := toUpstreamSchedule S
    have moves (i : Fin (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet)) :
        toUpstreamMove (S.move i) = U.move i := rfl
    exact ⟨A, U, (cleanTrace_iff S U moves).mp hclean,
      (schedule_cost_eq S U moves).symm.trans hcost⟩
  · rintro ⟨A, U, hclean, hcost⟩
    let S := toTargetSchedule U
    have moves (i : Fin (Fintype.card (⊤ : SimpleGraph (Fin n)).edgeSet)) :
        toUpstreamMove (S.move i) = U.move i := upstreamRoundTrip (U.move i)
    exact ⟨A, S, (cleanTrace_iff S U moves).mpr hclean,
      (schedule_cost_eq S U moves).trans hcost⟩

theorem wishpool_solution : wishpool_target_prop := by
  intro n hn
  change IsLeast (CompleteGlove.costs n) (n - 1)
  rw [costs_eq n]
  exact complete_glove_number n hn
