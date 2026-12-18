module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import StrongColoringFour.Proof.Main

/-!
# Proved Solution for Unrestricted Strong Four-Colouring and Strong Four-Choosability

Proves the three headline theorems stated in `StrongColoringFour.Challenge` with
identical kernel types, using only the standard axioms `propext`, `Classical.choice`,
and `Quot.sound` (zero `sorry`, zero `admit`, zero `native_decide`).
-/

@[expose] public section

namespace StrongColoringFour.Palomar

open SimpleGraph

/-- Unrestricted strong `4`-colourability for disjoint unions of cycles and isolated
vertices (Haxell Problem 3.1, `arXiv:2511.02892`). -/
theorem strong_colouring_cycles_four :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v = 0 ∨ G.degree v = 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      (G ⊔ SimpleGraph.fromRel fun u v => p u = p v).Colorable 4 :=
  _root_.strong_colouring_cycles_four

/-- Unrestricted strong `4`-colourability for every finite simple graph of maximum
degree at most `2` (the `d = 2` Strong Colouring Conjecture). -/
theorem strong_colouring_max_degree_le_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v ≤ 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      (G ⊔ SimpleGraph.fromRel fun u v => p u = p v).Colorable 4 :=
  Proof.strongColouringMaxDegreeLeTwo

/-- Unrestricted strong `4`-choosability (list `4`-colourability) for every finite
simple graph of maximum degree at most `2`. -/
theorem strong_four_choosable_max_degree_le_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v ≤ 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      ∀ (α : Type) (L : V → Finset α),
        (∀ v, 4 ≤ (L v).card) →
        ∃ f : V → α,
          (∀ v, f v ∈ L v) ∧
          ∀ ⦃u v⦄, (G ⊔ SimpleGraph.fromRel fun x y => p x = p y).Adj u v → f u ≠ f v := by
  intro V _ G _ p hdeg hpart α L hL
  classical
  exact Proof.strongFourChoosableMaxDegreeLeTwo V G p hdeg hpart α L hL

end StrongColoringFour.Palomar
