module

public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card

/-!
# Strong Four-Colouring and Strong Four-Choosability for Maximum Degree at Most Two

This module states the three headline theorems submitted for verification:

1. `StrongColoringFour.Palomar.strong_colouring_cycles_four`: Haxell's Problem 3.1
   (`arXiv:2511.02892`, definitionally equal to
   `Arxiv.«2511.02892».strong_colouring_cycles_four` in Google DeepMind
   `formal-conjectures`). For every finite simple graph `G` whose vertices all have
   degree `0` or `2` (a disjoint union of cycles and isolated vertices) and every
   partition of `V` into 4-element cliques (fibres of `p : V → V`), the union
   `G ⊔ SimpleGraph.fromRel fun u v => p u = p v` is `4`-colourable.
2. `StrongColoringFour.Palomar.strong_colouring_max_degree_le_two`: the unrestricted
   `d = 2` Strong Colouring Conjecture for every finite simple graph `G` with
   `∀ v, G.degree v ≤ 2` (cycles, paths, and isolated vertices).
3. `StrongColoringFour.Palomar.strong_four_choosable_max_degree_le_two`: the
   list-colouring strengthening (strong `4`-choosability) for every finite simple
   graph `G` with `∀ v, G.degree v ≤ 2` and every assignment of finite colour lists
   `L : V → Finset α` with `∀ v, 4 ≤ (L v).card`.

All three statements use standard Mathlib definitions directly, with no auxiliary
project definitions and no restrictions on the number or lengths of cycles.
-/

@[expose] public section

namespace StrongColoringFour.Palomar

open SimpleGraph

/-- Unrestricted strong `4`-colourability for disjoint unions of cycles and isolated
vertices (Haxell Problem 3.1, `arXiv:2511.02892`).

Let `G` be a finite simple graph in which every vertex has degree `0` or `2`, and let
`p : V → V` partition `V` into fibres of cardinality `4`. Then the graph union of `G`
with the disjoint union of `4`-cliques `SimpleGraph.fromRel fun u v => p u = p v` is
`4`-colourable. This is `Arxiv.«2511.02892».strong_colouring_cycles_four` with
`cliquesOf` unfolded. -/
theorem strong_colouring_cycles_four :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v = 0 ∨ G.degree v = 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      (G ⊔ SimpleGraph.fromRel fun u v => p u = p v).Colorable 4 := by
  sorry

/-- Unrestricted strong `4`-colourability for every finite simple graph of maximum
degree at most `2` (the `d = 2` Strong Colouring Conjecture).

Let `G` be a finite simple graph with `G.degree v ≤ 2` for every vertex `v`, and let
`p : V → V` partition `V` into fibres of cardinality `4`. Then the graph union of `G`
with the disjoint union of `4`-cliques `SimpleGraph.fromRel fun u v => p u = p v` is
`4`-colourable. -/
theorem strong_colouring_max_degree_le_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v ≤ 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      (G ⊔ SimpleGraph.fromRel fun u v => p u = p v).Colorable 4 := by
  sorry

/-- Unrestricted strong `4`-choosability (list `4`-colourability) for every finite
simple graph of maximum degree at most `2`.

Let `G` be a finite simple graph with `G.degree v ≤ 2` for every vertex `v`, and let
`p : V → V` partition `V` into fibres of cardinality `4`. For every type `α` of
colours and every list assignment `L : V → Finset α` with `4 ≤ (L v).card` for all
`v`, there exists a proper vertex colouring `f : V → α` of
`G ⊔ SimpleGraph.fromRel fun u v => p u = p v` satisfying `f v ∈ L v` for all `v`. -/
theorem strong_four_choosable_max_degree_le_two :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
      (∀ v, G.degree v ≤ 2) →
      (∀ v, {w | p w = p v}.ncard = 4) →
      ∀ (α : Type) (L : V → Finset α),
        (∀ v, 4 ≤ (L v).card) →
        ∃ f : V → α,
          (∀ v, f v ∈ L v) ∧
          ∀ ⦃u v⦄, (G ⊔ SimpleGraph.fromRel fun x y => p x = p y).Adj u v → f u ≠ f v := by
  sorry

end StrongColoringFour.Palomar
