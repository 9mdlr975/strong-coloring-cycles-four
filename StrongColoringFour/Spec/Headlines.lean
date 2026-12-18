module

public import Mathlib.Data.ZMod.Basic
public import StrongColoringFour.Spec.Defs

/-!
# Frozen Headline Propositions

Defines the four closed headline propositions for unrestricted `d = 2` strong
colouring and strong list-colouring:

1. `Spec.StrongColouringCyclesFour` — verbatim statement of Haxell's Problem 3.1
   (`FormalConjectures/Arxiv/2511.02892/StrongColouring.lean`, unrestricted).
2. `Spec.StrongColouringMaxDegreeLeTwo` — unrestricted Alon–Fellows strong
   `4`-colourability for all finite graphs of maximum degree at most `2`.
3. `Spec.StrongFourChoosableMaxDegreeLeTwo` — unrestricted strong
   `4`-choosability (list `4`-colourability) for all finite graphs of maximum
   degree at most `2`.
4. `Spec.ModFiveGraphPolyCertificate` — the algebraic mod-`5` Combinatorial
   Nullstellensatz / Alon–Tarsi certificate for `G ⊔ cliquesOf p`.
-/

@[expose] public section

namespace Spec

open SimpleGraph

/-- Unrestricted strong `4`-colourability for disjoint unions of cycles and isolated vertices
(Haxell Problem 3.1, `arXiv:2511.02892`, verbatim `strong_colouring_cycles_four`). -/
def StrongColouringCyclesFour : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsCycleUnion G → IsFourBlockPartition p → (G ⊔ cliquesOf p).Colorable 4

/-- Unrestricted strong `4`-colourability for every finite simple graph of maximum degree
at most `2` (Alon–Fellows `d = 2` Strong Colouring Conjecture). -/
def StrongColouringMaxDegreeLeTwo : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsMaxDegreeLeTwo G → IsFourBlockPartition p → (G ⊔ cliquesOf p).Colorable 4

/-- Unrestricted strong `4`-choosability (list `4`-colourability) for every finite simple graph
of maximum degree at most `2`. -/
def StrongFourChoosableMaxDegreeLeTwo : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsMaxDegreeLeTwo G → IsFourBlockPartition p → Choosable (G ⊔ cliquesOf p) 4

/-- Mod-`5` graph-polynomial certificate (`AT ≤ 4` over `ZMod 5`): for every finite simple graph `G`
of maximum degree at most `2`, every `4`-block partition `p`, and every linear ordering of `V`,
there exists an exponent vector `d` bounded pointwise by `3` whose coefficient in
`graphPoly (ZMod 5) (G ⊔ cliquesOf p)` is nonzero. -/
def ModFiveGraphPolyCertificate : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    IsMaxDegreeLeTwo G →
    IsFourBlockPartition p →
    ∃ d : V →₀ ℕ,
      (∀ v, d v ≤ 3) ∧
      (graphPoly (ZMod 5) (G ⊔ cliquesOf p)).coeff d ≠ 0

end Spec
