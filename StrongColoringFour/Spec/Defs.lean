module

public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-!
# Strong Four-Colouring and List-Colouring Definitions

Core graph-theoretic and polynomial definitions for unrestricted strong
`4`-colourability and strong `4`-choosability of graphs of maximum degree at
most `2`.

The definitions `cliquesOf`, `IsCycleUnion`, and `IsFourBlockPartition` match
the canonical `SimpleGraph` formulation of Haxell's Problem 3.1
(`arXiv:2511.02892`, `FormalConjectures/Arxiv/2511.02892/StrongColouring.lean`).
-/

@[expose] public section

namespace Spec

open SimpleGraph

/-- The disjoint union of cliques whose vertex sets are the fibres of `p`. -/
def cliquesOf {V ι : Type*} (p : V → ι) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => p u = p v

/-- Two vertices are adjacent in `cliquesOf p` iff they are distinct and lie in the same fibre. -/
theorem cliquesOf_adj_iff {V ι : Type*} (p : V → ι) (u v : V) :
    (cliquesOf p).Adj u v ↔ u ≠ v ∧ p u = p v := by
  simp [cliquesOf, SimpleGraph.fromRel_adj, eq_comm]

/-- Every vertex of `G` has degree `0` or `2`, so `G` is a finite disjoint union of simple cycles
and isolated vertices. -/
def IsCycleUnion {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 0 ∨ G.degree v = 2

/-- Every vertex of `G` has degree at most `2` (a finite disjoint union of simple cycles, paths,
and isolated vertices). -/
def IsMaxDegreeLeTwo {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v ≤ 2

/-- Every cycle union has maximum degree at most `2`. -/
theorem IsCycleUnion.isMaxDegreeLeTwo {V : Type*} [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : IsCycleUnion G) : IsMaxDegreeLeTwo G := by
  intro v
  rcases h v with h0 | h2 <;> omega

/-- Every fibre of `p` has cardinality `4`, so `cliquesOf p` is a disjoint union of copies of
`K_4`. -/
def IsFourBlockPartition {V : Type*} (p : V → V) : Prop :=
  ∀ v, {w | p w = p v}.ncard = 4

/-- A graph `G` is `L`-list-colourable if there is a proper vertex colouring selecting each
vertex's colour from its prescribed finite list `L v`. -/
def ListColorable {V α : Type*} (G : SimpleGraph V) (L : V → Finset α) : Prop :=
  ∃ f : V → α, (∀ v, f v ∈ L v) ∧ ∀ ⦃u v⦄, G.Adj u v → f u ≠ f v

/-- A graph `G` is `k`-choosable if it is `L`-list-colourable for every assignment of lists
of cardinality at least `k`. -/
def Choosable {V : Type*} (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ (α : Type) [DecidableEq α] (L : V → Finset α),
    (∀ v, k ≤ (L v).card) → ListColorable G L

/-- Any `k`-choosable graph is `k`-colourable (taking constant lists `Finset.univ : Finset (Fin k)`). -/
theorem Choosable.colorable {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (h : Choosable G k) : G.Colorable k := by
  have hlist : ListColorable G (fun _ : V => (Finset.univ : Finset (Fin k))) :=
    h (Fin k) (fun _ => Finset.univ) (fun _ => by simp)
  rcases hlist with ⟨f, _, hvalid⟩
  exact ⟨SimpleGraph.Coloring.mk f (fun hadj => hvalid hadj)⟩

/-- Oriented edge set of a finite simple graph `G` with respect to a linear order on `V`. -/
noncomputable def orientedEdges {V : Type*} [Fintype V] [LinearOrder V]
    (G : SimpleGraph V) : Finset (V × V) := by
  classical
  exact Finset.univ.filter fun e : V × V => e.1 < e.2 ∧ G.Adj e.1 e.2

/-- The graph polynomial `∏_{u < v, G.Adj u v} (X u - X v)` over a commutative ring `R`. -/
noncomputable def graphPoly {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommRing R] (G : SimpleGraph V) : MvPolynomial V R :=
  ∏ e ∈ orientedEdges G, (MvPolynomial.X e.1 - MvPolynomial.X e.2)

/-- Functoriality of `graphPoly` under ring homomorphisms. -/
theorem map_graphPoly {V : Type*} [Fintype V] [LinearOrder V]
    {R S : Type*} [CommRing R] [CommRing S] (f : R →+* S) (G : SimpleGraph V) :
    MvPolynomial.map f (graphPoly R G) = graphPoly S G := by
  unfold graphPoly
  rw [map_prod]
  refine Finset.prod_congr rfl ?_
  intro e _
  simp

/-- A nonvanishing evaluation of `graphPoly R G` defines a proper colouring of `G`. -/
theorem eval_graphPoly_ne_zero_imp_adj_ne {V : Type*} [Fintype V] [LinearOrder V]
    {R : Type*} [CommRing R] {G : SimpleGraph V} {c : V → R}
    (hc : MvPolynomial.eval c (graphPoly R G) ≠ 0) :
    ∀ ⦃u v⦄, G.Adj u v → c u ≠ c v := by
  intro u v hadj heq
  apply hc
  unfold graphPoly
  rw [map_prod]
  have hne : u ≠ v := G.ne_of_adj hadj
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hmem : (u, v) ∈ orientedEdges G := by
      classical
      simp [orientedEdges, hlt, hadj]
    exact Finset.prod_eq_zero hmem (by simp [heq])
  · have hmem : (v, u) ∈ orientedEdges G := by
      classical
      simp [orientedEdges, hgt, hadj.symm]
    exact Finset.prod_eq_zero hmem (by simp [heq])

/-- `graphPoly R G` is homogeneous of degree `(orientedEdges G).card`. -/
theorem isHomogeneous_graphPoly {V : Type*} [Fintype V] [LinearOrder V]
    (R : Type*) [CommRing R] (G : SimpleGraph V) :
    (graphPoly R G).IsHomogeneous (orientedEdges G).card := by
  classical
  unfold graphPoly
  induction (orientedEdges G) using Finset.induction_on with
  | empty =>
    simpa using (MvPolynomial.isHomogeneous_one V R)
  | @insert e s he ih =>
    rw [Finset.prod_insert he, Finset.card_insert_of_notMem he, add_comm]
    have hfactor : (MvPolynomial.X e.1 - MvPolynomial.X e.2 : MvPolynomial V R).IsHomogeneous 1 :=
      (MvPolynomial.isHomogeneous_X R e.1).sub (MvPolynomial.isHomogeneous_X R e.2)
    exact hfactor.mul ih

/-- Every nonzero monomial of `graphPoly R G` achieves its total degree. -/
theorem graphPoly_totalDegree_le_of_coeff_ne_zero {V : Type*} [Fintype V] [LinearOrder V]
    {R : Type*} [CommRing R] {G : SimpleGraph V} {d : V →₀ ℕ}
    (hd : (graphPoly R G).coeff d ≠ 0) :
    (graphPoly R G).totalDegree ≤ d.sum fun _ k => k := by
  have hhom := isHomogeneous_graphPoly R G
  have hd_deg : (d.sum fun _ k => k) = (orientedEdges G).card := by
    have h := hhom hd
    simpa [Finsupp.weight_apply, Finsupp.linearCombination_apply] using h
  rw [hd_deg]
  exact hhom.totalDegree_le

end Spec
