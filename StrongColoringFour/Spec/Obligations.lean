module

public import Mathlib.GroupTheory.Perm.Sign
public import Mathlib.LinearAlgebra.LinearIndependent.Defs
public import StrongColoringFour.Spec.Headlines

/-!
# Modular Computer-Free Proof Obligations

Defines the oriented loopless multigraph structures, the canonical cubic padding
family (necklaces `N_k`, decorated prisms `P[s, t]`, and corner graphs `K_4(s)`),
the `SL_2(F_5)` / `C_5` tensor formalism on `Sym^3(F_5^2)`, and the eight modular
proof obligations forming the computer-free proof DAG for unrestricted `d = 2`
strong `4`-colourability and strong `4`-choosability.
-/

@[expose] public section

namespace Spec

/-! ### Oriented loopless multigraphs and polynomials -/

/-- A finite oriented loopless multigraph on vertex type `V`, given by its list of
oriented edges `(u, v)` with `u ≠ v`. Parallel edges appear as repeated list entries. -/
structure OrientedMultigraph (V : Type*) where
  edges : List (V × V)
  loopless : ∀ e ∈ edges, e.1 ≠ e.2

/-- Total incidence count of vertex `v` in an edge list `es`. -/
def edgeCountIn {V : Type*} [DecidableEq V] (v : V) (es : List (V × V)) : ℕ :=
  (es.filter fun e => e.1 = v).length + (es.filter fun e => e.2 = v).length

@[simp]
theorem edgeCountIn_nil {V : Type*} [DecidableEq V] (v : V) :
    edgeCountIn v [] = 0 := rfl

theorem edgeCountIn_cons {V : Type*} [DecidableEq V] (v : V) (e : V × V) (es : List (V × V)) :
    edgeCountIn v (e :: es) =
      (if e.1 = v then 1 else 0) + (if e.2 = v then 1 else 0) + edgeCountIn v es := by
  by_cases h1 : e.1 = v <;> by_cases h2 : e.2 = v <;> simp [edgeCountIn, h1, h2] <;> omega

theorem edgeCountIn_append {V : Type*} [DecidableEq V] (v : V) (es₁ es₂ : List (V × V)) :
    edgeCountIn v (es₁ ++ es₂) = edgeCountIn v es₁ + edgeCountIn v es₂ := by
  unfold edgeCountIn
  simp only [List.filter_append, List.length_append]
  omega

/-- Degree of vertex `v` in an oriented loopless multigraph. -/
def OrientedMultigraph.degree {V : Type*} [DecidableEq V] (Γ : OrientedMultigraph V) (v : V) : ℕ :=
  edgeCountIn v Γ.edges

/-- Every vertex of `Γ` has degree `3` (a loopless cubic multigraph). -/
def OrientedMultigraph.IsCubic {V : Type*} [DecidableEq V] (Γ : OrientedMultigraph V) : Prop :=
  ∀ v : V, Γ.degree v = 3

/-- Transport an oriented multigraph along a vertex equivalence. -/
def OrientedMultigraph.relabel {V W : Type*} (e : V ≃ W) (Γ : OrientedMultigraph V) :
    OrientedMultigraph W where
  edges := Γ.edges.map fun p => (e p.1, e p.2)
  loopless := by
    intro p hp
    rcases List.mem_map.mp hp with ⟨q, hq, rfl⟩
    exact fun h => Γ.loopless q hq (e.injective h)

@[simp]
theorem OrientedMultigraph.relabel_refl {V : Type*} (Γ : OrientedMultigraph V) :
    Γ.relabel (Equiv.refl V) = Γ := by
  cases Γ
  simp [OrientedMultigraph.relabel]

theorem OrientedMultigraph.relabel_trans {U V W : Type*} (e₁ : U ≃ V) (e₂ : V ≃ W)
    (Γ : OrientedMultigraph U) :
    (Γ.relabel e₁).relabel e₂ = Γ.relabel (e₁.trans e₂) := by
  cases Γ
  simp [OrientedMultigraph.relabel, List.map_map]

/-- Transport an oriented multigraph along an equality of vertex counts `Fin m = Fin n`. -/
def OrientedMultigraph.castOrder {m n : ℕ} (h : m = n) (Γ : OrientedMultigraph (Fin m)) :
    OrientedMultigraph (Fin n) :=
  Γ.relabel (finCongr h)

@[simp]
theorem OrientedMultigraph.castOrder_rfl {n : ℕ} (Γ : OrientedMultigraph (Fin n)) :
    Γ.castOrder rfl = Γ := by
  unfold OrientedMultigraph.castOrder
  have h : finCongr (rfl : n = n) = Equiv.refl (Fin n) := by
    ext x
    rfl
  rw [h, OrientedMultigraph.relabel_refl]

theorem OrientedMultigraph.castOrder_castOrder {k m n : ℕ} (h₁ : k = m) (h₂ : m = n)
    (Γ : OrientedMultigraph (Fin k)) :
    (Γ.castOrder h₁).castOrder h₂ = Γ.castOrder (h₁.trans h₂) := by
  unfold OrientedMultigraph.castOrder
  rw [OrientedMultigraph.relabel_trans]
  have h : (finCongr h₁).trans (finCongr h₂) = finCongr (h₁.trans h₂) := by
    ext x
    rfl
  rw [h]

private theorem edgeCountIn_map_equiv {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (w : W) (es : List (V × V)) :
    edgeCountIn w (es.map fun p => (e p.1, e p.2)) = edgeCountIn (e.symm w) es := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons, edgeCountIn_cons, ih]
    have h1 : (e a.1 = w) ↔ (a.1 = e.symm w) := by
      constructor
      · intro h; exact (e.eq_symm_apply).mpr h
      · intro h; rw [h, e.apply_symm_apply]
    have h2 : (e a.2 = w) ↔ (a.2 = e.symm w) := by
      constructor
      · intro h; exact (e.eq_symm_apply).mpr h
      · intro h; rw [h, e.apply_symm_apply]
    simp [h1, h2]

theorem OrientedMultigraph.degree_relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    (e : V ≃ W) (Γ : OrientedMultigraph V) (w : W) :
    (Γ.relabel e).degree w = Γ.degree (e.symm w) :=
  edgeCountIn_map_equiv e w Γ.edges

theorem OrientedMultigraph.IsCubic.relabel {V W : Type*} [DecidableEq V] [DecidableEq W]
    {Γ : OrientedMultigraph V} (hΓ : Γ.IsCubic) (e : V ≃ W) :
    (Γ.relabel e).IsCubic := by
  intro w
  rw [OrientedMultigraph.degree_relabel]
  exact hΓ (e.symm w)

theorem OrientedMultigraph.IsCubic.castOrder {m n : ℕ} {Γ : OrientedMultigraph (Fin m)}
    (hΓ : Γ.IsCubic) (h : m = n) :
    (Γ.castOrder h).IsCubic :=
  hΓ.relabel (finCongr h)

/-- Disjoint union of two oriented multigraphs on `Fin n₁` and `Fin n₂`, realized on
`Fin (n₁ + n₂)`. -/
def OrientedMultigraph.disjointUnion {n₁ n₂ : ℕ}
    (Γ₁ : OrientedMultigraph (Fin n₁)) (Γ₂ : OrientedMultigraph (Fin n₂)) :
    OrientedMultigraph (Fin (n₁ + n₂)) where
  edges :=
    (Γ₁.edges.map fun p => (Fin.castAdd n₂ p.1, Fin.castAdd n₂ p.2)) ++
    (Γ₂.edges.map fun p => (Fin.natAdd n₁ p.1, Fin.natAdd n₁ p.2))
  loopless := by
    intro p hp
    rcases List.mem_append.mp hp with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨q, hq, rfl⟩
      exact fun h => Γ₁.loopless q hq (Fin.castAdd_injective n₁ n₂ h)
    · rcases List.mem_map.mp h2 with ⟨q, hq, rfl⟩
      exact fun h => Γ₂.loopless q hq (Fin.natAdd_injective n₂ n₁ h)

private theorem edgeCountIn_map_castAdd {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂))
    (es : List (Fin n₁ × Fin n₁)) :
    edgeCountIn v (es.map fun p => (Fin.castAdd n₂ p.1, Fin.castAdd n₂ p.2)) =
      if h : v.val < n₁ then edgeCountIn ⟨v.val, h⟩ es else 0 := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons, edgeCountIn_cons, ih]
    by_cases hv : v.val < n₁
    · simp only [hv, ↓reduceDIte, Fin.ext_iff, Fin.val_castAdd]
    · have h1 : ¬ (a.1.val = v.val) := by have := a.1.isLt; omega
      have h2 : ¬ (a.2.val = v.val) := by have := a.2.isLt; omega
      simp [hv, Fin.ext_iff, Fin.val_castAdd, h1, h2]

private theorem edgeCountIn_map_natAdd {n₁ n₂ : ℕ} (v : Fin (n₁ + n₂))
    (es : List (Fin n₂ × Fin n₂)) :
    edgeCountIn v (es.map fun p => (Fin.natAdd n₁ p.1, Fin.natAdd n₁ p.2)) =
      if h : n₁ ≤ v.val then edgeCountIn ⟨v.val - n₁, by omega⟩ es else 0 := by
  induction es with
  | nil => simp
  | cons a es ih =>
    simp only [List.map_cons, edgeCountIn_cons, ih]
    by_cases hv : n₁ ≤ v.val
    · have h1 : (n₁ + a.1.val = v.val) ↔ (a.1.val = v.val - n₁) := by omega
      have h2 : (n₁ + a.2.val = v.val) ↔ (a.2.val = v.val - n₁) := by omega
      simp [hv, Fin.ext_iff, Fin.val_natAdd, h1, h2]
    · have h1 : ¬ (n₁ + a.1.val = v.val) := by omega
      have h2 : ¬ (n₁ + a.2.val = v.val) := by omega
      simp [hv, Fin.ext_iff, Fin.val_natAdd, h1, h2]

theorem OrientedMultigraph.IsCubic.disjointUnion {n₁ n₂ : ℕ}
    {Γ₁ : OrientedMultigraph (Fin n₁)} {Γ₂ : OrientedMultigraph (Fin n₂)}
    (h₁ : Γ₁.IsCubic) (h₂ : Γ₂.IsCubic) :
    (Γ₁.disjointUnion Γ₂).IsCubic := by
  intro v
  unfold OrientedMultigraph.degree OrientedMultigraph.disjointUnion
  rw [edgeCountIn_append, edgeCountIn_map_castAdd, edgeCountIn_map_natAdd]
  by_cases hv : v.val < n₁
  · have hge : ¬ n₁ ≤ v.val := by omega
    simp only [hv, hge, ↓reduceDIte, add_zero]
    exact h₁ ⟨v.val, hv⟩
  · have hge : n₁ ≤ v.val := by omega
    simp only [hv, hge, ↓reduceDIte, zero_add]
    exact h₂ ⟨v.val - n₁, by omega⟩

/-- Disjoint union of two even-order oriented multigraphs on `Fin (2 * m₁)` and `Fin (2 * m₂)`,
realized on `Fin (2 * (m₁ + m₂))`. -/
def OrientedMultigraph.disjointUnionEven {m₁ m₂ : ℕ}
    (Γ₁ : OrientedMultigraph (Fin (2 * m₁))) (Γ₂ : OrientedMultigraph (Fin (2 * m₂))) :
    OrientedMultigraph (Fin (2 * (m₁ + m₂))) :=
  (Γ₁.disjointUnion Γ₂).castOrder (by omega)

theorem OrientedMultigraph.IsCubic.disjointUnionEven {m₁ m₂ : ℕ}
    {Γ₁ : OrientedMultigraph (Fin (2 * m₁))} {Γ₂ : OrientedMultigraph (Fin (2 * m₂))}
    (h₁ : Γ₁.IsCubic) (h₂ : Γ₂.IsCubic) :
    (Γ₁.disjointUnionEven Γ₂).IsCubic :=
  (h₁.disjointUnion h₂).castOrder (by omega)

/-- The multigraph polynomial `∏_{(u, v) ∈ Γ.edges} (X u - X v)` over a commutative ring `R`. -/
noncomputable def multigraphPoly (R : Type*) [CommRing R] {V : Type*}
    (Γ : OrientedMultigraph V) : MvPolynomial V R :=
  (Γ.edges.map fun e => MvPolynomial.X e.1 - MvPolynomial.X e.2).prod

/-! ### Canonical cubic padding family (`N_k`, `P[s, t]`, `K_4(s)`) -/

/-- Recursive edge list for a chain of `s` digons inserted from `p` to `q`, occupying consecutive
pairs `(base, base + 1), ..., (base + 2*(s - 1), base + 2*(s - 1) + 1)`. -/
def digonChainEdges (n : ℕ) (p q : Fin n) :
    (s base : ℕ) → base + 2 * s ≤ n → List (Fin n × Fin n)
  | 0, _, _ => [(p, q)]
  | s + 1, base, hb =>
      let u : Fin n := ⟨base, by omega⟩
      let v : Fin n := ⟨base + 1, by omega⟩
      (p, u) :: (u, v) :: (u, v) :: digonChainEdges n v q s (base + 2) (by omega)

private theorem digonChainEdges_loopless (n : ℕ) (p q : Fin n) (s base : ℕ)
    (hb : base + 2 * s ≤ n) (hpq : p ≠ q)
    (hp : p.val < base ∨ base + 2 * s ≤ p.val)
    (hq : q.val < base ∨ base + 2 * s ≤ q.val) :
    ∀ e ∈ digonChainEdges n p q s base hb, e.1 ≠ e.2 := by
  induction s generalizing p base with
  | zero =>
    intro e he
    simp only [digonChainEdges, List.mem_singleton] at he
    subst he
    exact hpq
  | succ s ih =>
    intro e he
    simp only [digonChainEdges, List.mem_cons] at he
    rcases he with rfl | rfl | rfl | hrest
    · intro h
      have := congrArg Fin.val h
      simp at this
      omega
    · intro h
      have := congrArg Fin.val h
      simp at this
    · intro h
      have := congrArg Fin.val h
      simp at this
    · apply ih ⟨base + 1, by omega⟩ (base + 2) (by omega)
      · intro h
        have := congrArg Fin.val h
        simp at this
        omega
      · left; simp
      · rcases hq with hq | hq <;> omega
      · exact hrest

private theorem edgeCountIn_digonChainEdges (n : ℕ) (p q w : Fin n) (s base : ℕ)
    (hb : base + 2 * s ≤ n) (hpq : p ≠ q)
    (hp : p.val < base ∨ base + 2 * s ≤ p.val)
    (hq : q.val < base ∨ base + 2 * s ≤ q.val) :
    edgeCountIn w (digonChainEdges n p q s base hb) =
      (if p = w then 1 else 0) +
      (if q = w then 1 else 0) +
      (if base ≤ w.val ∧ w.val < base + 2 * s then 3 else 0) := by
  induction s generalizing p base with
  | zero =>
    simp [digonChainEdges, edgeCountIn_cons]
  | succ s ih =>
    simp only [digonChainEdges, edgeCountIn_cons]
    have hrec := ih ⟨base + 1, by omega⟩ (base + 2) (by omega)
      (by intro h; have := congrArg Fin.val h; simp at this; omega)
      (Or.inl (by simp))
      (by rcases hq with hq | hq <;> omega)
    rw [hrec]
    simp only [Fin.ext_iff]
    have hpq' : p.val ≠ q.val := fun h => hpq (Fin.ext h)
    split_ifs <;> omega

/-- The necklace graph `N_{k+1}` on `2 * (k + 1)` vertices: a ring of `k + 1` digons.
At `k = 0`, `necklaceGraph 0` is the triple-edge graph `θ`. -/
def necklaceGraph (k : ℕ) : OrientedMultigraph (Fin (2 * (k + 1))) where
  edges :=
    (⟨0, by omega⟩, ⟨1, by omega⟩) ::
    (⟨0, by omega⟩, ⟨1, by omega⟩) ::
    digonChainEdges (2 * (k + 1)) ⟨0, by omega⟩ ⟨1, by omega⟩ k 2 (by omega)
  loopless := by
    intro e he
    simp only [List.mem_cons] at he
    rcases he with rfl | rfl | hrest
    · intro h; have := congrArg Fin.val h; simp at this
    · intro h; have := congrArg Fin.val h; simp at this
    · exact digonChainEdges_loopless _ _ _ _ _ _
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp)) (Or.inl (by simp)) e hrest

theorem necklaceGraph_isCubic (k : ℕ) : (necklaceGraph k).IsCubic := by
  intro w
  unfold OrientedMultigraph.degree necklaceGraph
  simp only [edgeCountIn_cons]
  rw [edgeCountIn_digonChainEdges _ _ _ _ _ _ _
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp)) (Or.inl (by simp))]
  have hw := w.isLt
  simp only [Fin.ext_iff]
  split_ifs <;> omega

/-- The decorated triangular prism `P[s, t]` on `2 * (3 + s + t)` vertices: core triangles
`(0, 2, 4)` and `(1, 3, 5)` joined by cross-chords `(0, 1), (2, 3), (4, 5)`, with `s` digons
subdividing `(4, 0)` and `t` digons subdividing `(5, 1)`. -/
def prismGraph (s t : ℕ) : OrientedMultigraph (Fin (2 * (3 + s + t))) where
  edges :=
    [ (⟨0, by omega⟩, ⟨1, by omega⟩),
      (⟨2, by omega⟩, ⟨3, by omega⟩),
      (⟨4, by omega⟩, ⟨5, by omega⟩),
      (⟨0, by omega⟩, ⟨2, by omega⟩),
      (⟨2, by omega⟩, ⟨4, by omega⟩),
      (⟨1, by omega⟩, ⟨3, by omega⟩),
      (⟨3, by omega⟩, ⟨5, by omega⟩) ] ++
    digonChainEdges (2 * (3 + s + t)) ⟨4, by omega⟩ ⟨0, by omega⟩ s 6 (by omega) ++
    digonChainEdges (2 * (3 + s + t)) ⟨5, by omega⟩ ⟨1, by omega⟩ t (6 + 2 * s) (by omega)
  loopless := by
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with (hcore | hA) | hB
    · rcases hcore with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
        exact fun h => by have := congrArg Fin.val h; simp at this
    · exact digonChainEdges_loopless _ _ _ _ _ _
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp)) (Or.inl (by simp)) e hA
    · exact digonChainEdges_loopless _ _ _ _ _ _
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp; omega)) (Or.inl (by simp; omega)) e hB

theorem prismGraph_isCubic (s t : ℕ) : (prismGraph s t).IsCubic := by
  intro w
  unfold OrientedMultigraph.degree prismGraph
  rw [edgeCountIn_append, edgeCountIn_append]
  rw [edgeCountIn_digonChainEdges _ ⟨4, by omega⟩ ⟨0, by omega⟩ w s 6 (by omega)
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp)) (Or.inl (by simp))]
  rw [edgeCountIn_digonChainEdges _ ⟨5, by omega⟩ ⟨1, by omega⟩ w t (6 + 2 * s) (by omega)
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp; omega)) (Or.inl (by simp; omega))]
  simp only [edgeCountIn_cons, edgeCountIn_nil, Fin.ext_iff]
  have hw := w.isLt
  split_ifs <;> omega

/-- The corner component `K_4(s)` on `2 * (2 + s)` vertices: vertex `0` joined to `1, 2, 3`,
path `1 - 2 - 3`, and a chain of `s` digons subdividing `(1, 3)`.
At `s = 0`, `cornerK4Graph 0` is `K_4` with Vandermonde orientation. -/
def cornerK4Graph (s : ℕ) : OrientedMultigraph (Fin (2 * (2 + s))) where
  edges :=
    [ (⟨0, by omega⟩, ⟨1, by omega⟩),
      (⟨0, by omega⟩, ⟨2, by omega⟩),
      (⟨0, by omega⟩, ⟨3, by omega⟩),
      (⟨1, by omega⟩, ⟨2, by omega⟩),
      (⟨2, by omega⟩, ⟨3, by omega⟩) ] ++
    digonChainEdges (2 * (2 + s)) ⟨1, by omega⟩ ⟨3, by omega⟩ s 4 (by omega)
  loopless := by
    intro e he
    simp only [List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at he
    rcases he with hcore | hchain
    · rcases hcore with rfl | rfl | rfl | rfl | rfl <;>
        exact fun h => by have := congrArg Fin.val h; simp at this
    · exact digonChainEdges_loopless _ _ _ _ _ _
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp)) (Or.inl (by simp)) e hchain

theorem cornerK4Graph_isCubic (s : ℕ) : (cornerK4Graph s).IsCubic := by
  intro w
  unfold OrientedMultigraph.degree cornerK4Graph
  rw [edgeCountIn_append]
  rw [edgeCountIn_digonChainEdges _ ⟨1, by omega⟩ ⟨3, by omega⟩ w s 4 (by omega)
        (fun h => by have := congrArg Fin.val h; simp at this)
        (Or.inl (by simp)) (Or.inl (by simp))]
  simp only [edgeCountIn_cons, edgeCountIn_nil, Fin.ext_iff]
  have hw := w.isLt
  split_ifs <;> omega

/-- The triple-edge base component `θ = N_1` on `2` vertices. -/
abbrev thetaGraph : OrientedMultigraph (Fin (2 * 1)) := necklaceGraph 0

/-- The complete graph base component `K_4 = K_4(0)` on `4` vertices. -/
abbrev k4Graph : OrientedMultigraph (Fin (2 * 2)) := cornerK4Graph 0

/-- The triangular prism base component `P[0, 0]` on `6` vertices. -/
abbrev prism00Graph : OrientedMultigraph (Fin (2 * 3)) := prismGraph 0 0

/-- The three component families arising in canonical cubic padding of a graph of maximum degree
at most `2`. -/
inductive CanonicalComponent where
  | necklace (k : ℕ)
  | prism (s t : ℕ)
  | cornerK4 (s : ℕ)
  deriving DecidableEq

/-- Indicator predicate for corner `K_4(s)` components. -/
def CanonicalComponent.isCornerK4 : CanonicalComponent → Bool
  | .cornerK4 _ => true
  | _ => false

/-- Half the number of vertices of a canonical component. -/
def CanonicalComponent.halfOrder : CanonicalComponent → ℕ
  | .necklace k => k + 1
  | .prism s t => 3 + s + t
  | .cornerK4 s => 2 + s

/-- Realization of a canonical component as an oriented loopless cubic multigraph on
`Fin (2 * c.halfOrder)`. -/
def CanonicalComponent.toMultigraph : (c : CanonicalComponent) →
    OrientedMultigraph (Fin (2 * c.halfOrder))
  | .necklace k => necklaceGraph k
  | .prism s t => prismGraph s t
  | .cornerK4 s => cornerK4Graph s

theorem CanonicalComponent.toMultigraph_isCubic (c : CanonicalComponent) :
    c.toMultigraph.IsCubic := by
  cases c with
  | necklace k => exact necklaceGraph_isCubic k
  | prism s t => exact prismGraph_isCubic s t
  | cornerK4 s => exact cornerK4Graph_isCubic s

/-- Half the total vertex count of a list of canonical components. -/
def canonicalHalfOrder (cs : List CanonicalComponent) : ℕ :=
  (cs.map CanonicalComponent.halfOrder).sum

/-- Disjoint union of a list of canonical components on `Fin (2 * canonicalHalfOrder cs)`. -/
def canonicalUnion : (cs : List CanonicalComponent) →
    OrientedMultigraph (Fin (2 * canonicalHalfOrder cs))
  | [] => ⟨[], by simp⟩
  | c :: cs => c.toMultigraph.disjointUnionEven (canonicalUnion cs)

theorem canonicalUnion_isCubic (cs : List CanonicalComponent) :
    (canonicalUnion cs).IsCubic := by
  induction cs with
  | nil =>
    intro v
    exact Fin.elim0 v
  | cons c cs ih =>
    exact c.toMultigraph_isCubic.disjointUnionEven ih

/-- Half-order of `b` copies of `K_4(0)` equals `2 * b`. -/
theorem canonicalHalfOrder_replicate_k4 (b : ℕ) :
    canonicalHalfOrder (List.replicate b (.cornerK4 0)) = 2 * b := by
  induction b with
  | zero => simp [canonicalHalfOrder]
  | succ b ih =>
    simp only [List.replicate_succ, canonicalHalfOrder, List.map_cons, List.sum_cons,
      CanonicalComponent.halfOrder] at ih ⊢
    omega

/-- The standard `K_4`-factor on `Fin (4 * b)` with blocks `(4k, 4k+1, 4k+2, 4k+3)`. -/
def standardK4Factor (b : ℕ) : OrientedMultigraph (Fin (4 * b)) :=
  (canonicalUnion (List.replicate b (.cornerK4 0))).castOrder
    (by rw [canonicalHalfOrder_replicate_k4]; omega)

theorem standardK4Factor_isCubic (b : ℕ) : (standardK4Factor b).IsCubic :=
  (canonicalUnion_isCubic _).castOrder _

/-- The ordered `K_4`-factor on `Fin (4 * b)` obtained by permuting `standardK4Factor b` by `σ`. -/
def permK4Factor (b : ℕ) (σ : Equiv.Perm (Fin (4 * b))) : OrientedMultigraph (Fin (4 * b)) :=
  (standardK4Factor b).relabel σ

theorem permK4Factor_isCubic (b : ℕ) (σ : Equiv.Perm (Fin (4 * b))) :
    (permK4Factor b σ).IsCubic :=
  (standardK4Factor_isCubic b).relabel σ

@[simp]
theorem permK4Factor_one (b : ℕ) : permK4Factor b 1 = standardK4Factor b :=
  OrientedMultigraph.relabel_refl _

/-- The central coefficient `[∏_v x_v^3] (P_Γ · P_H)` in `ZMod 5`, where `H = permK4Factor b σ`. -/
noncomputable def centralCoeff {b : ℕ} (Γ : OrientedMultigraph (Fin (4 * b)))
    (σ : Equiv.Perm (Fin (4 * b))) : ZMod 5 :=
  (multigraphPoly (ZMod 5) Γ * multigraphPoly (ZMod 5) (permK4Factor b σ)).coeff
    (Finsupp.equivFunOnFinite.symm fun _ => 3)

/-! ### `Sym^3(F_5^2)` tensor space, skew pairing, `C_5`-action, and `π`-functional -/

/-- Coordinates of `V_3^{\otimes n}` where `V_3 = Sym^3(F_5^2)` has basis `b_j = x^j y^{3-j}`
for `j : Fin 4`. -/
abbrev TensorV3 (n : ℕ) := (Fin n → Fin 4) → ZMod 5

/-- Weights `(-1)^j / choose 3 j` in `ZMod 5` of the `SL_2(F_5)`-invariant skew form `ω` on `V_3`. -/
def omegaWeight : Fin 4 → ZMod 5
  | ⟨0, _⟩ => 1
  | ⟨1, _⟩ => 3
  | ⟨2, _⟩ => 2
  | ⟨3, _⟩ => 4

/-- Induced pairing `⟨x, y⟩ = ω^{\otimes n}(x, y)` on `V_3^{\otimes n}` in `ZMod 5`. -/
def tensorPairing {n : ℕ} (x y : TensorV3 n) : ZMod 5 :=
  ∑ e : Fin n → Fin 4, (∏ i : Fin n, omegaWeight (e i)) * x e * y (fun i => (e i).rev)

/-- The `SL_2(F_5)`-invariant element `e = (x_1 y_2 - y_1 x_2)^3 ∈ V_3 ⊗ V_3`. -/
def eVec : TensorV3 2 := fun f =>
  if f 1 = (f 0).rev then
    ((-1 : ZMod 5) ^ (3 - (f 0).val)) * (Nat.choose 3 (f 0).val : ZMod 5)
  else
    0

/-- Tensor power `e^{\otimes m} ∈ V_3^{\otimes 2m}`. -/
def eTensor (m : ℕ) : TensorV3 (2 * m) := fun f =>
  ∏ i : Fin m, eVec ![f ⟨2 * i.val, by omega⟩, f ⟨2 * i.val + 1, by omega⟩]

/-- The rank-`1` projection functional `π(x) = (-1)^m ⟨e^{\otimes m}, x⟩` in `ZMod 5`. -/
def piTensor {m : ℕ} (x : TensorV3 (2 * m)) : ZMod 5 :=
  ((-1 : ZMod 5) ^ m) * tensorPairing (eTensor m) x

/-- Action of the `C_5`-generator `u = [[1, 1], [0, 1]] ∈ SL_2(F_5)` (`x ↦ x + y`, `y ↦ y`)
on `V_3^{\otimes n}`. -/
def c5Step {n : ℕ} (x : TensorV3 n) : TensorV3 n := fun e =>
  ∑ f : Fin n → Fin 4, (∏ i : Fin n, (Nat.choose (f i).val (e i).val : ZMod 5)) * x f

/-- The orthogonal complement `N = (F_5 · e)^⊥ ⊆ V_3 ⊗ V_3` under `tensorPairing`. -/
def orthoComplement : Submodule (ZMod 5) (TensorV3 2) where
  carrier := {w | tensorPairing eVec w = 0}
  add_mem' := by
    intro a b ha hb
    change tensorPairing eVec (a + b) = 0
    have ha' : tensorPairing eVec a = 0 := ha
    have hb' : tensorPairing eVec b = 0 := hb
    unfold tensorPairing at ha' hb' ⊢
    simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib, ha', hb', add_zero]
  zero_mem' := by
    change tensorPairing eVec 0 = 0
    unfold tensorPairing
    simp
  smul_mem' := by
    intro c a ha
    change tensorPairing eVec (c • a) = 0
    have ha' : tensorPairing eVec a = 0 := ha
    unfold tensorPairing at ha' ⊢
    calc
      ∑ e : Fin 2 → Fin 4, (∏ i : Fin 2, omegaWeight (e i)) * eVec e * (c * a fun i => (e i).rev)
          = c * ∑ e : Fin 2 → Fin 4,
              (∏ i : Fin 2, omegaWeight (e i)) * eVec e * a (fun i => (e i).rev) := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun e _ => ?_
            ring
      _ = c * 0 := by rw [ha']
      _ = 0 := mul_zero c

/-- Coefficient tensor of `multigraphPoly (ZMod 5) Γ` inside `V_3^{\otimes n}`.
For cubic `Γ`, affine-to-homogeneous specialization is bijective, so `cubicTensor Γ` equals
the homogenized bracket tensor `P̂_Γ` in `V_3^{\otimes n}`. -/
noncomputable def cubicTensor {n : ℕ} (Γ : OrientedMultigraph (Fin n)) : TensorV3 n :=
  fun e => (multigraphPoly (ZMod 5) Γ).coeff (Finsupp.equivFunOnFinite.symm fun i => (e i).val)

/-- The `π`-invariant of an even-order oriented multigraph `Γ` on `Fin (2 * m)` in `ZMod 5`. -/
noncomputable def piGraph {m : ℕ} (Γ : OrientedMultigraph (Fin (2 * m))) : ZMod 5 :=
  piTensor (cubicTensor Γ)

theorem piGraph_castOrder {m₁ m₂ : ℕ} (h : 2 * m₁ = 2 * m₂)
    (Γ : OrientedMultigraph (Fin (2 * m₁))) :
    piGraph (Γ.castOrder h) = piGraph Γ := by
  have hm : m₁ = m₂ := by omega
  subst hm
  rw [OrientedMultigraph.castOrder_rfl]

theorem piGraph_empty : piGraph (canonicalUnion []) = 1 := by
  change piTensor (m := 0) (cubicTensor (⟨[], by simp⟩ : OrientedMultigraph (Fin (2 * 0)))) = 1
  unfold piTensor tensorPairing eTensor cubicTensor multigraphPoly
  simp only [pow_zero, one_mul, List.map_nil, List.prod_nil]
  have huniv : (Finset.univ : Finset (Fin (2 * 0) → Fin 4)) = {Fin.elim0} := by
    ext f
    simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
    funext i
    exact Fin.elim0 i
  rw [huniv, Finset.sum_singleton]
  have hzero : (Finsupp.equivFunOnFinite.symm fun i : Fin (2 * 0) =>
      ((Fin.elim0 i : Fin 4).rev).val) = 0 := by
    ext i
    exact Fin.elim0 i
  rw [hzero, MvPolynomial.coeff_one]
  simp

/-! ### The eight modular proof obligations -/

namespace Obligations

/-- **Slot 1 (`CombinatorialNullstellensatz`):** Alon's Combinatorial Nullstellensatz over an
arbitrary field `K`. Any polynomial `P` whose nonzero coefficient at `d` achieves its total degree
admits a nonvanishing evaluation on every product of finite sets `L v` of size `> d v`. -/
def CombinatorialNullstellensatz : Prop :=
  ∀ (K : Type) [Field K] (V : Type) [Fintype V] (P : MvPolynomial V K) (d : V →₀ ℕ),
    P.coeff d ≠ 0 →
    P.totalDegree ≤ (d.sum fun _ k => k) →
    ∀ (L : V → Finset K),
      (∀ v, d v < (L v).card) →
      ∃ f : V → K, (∀ v, f v ∈ L v) ∧ MvPolynomial.eval f P ≠ 0

/-- **Slot 2a (`CanonicalPadding`):** Every finite simple graph `G` of maximum degree at most `2`
paired with a `4`-block partition `p` embeds as a subgraph of a canonical cubic multigraph `Γ`
(built from necklaces, decorated prisms, and at most one corner `K_4(s)`) with `cliquesOf p`
aligned to `permK4Factor b σ`. -/
def CanonicalPadding : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    Spec.IsMaxDegreeLeTwo G →
    Spec.IsFourBlockPartition p →
    ∃ (b : ℕ) (cs : List CanonicalComponent)
      (horder : 2 * canonicalHalfOrder cs = 4 * b)
      (_ : (cs.filter CanonicalComponent.isCornerK4).length ≤ 1)
      (e : V ≃ Fin (4 * b)) (σ : Equiv.Perm (Fin (4 * b))),
      (∀ u v : V, G.Adj u v →
        (e u, e v) ∈ ((canonicalUnion cs).castOrder horder).edges ∨
        (e v, e u) ∈ ((canonicalUnion cs).castOrder horder).edges) ∧
      (∀ u v : V, (Spec.cliquesOf p).Adj u v ↔
        (e u, e v) ∈ (permK4Factor b σ).edges ∨
        (e v, e u) ∈ (permK4Factor b σ).edges)

/-- **Slot 2b (`MonotonicityFromCentralCoeff`):** Subgraph / quotient monotonicity modulo `(x_v^4)`:
if `G` embeds in `Γ`, `cliquesOf p` embeds in `permK4Factor b σ`, and `centralCoeff Γ σ ≠ 0` in
`ZMod 5`, then the simple union `G ⊔ cliquesOf p` has a nonzero coefficient at some `d` with
`∀ v, d v ≤ 3` in `ZMod 5`. -/
def MonotonicityFromCentralCoeff : Prop :=
  ∀ (V : Type) [Fintype V] [LinearOrder V] (G : SimpleGraph V) (p : V → V)
    (b : ℕ) (Γ : OrientedMultigraph (Fin (4 * b)))
    (e : V ≃ Fin (4 * b)) (σ : Equiv.Perm (Fin (4 * b))),
    (∀ u v : V, G.Adj u v → (e u, e v) ∈ Γ.edges ∨ (e v, e u) ∈ Γ.edges) →
    (∀ u v : V, (Spec.cliquesOf p).Adj u v →
      (e u, e v) ∈ (permK4Factor b σ).edges ∨ (e v, e u) ∈ (permK4Factor b σ).edges) →
    centralCoeff Γ σ ≠ 0 →
    ∃ d : V →₀ ℕ,
      (∀ v, d v ≤ 3) ∧
      (Spec.graphPoly (ZMod 5) (G ⊔ Spec.cliquesOf p)).coeff d ≠ 0

/-- **Slot 2 (`PaddingAndMonotonicity`):** Canonical cubic padding combined with subgraph
monotonicity modulo `(x_v^4)`. -/
def PaddingAndMonotonicity : Prop :=
  CanonicalPadding ∧ MonotonicityFromCentralCoeff

/-- **Slot 3 (`C5RankOneFactorization`):** On `V_3 ⊗ V_3`, `eVec` satisfies `⟨e, e⟩ = -1 ≠ 0` so
`V_3 ⊗ V_3 = F_5 · e ⊕ N` orthogonally with `N|_{C_5} ≅ F_5[C_5]^3` free, yielding the rank-`1`
factorization `⟨x, y⟩ = (-1)^m · π(x) · π(y)` on all `C_5`-invariants in `V_3^{\otimes 2m}`. -/
def C5RankOneFactorization : Prop :=
  (tensorPairing eVec eVec = 4) ∧
  (∃ g : Fin 3 → TensorV3 2,
    (∀ i, g i ∈ orthoComplement) ∧
    LinearIndependent (ZMod 5) (fun p : Fin 3 × Fin 5 => c5Step^[p.2.val] (g p.1)) ∧
    Submodule.span (ZMod 5)
      (Set.range (fun p : Fin 3 × Fin 5 => c5Step^[p.2.val] (g p.1))) = orthoComplement) ∧
  (∀ (m : ℕ) (x y : TensorV3 (2 * m)),
    c5Step x = x →
    c5Step y = y →
    tensorPairing x y = ((-1 : ZMod 5) ^ m) * piTensor x * piTensor y)

/-- **Slot 4 (`SwapLemmaAndFactorization`):** For every loopless cubic multigraph `Γ` on `4b`
vertices and every `K_4`-partition `σ`:
1. Rank-`1` factorization `centralCoeff Γ σ = (-1)^b · π(Γ) · π(permK4Factor b σ)` in `ZMod 5`.
2. Swap Lemma `centralCoeff Γ (τ * σ) = sign τ · centralCoeff Γ σ` in `ZMod 5`.
3. Disjoint-union multiplicativity of `π` across arbitrary even-order cubic components. -/
def SwapLemmaAndFactorization : Prop :=
  (∀ (b : ℕ) (Γ : OrientedMultigraph (Fin (4 * b))) (σ : Equiv.Perm (Fin (4 * b))),
    Γ.IsCubic →
    centralCoeff Γ σ =
      ((-1 : ZMod 5) ^ b) *
        piGraph (Γ.castOrder (by omega : 4 * b = 2 * (2 * b))) *
        piGraph ((permK4Factor b σ).castOrder (by omega : 4 * b = 2 * (2 * b)))) ∧
  (∀ (b : ℕ) (Γ : OrientedMultigraph (Fin (4 * b))) (σ τ : Equiv.Perm (Fin (4 * b))),
    Γ.IsCubic →
    centralCoeff Γ (τ * σ) = (Equiv.Perm.sign τ : ZMod 5) * centralCoeff Γ σ) ∧
  (∀ (m₁ m₂ : ℕ)
    (Γ₁ : OrientedMultigraph (Fin (2 * m₁)))
    (Γ₂ : OrientedMultigraph (Fin (2 * m₂))),
    Γ₁.IsCubic →
    Γ₂.IsCubic →
    piGraph (Γ₁.disjointUnionEven Γ₂) = piGraph Γ₁ * piGraph Γ₂)

/-- **Slot 5 (`DigonContraction`):** Contracting a single digon multiplies `π` by `± 2` (`2` or
`3`, a unit in `ZMod 5`) across necklaces, both prism chains, and corner `K_4` chains. -/
def DigonContraction : Prop :=
  (∀ k : ℕ, ∃ u : ZMod 5, (u = 2 ∨ u = 3) ∧
    piGraph (necklaceGraph (k + 1)) = u * piGraph (necklaceGraph k)) ∧
  (∀ s t : ℕ, ∃ u : ZMod 5, (u = 2 ∨ u = 3) ∧
    piGraph (prismGraph (s + 1) t) = u * piGraph (prismGraph s t)) ∧
  (∀ s t : ℕ, ∃ u : ZMod 5, (u = 2 ∨ u = 3) ∧
    piGraph (prismGraph s (t + 1)) = u * piGraph (prismGraph s t)) ∧
  (∀ s : ℕ, ∃ u : ZMod 5, (u = 2 ∨ u = 3) ∧
    piGraph (cornerK4Graph (s + 1)) = u * piGraph (cornerK4Graph s))

/-- **Slot 6 (`ThreeBaseValues`):** Exact nonzero mod-`5` values on the three base components:
`π(θ) = 1`, `π(K_4) = 4` (`-1 mod 5`), and `π(P[0, 0]) = 4` (`-1 mod 5`). -/
def ThreeBaseValues : Prop :=
  piGraph thetaGraph = 1 ∧
  piGraph k4Graph = 4 ∧
  piGraph prism00Graph = 4

/-- **Slot 7 (`CanonicalNonvanishing`):** Every canonical padded cubic multigraph on `4b` vertices
has nonzero central coefficient modulo `5` against every `K_4`-partition `σ`. -/
def CanonicalNonvanishing : Prop :=
  ∀ (b : ℕ) (cs : List CanonicalComponent)
    (horder : 2 * canonicalHalfOrder cs = 4 * b)
    (σ : Equiv.Perm (Fin (4 * b))),
    centralCoeff ((canonicalUnion cs).castOrder horder) σ ≠ 0

/-- **Slot 8 (`TopLevelAssembly`):** Top-level conditional contract assembling all four frozen
headlines from Slots 1, 2, and 7. -/
def TopLevelAssembly : Prop :=
  CombinatorialNullstellensatz →
  PaddingAndMonotonicity →
  CanonicalNonvanishing →
  Spec.ModFiveGraphPolyCertificate ∧
  Spec.StrongFourChoosableMaxDegreeLeTwo ∧
  Spec.StrongColouringMaxDegreeLeTwo ∧
  Spec.StrongColouringCyclesFour

end Obligations

end Spec
