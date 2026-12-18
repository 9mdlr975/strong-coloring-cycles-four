module

public import StrongColoringFour.Proof.Average

/-!
# The three families with their chains contracted

Use the given order of every edge. In particular the two closing
edges of the prism run back to the first pair, whereas the closing
edge of the corner runs from vertex one to vertex three.
-/

@[expose] public section

namespace Proof.Contraction

open Spec Tensor

variable {m s : ℕ}

private lemma read_chain (c : Config m) (d : Config s) (offset base : ℕ)
    (p q : Fin (2*m)) (hb : base + 2*s ≤ 2*m) (he : base = 2*offset)
    (h : ∀ i : Fin s, c ⟨offset+i.val, by omega⟩ = d i) :
    edgeValue (value c) (digonChainEdges (2*m) p q s base hb) =
      chain s d (value c p) (value c q) := by
  apply chain_edges
  · intro i
    rw [← h i, ← value_even]
    congr 1
    ext; simp only [evenVertex]; omega
  · intro i
    rw [← h i, ← value_odd]
    congr 1
    ext; simp only [oddVertex]; omega

def thetaValue : K := integrate fun x => (x.1-x.2)^3

def cornerValue : K :=
  integrate fun x => integrate fun y =>
    (x.1-x.2) * (x.1-y.1) * (x.1-y.2) * (x.2-y.1) * (y.1-y.2) * (x.2-y.2)

def prismCore (x y z : Point) : K :=
  (x.1-x.2) * (y.1-y.2) * (z.1-z.2) * (x.1-y.1) * (y.1-z.1) * (x.2-y.2) * (y.2-z.2)

def prismValue : K :=
  integrate fun x => integrate fun y => integrate fun z =>
    prismCore x y z * (z.1-x.1) * (z.2-x.2)

private lemma necklace_edges (k : ℕ) (x : Point) (c : Config k) :
    edgeValue (value (Fin.cons (α := fun _ => Point) x c)) (necklaceGraph k).edges =
      (x.1-x.2)^2 * chain k c x.1 x.2 := by
  let a : Config (k+1) := Fin.cons x c
  change edgeValue (value a) _ = _
  rw [necklaceGraph, edge_cons, edge_cons, read_chain a c 1 2 _ _ _ rfl]
  · have h₀ : a 0 = x := Fin.cons_zero (α := fun _ => Point) x c
    simp [value, h₀]
    ring
  · intro i
    rw [show (⟨1+i.val, by omega⟩ : Fin (k+1)) = i.succ by ext; simp [add_comm]]
    exact Fin.cons_succ (α := fun _ => Point) x c i

lemma necklace_value (k : ℕ) : piGraph (necklaceGraph k) = 2^k * thetaValue := by
  rw [eval_graph (necklaceGraph_isCubic k), avg_cons]
  simp only [necklace_edges, avg_mul, chain_avg]
  rw [thetaValue, ← integrate_mul]
  refine congrArg integrate (funext fun x => ?_); ring

private lemma corner_edges (s : ℕ) (x y : Point) (c : Config s) :
    edgeValue (value (Fin.append ![x,y] c)) (cornerK4Graph s).edges =
      ((x.1-x.2) * (x.1-y.1) * (x.1-y.2) * (x.2-y.1) * (y.1-y.2)) *
        chain s c x.2 y.2 := by
  let a := Fin.append ![x,y] c
  have h₀ : a 0 = x := Fin.append_left ![x,y] c 0
  have h₁ : a ⟨1, by omega⟩ = y := Fin.append_left ![x,y] c 1
  change edgeValue (value a) _ = _
  rw [cornerK4Graph, edge_append, read_chain a c 2 4 _ _ _ rfl (Fin.append_right _ _)]
  simp only [edgeValue, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
  simp [value, h₀, h₁]
  simp only [mul_assoc]

lemma corner_value (s : ℕ) : piGraph (cornerK4Graph s) = 2^s * cornerValue := by
  rw [eval_graph (cornerK4Graph_isCubic s), avg_append, avg_two]
  simp only [corner_edges, avg_mul, chain_avg]
  rw [cornerValue, ← integrate_mul]
  refine congrArg integrate (funext fun x => ?_)
  rw [← integrate_mul]
  refine congrArg integrate (funext fun y => ?_); ring

private lemma prism_edges (s t : ℕ) (x y z : Point) (c : Config s) (d : Config t) :
    edgeValue (value (Fin.append (Fin.append ![x,y,z] c) d)) (prismGraph s t).edges =
      prismCore x y z * chain s c z.1 x.1 * chain t d z.2 x.2 := by
  let a := Fin.append (Fin.append ![x,y,z] c) d
  have hfirst (i : Fin 3) : a ⟨i.val, by omega⟩ = ![x,y,z] i :=
    (Fin.append_left _ d (i.castAdd s)).trans (Fin.append_left _ c i)
  have h₀ : a 0 = x := hfirst 0
  have h₁ : a ⟨1, by omega⟩ = y := hfirst 1
  have h₂ : a ⟨2, by omega⟩ = z := hfirst 2
  have hstart (i : Fin s) : a ⟨3+i.val, by omega⟩ = c i :=
    (Fin.append_left _ d (i.natAdd 3)).trans (Fin.append_right _ c i)
  change edgeValue (value a) _ = _
  rw [prismGraph, edge_append, edge_append,
    read_chain a c 3 6 _ _ _ rfl hstart,
    read_chain a d (3+s) (6+2*s) _ _ _ (by omega) (Fin.append_right _ _)]
  simp only [edgeValue, List.map_cons, List.prod_cons, List.map_nil, List.prod_nil, mul_one]
  simp [value, h₀, h₁, h₂]
  simp only [prismCore, mul_assoc]

lemma prism_value (s t : ℕ) : piGraph (prismGraph s t) = 2^(s+t) * prismValue := by
  rw [eval_graph (prismGraph_isCubic s t), avg_append, avg_append 3 s, avg_three]
  simp only [prism_edges, avg_mul, chain_avg]
  rw [prismValue, ← integrate_mul]
  refine congrArg integrate (funext fun x => ?_)
  rw [← integrate_mul]
  refine congrArg integrate (funext fun y => ?_)
  rw [← integrate_mul]
  refine congrArg integrate (funext fun z => ?_)
  rw [pow_add]
  have he (k : K) : avg (fun c : Config s => k * chain s c z.1 x.1 *
      (2^t * (z.2-x.2))) = k * (2^t * (z.2-x.2)) * (2^s * (z.1-x.1)) := by
    rw [← chain_avg s z.1 x.1, ← avg_mul]
    refine congrArg avg (funext fun c => ?_); ring
  rw [he]
  ring

end Proof.Contraction
