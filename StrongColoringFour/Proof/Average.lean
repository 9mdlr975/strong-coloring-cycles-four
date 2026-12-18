module

public import StrongColoringFour.Proof.Evaluation

/-!
# Eliminating a chain of digons

Finite sums over configurations may be split at any pair boundary.
An open chain with fixed terminal values contributes a power of two
times the original edge difference. This calculation keeps the
orientations of the entry and exit edges.
-/

@[expose] public section

namespace Proof.Contraction

open Tensor Spec Finset

variable {m n : ℕ}

lemma avg_mul (k : K) (f : Config m → K) :
    avg (fun c => k * f c) = k * avg f := by
  unfold avg
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

lemma avg_append (m n : ℕ) (f : Config (m+n) → K) :
    avg f = avg (fun a : Config m => avg (fun b : Config n => f (Fin.append a b))) := by
  unfold avg
  rw [← (Fin.appendEquiv m n).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun a _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun b _ => ?_
  change (∏ i, mass (Fin.append a b i)) * f (Fin.append a b) = _
  rw [Fin.prod_univ_add]
  simp only [Fin.append_left, Fin.append_right, mul_assoc]

lemma avg_cons (f : Config (m+1) → K) :
    avg f = integrate (fun p => avg (fun c : Config m => f (Fin.cons (α := fun _ => Point) p c))) := by
  unfold avg integrate
  rw [← (Fin.consEquiv (n := m) (fun _ => Point)).sum_comp, Fintype.sum_prod_type]
  refine sum_congr rfl fun p _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun c _ => ?_
  change (∏ i, mass (Fin.cons (α := fun _ => Point) p c i)) * f (Fin.cons (α := fun _ => Point) p c) = _
  rw [Fin.prod_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ, mul_assoc]

lemma avg_one (f : Config 1 → K) : avg f = integrate (fun p => f ![p]) := by
  rw [avg_cons]
  simp only [avg, Fin.prod_univ_zero, one_mul]
  congr 1
  funext p
  rw [Fintype.sum_eq_single (fun x => Fin.elim0 x)]
  · rfl
  · exact fun c hn => (hn (funext fun i => Fin.elim0 i)).elim

lemma avg_two (f : Config 2 → K) :
    avg f = integrate (fun a => integrate (fun b => f ![a,b])) := by
  rw [avg_cons]
  simp only [avg_one]
  rfl

lemma avg_three (f : Config 3 → K) :
    avg f = integrate (fun a => integrate (fun b => integrate (fun c => f ![a,b,c]))) := by
  rw [avg_cons]
  simp only [avg_two]
  rfl

def chain : (s : ℕ) → Config s → K → K → K
  | 0, _, p, q => p-q
  | s+1, c, p, q =>
    (p - (c 0).1) * ((c 0).1 - (c 0).2)^2 * chain s (Fin.tail c) (c 0).2 q

theorem chain_avg (s : ℕ) (p q : K) :
    avg (fun c => chain s c p q) = 2^s * (p-q) := by
  induction s generalizing p with
  | zero => simp [avg, chain]
  | succ s ih =>
    rw [avg_cons]
    simp only [chain, Fin.cons_zero, Fin.tail_cons, avg_mul, ih]
    calc
      _ = integrate (fun x => 2^s * ((p-x.1) * (x.1-x.2)^2 * (x.2-q))) := by
        congr 1; funext x; ring
      _ = _ := by rw [integrate_mul, digon, pow_succ, mul_assoc]

lemma edge_append (f : Fin n → K) (es fs : List (Fin n × Fin n)) :
    edgeValue f (es ++ fs) = edgeValue f es * edgeValue f fs := by
  simp [edgeValue]

lemma edge_cons (f : Fin n → K) (i j : Fin n) (es : List (Fin n × Fin n)) :
    edgeValue f ((i,j) :: es) = (f i - f j) * edgeValue f es := rfl

lemma chain_edges (f : Fin n → K) (p q : Fin n) (s base : ℕ) (hb : base + 2*s ≤ n)
    (c : Config s)
    (hx : ∀ i : Fin s, f ⟨base + 2*i.val, by omega⟩ = (c i).1)
    (hy : ∀ i : Fin s, f ⟨base + 2*i.val + 1, by omega⟩ = (c i).2) :
    edgeValue f (digonChainEdges n p q s base hb) = chain s c (f p) (f q) := by
  induction s generalizing p base with
  | zero => simp [edgeValue, digonChainEdges, chain]
  | succ s ih =>
    have hx0 : f ⟨base, by omega⟩ = (c 0).1 := by simpa using hx 0
    have hy0 : f ⟨base+1, by omega⟩ = (c 0).2 := by simpa using hy 0
    have hrest := ih ⟨base+1, by omega⟩ (base+2) (by omega) (Fin.tail c)
      (fun i => by
        rw [← show c i.succ = Fin.tail c i from rfl, ← hx]
        congr 2; simp only [Fin.val_succ]; omega)
      (fun i => by
        rw [← show c i.succ = Fin.tail c i from rfl, ← hy]
        congr 2; simp only [Fin.val_succ]; omega)
    rw [digonChainEdges, edge_cons, edge_cons, edge_cons, hrest, hx0, hy0, chain]
    ring

end Proof.Contraction
