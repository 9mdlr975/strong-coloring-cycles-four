module

public import StrongColoringFour.Proof.Cubic
public import StrongColoringFour.Proof.Moments
public import StrongColoringFour.Proof.RankOne

/-!
# Evaluating the projection pair by pair

A configuration assigns a pair of field elements to each consecutive
pair of vertices. Summing evaluations against the product of the pair
weights gives exactly the projection of the coefficient tensor.
-/

@[expose] public section

namespace Proof.Contraction

open Tensor Spec MvPolynomial Finset

abbrev Config (m : ℕ) := Fin m → Point

variable {m n : ℕ}

def value (c : Config m) (i : Fin (2*m)) : K :=
  let p := c ⟨i.val/2, by omega⟩
  if i.val % 2 = 0 then p.1 else p.2

def avg (f : Config m → K) : K :=
  ∑ c : Config m, (∏ i, mass (c i)) * f c

def evenVertex (i : Fin m) : Fin (2*m) := ⟨2*i.val, by omega⟩
def oddVertex (i : Fin m) : Fin (2*m) := ⟨2*i.val+1, by omega⟩

lemma value_even (c : Config m) (i : Fin m) : value c (evenVertex i) = (c i).1 := by
  unfold value evenVertex
  dsimp
  rw [show (⟨2*i.val/2, by omega⟩ : Fin m) = i by ext; simp]
  simp

lemma value_odd (c : Config m) (i : Fin m) : value c (oddVertex i) = (c i).2 := by
  unfold value oddVertex
  dsimp
  rw [show (⟨(2*i.val+1)/2, by omega⟩ : Fin m) = i by ext; dsimp; omega]
  rw [ite_eq_right (by omega)]

private lemma prod_pairs (f : Fin (2*m) → K) :
    ∏ i, f i = ∏ i, f (evenVertex i) * f (oddVertex i) := by
  let e : Fin m × Fin 2 ≃ Fin (2*m) := finProdFinEquiv.trans (finCongr (by omega))
  rw [← e.prod_comp f, Fintype.prod_prod_type]
  apply prod_congr rfl
  intro i _
  rw [Fin.prod_univ_two]
  have h₀ : e (i,0) = evenVertex i := by ext; simp [e, evenVertex]
  have h₁ : e (i,1) = oddVertex i := by ext; simp [e, oddVertex, add_comm]
  rw [h₀, h₁]

private lemma local_weight : ∀ i j : Fin 4,
    (-1 : K) * (omegaWeight i.rev * omegaWeight j.rev) * eVec ![i.rev,j.rev] =
      if j = i.rev then omegaWeight i else 0 := by decide

private lemma pi_unit (a : Index (2*m)) :
    piTensor (unitVector a) =
      ∏ i : Fin m, integrate fun p =>
        p.1^(a (evenVertex i)).val * p.2^(a (oddVertex i)).val := by
  rw [piTensor, pairing_formula, Fintype.sum_eq_single (opposite a)]
  · rw [opposite_twice, unitVector, ite_eq_left rfl, mul_one, weight, prod_pairs, eTensor,
      ← Fin.prod_const, ← prod_mul_distrib, ← prod_mul_distrib]
    refine prod_congr rfl fun i _ => ?_
    rw [moments, ← mul_assoc]
    exact local_weight (a (evenVertex i)) (a (oddVertex i))
  · intro b hb
    have hn : a ≠ opposite b := by
      intro he
      rw [he, opposite_twice] at hb
      contradiction
    simp [unitVector, hn]

private lemma eval_unit (a : Index (2*m)) :
    avg (fun c : Config m => ∏ i, value c i ^ (a i).val) = piTensor (unitVector a) := by
  rw [pi_unit]
  unfold avg integrate
  rw [Fintype.prod_sum]
  refine sum_congr rfl fun c _ => ?_
  dsimp only
  rw [prod_pairs (m := m) (fun i => value c i ^ (a i).val), ← prod_mul_distrib]
  simp only [value_even, value_odd]

theorem eval_tensor (x : TensorV3 (2*m)) :
    piTensor x = avg (fun c : Config m => eval (value c) (polynomial x)) := by
  have hp : piTensor x = ∑ a, x a * piTensor (unitVector a) := by
    change projection m x = _
    conv_lhs => rw [← expansion x, map_sum]
    simp only [map_smul, project, smul_eq_mul]
  rw [hp]
  simp only [← eval_unit, polynomial_product, map_sum, map_mul, map_prod, map_pow, eval_C, eval_X,
    avg, mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm ..

def edgeValue (f : Fin n → K) (es : List (Fin n × Fin n)) : K :=
  (es.map fun e => f e.1 - f e.2).prod

theorem eval_graph {Γ : OrientedMultigraph (Fin (2*m))} (hg : Γ.IsCubic) :
    piGraph Γ = avg (fun c : Config m => edgeValue (value c) Γ.edges) := by
  rw [piGraph, eval_tensor, recover hg]
  simp [multigraphPoly, edgeValue, map_list_prod, List.map_map, Function.comp_def]

end Proof.Contraction
