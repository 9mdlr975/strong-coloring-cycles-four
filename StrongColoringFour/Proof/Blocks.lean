module

public import StrongColoringFour.Proof.Transport

/-!
# Weights on a complete-graph factor

The four-variable Vandermonde polynomial is alternating. Each monomial
in its support must therefore have distinct exponents, hence uses all
four exponents. The four weights on the complementary exponents have
product `-1`, independently of their order.
-/

@[expose] public section

namespace Proof.Tensor

open Spec MvPolynomial Equiv

variable {n m : ℕ}

private noncomputable def vandermonde (v : Fin 4 → Poly 4) : Poly 4 :=
  (v 0 - v 1) * (v 0 - v 2) * (v 0 - v 3) *
    (v 1 - v 2) * (v 2 - v 3) * (v 1 - v 3)

private lemma alternating (v : Fin 4 → Poly 4) (i j : Fin 4) (h : i < j) :
    vandermonde (v ∘ swap i j) = -vandermonde v := by
  fin_cases i <;> fin_cases j <;> first | exact (by exfalso; revert h; decide) |
    (simp [vandermonde, swap_apply_def]; ring)

private lemma swap_k4 (i j : Fin 4) (h : i < j) :
    multigraphPoly K (k4Graph.relabel (swap i j)) = -multigraphPoly K k4Graph := by
  have hv : multigraphPoly K k4Graph = vandermonde X := by
    simp [multigraphPoly, k4Graph, cornerK4Graph, digonChainEdges, vandermonde, mul_assoc]
  rw [graph_rename, hv, ← alternating _ i j h]
  simp [vandermonde]

private lemma k4_distinct (a : Index 4) (h : cubicTensor k4Graph a ≠ 0) :
    Function.Injective a := by
  have aux (i j : Fin 4) (hij : i < j) (he : a i = a j) : False := by
    have hp : pull (swap i j) a = a := by
      funext k
      change a (swap i j k) = a k
      rw [swap_apply_def]
      split_ifs <;> simp_all only
    have neg : cubicTensor k4Graph a = -cubicTensor k4Graph a := by
      calc
        _ = cubicTensor (k4Graph.relabel (swap i j)) a := by rw [cubic_relabel, move, hp]
        _ = _ := by unfold cubicTensor; rw [swap_k4 _ _ hij, coeff_neg]
    exact h ((show ∀ x : K, x = -x → x = 0 from by decide) _ neg)
  intro i j he
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (aux i j hlt he).elim
  · rfl
  · exact (aux j i hgt he.symm).elim

private def Uniform (Γ : OrientedMultigraph (Fin n)) (w : K) : Prop :=
  ∀ a, cubicTensor Γ a ≠ 0 → weight (opposite a) = w

private lemma uniform_k4 : Uniform k4Graph (-1) := by
  intro a ha
  have h : Function.Injective (opposite a) := Fin.rev_injective.comp (k4_distinct a ha)
  let e : Fin 4 ≃ Fin 4 := Equiv.ofBijective _ h.bijective_of_finite
  exact (e.prod_comp omegaWeight).trans (by decide)

private lemma Uniform.relabel {Γ : OrientedMultigraph (Fin n)} {w : K}
    (h : Uniform Γ w) (e : Fin n ≃ Fin m) : Uniform (Γ.relabel e) w := by
  intro a ha
  rw [cubic_relabel] at ha
  rw [← weight_pull e (opposite a)]
  exact h (pull e a) ha

private lemma Uniform.union {Γ : OrientedMultigraph (Fin (2*m))}
    {H : OrientedMultigraph (Fin (2*n))} {w v : K} (h : Uniform Γ w) (h' : Uniform H v)
    (hc : Γ.IsCubic) (hc' : H.IsCubic) : Uniform (Γ.disjointUnionEven H) (w*v) := by
  intro a ha
  rw [cubic_union hc hc', box] at ha
  rw [← join_split (opposite a), weight_join]
  exact congrArg₂ (· * ·) (h _ (left_ne_zero_of_mul ha)) (h' _ (right_ne_zero_of_mul ha))

private lemma uniform_copies (b : ℕ) :
    Uniform (canonicalUnion (List.replicate b (.cornerK4 0))) ((-1 : K)^b) := by
  induction b with
  | zero =>
    intro a _
    rw [pow_zero]
    exact Fintype.prod_eq_one _ fun i => Fin.elim0 i
  | succ b ih =>
    rw [List.replicate_succ, pow_succ']
    exact uniform_k4.union ih (cornerK4Graph_isCubic 0) (canonicalUnion_isCubic _)

theorem block_weight (b : ℕ) (σ : Perm (Fin (4*b))) (a : Index (4*b))
    (ha : cubicTensor (permK4Factor b σ) a ≠ 0) :
    weight (opposite a) = (-1 : K)^b :=
  (((uniform_copies b).relabel (finCongr (by rw [canonicalHalfOrder_replicate_k4]; omega :
    2 * canonicalHalfOrder (List.replicate b (.cornerK4 0)) = 4*b))).relabel σ) a ha

end Proof.Tensor
