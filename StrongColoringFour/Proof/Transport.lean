module

public import StrongColoringFour.Proof.Cubic
public import StrongColoringFour.Proof.Sign

/-!
# Relabelling and disjoint union

Relabelling changes only the variable names. Disjoint union multiplies
the two polynomials in separate sets of variables, so the coefficient
tensor is the product tensor in the corresponding order.
-/

@[expose] public section

namespace Proof.Tensor

open Spec MvPolynomial Finset

variable {n m : ℕ}

lemma graph_rename (Γ : OrientedMultigraph (Fin n)) (e : Fin n ≃ Fin m) :
    multigraphPoly K (Γ.relabel e) = rename e (multigraphPoly K Γ) := by
  simp [multigraphPoly, OrientedMultigraph.relabel, map_list_prod, List.map_map, Function.comp_def]

lemma powers_pull (e : Fin n ≃ Fin m) (a : Index m) :
    Finsupp.mapDomain e (powers (pull e a)) = powers a := by
  ext i
  obtain ⟨j, rfl⟩ := e.surjective i
  rw [Finsupp.mapDomain_apply_of_injective e.injective, powers_apply, powers_apply]
  rfl

lemma cubic_relabel (Γ : OrientedMultigraph (Fin n)) (e : Fin n ≃ Fin m) :
    cubicTensor (Γ.relabel e) = move e (cubicTensor Γ) := by
  funext a
  change (multigraphPoly K (Γ.relabel e)).coeff (powers a) = _
  rw [graph_rename, ← powers_pull e a, coeff_rename_mapDomain _ e.injective]
  rfl

lemma polynomial_box (x : TensorV3 (2*m)) (y : TensorV3 (2*n)) :
    polynomial (box x y) = rename (left n) (polynomial x) * rename (right m) (polynomial y) := by
  rw [polynomial_product, polynomial_product, polynomial_product, ← (join m n).sum_comp,
    Fintype.sum_prod_type, map_sum, map_sum, Fintype.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [box_join, prod_split]
  simp only [join_left, join_right, map_mul, map_prod, map_pow, rename_X, algHom_C,
    algebraMap_eq]
  ring

lemma poly_union (Γ : OrientedMultigraph (Fin (2*m))) (H : OrientedMultigraph (Fin (2*n))) :
    multigraphPoly K (Γ.disjointUnionEven H) =
      rename (left n) (multigraphPoly K Γ) * rename (right m) (multigraphPoly K H) := by
  simp only [multigraphPoly, OrientedMultigraph.disjointUnionEven, OrientedMultigraph.castOrder,
    OrientedMultigraph.relabel, OrientedMultigraph.disjointUnion, List.map_append, List.prod_append,
    map_list_prod, List.map_map, Function.comp_def, map_sub, rename_X]
  rfl

lemma cubic_union {Γ : OrientedMultigraph (Fin (2*m))} {H : OrientedMultigraph (Fin (2*n))}
    (hΓ : Γ.IsCubic) (hH : H.IsCubic) :
    cubicTensor (Γ.disjointUnionEven H) = box (cubicTensor Γ) (cubicTensor H) := by
  apply polynomial_injective
  rw [recover (hΓ.disjointUnionEven hH), poly_union, polynomial_box, recover hΓ, recover hH]

theorem pi_union (m n : ℕ) (Γ : OrientedMultigraph (Fin (2*m))) (H : OrientedMultigraph (Fin (2*n)))
    (hΓ : Γ.IsCubic) (hH : H.IsCubic) :
    piGraph (Γ.disjointUnionEven H) = piGraph Γ * piGraph H := by
  unfold piGraph
  rw [cubic_union hΓ hH, pi_box]

lemma pi_relabel {Γ : OrientedMultigraph (Fin (2*m))} (hΓ : Γ.IsCubic)
    (σ : Equiv.Perm (Fin (2*m))) :
    piGraph (Γ.relabel σ) = (Equiv.Perm.sign σ : K) * piGraph Γ := by
  unfold piGraph
  rw [cubic_relabel]
  exact pi_move σ (cubic_fixed hΓ)

end Proof.Tensor
