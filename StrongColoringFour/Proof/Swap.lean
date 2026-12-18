module

public import StrongColoringFour.Proof.Blocks

/-!
# The central coefficient and the swap lemma

In the central coefficient the exponents are complementary. Inserting
the invariant pairing weights costs exactly one minus sign per block.
The rank-one formula and the sign character now apply directly.
-/

@[expose] public section

namespace Proof
namespace Tensor

open Spec MvPolynomial Finset Equiv

variable {n b : ℕ}

private lemma complement (a : Index n) :
    powers (opposite a) + powers a = Finsupp.equivFunOnFinite.symm (fun _ => 3) := by
  ext i
  simp only [Finsupp.add_apply, powers_apply, opposite, Fin.val_rev,
    Finsupp.equivFunOnFinite_symm_apply_apply]
  omega

private lemma central_sum {Γ : OrientedMultigraph (Fin (4*b))} (σ : Perm (Fin (4*b)))
    (hΓ : Γ.IsCubic) :
    centralCoeff Γ σ = ∑ a, cubicTensor Γ a * cubicTensor (permK4Factor b σ) (opposite a) := by
  unfold centralCoeff
  rw [← recover hΓ, mul_comm (polynomial _), polynomial, mul_sum, coeff_sum]
  apply sum_congr rfl
  intro a _
  rw [← complement a, coeff_mul_monomial, mul_comm _ (cubicTensor Γ a)]
  rfl

lemma central_pairing {Γ : OrientedMultigraph (Fin (4*b))} (σ : Perm (Fin (4*b)))
    (hΓ : Γ.IsCubic) :
    centralCoeff Γ σ = (-1 : K)^b * tensorPairing (cubicTensor Γ) (cubicTensor (permK4Factor b σ)) := by
  rw [central_sum σ hΓ, pairing_formula, mul_sum]
  apply sum_congr rfl
  intro a _
  by_cases h : cubicTensor (permK4Factor b σ) (opposite a) = 0
  · simp [h]
  have hw := block_weight b σ _ h
  rw [opposite_twice] at hw
  have hs : (-1 : K)^b * (-1)^b = 1 := by rw [← mul_pow]; simp
  rw [hw, ← mul_assoc, ← mul_assoc, hs, one_mul]

theorem central_factor (b : ℕ) (Γ : OrientedMultigraph (Fin (4*b))) (σ : Perm (Fin (4*b)))
    (hΓ : Γ.IsCubic) :
    centralCoeff Γ σ = (-1 : K)^b *
      piGraph (Γ.castOrder (by omega : 4*b = 2*(2*b))) *
      piGraph ((permK4Factor b σ).castOrder (by omega : 4*b = 2*(2*b))) := by
  let e : Fin (4*b) ≃ Fin (2*(2*b)) := finCongr (by omega)
  have hH := permK4Factor_isCubic b σ
  have h := factor (2*b) _ _ (cubic_fixed (hΓ.relabel e)) (cubic_fixed (hH.relabel e))
  have hs : (-1 : K)^(2*b) = 1 := by rw [pow_mul]; simp
  rw [cubic_relabel, cubic_relabel, move_pair, hs, one_mul] at h
  rw [central_pairing σ hΓ, h, ← mul_assoc]
  unfold piGraph OrientedMultigraph.castOrder
  rw [cubic_relabel, cubic_relabel]

private lemma moved_factor (b : ℕ) (σ τ : Perm (Fin (4*b))) :
    piGraph ((permK4Factor b (τ * σ)).castOrder (by omega : 4*b = 2*(2*b))) =
      (Perm.sign τ : K) *
        piGraph ((permK4Factor b σ).castOrder (by omega : 4*b = 2*(2*b))) := by
  let e : Fin (4*b) ≃ Fin (2*(2*b)) := finCongr (by omega)
  have he : (permK4Factor b (τ * σ)).relabel e =
      ((permK4Factor b σ).relabel e).relabel (e.permCongr τ) := by
    unfold permK4Factor
    rw [OrientedMultigraph.relabel_trans, OrientedMultigraph.relabel_trans,
      OrientedMultigraph.relabel_trans]
    congr 1
  change piGraph ((permK4Factor b (τ * σ)).relabel e) = _ * piGraph ((permK4Factor b σ).relabel e)
  rw [he, pi_relabel ((permK4Factor_isCubic b σ).relabel e), Perm.sign_permCongr]

theorem central_swap (b : ℕ) (Γ : OrientedMultigraph (Fin (4*b))) (σ τ : Perm (Fin (4*b)))
    (hΓ : Γ.IsCubic) :
    centralCoeff Γ (τ * σ) = (Perm.sign τ : K) * centralCoeff Γ σ := by
  rw [central_factor _ _ _ hΓ, central_factor _ _ σ hΓ, moved_factor, mul_left_comm]

end Tensor

theorem swapLemmaAndFactorization : Spec.Obligations.SwapLemmaAndFactorization :=
  ⟨Tensor.central_factor, Tensor.central_swap, Tensor.pi_union⟩

end Proof
