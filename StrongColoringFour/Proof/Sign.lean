module

public import StrongColoringFour.Proof.RankOne

/-!
# The sign character

On the invariant line modulo the radical, permutation of tensor factors
acts by a character. The first transposition negates the first bracket
cube. Since all transpositions are conjugate, this determines the
character on the whole symmetric group.
-/

@[expose] public section

namespace Proof.Tensor

open Spec Equiv

variable {m n : ℕ}

lemma move_mul (τ σ : Perm (Fin n)) (x : TensorV3 n) :
    move (τ * σ) x = move τ (move σ x) := rfl

lemma move_one (x : TensorV3 n) : move (1 : Perm (Fin n)) x = x := rfl

private def movedProjection (σ : Perm (Fin (2*m))) : TensorV3 (2*m) →ₗ[K] K :=
  (projection m).comp
    ({ toFun := move σ
       map_add' := fun _ _ => rfl
       map_smul' := fun _ _ => rfl } : TensorV3 (2*m) →ₗ[K] TensorV3 (2*m))

private lemma moved (σ : Perm (Fin (2*m))) {x : TensorV3 (2*m)} (hx : c5Step x = x) :
    piTensor (move σ x) = piTensor x * piTensor (move σ (eTensor m)) := by
  apply functional x hx (movedProjection σ)
  intro z
  change piTensor (move σ (c5Step z)) = piTensor (move σ z)
  rw [← step_move, pi_shift]

private def character (m : ℕ) : Perm (Fin (2*m)) →* K where
  toFun σ := piTensor (move σ (eTensor m))
  map_one' := by rw [move_one, pi_power]
  map_mul' := by
    intro τ σ
    rw [move_mul, moved τ (by rw [step_move, fixed_power]), mul_comm]

private lemma flip_e : ∀ a b : Fin 4, eVec ![b,a] = -eVec ![a,b] := by decide

private lemma first (m : ℕ) (z o : Fin (2*(m+1))) (hz : z.val = 0) (ho : o.val = 1) :
    move (swap z o) (eTensor (m+1)) = -eTensor (m+1) := by
  funext a
  have ha (i) : pull (swap z o) a i = a (swap z o i) := rfl
  have hz' : (⟨2 * (0 : Fin (m+1)).val, by omega⟩ : Fin (2*(m+1))) = z := by
    ext; simp [hz]
  have ho' : (⟨2 * (0 : Fin (m+1)).val + 1, by omega⟩ : Fin (2*(m+1))) = o := by
    ext; simp [ho]
  simp only [move, eTensor, Pi.neg_apply, Fin.prod_univ_succ, hz', ho', ha,
    swap_apply_left, swap_apply_right]
  rw [flip_e, neg_mul]
  congr 2
  apply Finset.prod_congr rfl
  intro i _
  rw [swap_apply_of_ne_of_ne, swap_apply_of_ne_of_ne] <;>
    simp only [ne_eq, Fin.ext_iff, Fin.val_succ] <;> omega

private lemma character_swap (i j : Fin (2*m)) (h : i ≠ j) :
    character m (swap i j) = -1 := by
  cases m with
  | zero => exact Fin.elim0 i
  | succ m =>
    let z : Fin (2*(m+1)) := ⟨0, by omega⟩
    let o : Fin (2*(m+1)) := ⟨1, by omega⟩
    have hzo : z ≠ o := by simp [z, o]
    rw [isConj_iff_eq.mp ((character _).map_isConj (Perm.isConj_swap h hzo))]
    change projection _ (move (swap z o) (eTensor (m+1))) = -1
    rw [first m z o rfl rfl, map_neg, project, pi_power]

private lemma character_sign (σ : Perm (Fin (2*m))) :
    character m σ = (Perm.sign σ : K) := by
  induction σ using Perm.swap_induction_on with
  | one => simp
  | swap_mul σ i j hij ih =>
    rw [map_mul, character_swap i j hij, ih, Perm.sign_mul, Perm.sign_swap hij]
    simp

theorem pi_move (σ : Perm (Fin (2*m))) {x : TensorV3 (2*m)} (hx : c5Step x = x) :
    piTensor (move σ x) = (Perm.sign σ : K) * piTensor x := by
  rw [moved σ hx, mul_comm, ← character_sign]
  rfl

end Proof.Tensor
