module

public import StrongColoringFour.Proof.Frame
public import StrongColoringFour.Proof.Products

/-!
# A rank-one pairing in every even arity

Expand only the last two slots in the adapted basis. In a fixed tensor,
translation permutes the terms of this expansion, including their
coefficients in the other slots. Any invariant linear functional kills
each five-term orbit, leaving just the distinguished line. Induction
reduces the value of every such functional to its value on the pure
power of the bracket cube.
-/

@[expose] public section

namespace Proof
namespace Tensor

open Spec Finset

variable {m : ℕ}

private def build (c : Label → TensorV3 (2*m)) : TensorV3 (2*(m+1)) :=
  ∑ a, box (c a) (frame a)

private lemma slice (c : Label → TensorV3 (2*m)) (u : Index (2*m)) (v : Index 2) :
    build c (join m 1 (u,v)) = assemble (fun a => c a u) v := by
  simp only [build, assemble, Finset.sum_apply, box_join, Pi.smul_apply, smul_eq_mul]

private lemma build_injective : Function.Injective (build (m := m)) := by
  intro c d h
  funext a u
  have h' : assemble (fun i => c i u) = assemble (fun i => d i u) := by
    funext v
    rw [← slice, ← slice, h]
  exact congrFun (assemble_bijective.1 h') a

private lemma build_surjective : Function.Surjective (build (m := m)) := by
  intro x
  have h (u : Index (2*m)) := assemble_bijective.2 (fun v => x (join m 1 (u,v)))
  choose c hc using h
  refine ⟨fun a u => c u a, ?_⟩
  funext w
  obtain ⟨⟨u,v⟩, rfl⟩ := (join m 1).surjective w
  rw [slice]
  exact congrFun (hc u) v

private lemma covariant {c : Label → TensorV3 (2*m)}
    (h : c5Step (build c) = build c) (a : Label) : c5Step (c a) = c (bump a) := by
  let d := fun i => c5Step (c (bump.symm i))
  have hd : build d = build c := by
    rw [← h]
    change build d = shift _ (∑ i, box (c i) (frame i))
    rw [map_sum]
    symm
    apply Fintype.sum_equiv bump
    intro i
    change c5Step (box (n := 1) (c i) (frame i)) = box (n := 1) (c5Step (c (bump.symm (bump i)))) (frame (bump i))
    rw [step_box, step_frame, Equiv.symm_apply_apply]
  have he := congrFun (build_injective hd) (bump a)
  simpa only [d, Equiv.symm_apply_apply] using he

/-- In characteristic five an invariant functional vanishes on a sum
of five terms cyclically permuted by translation. -/
private lemma discard {c : Label → TensorV3 (2*m)}
    (h : c5Step (build c) = build c)
    (L : TensorV3 (2*(m+1)) →ₗ[K] K) (hL : ∀ z, L (c5Step z) = L z) :
    L (build c) = L (box (c none) eVec) := by
  let f (a : Label) := L (box (c a) (frame a))
  have hf (a : Label) : f (bump a) = f a := by
    unfold f
    rw [← covariant h, ← step_frame, ← step_box, hL]
  have same (i : Fin 3) (s : Fin 5) : f (some (i,s)) = f (some (i,0)) := by
    induction s using Fin.induction with
    | zero => rfl
    | succ s ih =>
      rw [show s.succ = s.castSucc + 1 from
        (by decide : ∀ t : Fin 4, t.succ = t.castSucc + 1) s]
      exact (hf (some (i,s.castSucc))).trans ih
  unfold build
  rw [map_sum]
  change ∑ a, f a = f none
  rw [Fintype.sum_option, Fintype.sum_prod_type]
  simp only [same, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
    ZMod.natCast_self, zero_mul, mul_zero, add_zero]

private def attach (m : ℕ) : TensorV3 (2*m) →ₗ[K] TensorV3 (2*(m+1)) where
  toFun x := box x eVec
  map_add' := by intros; funext i; simp only [box, Pi.add_apply, add_mul]
  map_smul' := by
    intros; funext i
    simp only [box, RingHom.id_apply, Pi.smul_apply, smul_eq_mul, mul_assoc]

def projection (m : ℕ) : TensorV3 (2*m) →ₗ[K] K := (-1 : K)^m • pairRight (eTensor m)

lemma project (x : TensorV3 (2*m)) : projection m x = piTensor x := rfl

lemma pi_shift (x : TensorV3 (2*m)) : piTensor (c5Step x) = piTensor x := by
  unfold piTensor
  rw [← fixed_power m, isometry, fixed_power]

lemma pi_e : piTensor (m := 1) eVec = 1 := by
  rw [piTensor, e_one, self_e]
  decide

lemma pi_power (m : ℕ) : piTensor (eTensor m) = 1 := by
  induction m with
  | zero => simp [piTensor, tensorPairing, eTensor]
  | succ m ih => rw [e_add, pi_box, ih, e_one, pi_e, mul_one]

theorem functional {m : ℕ} (x : TensorV3 (2*m)) (hx : c5Step x = x)
    (L : TensorV3 (2*m) →ₗ[K] K) (hL : ∀ z, L (c5Step z) = L z) :
    L x = piTensor x * L (eTensor m) := by
  induction m with
  | zero =>
    have he : x = piTensor x • eTensor 0 := by
      funext i
      simp [piTensor, pairing_formula, weight, eTensor]
      exact congrArg x (funext fun j => Fin.elim0 j)
    exact (congrArg L he).trans (map_smul L _ _)
  | succ m ih =>
    obtain ⟨c, rfl⟩ := build_surjective x
    have hπ : piTensor (build c) = piTensor (c none) := by
      have h : piTensor (build c) = piTensor (box (n := 1) (c none) eVec) := by
        rw [← project, ← project]
        apply discard hx
        intro z
        rw [project, project, pi_shift]
      rw [h, pi_box, pi_e, mul_one]
    have h' : c5Step (c none) = c none := covariant hx none
    have hL' (z) : (L.comp (attach m)) (c5Step z) = (L.comp (attach m)) z := by
      change L (box (n := 1) (c5Step z) eVec) = L (box (n := 1) z eVec)
      rw [← hL (box z eVec), step_box, fixed_e]
    rw [discard hx L hL, hπ, e_add, e_one]
    exact ih (c none) h' (L.comp (attach m)) hL'

lemma power_norm (m : ℕ) : tensorPairing (eTensor m) (eTensor m) = (-1 : K)^m := by
  induction m with
  | zero => simp [tensorPairing, eTensor]
  | succ m ih =>
    rw [e_add, pair_box, ih, e_one, self_e, pow_succ, show (4 : K) = -1 from by decide]

theorem factor (m : ℕ) (x y : TensorV3 (2*m)) (hx : c5Step x = x) (hy : c5Step y = y) :
    tensorPairing x y = (-1 : K)^m * piTensor x * piTensor y := by
  have h₁ : tensorPairing x y = piTensor x * tensorPairing (eTensor m) y :=
    functional x hx (pairLeft y) (fun z => by
      change tensorPairing (c5Step z) y = tensorPairing z y
      rw [← hy, isometry, hy])
  have h₂ : tensorPairing (eTensor m) y = piTensor y * tensorPairing (eTensor m) (eTensor m) :=
    functional y hy (pairRight (eTensor m)) (fun z => by
      change tensorPairing (eTensor m) (c5Step z) = tensorPairing (eTensor m) z
      rw [← fixed_power m, isometry, fixed_power])
  rw [h₁, h₂, power_norm]
  ring

end Tensor

open Tensor Spec

theorem c5RankOneFactorization : Obligations.C5RankOneFactorization := by
  refine ⟨self_e, ⟨generators, ?_, ?_⟩, factor⟩
  · exact fun i => orbit_orthogonal (i,0)
  · rw [iterates]
    exact ⟨orbit_independent, orbit_span⟩

end Proof
