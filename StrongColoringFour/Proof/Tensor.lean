module

public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Field.ZMod
public import StrongColoringFour.Spec.Obligations

/-!
# Translation and the invariant pairing

Write the action and both arguments of the pairing as linear maps.
The isometry follows from the single binary cubic calculation by taking
products, including the empty product. No averaging by the group order
is available in characteristic five.
-/

@[expose] public section

namespace Proof.Tensor

open Spec Finset

abbrev K := ZMod 5
abbrev Index (n : ℕ) := Fin n → Fin 4

variable {n m : ℕ}

def opposite (a : Index n) : Index n := fun i => (a i).rev

@[simp] lemma opposite_twice (a : Index n) : opposite (opposite a) = a := by
  funext i
  exact Fin.rev_rev _

def weight (a : Index n) : K := ∏ i, omegaWeight (a i)

def entry (a b : Index n) : K :=
  ∏ i, (Nat.choose (b i).val (a i).val : K)

lemma pairing_formula (x y : TensorV3 n) :
    tensorPairing x y = ∑ a, weight a * x a * y (opposite a) := rfl

lemma step_formula (x : TensorV3 n) (a : Index n) :
    c5Step x a = ∑ b, entry a b * x b := rfl

/-- Translation by one on every variable. -/
def shift (n : ℕ) : TensorV3 n →ₗ[K] TensorV3 n where
  toFun := c5Step
  map_add' := by
    intro x y
    funext a
    simp only [step_formula, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intro c x
    funext a
    simp only [step_formula, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

def pairLeft (y : TensorV3 n) : TensorV3 n →ₗ[K] K where
  toFun x := tensorPairing x y
  map_add' := by
    intros
    simp only [pairing_formula, Pi.add_apply, mul_add, add_mul, sum_add_distrib]
  map_smul' := by
    intros
    simp only [pairing_formula, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def pairRight (x : TensorV3 n) : TensorV3 n →ₗ[K] K where
  toFun y := tensorPairing x y
  map_add' := by
    intros
    simp only [pairing_formula, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' := by
    intros
    simp only [pairing_formula, Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => mul_left_comm ..

def unitVector (a : Index n) : TensorV3 n :=
  fun b => if a = b then 1 else 0

lemma expansion (x : TensorV3 n) : ∑ a, x a • unitVector a = x := by
  funext b
  simp [sum_apply, unitVector]

lemma step_unit (a b : Index n) : c5Step (unitVector a) b = entry b a := by
  simp [step_formula, unitVector]

private lemma cubic_isometry : ∀ a b : Fin 4,
    (∑ i : Fin 4, omegaWeight i * (Nat.choose a.val i.val : K) *
      (Nat.choose b.val i.rev.val : K)) =
        if a.rev = b then omegaWeight a else 0 := by decide

private lemma isometry_unit (a b : Index n) :
    tensorPairing (c5Step (unitVector a)) (c5Step (unitVector b)) =
      tensorPairing (unitVector a) (unitVector b) := by
  rw [pairing_formula, pairing_formula]
  conv_rhs =>
    rw [Fintype.sum_eq_single a (fun i hi => by simp [unitVector, Ne.symm hi])]
  simp only [step_unit, unitVector, ↓reduceIte, mul_one, mul_ite, mul_zero]
  unfold weight entry opposite
  simp only [← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun j i => omegaWeight i * (Nat.choose (a j).val i.val : K) *
      (Nat.choose (b j).val i.rev.val : K))]
  simp only [cubic_isometry, Fintype.prod_ite_zero]
  simp [funext_iff, eq_comm]

/-- The translation preserves the product of the skew forms, in any arity. -/
theorem isometry (x y : TensorV3 n) :
    tensorPairing (c5Step x) (c5Step y) = tensorPairing x y := by
  have first (a : Index n) :
      pairRight (c5Step (unitVector a)) (shift n y) = pairRight (unitVector a) y := by
    rw [← expansion y]
    simp only [map_sum, map_smul]
    refine sum_congr rfl fun b _ => congrArg (fun v : K => y b • v) ?_
    exact isometry_unit a b
  change pairLeft (c5Step y) (shift n x) = pairLeft y x
  rw [← expansion x]
  simp only [map_sum, map_smul]
  exact sum_congr rfl fun a _ => congrArg (fun v : K => x a • v) (first a)

/-- Pull an index back along a relabelling. -/
def pull (e : Fin n ≃ Fin m) : Index m ≃ Index n :=
  Equiv.arrowCongr e.symm (Equiv.refl _)

/-- Permute the tensor factors according to a vertex labelling. -/
def move (e : Fin n ≃ Fin m) (x : TensorV3 n) : TensorV3 m := fun a => x (pull e a)

lemma weight_pull (e : Fin n ≃ Fin m) (a : Index m) :
    weight (pull e a) = weight a := e.prod_comp fun i => omegaWeight (a i)

lemma move_pair (e : Fin n ≃ Fin m) (x y : TensorV3 n) :
    tensorPairing (move e x) (move e y) = tensorPairing x y := by
  rw [pairing_formula, pairing_formula]
  apply Fintype.sum_equiv (pull e)
  intro a
  rw [weight_pull]
  rfl

lemma step_move (e : Fin n ≃ Fin m) (x : TensorV3 n) :
    c5Step (move e x) = move e (c5Step x) := by
  funext a
  change c5Step (move e x) a = c5Step x (pull e a)
  rw [step_formula, step_formula]
  apply Fintype.sum_equiv (pull e)
  intro b
  have h : entry (pull e a) (pull e b) = entry a b :=
    e.prod_comp fun i => (Nat.choose (b i).val (a i).val : K)
  rw [h]
  rfl

end Proof.Tensor
