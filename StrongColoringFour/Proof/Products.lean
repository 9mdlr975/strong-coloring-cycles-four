module

public import StrongColoringFour.Proof.Orbits

/-!
# Products of even tensors

The two injections below follow exactly the vertex order used in
`disjointUnionEven`. All three operations (translation, pairing and
projection) respect this product.
-/

@[expose] public section

namespace Proof.Tensor

open Spec Finset

variable {m n : ℕ}

def left (n : ℕ) (i : Fin (2*m)) : Fin (2*(m+n)) := ⟨i.val, by omega⟩

def right (m : ℕ) (i : Fin (2*n)) : Fin (2*(m+n)) := ⟨2*m+i.val, by omega⟩

def join (m n : ℕ) : Index (2*m) × Index (2*n) ≃ Index (2*(m+n)) :=
  (Fin.appendEquiv _ _).trans (pull (finCongr (by omega)))

@[simp] lemma join_left (a : Index (2*m)) (b : Index (2*n)) (i : Fin (2*m)) :
    join m n (a,b) (left n i) = a i :=
  Fin.append_left a b i

@[simp] lemma join_right (a : Index (2*m)) (b : Index (2*n)) (i : Fin (2*n)) :
    join m n (a,b) (right m i) = b i :=
  Fin.append_right a b i

lemma join_split (a : Index (2*(m+n))) :
    join m n (a ∘ left n, a ∘ right m) = a :=
  (join m n).apply_symm_apply a

lemma prod_split {M : Type} [CommMonoid M] (f : Fin (2*(m+n)) → M) :
    ∏ i, f i = (∏ i, f (left n i)) * ∏ j, f (right m j) := by
  let e : Fin (2*m + 2*n) ≃ Fin (2*(m+n)) := finCongr (by omega)
  rw [← e.prod_comp f, Fin.prod_univ_add]
  rfl

lemma weight_join (a : Index (2*m)) (b : Index (2*n)) :
    weight (join m n (a,b)) = weight a * weight b := by
  unfold weight
  rw [prod_split]
  simp only [join_left, join_right]

lemma entry_join (a c : Index (2*m)) (b d : Index (2*n)) :
    entry (join m n (a,b)) (join m n (c,d)) = entry a c * entry b d := by
  unfold entry
  rw [prod_split]
  simp only [join_left, join_right]

def box (x : TensorV3 (2*m)) (y : TensorV3 (2*n)) : TensorV3 (2*(m+n)) :=
  fun a => x (a ∘ left n) * y (a ∘ right m)

@[simp] lemma box_join (x : TensorV3 (2*m)) (y : TensorV3 (2*n))
    (a : Index (2*m)) (b : Index (2*n)) :
    box x y (join m n (a,b)) = x a * y b := by
  simp [box, Function.comp_def]

lemma box_opposite (x : TensorV3 (2*m)) (y : TensorV3 (2*n))
    (a : Index (2*m)) (b : Index (2*n)) :
    box x y (opposite (join m n (a,b))) = x (opposite a) * y (opposite b) := by
  simp only [box, opposite, Function.comp_def, join_left, join_right]
  rfl

lemma step_box (x : TensorV3 (2*m)) (y : TensorV3 (2*n)) :
    c5Step (box x y) = box (c5Step x) (c5Step y) := by
  funext w
  obtain ⟨⟨a,b⟩, rfl⟩ := (join m n).surjective w
  rw [box_join, step_formula, step_formula, step_formula, ← (join m n).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_mul_sum]
  refine sum_congr rfl fun c _ => sum_congr rfl fun d _ => ?_
  rw [entry_join, box_join]
  ring

lemma pair_box (x u : TensorV3 (2*m)) (y v : TensorV3 (2*n)) :
    tensorPairing (box x y) (box u v) = tensorPairing x u * tensorPairing y v := by
  rw [pairing_formula, pairing_formula, pairing_formula, ← (join m n).sum_comp,
    Fintype.sum_prod_type, Fintype.sum_mul_sum]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  rw [weight_join, box_join, box_opposite]
  ring

/-- The distinguished vector is a product over consecutive pairs. -/
lemma e_add (m n : ℕ) : eTensor (m+n) = box (eTensor m) (eTensor n) := by
  funext a
  unfold box eTensor
  rw [Fin.prod_univ_add]
  congr 1
  · apply prod_congr rfl
    intro i _
    simp only [Function.comp_apply, right, Fin.val_natAdd, mul_add, add_assoc]

lemma e_one : eTensor 1 = eVec := by
  funext a
  rw [eTensor, Fin.prod_univ_one]
  have he : ![a 0,a 1] = a := by
    funext i
    fin_cases i <;> rfl
  exact congrArg eVec he

lemma pi_box (x : TensorV3 (2*m)) (y : TensorV3 (2*n)) :
    piTensor (box x y) = piTensor x * piTensor y := by
  unfold piTensor
  rw [e_add, pair_box, pow_add]
  ring

lemma fixed_power (m : ℕ) : c5Step (eTensor m) = eTensor m := by
  induction m with
  | zero => funext a; simp [c5Step, eTensor]
  | succ m ih =>
    rw [e_add, step_box, ih, e_one, fixed_e]

end Proof.Tensor
