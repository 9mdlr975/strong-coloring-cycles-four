module

public import StrongColoringFour.Proof.Products

/-!
# Cubic graph polynomials as tensors

A vertex occurs in three linear factors. Hence all exponents are at
most three, and the coefficient tensor determines the entire graph
polynomial. Under this correspondence the Pascal matrix on each slot
is exactly the substitution `X ↦ X + 1`.
-/

@[expose] public section

namespace Proof.Tensor

open Spec Finset MvPolynomial

noncomputable section

variable {n m : ℕ}

abbrev Poly (n : ℕ) := MvPolynomial (Fin n) K

def powers (a : Index n) : Fin n →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm fun i => (a i).val

@[simp] lemma powers_apply (a : Index n) (i : Fin n) : powers a i = (a i).val :=
  Finsupp.equivFunOnFinite_symm_apply_apply _ _

lemma powers_injective : Function.Injective (powers (n := n)) := by
  intro a b h
  funext i
  exact Fin.ext (by simpa only [powers_apply] using DFunLike.congr_fun h i)

def polynomial (x : TensorV3 n) : Poly n :=
  ∑ a, monomial (powers a) (x a)

lemma read (x : TensorV3 n) (a : Index n) : (polynomial x).coeff (powers a) = x a := by
  simp [polynomial, coeff_monomial, powers_injective.eq_iff]

lemma polynomial_injective : Function.Injective (polynomial (n := n)) := by
  intro x y he
  funext a
  rw [← read x a, ← read y a, he]

lemma monomial_product (a : Index n) (c : K) :
    monomial (powers a) c = C c * ∏ i, (X i : Poly n) ^ (a i).val := by
  rw [monomial_eq, Finsupp.prod_fintype _ _ (by simp)]
  simp only [powers_apply]

lemma polynomial_product (x : TensorV3 n) :
    polynomial x = ∑ a, C (x a) * ∏ i, (X i : Poly n) ^ (a i).val := by
  simp only [polynomial, monomial_product]

private lemma incidence (es : List (Fin n × Fin n)) (i : Fin n) :
    degreeOf i (es.map (fun e => (X e.1 - X e.2 : Poly n))).prod ≤ edgeCountIn i es := by
  let : Nontrivial K := ⟨0, 1, by decide⟩
  induction es with
  | nil => simp
  | cons e es ih =>
    rw [edgeCountIn_cons, List.map_cons, List.prod_cons]
    refine (degreeOf_mul_le ..).trans (Nat.add_le_add ((degreeOf_sub_le ..).trans ?_) ih)
    rw [degreeOf_X, degreeOf_X]
    split_ifs <;> omega

lemma recover {Γ : OrientedMultigraph (Fin n)} (h : Γ.IsCubic) :
    polynomial (cubicTensor Γ) = multigraphPoly K Γ := by
  apply MvPolynomial.ext
  intro d
  by_cases hd : ∀ i, d i < 4
  · let a : Index n := fun i => ⟨d i, hd i⟩
    have he : d = powers a := by ext i; simp [a]
    rw [he, read]
    rfl
  push Not at hd
  obtain ⟨i, hi⟩ := hd
  have hzero : (multigraphPoly K Γ).coeff d = 0 := by
    by_contra hc
    have hle := (monomial_le_degreeOf i (mem_support_iff.mpr hc)).trans (incidence Γ.edges i)
    exact (show d i ≤ 3 from hle.trans_eq (h i)).not_gt hi
  rw [hzero, polynomial, coeff_sum]
  refine sum_eq_zero fun a _ => ?_
  rw [coeff_monomial, ite_eq_right]
  intro ha
  have he := DFunLike.congr_fun ha i
  rw [powers_apply] at he
  omega

/-- Apply a substitution to one monomial. -/
private lemma binomial (i : Fin n) (d : Fin 4) :
    ((X i : Poly n) + 1)^d.val =
      ∑ j : Fin 4, C (Nat.choose d.val j.val : K) * (X i : Poly n)^j.val := by
  rw [Fin.sum_univ_four]
  fin_cases d <;> norm_num [Nat.choose, map_ofNat] <;> ring

def translatePoly (n : ℕ) : Poly n →ₐ[K] Poly n :=
  aeval fun i => X i + 1

private lemma translate_prod (a : Index n) :
    translatePoly n (∏ i, (X i : Poly n) ^ (a i).val) =
      ∑ b, C (entry b a) * ∏ i, (X i : Poly n) ^ (b i).val := by
  unfold translatePoly
  rw [map_prod]
  simp only [map_pow, aeval_X, binomial]
  rw [Fintype.prod_sum]
  simp only [entry, map_prod, prod_mul_distrib]

lemma translate_polynomial (x : TensorV3 n) :
    polynomial (c5Step x) = translatePoly n (polynomial x) := by
  rw [polynomial_product, polynomial_product, map_sum]
  simp only [map_mul, translate_prod, algHom_C, algebraMap_eq, step_formula, map_sum,
    mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => sum_congr rfl fun b _ => ?_
  ring

/-- Simultaneously translating the vertices leaves every edge difference fixed. -/
theorem cubic_fixed {Γ : OrientedMultigraph (Fin n)} (h : Γ.IsCubic) :
    c5Step (cubicTensor Γ) = cubicTensor Γ := by
  apply polynomial_injective
  rw [translate_polynomial, recover h]
  simp [multigraphPoly, translatePoly, map_list_prod, List.map_map, Function.comp_def]

end

end Proof.Tensor
