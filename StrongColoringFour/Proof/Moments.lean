module

public import StrongColoringFour.Proof.Tensor

/-!
# The two-variable contraction as a weighted sum

On powers through degree three, the functions `x ↦ -x^(4-i)` extract
the coefficient of `x^i` by summation over the field. Use their products
with the four skew weights to write the contraction as a sum of ordinary
evaluations. This lets us eliminate pairs of variables in any order.
-/

@[expose] public section

namespace Proof.Contraction

open Spec Tensor Finset

abbrev Point := K × K

def mass (p : Point) : K :=
  p.1 * p.2 * (p.1^3 + 3*p.1^2*p.2 + 2*p.1*p.2^2 - p.2^3)

def integrate (f : Point → K) : K := ∑ p, mass p * f p

/-- The sixteen entries of the skew form in evaluation coordinates. -/
lemma moments : ∀ i j : Fin 4,
    integrate (fun p => p.1^i.val * p.2^j.val) =
      if j = i.rev then omegaWeight i else 0 := by decide

lemma integrate_sub (f g : Point → K) :
    integrate (fun p => f p - g p) = integrate f - integrate g := by
  simp only [integrate, mul_sub, sum_sub_distrib]

lemma integrate_add (f g : Point → K) :
    integrate (fun p => f p + g p) = integrate f + integrate g := by
  simp only [integrate, mul_add, sum_add_distrib]

lemma integrate_mul (k : K) (f : Point → K) :
    integrate (fun p => k * f p) = k * integrate f := by
  unfold integrate
  rw [mul_sum]
  exact sum_congr rfl fun _ _ => mul_left_comm ..

/-- After including the edge within a pair, only complementary quadratic
powers survive. Their weights are `2,-1,2`. -/
private lemma cross_moment : ∀ i j : Fin 3,
    integrate (fun p => (p.1 - p.2) * (p.1^i.val * p.2^j.val)) =
      if j = i.rev then (![2,-1,2] : Fin 3 → K) i else 0 := by
  intro i j
  have he : integrate (fun p => (p.1 - p.2) * (p.1^i.val * p.2^j.val)) =
      integrate (fun p => p.1^i.succ.val * p.2^j.castSucc.val) -
      integrate (fun p => p.1^i.castSucc.val * p.2^j.succ.val) := by
    rw [← integrate_sub]
    congr 1
    funext p
    rw [Fin.val_succ, Fin.val_succ, Fin.val_castSucc, Fin.val_castSucc, pow_succ, pow_succ]
    ring
  rw [he, moments, moments]
  revert i j
  decide

private def quadratic (a : Fin 3 → K) (x : K) := ∑ i, a i * x^i.val

private lemma quadratics (a b : Fin 3 → K) :
    integrate (fun p => (p.1 - p.2) * (quadratic a p.1 * quadratic b p.2)) =
      2 * (a 0 * b 2 + a 2 * b 0) - a 1 * b 1 := by
  calc
    _ = ∑ i, ∑ j, a i * b j *
        integrate (fun p => (p.1 - p.2) * (p.1^i.val * p.2^j.val)) := by
      unfold integrate quadratic
      simp only [Fintype.sum_mul_sum]
      simp only [mul_sum]
      rw [sum_comm]
      apply sum_congr rfl
      intro i _
      rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ = _ := by
      simp only [cross_moment, mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte]
      rw [Fin.sum_univ_three]
      change a 0 * b 2 * 2 + a 1 * b 1 * (-1) + a 2 * b 0 * 2 = _
      ring

/-- Contract a matched edge against two arbitrary quadratics. -/
lemma cross (a b c d e f : K) :
    integrate (fun p => (p.1 - p.2) * ((a + b*p.1 + c*p.1^2) *
      (d + e*p.2 + f*p.2^2))) = 2 * (a*f + c*d) - b*e := by
  simpa [quadratic, Fin.sum_univ_three] using quadratics ![a,b,c] ![d,e,f]

lemma digon (p q : K) :
    integrate (fun x => (p-x.1) * (x.1-x.2)^2 * (x.2-q)) = 2 * (p-q) := by
  have h₁ := cross 0 p (-1) (-q) 1 0
  have h₂ := cross p (-1) 0 0 (-q) 1
  calc
    _ = (2 * (0*0 + (-1)*(-q)) - p*1) - (2 * (p*1 + 0*0) - (-1)*(-q)) := by
      rw [← h₁, ← h₂, ← integrate_sub]
      congr 1; funext x; ring
    _ = 2 * (p-q) + 5 * (q-p) := by ring
    _ = _ := by rw [show (5 : K) = 0 from by decide]; ring

end Proof.Contraction
