module

public import StrongColoringFour.Proof.Chains

/-!
# Exact component values

For the prism, contract the last matched edge to a quadratic in the
four remaining values. Contracting the middle edge then gives four
times the square of the first edge. Only the bracket cube remains.
-/

@[expose] public section

namespace Proof
namespace Contraction

open Tensor Spec

lemma theta : thetaValue = 1 := by
  have h₁ := cross 0 0 1 1 0 0
  have h₂ := cross 0 1 0 0 1 0
  have h₃ := cross 1 0 0 0 0 1
  calc
    thetaValue = (2 * (0*0 + 1*1) - 0*0) - 2 * (2 * (0*0 + 0*0) - 1*1)
        + (2 * (1*1 + 0*0) - 0*0) := by
      rw [← h₁, ← h₂, ← h₃, ← integrate_mul, ← integrate_sub, ← integrate_add]
      refine congrArg integrate (funext fun p => ?_)
      ring
    _ = 1 := by decide

/-- Two quadratics specified by their roots, with an edge joining their variables. -/
private lemma between (a b c d : K) :
    integrate (fun z => (z.1-z.2) * ((z.1-a)*(z.1-b) * ((z.2-c)*(z.2-d)))) =
      2 * (a*b+c*d) - (a+b)*(c+d) := by
  have h := cross (a*b) (-(a+b)) 1 (c*d) (-(c+d)) 1
  simp only [one_mul, mul_one, neg_mul_neg] at h
  rw [← h]
  refine congrArg integrate (funext fun z => ?_)
  ring

lemma complete : cornerValue = 4 := by
  have h (x : Point) :
      integrate (fun y => (x.1-x.2) * (x.1-y.1) * (x.1-y.2) * (x.2-y.1) *
        (y.1-y.2) * (x.2-y.2)) = -1 * (x.1-x.2)^3 := by
    calc
      _ = (x.1-x.2) * (2 * (x.1*x.2+x.1*x.2) - (x.1+x.2)*(x.1+x.2)) := by
        rw [← between, ← integrate_mul]
        refine congrArg integrate (funext fun y => ?_)
        rw [← neg_sub y.1 x.1, ← neg_sub y.2 x.1, ← neg_sub y.1 x.2, ← neg_sub y.2 x.2]
        simp only [mul_neg, neg_mul, neg_neg]
        simp only [mul_assoc, mul_left_comm, mul_comm]
      _ = _ := by ring
  simp only [cornerValue, h]
  rw [integrate_mul, ← thetaValue, theta]
  decide

private def residual (x y : Point) : K :=
  2 * (x.1*y.1+x.2*y.2) - (x.1+y.1)*(x.2+y.2)

private lemma prism_last (x y : Point) :
    integrate (fun z => prismCore x y z * (z.1-x.1) * (z.2-x.2)) =
      (x.1-x.2) * ((y.1-y.2) * (x.1-y.1) * (x.2-y.2) * residual x y) := by
  unfold residual
  rw [← between, ← integrate_mul, ← integrate_mul]
  refine congrArg integrate (funext fun z => ?_)
  unfold prismCore
  rw [← neg_sub z.1 y.1, ← neg_sub z.2 y.2]
  simp only [mul_neg, neg_mul, neg_neg]
  simp only [mul_assoc, mul_left_comm, mul_comm]

private lemma prism_middle (x : Point) :
    integrate (fun y => (y.1-y.2) * (x.1-y.1) * (x.2-y.2) * residual x y) =
      4 * (x.1-x.2)^2 := by
  let a := x.1
  let b := x.2
  have h₁ := cross 0 (-a) 1 (-b) 1 0
  have h₂ := cross (-a) 1 0 0 (-b) 1
  have h₃ := cross 0 (-a) 1 0 (-b) 1
  have h₄ := cross (-a) 1 0 (-b) 1 0
  calc
    _ = (2*a-b) * (2 * (0*0 + 1*(-b)) - (-a)*1) +
        (2*b-a) * (2 * ((-a)*1 + 0*0) - 1*(-b)) -
        (2 * (0*1 + 1*0) - (-a)*(-b)) -
        (a*b) * (2 * ((-a)*0 + 0*(-b)) - 1*1) := by
      rw [← h₁, ← h₂, ← h₃, ← h₄, ← integrate_mul, ← integrate_mul, ← integrate_mul,
        ← integrate_add, ← integrate_sub, ← integrate_sub]
      refine congrArg integrate (funext fun y => ?_)
      unfold residual
      dsimp only [a, b]
      ring
    _ = _ := by dsimp only [a,b]; ring

lemma prism : prismValue = 4 := by
  have h (x : Point) : integrate (fun y => integrate (fun z =>
      prismCore x y z * (z.1-x.1) * (z.2-x.2))) = 4 * (x.1-x.2)^3 := by
    simp only [prism_last]
    rw [integrate_mul, prism_middle]
    ring
  simp only [prismValue, h]
  rw [integrate_mul, ← thetaValue, theta, mul_one]

end Contraction

open Contraction Spec

/-- Every inserted digon contributes exactly `+2` under the chosen orientations. -/
theorem digonContraction : Obligations.DigonContraction := by
  refine ⟨fun k => ⟨2, .inl rfl, ?_⟩, fun s t => ⟨2, .inl rfl, ?_⟩,
    fun s t => ⟨2, .inl rfl, ?_⟩, fun s => ⟨2, .inl rfl, ?_⟩⟩
  · rw [necklace_value, necklace_value, pow_succ', mul_assoc]
  · rw [prism_value, prism_value, Nat.succ_add, pow_succ', mul_assoc]
  · rw [prism_value, prism_value, Nat.add_succ, pow_succ', mul_assoc]
  · rw [corner_value, corner_value, pow_succ', mul_assoc]

theorem threeBaseValues : Obligations.ThreeBaseValues := by
  refine ⟨?_, ?_, ?_⟩
  · rw [thetaGraph, necklace_value, pow_zero, one_mul, theta]
  · rw [k4Graph, corner_value, pow_zero, one_mul, complete]
  · rw [prism00Graph, prism_value, Nat.add_zero, pow_zero, one_mul, prism]

end Proof
