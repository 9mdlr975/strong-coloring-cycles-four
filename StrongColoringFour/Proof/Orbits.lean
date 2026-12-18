module

public import StrongColoringFour.Proof.Tensor

/-!
# Three free orbits on a pair of vertices

Use the simultaneous translates of `x y³`, `x² y³`, `x³ y³`.
Any space of relations is stable under cyclic difference. Its fifth
difference is zero, so a nontrivial relation would yield a nontrivial
constant-on-orbits relation. Three coefficients of the orbit sums
rule this out.
-/

@[expose] public section

namespace Proof.Tensor

open Spec Finset

lemma self_e : tensorPairing eVec eVec = 4 := by decide

lemma fixed_e : c5Step eVec = eVec := by
  exact funext (by decide : ∀ i, c5Step eVec i = eVec i)

abbrev Orbit := Fin 3 × Fin 5

/-- Coefficient of degree `j` in the translate of a monomial of degree `d`. -/
def translate (d : Fin 4) (s : Fin 5) (j : Fin 4) : K :=
  (Nat.choose d.val j.val : K) * (s.val : K) ^ (d.val - j.val)

def orbit (p : Orbit) : TensorV3 2 :=
  fun a => ∏ i : Fin 2, translate (![p.1.succ, 3] i) p.2 (a i)

private lemma translate_one : ∀ (d : Fin 4) (s : Fin 5) (a : Fin 4),
    ∑ j : Fin 4, (Nat.choose j.val a.val : K) * translate d s j =
      translate d (s+1) a := by decide

lemma step_orbit (i : Fin 3) (s : Fin 5) :
    c5Step (orbit (i,s)) = orbit (i,s+1) := by
  funext a
  rw [step_formula]
  simp only [orbit, entry, ← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun l j => (Nat.choose j.val (a l).val : K) *
    translate (![i.succ, 3] l) s j)]
  simp only [translate_one]

private lemma zero_orthogonal : ∀ i : Fin 3, tensorPairing eVec (orbit (i,0)) = 0 :=
  by decide

private lemma succ_shift : ∀ s : Fin 4, s.succ = s.castSucc + 1 := by decide

lemma orbit_orthogonal (p : Orbit) : tensorPairing eVec (orbit p) = 0 := by
  obtain ⟨i, s⟩ := p
  induction s using Fin.induction with
  | zero => exact zero_orthogonal i
  | succ s ih =>
    rw [succ_shift, ← step_orbit, ← fixed_e, isometry, ih]

/-- Three coordinates that detect the three orbit sums. -/
private lemma orbit_sums : ∀ i j : Fin 3,
    ∑ s : Fin 5, orbit (i,s) ![j.castSucc, 0] =
      if i = j then (![4,3,2] : Fin 3 → K) j else 0 := by decide

private def diff (c : Orbit → K) : Orbit → K :=
  fun p => c (p.1, p.2 - 1) - c p

private lemma diff_relation {c : Orbit → K} (h : ∑ p, c p • orbit p = 0) :
    ∑ p, diff c p • orbit p = 0 := by
  unfold diff
  simp only [sub_smul, sum_sub_distrib, h, sub_zero]
  have he := congrArg (shift 2) h
  rw [map_sum, map_zero] at he
  refine Eq.trans ?_ he
  symm
  apply Fintype.sum_equiv ((Equiv.refl (Fin 3)).prodCongr (Equiv.addRight 1))
  rintro ⟨i,s⟩
  rw [map_smul]
  change c (i,s) • c5Step (orbit (i,s)) = c (i,s+1-1) • orbit (i,s+1)
  rw [step_orbit, add_sub_cancel_right]

/-- In characteristic five the fifth difference equals translation by
five minus the identity. -/
private lemma diff_five (c : Orbit → K) : diff (diff (diff (diff (diff c)))) = 0 := by
  funext ⟨i,s⟩
  have hs : s-1-1-1-1-1 = s := by revert s; decide
  simp only [diff, Pi.zero_apply]
  calc
    _ = c (i,s-1-1-1-1-1) - c (i,s) +
        5 * (-c (i,s-1-1-1-1) + 2*c (i,s-1-1-1) - 2*c (i,s-1-1) + c (i,s-1)) := by ring
    _ = 0 := by rw [hs, show (5 : K) = 0 from by decide]; ring

private lemma descend {c : Orbit → K} (h : ∑ p, c p • orbit p = 0) (hd : diff c = 0) :
    c = 0 := by
  have hc (i : Fin 3) (s : Fin 5) : c (i,s) = c (i,0) := by
    induction s using Fin.induction with
    | zero => rfl
    | succ s ih =>
      have hd' := congrFun hd (i, s.castSucc + 1)
      simp only [diff, add_sub_cancel_right, Pi.zero_apply, sub_eq_zero] at hd'
      rwa [succ_shift, ← hd']
  funext ⟨j,s⟩
  have he := congrFun h ![j.castSucc, 0]
  rw [Fintype.sum_prod_type] at he
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, hc, ← mul_sum, orbit_sums, Pi.zero_apply,
    mul_ite, mul_zero, sum_ite_eq', mem_univ, ↓reduceIte] at he
  rw [hc]
  exact (show ∀ (a : K) (k : Fin 3), a * (![4,3,2] : Fin 3 → K) k = 0 → a = 0 from
    by decide) _ j he

lemma orbit_independent : LinearIndependent K orbit := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h p
  have h₁ := diff_relation h
  have h₂ := diff_relation h₁
  have h₃ := diff_relation h₂
  have h₄ := diff_relation h₃
  have hz := descend h (descend h₁ (descend h₂ (descend h₃ (descend h₄ (diff_five c)))))
  exact congrFun hz p

end Proof.Tensor
