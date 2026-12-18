module

public import StrongColoringFour.Proof.Orbits

/-!
# A basis adapted to translation

The invariant line and the three free orbits give sixteen independent
vectors. The coefficient map is bijective by counting dimensions (here,
equivalently, counting the elements of the two finite vector spaces).
-/

@[expose] public section

namespace Proof.Tensor

open Spec Finset

abbrev Label := Option Orbit

def frame : Label → TensorV3 2
  | none => eVec
  | some p => orbit p

def bump : Equiv.Perm Label :=
  Equiv.optionCongr ((Equiv.refl (Fin 3)).prodCongr (Equiv.addRight 1))

lemma step_frame (a : Label) : c5Step (frame a) = frame (bump a) := by
  rcases a with _ | ⟨i,s⟩
  · exact fixed_e
  · exact step_orbit i s

def assemble (c : Label → K) : TensorV3 2 := ∑ a, c a • frame a

lemma isolate (c : Label → K) (h : tensorPairing eVec (assemble c) = 0) : c none = 0 := by
  change pairRight eVec (∑ a, c a • frame a) = 0 at h
  have he : pairRight eVec (frame none) = 4 := self_e
  have ho (p : Orbit) : pairRight eVec (frame (some p)) = 0 := orbit_orthogonal p
  rw [map_sum, Fintype.sum_option] at h
  simp only [map_smul, he, ho, mul_zero, sum_const_zero, add_zero,
    smul_eq_mul] at h
  exact (show ∀ a : K, a * 4 = 0 → a = 0 from by decide) _ h

lemma frame_independent : LinearIndependent K frame := by
  apply Fintype.linearIndependent_iff.mpr
  intro c h
  have hc := isolate c (by unfold assemble; rw [h]; simp [tensorPairing])
  rw [Fintype.sum_option, hc, zero_smul, zero_add] at h
  rintro (_ | p)
  · exact hc
  · exact Fintype.linearIndependent_iff.mp orbit_independent (fun p => c (some p)) h p

theorem assemble_bijective : Function.Bijective assemble := by
  rw [Fintype.bijective_iff_injective_and_card]
  constructor
  · exact fun _ _ h => funext (Fintype.linearIndependent_iffₛ.mp frame_independent _ _ h)
  · simp only [Label, Orbit, TensorV3, Fintype.card_fun, Fintype.card_option,
      Fintype.card_prod, Fintype.card_fin]
    rfl

lemma orbit_span : Submodule.span K (Set.range orbit) = orthoComplement := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro _ ⟨p, rfl⟩
    exact orbit_orthogonal p
  · intro x hx
    obtain ⟨c, rfl⟩ := assemble_bijective.2 x
    have hc := isolate c hx
    unfold assemble
    rw [Fintype.sum_option, hc, zero_smul, zero_add]
    exact Submodule.sum_mem _ fun p _ =>
      Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_range_self p))

def generators (i : Fin 3) := orbit (i,0)

lemma iterates :
    (fun p : Orbit => c5Step^[p.2.val] (generators p.1)) = orbit := by
  funext ⟨i,s⟩
  change c5Step^[s.val] (generators i) = orbit (i,s)
  induction s using Fin.induction with
  | zero => rfl
  | succ s ih =>
    rw [Fin.val_castSucc] at ih
    rw [Fin.val_succ, Function.iterate_succ_apply', ih, step_orbit]
    rw [show s.succ = s.castSucc + 1 from
      (by decide : ∀ t : Fin 4, t.succ = t.castSucc + 1) s]

end Proof.Tensor
