module

public import Mathlib.Combinatorics.Nullstellensatz
public import StrongColoringFour.Spec.Obligations

/-!
# Passing to subgraphs

Extract one oriented occurrence of each simple edge. This includes shared edges
only once, even when the covering product has several copies in both directions.
A nonzero coefficient of the product then has a summand whose first exponent
is bounded by that of the product.
-/

@[expose] public section

namespace Proof

open Spec MvPolynomial

theorem combinatorialNullstellensatz : Obligations.CombinatorialNullstellensatz := by
  intro K _ V _ P d hd hdeg L hL
  exact combinatorial_nullstellensatz_exists_eval_nonzero P d hd
    (le_antisymm hdeg (le_totalDegree (mem_support_iff.mpr hd))) L hL

section Divisibility

variable {V W : Type} [LinearOrder V] (e : V ≃ W)

private def covers (a : V × V) (b : W × W) : Prop :=
  (e a.1, e a.2) = b ∨ (e a.2, e a.1) = b

private lemma unique_edge {a a' : V × V} {b : W × W}
    (ha : a.1 < a.2) (ha' : a'.1 < a'.2)
    (h : covers e a b) (h' : covers e a' b) : a = a' := by
  rcases h with rfl | rfl <;>
    simp only [covers, Prod.mk.injEq, Equiv.apply_eq_iff_eq] at h' <;>
    rcases h' with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · exact Prod.ext hx.symm hy.symm
  · exact (lt_asymm ha (hx ▸ hy ▸ ha')).elim
  · exact (lt_asymm ha (hx ▸ hy ▸ ha')).elim
  · exact Prod.ext hy.symm hx.symm

private lemma edge_product_dvd (s : Finset (V × V)) (es : List (W × W))
    (ho : ∀ a ∈ s, a.1 < a.2) (hc : ∀ a ∈ s, ∃ b ∈ es, covers e a b) :
    (∏ a ∈ s, (X (e a.1) - X (e a.2) : MvPolynomial W (ZMod 5))) ∣
      (es.map fun b => X b.1 - X b.2).prod := by
  induction s using Finset.induction_on generalizing es with
  | empty => simp
  | @insert a s ha ih =>
    obtain ⟨b, hb, hab⟩ := hc a (Finset.mem_insert_self ..)
    obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hb
    have htail : ∀ a' ∈ s, ∃ b' ∈ l ++ r, covers e a' b' := by
      intro a' ha'
      have hmem : a' ∈ insert a s := Finset.mem_insert_of_mem ha'
      obtain ⟨b', hb', h'⟩ := hc a' hmem
      refine ⟨b', ?_, h'⟩
      have hne : b' ≠ b := by
        rintro rfl
        exact ha ((unique_edge e (ho a (Finset.mem_insert_self ..)) (ho a' hmem) hab h').symm ▸ ha')
      simpa [hne] using hb'
    have hrest := ih (l ++ r) (fun a' h => ho a' (Finset.mem_insert_of_mem h)) htail
    have hd : (X (e a.1) - X (e a.2) : MvPolynomial W (ZMod 5)) ∣ X b.1 - X b.2 := by
      rcases hab with rfl | rfl
      · exact dvd_refl _
      · rw [← neg_sub (X (e a.1)) (X (e a.2)), dvd_neg]
    rw [Finset.prod_insert ha, List.map_append, List.prod_append, List.map_cons,
      List.prod_cons, mul_left_comm]
    rw [List.map_append, List.prod_append] at hrest
    exact mul_dvd_mul hd hrest

end Divisibility

private lemma of_oriented {V : Type} [Fintype V] [LinearOrder V] {G : SimpleGraph V}
    {a : V × V} (ha : a ∈ orientedEdges G) : a.1 < a.2 ∧ G.Adj a.1 a.2 := by
  classical
  exact (Finset.mem_filter.mp ha).2

theorem monotonicityFromCentralCoeff : Obligations.MonotonicityFromCentralCoeff := by
  intro V _ _ G p b Γ e σ hG hH h
  classical
  let H := permK4Factor b σ
  have hdvd : rename e (graphPoly (ZMod 5) (G ⊔ cliquesOf p)) ∣
      multigraphPoly (ZMod 5) Γ * multigraphPoly (ZMod 5) H := by
    unfold graphPoly multigraphPoly
    rw [map_prod, ← List.prod_append, ← List.map_append]
    simp only [map_sub, rename_X]
    apply edge_product_dvd
    · exact fun a ha => (of_oriented ha).1
    · intro a ha
      rcases (of_oriented ha).2 with hg | hh
      · rcases hG _ _ hg with h₁ | h₂
        · exact ⟨_, List.mem_append_left _ h₁, Or.inl rfl⟩
        · exact ⟨_, List.mem_append_left _ h₂, Or.inr rfl⟩
      · rcases hH _ _ hh with h₁ | h₂
        · exact ⟨_, List.mem_append_right _ h₁, Or.inl rfl⟩
        · exact ⟨_, List.mem_append_right _ h₂, Or.inr rfl⟩
  obtain ⟨Q, hQ⟩ := hdvd
  unfold centralCoeff at h
  rw [hQ, coeff_mul] at h
  obtain ⟨⟨m, n⟩, hmn, hprod⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  obtain ⟨d, rfl, hd⟩ := coeff_rename_ne_zero _ _ _ (left_ne_zero_of_mul hprod)
  refine ⟨d, fun v => ?_, hd⟩
  have hv := DFunLike.congr_fun (Finset.mem_antidiagonal.mp hmn) (e v)
  simp only [Finsupp.add_apply, Finsupp.mapDomain_apply_of_injective e.injective,
    Finsupp.equivFunOnFinite_symm_apply_apply] at hv
  omega

end Proof
