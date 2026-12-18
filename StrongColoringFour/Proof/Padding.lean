module

public import StrongColoringFour.Proof.Packing
public import StrongColoringFour.Proof.Polynomial

/-!
# Matching the block partition

Number the fibres of the prescribed map, then number the four elements
of each fibre. The resulting order identifies that partition with the
standard complete-graph factor. Composing the two labellings gives the
permutation in the polynomial certificate.
-/

@[expose] public section

namespace Proof
namespace Padding

open Spec Set

variable {n m : ℕ}

lemma link_relabel (Γ : OrientedMultigraph (Fin n)) (e : Fin n ≃ Fin m) (i j : Fin n) :
    Link (Γ.relabel e) (e i) (e j) ↔ Link Γ i j := by
  simp [Link, OrientedMultigraph.relabel, Prod.ext_iff]

private def BlockOrder (Γ : OrientedMultigraph (Fin n)) : Prop :=
  ∀ i j, Link Γ i j ↔ i ≠ j ∧ i.val / 4 = j.val / 4

private lemma BlockOrder.cast {Γ : OrientedMultigraph (Fin n)}
    (h : BlockOrder Γ) (he : n = m) : BlockOrder (Γ.castOrder he) := by
  subst m
  rwa [OrientedMultigraph.castOrder_rfl]

private lemma separate (i : Fin n) (j : Fin m) : i.castAdd m ≠ j.natAdd n := by
  simp only [ne_eq, Fin.ext_iff, Fin.val_castAdd, Fin.val_natAdd]
  omega

private lemma BlockOrder.cons {Γ : OrientedMultigraph (Fin n)} (h : BlockOrder Γ) :
    BlockOrder (k4Graph.disjointUnion Γ) := by
  have hk : ∀ i j, Link k4Graph i j ↔ i ≠ j := by
    unfold Link
    decide
  intro i j
  refine Fin.addCases (m := 4) (n := n) (fun a => ?_) (fun a => ?_) i <;>
    refine Fin.addCases (m := 4) (n := n) (fun b => ?_) (fun b => ?_) j
  · have hl : Link (k4Graph.disjointUnion Γ) (a.castAdd n) (b.castAdd n) ↔
        Link k4Graph a b := by
      simp [Link, OrientedMultigraph.disjointUnion, Ne.symm (separate _ _), Prod.ext_iff]
    rw [hl, hk, Ne, Ne, Fin.castAdd_inj, Fin.val_castAdd, Fin.val_castAdd]
    omega
  · have : ¬ Link (k4Graph.disjointUnion Γ) (a.castAdd n) (b.natAdd 4) := by
      simp [Link, OrientedMultigraph.disjointUnion, separate, Ne.symm (separate _ _)]
    simp only [this, Fin.val_castAdd, Fin.val_natAdd, false_iff, not_and]
    intro _
    omega
  · have : ¬ Link (k4Graph.disjointUnion Γ) (a.natAdd 4) (b.castAdd n) := by
      simp [Link, OrientedMultigraph.disjointUnion, separate, Ne.symm (separate _ _)]
    simp only [this, Fin.val_castAdd, Fin.val_natAdd, false_iff, not_and]
    intro _
    omega
  · have hr : Link (k4Graph.disjointUnion Γ) (a.natAdd 4) (b.natAdd 4) ↔
        Link Γ a b := by
      simp [Link, OrientedMultigraph.disjointUnion, separate, Prod.ext_iff]
    rw [hr, h, Ne, Ne, Fin.natAdd_inj, Fin.val_natAdd, Fin.val_natAdd]
    omega

private lemma standard (b : ℕ) : BlockOrder (standardK4Factor b) := by
  apply BlockOrder.cast
  induction b with
  | zero => intro i; exact Fin.elim0 i
  | succ b ih =>
    rw [List.replicate_succ]
    exact ih.cons.cast _

private lemma number {V : Type} [Fintype V] (p : V → V) (hp : IsFourBlockPartition p) :
    ∃ (b : ℕ) (f : V ≃ Fin (4*b)), ∀ x y, (f x).val / 4 = (f y).val / 4 ↔ p x = p y := by
  classical
  let q := rangeFactorization p
  have hcard (a : range p) : Fintype.card {x // q x = a} = 4 := by
    obtain ⟨x, rfl⟩ := rangeFactorization_surjective (f := p) a
    have he : {y | q y = q x} = {y | p y = p x} := by
      ext y; simp [q, Subtype.ext_iff]
    change Fintype.card ↥{y | q y = q x} = 4
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, he]
    exact hp x
  let b := Fintype.card (range p)
  let label : range p ≃ Fin b := Fintype.equivFin _
  let cells : V ≃ range p × Fin 4 :=
    (Equiv.sigmaFiberEquiv q).symm.trans
      (Equiv.sigmaEquivProdOfEquiv fun a => Fintype.equivFinOfCardEq (hcard a))
  let g := cells.trans (Equiv.prodCongr label (Equiv.refl (Fin 4)))
  let h := g.trans finProdFinEquiv
  let f := h.trans (finCongr (Nat.mul_comm b 4))
  have hf (x : V) : (f x).val / 4 = (label (q x)).val := by
    have he := congrArg (fun z : Fin b × Fin 4 => z.1.val)
      (finProdFinEquiv.symm_apply_apply (g x))
    exact he
  refine ⟨b, f, fun x y => ?_⟩
  rw [hf, hf, ← Fin.ext_iff, Equiv.apply_eq_iff_eq]
  exact Subtype.ext_iff

theorem embed {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : V → V) (hg : IsMaxDegreeLeTwo G) (hp : IsFourBlockPartition p) :
    ∃ (b : ℕ) (cs : List CanonicalComponent)
      (horder : 2 * canonicalHalfOrder cs = 4*b)
      (_ : (cs.filter CanonicalComponent.isCornerK4).length ≤ 1)
      (e : V ≃ Fin (4*b)) (σ : Equiv.Perm (Fin (4*b))),
      (∀ u v, G.Adj u v → Link ((canonicalUnion cs).castOrder horder) (e u) (e v)) ∧
      (∀ u v, (cliquesOf p).Adj u v ↔ Link (permK4Factor b σ) (e u) (e v)) := by
  obtain ⟨b, f, hf⟩ := number p hp
  have hcard : (univ : Set V).ncard = 4*b := by
    rw [ncard_univ, Nat.card_congr f, Nat.card_fin]
  obtain ⟨cs, hcs, hcount, _⟩ := pack (S := univ) hg (fun _ _ _ _ => trivial) (by omega)
  have he := hcs.size.symm.trans hcard
  obtain ⟨g, hg'⟩ := (hcs.cast he).2
  let e := (Equiv.Set.univ V).symm.trans g
  let σ := f.symm.trans e
  refine ⟨b, cs, he, hcount, e, σ, fun u v => hg' ⟨u, trivial⟩ ⟨v, trivial⟩, ?_⟩
  intro u v
  have hs (x : V) : σ (f x) = e x := by simp [σ]
  rw [cliquesOf_adj_iff, ← hs, ← hs, permK4Factor, link_relabel, standard b, hf,
    Ne, Ne, Equiv.apply_eq_iff_eq]

end Padding

theorem canonicalPadding : Spec.Obligations.CanonicalPadding := by
  intro V _ G _ p hg hp
  exact Padding.embed G p hg hp

theorem paddingAndMonotonicity : Spec.Obligations.PaddingAndMonotonicity :=
  ⟨canonicalPadding, monotonicityFromCentralCoeff⟩

end Proof
