module

public import StrongColoringFour.Spec.Obligations

/-!
# Circular orders for graphs of maximum degree two

A longest simple path in a nonempty closed set cannot be extended at
either end. Each interior vertex already has two neighbours, so the
only possible additional edge joins the ends. Thus the path gives a
closed piece with a circular ordering. We take isolated vertices first.
-/

@[expose] public section

namespace Proof.Padding

open Spec SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S T : Set V} {n m k : ℕ}

/-- No edge crosses the boundary. -/
def Closed (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ ⦃x y⦄, x ∈ S → G.Adj x y → y ∈ S

lemma Closed.diff (hs : Closed G S) (ht : Closed G T) : Closed G (S \ T) :=
  fun _ _ hx h => ⟨hs hx.1 h, fun hy => hx.2 (ht hy h.symm)⟩

/-- Label all vertices of a closed set, sending each edge to a pair in `R`. -/
def Fits (G : SimpleGraph V) (S : Set V) (R : Fin n → Fin n → Prop) : Prop :=
  Closed G S ∧ ∃ e : S ≃ Fin n, ∀ x y : S, G.Adj x y → R (e x) (e y)

lemma Fits.size {R : Fin n → Fin n → Prop} (h : Fits G S R) : S.ncard = n := by
  obtain ⟨e, _⟩ := h.2
  exact (Nat.card_congr e).trans (Nat.card_fin n)

lemma Fits.transport {R : Fin n → Fin n → Prop} {R' : Fin m → Fin m → Prop}
    (h : Fits G S R) (e : Fin n ≃ Fin m) (he : ∀ i j, R i j → R' (e i) (e j)) :
    Fits G S R' := by
  obtain ⟨hc, f, hf⟩ := h
  exact ⟨hc, f.trans e, fun x y hxy => he _ _ (hf x y hxy)⟩

/-- Place two disjoint closed pieces into disjoint parts of a larger graph. -/
lemma Fits.join {R : Fin n → Fin n → Prop} {R' : Fin m → Fin m → Prop}
    {Q : Fin k → Fin k → Prop} (h : Fits G S R) (h' : Fits G T R') (hd : Disjoint S T)
    (e : Fin n ⊕ Fin m ≃ Fin k)
    (hl : ∀ i j, R i j → Q (e (.inl i)) (e (.inl j)))
    (hr : ∀ i j, R' i j → Q (e (.inr i)) (e (.inr j))) :
    Fits G (S ∪ T) Q := by
  classical
  obtain ⟨hc, f, hf⟩ := h
  obtain ⟨hc', g, hg⟩ := h'
  refine ⟨fun _ _ hx a => hx.imp (fun hu => hc hu a) (fun hu => hc' hu a),
    ((Equiv.Set.union hd).trans (Equiv.sumCongr f g)).trans e, ?_⟩
  intro x y a
  simp only [Equiv.trans_apply]
  rcases x.property with hx | hx
  · rw [Equiv.Set.union_apply_left hd hx, Equiv.Set.union_apply_left hd (hc hx a)]
    exact hl _ _ (hf _ _ a)
  · rw [Equiv.Set.union_apply_right hd hx, Equiv.Set.union_apply_right hd (hc' hx a)]
    exact hr _ _ (hg _ _ a)

def Next (n : ℕ) (i j : Fin n) : Prop :=
  i.val + 1 = j.val ∨ (i.val + 1 = n ∧ j.val = 0)

def Circular (n : ℕ) (i j : Fin n) : Prop :=
  i ≠ j ∧ (Next n i j ∨ Next n j i)

/-- A simple path written in traversal order. -/
private def PathIn (G : SimpleGraph V) (S : Set V) (f : Fin n → V) : Prop :=
  Function.Injective f ∧ range f ⊆ S ∧
    ∀ i j : Fin n, i.val + 1 = j.val → G.Adj (f i) (f j)

private lemma PathIn.reverse {f : Fin n → V} (h : PathIn G S f) :
    PathIn G S (f ∘ Fin.rev) := by
  refine ⟨h.1.comp Fin.rev_injective, ?_, ?_⟩
  · rintro _ ⟨i, rfl⟩
    exact h.2.1 ⟨_, rfl⟩
  · intro i j hij
    exact (h.2.2 j.rev i.rev (by simp only [Fin.val_rev]; omega)).symm

private lemma PathIn.extend {f : Fin n → V} (h : PathIn G S f)
    (i : Fin n) (hi : i.val = 0) {x : V} (hx : x ∈ S) (ha : G.Adj (f i) x)
    (hn : x ∉ range f) : PathIn G S (Fin.cons (α := fun _ => V) x f) := by
  refine ⟨?_, ?_, ?_⟩
  · intro a b
    cases a using Fin.cases <;> cases b using Fin.cases
    · exact fun _ => rfl
    · intro he
      simp only [Fin.cons_zero, Fin.cons_succ] at he
      exact False.elim (hn ⟨_, he.symm⟩)
    · intro he
      simp only [Fin.cons_zero, Fin.cons_succ] at he
      exact False.elim (hn ⟨_, he⟩)
    · simp only [Fin.cons_succ, Fin.succ_inj]
      exact fun he => h.1 he
  · rintro _ ⟨a, rfl⟩
    cases a using Fin.cases with
    | zero => simpa using hx
    | succ a => simpa using h.2.1 (show f a ∈ range f from ⟨_, rfl⟩)
  · intro a b hab
    cases a using Fin.cases <;> cases b using Fin.cases <;>
      simp only [Fin.val_zero, Fin.val_succ, Fin.cons_zero, Fin.cons_succ] at hab ⊢
    · omega
    · rename_i b
      rw [show b = i by omega]
      exact ha.symm
    · omega
    · exact h.2.2 _ _ (by omega)

section Finite

variable [Fintype V] [DecidableRel G.Adj]

private lemma interior {f : Fin n → V} (h : PathIn G S f) (hg : IsMaxDegreeLeTwo G)
    (i : Fin n) (hi : 0 < i.val) (hi' : i.val + 1 < n) {y : V} (ha : G.Adj (f i) y) :
    ∃ j, f j = y ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  classical
  let l : Fin n := ⟨i.val - 1, by omega⟩
  let r : Fin n := ⟨i.val + 1, hi'⟩
  have hl : G.Adj (f i) (f l) := (h.2.2 l i (by dsimp [l]; omega)).symm
  have hr : G.Adj (f i) (f r) := h.2.2 i r rfl
  have hne : f l ≠ f r := h.1.ne (by intro he; have := congrArg Fin.val he; dsimp [l, r] at this; omega)
  have heq : {f l, f r} = G.neighborFinset (f i) := by
    apply Finset.eq_of_subset_of_card_le
    · simp [Finset.insert_subset_iff, hl, hr]
    · rw [Finset.card_pair hne, card_neighborFinset_eq_degree]
      exact hg _
  have hy := (G.mem_neighborFinset (f i) y).mpr ha
  rw [← heq, Finset.mem_insert, Finset.mem_singleton] at hy
  rcases hy with hyl | hyr
  · exact ⟨l, hyl.symm, Or.inr (by dsimp [l]; omega)⟩
  · exact ⟨r, hyr.symm, Or.inl rfl⟩

omit [DecidableRel G.Adj] in
private lemma longest (hs : S.Nonempty) :
    ∃ n, 0 < n ∧ ∃ f : Fin n → V, PathIn G S f ∧
      ∀ g : Fin (n + 1) → V, ¬ PathIn G S g := by
  classical
  let P (k : ℕ) := ∃ f : Fin k → V, PathIn G S f
  have h1 : P 1 := by
    obtain ⟨x, hx⟩ := hs
    exact ⟨fun _ => x, fun _ _ _ => Subsingleton.elim .., by simpa, fun _ _ h => by omega⟩
  have hle : ∀ k, P k → k ≤ S.ncard := by
    rintro k ⟨f, hf, hr, _⟩
    simpa [ncard_range_of_injective hf] using ncard_le_ncard hr
  let N := Nat.findGreatest P S.ncard
  obtain ⟨f, hf⟩ := Nat.findGreatest_spec (hle 1 h1) h1
  refine ⟨N, Nat.le_findGreatest (hle 1 h1) h1, f, hf, fun g hg => ?_⟩
  have hp : P (N + 1) := ⟨g, hg⟩
  exact Nat.not_succ_le_self N (Nat.le_findGreatest (hle _ hp) hp)

private lemma closed_circle (hg : IsMaxDegreeLeTwo G) (hs : Closed G S)
    {f : Fin n → V} (h : PathIn G S f) (hm : ∀ g : Fin (n + 1) → V, ¬ PathIn G S g) :
    Fits G (range f) (Circular n) := by
  constructor
  · rintro _ y ⟨i, rfl⟩ ha
    by_contra hn
    have hy := hs (h.2.1 (show f i ∈ range f from ⟨_, rfl⟩)) ha
    by_cases hl : i.val = 0
    · exact hm _ (h.extend i hl hy ha hn)
    by_cases hr : i.val + 1 = n
    · apply hm _ (h.reverse.extend i.rev (by rw [Fin.val_rev]; omega) hy
        (by simpa using ha) ?_)
      rintro ⟨j, rfl⟩
      exact hn ⟨j.rev, rfl⟩
    obtain ⟨j, hj, _⟩ := interior h hg i (by omega) (by omega) ha
    exact hn ⟨j, hj⟩
  · let e := Equiv.ofInjective f h.1
    refine ⟨e.symm, ?_⟩
    intro x y
    obtain ⟨i, rfl⟩ := e.surjective x
    obtain ⟨j, rfl⟩ := e.surjective y
    rw [e.symm_apply_apply, e.symm_apply_apply]
    change G.Adj (f i) (f j) → _
    intro ha
    have hne : i ≠ j := fun h => ha.ne (congrArg f h)
    refine ⟨hne, ?_⟩
    unfold Next
    by_cases hi : 0 < i.val ∧ i.val + 1 < n
    · obtain ⟨k, hk, hij⟩ := interior h hg i hi.1 hi.2 ha
      have := h.1 hk
      omega
    by_cases hj : 0 < j.val ∧ j.val + 1 < n
    · obtain ⟨k, hk, hji⟩ := interior h hg j hj.1 hj.2 ha.symm
      have := h.1 hk
      omega
    omega

/-- Isolates are taken first, so at most one can need a nontrivial partner. -/
def NoIsolates (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x ∈ S, ∃ y, G.Adj x y

theorem piece (hg : IsMaxDegreeLeTwo G) (hs : Closed G S) (hne : S.Nonempty) :
    ∃ n T, 0 < n ∧ T ⊆ S ∧ Fits G T (Circular n) ∧ (1 < n → NoIsolates G S) := by
  by_cases hi : NoIsolates G S
  · obtain ⟨n, hn, f, hf, hm⟩ := longest (G := G) hne
    exact ⟨n, _, hn, hf.2.1, closed_circle hg hs hf hm, fun _ => hi⟩
  unfold NoIsolates at hi
  push Not at hi
  obtain ⟨x, hx, hx'⟩ := hi
  refine ⟨1, {x}, by decide, singleton_subset_iff.mpr hx, ⟨?_, ?_⟩, by omega⟩
  · rintro _ y rfl ha
    exact (hx' y ha).elim
  · classical
    refine ⟨Fintype.equivFinOfCardEq (by simp), ?_⟩
    intro a b ha
    exact (ha.ne (congrArg Subtype.val (Subsingleton.elim a b))).elim

end Finite

end Proof.Padding
