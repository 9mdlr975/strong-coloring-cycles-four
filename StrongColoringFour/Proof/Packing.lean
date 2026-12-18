module

public import StrongColoringFour.Proof.Circuits

/-!
# Cubic padding on an even set

Remove an even piece or a pair of odd pieces. When both odd pieces are
singletons we simply use a triple edge. Only a singleton paired with a
larger piece requires a corner. At that point there are no isolates left.
-/

@[expose] public section

namespace Proof.Padding

open Spec SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S T U : Set V} {n m : ℕ}

lemma Fits.cast {Γ : OrientedMultigraph (Fin n)} (h : Fits G S (Link Γ)) (he : n = m) :
    Fits G S (Link (Γ.castOrder he)) :=
  h.transport (finCongr he) (fun _ _ hij => hij.relabel _)

private lemma prepend (c : CanonicalComponent) (cs : List CanonicalComponent)
    (h : Fits G T (Link c.toMultigraph)) (h' : Fits G (S \ T) (Link (canonicalUnion cs)))
    (ht : T ⊆ S) : Fits G S (Link (canonicalUnion (c :: cs))) := by
  have hu : Fits G (T ∪ S \ T)
      (Link (c.toMultigraph.disjointUnion (canonicalUnion cs))) := by
    refine h.join h' disjoint_sdiff_right finSumFinEquiv ?_ ?_
    · rintro i j (hij | hij)
      · left; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hij, rfl⟩)
      · right; exact List.mem_append_left _ (List.mem_map.mpr ⟨_, hij, rfl⟩)
    · rintro i j (hij | hij)
      · left; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hij, rfl⟩)
      · right; exact List.mem_append_right _ (List.mem_map.mpr ⟨_, hij, rfl⟩)
  rw [union_sdiff_cancel ht] at hu
  exact hu.cast (by simp only [canonicalHalfOrder, List.map_cons, List.sum_cons]; omega)

private lemma has_isolate (h : Fits G T (Circular 1)) (ht : T ⊆ S) : ¬ NoIsolates G S := by
  obtain ⟨x, rfl⟩ := ncard_eq_one.mp h.size
  intro hn
  obtain ⟨y, hy⟩ := hn x (ht (mem_singleton x))
  exact hy.ne (mem_singleton_iff.mp (h.1 (mem_singleton x) hy)).symm

private def Removable (G : SimpleGraph V) (S : Set V) : Prop :=
  ∃ (c : CanonicalComponent) (T : Set V), T ⊆ S ∧ Fits G T (Link c.toMultigraph) ∧
    (c.isCornerK4 = true → ¬ NoIsolates G S ∧ NoIsolates G (S \ T))

private lemma take_even (h : Fits G T (Circular n)) (ht : T ⊆ S)
    (hn : 0 < n) (he : n % 2 = 0) : Removable G S := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * (k+1) := ⟨n/2-1, by omega⟩
  exact ⟨.necklace k, T, ht, necklace k h, by simp [CanonicalComponent.isCornerK4]⟩

private lemma take_odd (h : Fits G T (Circular n)) (h' : Fits G U (Circular m))
    (ht : T ⊆ S) (hu : U ⊆ S \ T) (hn : 0 < n) (hm : 0 < m)
    (hn' : n % 2 ≠ 0) (hm' : m % 2 ≠ 0)
    (hi : 1 < n → NoIsolates G S) (hi' : 1 < m → NoIsolates G (S \ T)) :
    Removable G S := by
  have hd : Disjoint T U := disjoint_of_subset_right hu disjoint_sdiff_right
  have htu : T ∪ U ⊆ S := union_subset ht (hu.trans sdiff_subset)
  by_cases hn1 : n = 1
  · subst n
    by_cases hm1 : m = 1
    · subst m
      refine ⟨.necklace 0, _, htu, h.join h' hd finSumFinEquiv ?_ ?_, by simp [CanonicalComponent.isCornerK4]⟩
      · exact fun i j hij => (hij.1 (Subsingleton.elim i j)).elim
      · exact fun i j hij => (hij.1 (Subsingleton.elim i j)).elim
    obtain ⟨s, rfl⟩ : ∃ s, m = 3 + 2*s := ⟨(m-3)/2, by omega⟩
    refine ⟨.cornerK4 s, _, htu, corner s h h' hd, fun _ => ⟨has_isolate h ht, ?_⟩⟩
    exact fun x hx => hi' (by omega) x ⟨hx.1, fun hx' => hx.2 (Or.inl hx')⟩
  have hm1 : m ≠ 1 := by
    rintro rfl
    exact has_isolate h' (hu.trans sdiff_subset) (hi (by omega))
  obtain ⟨s, rfl⟩ : ∃ s, n = 3 + 2*s := ⟨(n-3)/2, by omega⟩
  obtain ⟨t, rfl⟩ : ∃ t, m = 3 + 2*t := ⟨(m-3)/2, by omega⟩
  exact ⟨.prism s t, _, htu, prism s t h h' hd, by simp [CanonicalComponent.isCornerK4]⟩

variable [Fintype V] [DecidableRel G.Adj]

private lemma remove (hg : IsMaxDegreeLeTwo G) (hs : Closed G S)
    (hne : S.Nonempty) (he : S.ncard % 2 = 0) : Removable G S := by
  obtain ⟨n, T, hn, ht, h, hi⟩ := piece hg hs hne
  by_cases he' : n % 2 = 0
  · exact take_even h ht hn he'
  have hr : (S \ T).Nonempty := by
    rw [← ncard_pos, ncard_sdiff ht]
    have := ncard_le_ncard ht
    have := h.size
    omega
  obtain ⟨m, U, hm, hu, h', hi'⟩ := piece hg (hs.diff h.1) hr
  by_cases he'' : m % 2 = 0
  · exact take_even h' (hu.trans sdiff_subset) hm he''
  exact take_odd h h' ht hu hn hm he' he'' hi hi'

theorem pack {S : Set V} (hg : IsMaxDegreeLeTwo G) (hs : Closed G S) (he : S.ncard % 2 = 0) :
    ∃ cs : List CanonicalComponent, Fits G S (Link (canonicalUnion cs)) ∧
      (cs.filter CanonicalComponent.isCornerK4).length ≤ 1 ∧
      (NoIsolates G S → (cs.filter CanonicalComponent.isCornerK4).length = 0) := by
  classical
  by_cases hne : S.Nonempty
  · obtain ⟨c, T, ht, h, hc⟩ := remove hg hs hne he
    have hpos : 0 < c.halfOrder := by cases c <;> simp [CanonicalComponent.halfOrder]
    have hcard : (S \ T).ncard = S.ncard - 2 * c.halfOrder := by
      rw [ncard_sdiff ht, h.size]
    have hlt : (S \ T).ncard < S.ncard := by
      have := (ncard_pos (s := S)).mpr hne
      omega
    have hev : (S \ T).ncard % 2 = 0 := by
      have hle := ncard_le_ncard ht
      rw [h.size] at hle
      omega
    obtain ⟨cs, hcs, h1, h0⟩ := pack hg (hs.diff h.1) hev
    refine ⟨c :: cs, prepend c cs h hcs ht, ?_⟩
    by_cases hk : c.isCornerK4 = true
    · obtain ⟨hno, hyes⟩ := hc hk
      simp only [List.filter_cons, hk, ↓reduceIte, List.length_cons, h0 hyes]
      exact ⟨by omega, fun hn => (hno hn).elim⟩
    · simp only [List.filter_cons, hk]
      exact ⟨h1, fun hi => h0 (fun x hx => hi x hx.1)⟩
  · rw [not_nonempty_iff_eq_empty.mp hne] at hs ⊢
    refine ⟨[], ⟨hs, Fintype.equivFinOfCardEq (by simp [canonicalHalfOrder]), ?_⟩,
      by simp, by simp⟩
    intro x
    exact (notMem_empty _ x.property).elim
termination_by S.ncard

end Proof.Padding
