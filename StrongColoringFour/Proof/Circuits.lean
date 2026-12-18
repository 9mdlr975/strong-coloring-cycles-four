module

public import StrongColoringFour.Proof.Paths

/-!
# Placing circular orders into the cubic components

An even circular order goes around a necklace. Two odd orders use the
two sides of a prism, with the first three vertices on each side joined
across the prism. A singleton paired with an odd order replaces one side
by the apex of a decorated complete graph.
-/

@[expose] public section

namespace Proof.Padding

open Spec SimpleGraph Set

variable {V : Type} {G : SimpleGraph V} {S T : Set V} {n m : ℕ}

/-- Ignore the orientation of a covering edge. -/
def Link (Γ : OrientedMultigraph (Fin n)) (i j : Fin n) : Prop :=
  (i, j) ∈ Γ.edges ∨ (j, i) ∈ Γ.edges

lemma Link.symm {Γ : OrientedMultigraph (Fin n)} {i j : Fin n}
    (h : Link Γ i j) : Link Γ j i := Or.symm h

lemma Link.relabel {Γ : OrientedMultigraph (Fin n)} {i j : Fin n}
    (h : Link Γ i j) (e : Fin n ≃ Fin m) : Link (Γ.relabel e) (e i) (e j) := by
  rcases h with h | h
  · exact Or.inl (List.mem_map.mpr ⟨_, h, rfl⟩)
  · exact Or.inr (List.mem_map.mpr ⟨_, h, rfl⟩)

private lemma bothWays {Γ : OrientedMultigraph (Fin n)} {f : Fin m → Fin n}
    (h : ∀ i j, Next m i j → Link Γ (f i) (f j)) :
    ∀ i j, Circular m i j → Link Γ (f i) (f j) := by
  rintro i j ⟨_, hij | hji⟩
  · exact h i j hij
  · exact (h j i hji).symm

/-- Position `0` is the entry vertex, positions `1,...,2s` are new,
and position `2s+1` is the exit vertex. -/
private lemma chainStep (p q : Fin n) (s base : ℕ) (hb : base + 2*s ≤ n)
    (i j : Fin n) (z : ℕ) (hz : z ≤ 2*s)
    (hi : i.val = if z = 0 then p.val else base + z - 1)
    (hj : j.val = if z = 2*s then q.val else base + z) :
    (i,j) ∈ digonChainEdges n p q s base hb := by
  induction s generalizing p base z with
  | zero =>
    simp only [digonChainEdges, List.mem_singleton, Prod.mk.injEq, Fin.ext_iff]
    split_ifs at * <;> omega
  | succ s ih =>
    simp only [digonChainEdges, List.mem_cons]
    by_cases h0 : z = 0
    · left
      simp only [Prod.mk.injEq, Fin.ext_iff]
      split_ifs at * <;> omega
    by_cases h1 : z = 1
    · right; left
      simp only [Prod.mk.injEq, Fin.ext_iff]
      split_ifs at * <;> omega
    right; right; right
    apply ih ⟨base + 1, by omega⟩ (base + 2) (by omega) (z - 2) (by omega)
    · simp only; split_ifs at * <;> omega
    · split_ifs at * <;> omega

/-- Around the necklace the labels occur in the order `0,2,3,...,2k+1,1`. -/
private noncomputable def necklaceOrder (k : ℕ) : Equiv.Perm (Fin (2 * (k+1))) :=
  let f : Fin (2 * (k+1)) → Fin (2 * (k+1)) := fun i =>
    ⟨if i.val = 0 then 0 else if i.val = 2*k+1 then 1 else i.val+1, by
      split_ifs <;> omega⟩
  Equiv.ofBijective f (Function.Injective.bijective_of_finite (by
    intro i j h
    simp only [f, Fin.mk.injEq] at h
    split_ifs at h <;> omega))

theorem necklace (k : ℕ) (h : Fits G S (Circular (2 * (k+1)))) :
    Fits G S (Link (necklaceGraph k)) := by
  apply h.transport (necklaceOrder k)
  apply bothWays (f := necklaceOrder k)
  intro i j hij
  let f := necklaceOrder k
  have hf (l : Fin (2 * (k+1))) :
      (f l).val = if l.val = 0 then 0 else if l.val = 2*k+1 then 1 else l.val+1 := rfl
  rcases hij with hi | ⟨hi,hj⟩
  · left
    apply List.mem_cons_of_mem
    apply List.mem_cons_of_mem
    apply chainStep _ _ _ _ _ _ _ i.val (by omega)
    · rw [hf]
      simp only
      split_ifs <;> omega
    · rw [hf]
      simp only
      split_ifs <;> omega
  · right
    apply List.mem_cons.mpr
    left
    change (f j, f i) = _
    simp only [Prod.mk.injEq, Fin.ext_iff, hf]
    split_ifs <;> omega

/-- The order on a triangle whose closing edge is replaced by a chain. -/
private def side (x y z : Fin n) (s base : ℕ) (hb : base + 2*s ≤ n)
    (i : Fin (3 + 2*s)) : Fin n :=
  ⟨if i.val = 0 then x.val else if i.val = 1 then y.val else if i.val = 2 then z.val
    else base + i.val - 3, by split_ifs <;> omega⟩

private lemma side_injective {x y z : Fin n} {s base : ℕ} {hb : base + 2*s ≤ n}
    (hxy : x.val ≠ y.val) (hyz : y.val ≠ z.val) (hxz : x.val ≠ z.val)
    (hx : x.val < base) (hy : y.val < base) (hz : z.val < base) :
    Function.Injective (side x y z s base hb) := by
  intro i j h
  simp only [side, Fin.mk.injEq] at h
  split_ifs at h <;> omega

private lemma side_links (Γ : OrientedMultigraph (Fin n)) (x y z : Fin n)
    (s base : ℕ) (hb : base + 2*s ≤ n)
    (hxy : Link Γ x y) (hyz : Link Γ y z)
    (hchain : ∀ a ∈ digonChainEdges n z x s base hb, a ∈ Γ.edges) :
    ∀ i j, Circular (3 + 2*s) i j →
      Link Γ (side x y z s base hb i) (side x y z s base hb j) := by
  apply bothWays (f := side x y z s base hb)
  intro i j hij
  unfold Next at hij
  by_cases hi : i.val = 0
  · have hj : j.val = 1 := by omega
    simpa [side, hi, hj] using hxy
  by_cases hi' : i.val = 1
  · have hj : j.val = 2 := by omega
    simpa [side, hi', hj] using hyz
  left
  apply hchain
  apply chainStep _ _ _ _ _ _ _ (i.val - 2) (by omega)
  · simp only [side]; split_ifs <;> omega
  · simp only [side]; split_ifs <;> omega

private noncomputable def halves {k : ℕ} (l : Fin n → Fin k) (r : Fin m → Fin k)
    (hl : Function.Injective l) (hr : Function.Injective r)
    (hd : ∀ i j, l i ≠ r j) (hk : n + m = k) : Fin n ⊕ Fin m ≃ Fin k :=
  Equiv.ofBijective (Sum.elim l r) (by
    rw [Fintype.bijective_iff_injective_and_card]
    refine ⟨?_, by simp [hk]⟩
    rintro (i | i) (j | j) he
    · exact congrArg Sum.inl (hl he)
    · exact (hd _ _ he).elim
    · exact (hd _ _ he.symm).elim
    · exact congrArg Sum.inr (hr he))

theorem prism (s t : ℕ) (h : Fits G S (Circular (3 + 2*s)))
    (h' : Fits G T (Circular (3 + 2*t))) (hd : Disjoint S T) :
    Fits G (S ∪ T) (Link (prismGraph s t)) := by
  let a := side (n := 2 * (3+s+t)) ⟨0, by omega⟩ ⟨2, by omega⟩ ⟨4, by omega⟩ s 6 (by omega)
  let b := side (n := 2 * (3+s+t)) ⟨1, by omega⟩ ⟨3, by omega⟩ ⟨5, by omega⟩ t (6 + 2*s) (by omega)
  have ha : Function.Injective a := by apply side_injective <;> simp
  have hb : Function.Injective b := by apply side_injective <;> simp <;> omega
  have hab : ∀ i j, a i ≠ b j := by
    intro i j
    simp only [a, b, side, ne_eq, Fin.mk.injEq]
    split_ifs <;> first | omega | decide
  refine h.join h' hd (halves a b ha hb hab (by omega)) ?_ ?_
  · change ∀ i j, _ → Link _ (a i) (a j)
    apply side_links
    · left; simp [prismGraph]
    · left; simp [prismGraph]
    · intro e he; exact List.mem_append_left _ (List.mem_append_right _ he)
  · change ∀ i j, _ → Link _ (b i) (b j)
    apply side_links
    · left; simp [prismGraph]
    · left; simp [prismGraph]
    · intro e he; exact List.mem_append_right _ he

theorem corner (s : ℕ) (h : Fits G S (Circular 1))
    (h' : Fits G T (Circular (3 + 2*s))) (hd : Disjoint S T) :
    Fits G (S ∪ T) (Link (cornerK4Graph s)) := by
  let a : Fin 1 → Fin (2 * (2+s)) := fun _ => ⟨0, by omega⟩
  let b := side (n := 2 * (2+s)) ⟨3, by omega⟩ ⟨2, by omega⟩ ⟨1, by omega⟩ s 4 (by omega)
  have ha : Function.Injective a := fun _ _ _ => Subsingleton.elim ..
  have hb : Function.Injective b := by apply side_injective <;> simp
  have hab : ∀ i j, a i ≠ b j := by
    intro i j
    simp only [a, b, side, ne_eq, Fin.mk.injEq]
    split_ifs <;> first | omega | decide
  refine h.join h' hd (halves a b ha hb hab (by omega)) ?_ ?_
  · exact fun i j hij => (hij.1 (Subsingleton.elim i j)).elim
  · change ∀ i j, _ → Link _ (b i) (b j)
    apply side_links
    · right; simp [cornerK4Graph]
    · right; simp [cornerK4Graph]
    · intro e he; exact List.mem_append_right _ he

end Proof.Padding
