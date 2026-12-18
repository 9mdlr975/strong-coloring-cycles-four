module

public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import StrongColoringFour.Spec.Conditional

/-!
# Non-Vacuity Witnesses and Sanity Checks

Explicit finite witnesses (all kernel-checked without external decision procedures)
verifying that the frozen headline specifications are non-vacuous and behave as
intended:

1. `cycleGraph 8` with `v ↦ v / 4` (cycle union, `4`-block partition, `4`-colourable).
2. `trianglePlusIsolate` (`C_3 + K_1` on `Fin 4`): the `4`-vertex corner case.
3. `pathFour` (`P_4` on `Fin 4`): satisfies `IsMaxDegreeLeTwo` but NOT `IsCycleUnion`.
4. `choosable_four_implies_colorable_four`: explicit check that `Choosable G 4 → G.Colorable 4`.
5. Non-vacuity obligations `O1`, `O2` for all four frozen headlines.
-/

@[expose] public section

namespace Spec.Witnesses

open SimpleGraph

/-! ### 1. Eight-cycle witness (`cycleGraph 8` with `v ↦ v / 4`) -/

/-- The `4`-block partition `v ↦ v / 4` on `Fin 8` (blocks `{0,1,2,3}` and `{4,5,6,7}`). -/
def blockDivFour : Fin 8 → Fin 8 :=
  fun v => ⟨v.val / 4, by omega⟩

/-- `cycleGraph 8` with `v ↦ v / 4` satisfies `IsCycleUnion`, `IsMaxDegreeLeTwo`,
`IsFourBlockPartition`, and `(cycleGraph 8 ⊔ cliquesOf blockDivFour).Colorable 4`. -/
theorem witness_cycleGraph_eight :
    Spec.IsCycleUnion (cycleGraph 8) ∧
    Spec.IsMaxDegreeLeTwo (cycleGraph 8) ∧
    Spec.IsFourBlockPartition blockDivFour ∧
    (cycleGraph 8 ⊔ Spec.cliquesOf blockDivFour).Colorable 4 := by
  have hCycle : Spec.IsCycleUnion (cycleGraph 8) := by
    intro v
    right
    revert v
    decide
  have hPart : Spec.IsFourBlockPartition blockDivFour := by
    intro v
    rw [Set.ncard_eq_toFinset_card']
    have hcard :
        (Finset.univ.filter fun w : Fin 8 => blockDivFour w = blockDivFour v).card = 4 := by
      revert v
      decide
    simpa [Set.toFinset_ofPred] using hcard
  have hCol : (cycleGraph 8 ⊔ Spec.cliquesOf blockDivFour).Colorable 4 := by
    refine ⟨SimpleGraph.Coloring.mk
      (fun v : Fin 8 => (⟨v.val % 4, by omega⟩ : Fin 4)) ?_⟩
    intro u v hadj
    revert u v hadj
    simp only [SimpleGraph.sup_adj, Spec.cliquesOf_adj_iff, blockDivFour]
    decide
  exact ⟨hCycle, hCycle.isMaxDegreeLeTwo, hPart, hCol⟩

/-! ### 2. Four-vertex `C_3 + isolate` corner-case witness -/

/-- The `4`-vertex graph consisting of a triangle on `{0, 1, 2}` and an isolated vertex `3`. -/
def trianglePlusIsolate : SimpleGraph (Fin 4) where
  Adj u v := u ≠ v ∧ u.val < 3 ∧ v.val < 3
  symm := ⟨fun _ _ ⟨hne, hu, hv⟩ => ⟨hne.symm, hv, hu⟩⟩
  loopless := ⟨fun _ ⟨hne, _, _⟩ => hne rfl⟩

instance : DecidableRel trianglePlusIsolate.Adj :=
  fun u v => inferInstanceAs (Decidable (u ≠ v ∧ u.val < 3 ∧ v.val < 3))

/-- The `4`-vertex `C_3 + isolate` corner case satisfies `IsCycleUnion`, `IsMaxDegreeLeTwo`,
`IsFourBlockPartition`, has degree `2` on the triangle and `0` on the isolate, and is
`4`-colourable with its `K_4`-block. -/
theorem witness_triangle_plus_isolate :
    Spec.IsCycleUnion trianglePlusIsolate ∧
    Spec.IsMaxDegreeLeTwo trianglePlusIsolate ∧
    Spec.IsFourBlockPartition (fun _ : Fin 4 => (0 : Fin 4)) ∧
    trianglePlusIsolate.degree 0 = 2 ∧
    trianglePlusIsolate.degree 3 = 0 ∧
    (trianglePlusIsolate ⊔ Spec.cliquesOf (fun _ : Fin 4 => (0 : Fin 4))).Colorable 4 := by
  have hCycle : Spec.IsCycleUnion trianglePlusIsolate := by
    intro v
    revert v
    decide
  have hPart : Spec.IsFourBlockPartition (fun _ : Fin 4 => (0 : Fin 4)) := by
    intro v
    simp [Set.ncard_univ]
  have hCol : (trianglePlusIsolate ⊔ Spec.cliquesOf (fun _ : Fin 4 => (0 : Fin 4))).Colorable 4 :=
    ⟨SimpleGraph.Coloring.mk id (fun {_ _} hadj => SimpleGraph.ne_of_adj _ hadj)⟩
  exact ⟨hCycle, hCycle.isMaxDegreeLeTwo, hPart, by decide, by decide, hCol⟩

/-! ### 3. Four-vertex path `P_4` witness (`IsMaxDegreeLeTwo` but NOT `IsCycleUnion`) -/

/-- The `4`-vertex path `0 - 1 - 2 - 3`. -/
def pathFour : SimpleGraph (Fin 4) where
  Adj u v :=
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)
  symm := ⟨by
    intro u v h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inr (Or.inl ⟨h2, h1⟩)
    · exact Or.inl ⟨h2, h1⟩
    · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩)))
    · exact Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨h2, h1⟩))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨h2, h1⟩))))⟩
  loopless := ⟨by
    intro u h
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> omega⟩

instance : DecidableRel pathFour.Adj :=
  fun u v => inferInstanceAs (Decidable (
    (u.val = 0 ∧ v.val = 1) ∨ (u.val = 1 ∧ v.val = 0) ∨
    (u.val = 1 ∧ v.val = 2) ∨ (u.val = 2 ∧ v.val = 1) ∨
    (u.val = 2 ∧ v.val = 3) ∨ (u.val = 3 ∧ v.val = 2)))

/-- `P_4` on `Fin 4` satisfies `IsMaxDegreeLeTwo` and `IsFourBlockPartition`, is strictly NOT a
cycle union (`degree 0 = 1`), and is `4`-colourable with its `K_4`-block. -/
theorem witness_path_four :
    Spec.IsMaxDegreeLeTwo pathFour ∧
    ¬ Spec.IsCycleUnion pathFour ∧
    Spec.IsFourBlockPartition (fun _ : Fin 4 => (0 : Fin 4)) ∧
    (pathFour ⊔ Spec.cliquesOf (fun _ : Fin 4 => (0 : Fin 4))).Colorable 4 := by
  have hDeg : Spec.IsMaxDegreeLeTwo pathFour := by
    intro v
    revert v
    decide
  have hNotCycle : ¬ Spec.IsCycleUnion pathFour := by
    intro hCycle
    have h0 : pathFour.degree 0 = 1 := by decide
    rcases hCycle 0 with h | h <;> omega
  have hPart : Spec.IsFourBlockPartition (fun _ : Fin 4 => (0 : Fin 4)) := by
    intro v
    simp [Set.ncard_univ]
  have hCol : (pathFour ⊔ Spec.cliquesOf (fun _ : Fin 4 => (0 : Fin 4))).Colorable 4 :=
    ⟨SimpleGraph.Coloring.mk id (fun {_ _} hadj => SimpleGraph.ne_of_adj _ hadj)⟩
  exact ⟨hDeg, hNotCycle, hPart, hCol⟩

/-! ### 4. Choosability-to-colourability check -/

/-- Direct witness check that `4`-choosability implies `4`-colourability. -/
theorem choosable_four_implies_colorable_four {V : Type*} (G : SimpleGraph V) :
    Spec.Choosable G 4 → G.Colorable 4 :=
  Spec.Choosable.colorable

/-! ### 5. Empty-graph (`b = 0`) mod-`5` graph-polynomial sanity check -/

/-- On `Fin 0`, `graphPoly (ZMod 5)` has coefficient `1 ≠ 0` at `d = 0`. -/
theorem witness_modFivePoly_empty :
    ∃ d : Fin 0 →₀ ℕ,
      (∀ v, d v ≤ 3) ∧
      (Spec.graphPoly (ZMod 5) ((⊥ : SimpleGraph (Fin 0)) ⊔ Spec.cliquesOf id)).coeff d ≠ 0 := by
  refine ⟨0, fun v => Fin.elim0 v, ?_⟩
  have hedge : Spec.orientedEdges ((⊥ : SimpleGraph (Fin 0)) ⊔ Spec.cliquesOf id) = ∅ := by
    ext ⟨u, _⟩
    exact Fin.elim0 u
  unfold Spec.graphPoly
  rw [hedge, Finset.prod_empty, MvPolynomial.coeff_one]
  decide

end Spec.Witnesses

/-! ### Non-vacuity obligations (`O1`, `O2`) for the four frozen headlines -/

namespace Spec.StrongColouringCyclesFour

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsCycleUnion G ∧ Spec.IsFourBlockPartition p := by
  rcases Spec.Witnesses.witness_cycleGraph_eight with ⟨hCycle, _, hPart, _⟩
  exact ⟨Fin 8, inferInstance, SimpleGraph.cycleGraph 8, inferInstance,
    Spec.Witnesses.blockDivFour, hCycle, hPart⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.StrongColouringCyclesFour

namespace Spec.StrongColouringMaxDegreeLeTwo

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsMaxDegreeLeTwo G ∧ Spec.IsFourBlockPartition p := by
  rcases Spec.Witnesses.witness_path_four with ⟨hDeg, _, hPart, _⟩
  exact ⟨Fin 4, inferInstance, Spec.Witnesses.pathFour, inferInstance, fun _ => 0, hDeg, hPart⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.StrongColouringMaxDegreeLeTwo

namespace Spec.StrongFourChoosableMaxDegreeLeTwo

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsMaxDegreeLeTwo G ∧ Spec.IsFourBlockPartition p :=
  Spec.StrongColouringMaxDegreeLeTwo.O1

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.StrongFourChoosableMaxDegreeLeTwo

namespace Spec.ModFiveGraphPolyCertificate

theorem O1 :
    ∃ (V : Type) (_ : Fintype V) (_ : LinearOrder V)
      (G : SimpleGraph V) (_ : DecidableRel G.Adj) (p : V → V),
      Spec.IsMaxDegreeLeTwo G ∧ Spec.IsFourBlockPartition p := by
  rcases Spec.Witnesses.witness_path_four with ⟨hDeg, _, hPart, _⟩
  exact ⟨Fin 4, inferInstance, inferInstance, Spec.Witnesses.pathFour, inferInstance,
    fun _ => 0, hDeg, hPart⟩

theorem O2 :
    Nonempty Type ∧ (∀ V : Type, Nonempty (SimpleGraph V)) ∧ (∀ V : Type, Nonempty (V → V)) :=
  ⟨⟨Unit⟩, fun _ => ⟨⊥⟩, fun _ => ⟨id⟩⟩

end Spec.ModFiveGraphPolyCertificate
