module

public import Mathlib.Data.Rat.Cast.CharZero
public import StrongColoringFour.Spec.Obligations

/-!
# Conditional Equivalences and Proof-DAG Assembly

Establishes:
1. Definitional (`Iff.rfl`) equivalence between `Spec.StrongColouringCyclesFour`
   and the verbatim unfolded signature of Haxell's Problem 3.1 (`arXiv:2511.02892`),
   as well as between `Spec.StrongColouringMaxDegreeLeTwo` and its unfolded form.
2. Direct implications across the four frozen headlines:
   `ModFiveGraphPolyCertificate → StrongFourChoosableMaxDegreeLeTwo →
    StrongColouringMaxDegreeLeTwo → StrongColouringCyclesFour`
   (the first step conditional on Slot 1, Alon's Combinatorial Nullstellensatz).
3. Explicit-argument conditional assembly theorems linking Slots 1–8 of the
   computer-free proof DAG to all four frozen headlines.
-/

@[expose] public section

namespace Conditional

open SimpleGraph

/-! ### Verbatim unfolded equivalences -/

/-- Verbatim unfolded statement of `strong_colouring_cycles_four`
(`FormalConjectures/Arxiv/2511.02892/StrongColouring.lean`, unrestricted). -/
def UnfoldedStrongColouringCyclesFour : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    (∀ v, G.degree v = 0 ∨ G.degree v = 2) →
    (∀ v, {w | p w = p v}.ncard = 4) →
    (G ⊔ Spec.cliquesOf p).Colorable 4

/-- `Spec.StrongColouringCyclesFour` is definitionally equivalent to
`UnfoldedStrongColouringCyclesFour`. -/
theorem strongColouringCyclesFour_iff_unfolded :
    Spec.StrongColouringCyclesFour ↔ UnfoldedStrongColouringCyclesFour :=
  Iff.rfl

/-- Verbatim unfolded statement of unrestricted Alon–Fellows `d = 2` strong `4`-colouring. -/
def UnfoldedStrongColouringMaxDegreeLeTwo : Prop :=
  ∀ (V : Type) [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] (p : V → V),
    (∀ v, G.degree v ≤ 2) →
    (∀ v, {w | p w = p v}.ncard = 4) →
    (G ⊔ Spec.cliquesOf p).Colorable 4

/-- `Spec.StrongColouringMaxDegreeLeTwo` is definitionally equivalent to
`UnfoldedStrongColouringMaxDegreeLeTwo`. -/
theorem strongColouringMaxDegreeLeTwo_iff_unfolded :
    Spec.StrongColouringMaxDegreeLeTwo ↔ UnfoldedStrongColouringMaxDegreeLeTwo :=
  Iff.rfl

/-! ### Headline hierarchy implications -/

/-- Strong `4`-choosability implies strong `4`-colourability for all graphs of max degree `≤ 2`. -/
theorem strongFourChoosable_implies_maxDegreeLeTwo :
    Spec.StrongFourChoosableMaxDegreeLeTwo → Spec.StrongColouringMaxDegreeLeTwo := by
  intro hChoose V _ G _ p hDeg hPart
  exact (hChoose V G p hDeg hPart).colorable

/-- Strong `4`-colourability for max degree `≤ 2` implies strong `4`-colourability for cycle
unions. -/
theorem strongColouringMaxDegreeLeTwo_implies_cyclesFour :
    Spec.StrongColouringMaxDegreeLeTwo → Spec.StrongColouringCyclesFour := by
  intro hMax V _ G _ p hCycle hPart
  exact hMax V G p hCycle.isMaxDegreeLeTwo hPart

/-- Strong `4`-choosability for max degree `≤ 2` implies strong `4`-colourability for cycle
unions. -/
theorem strongFourChoosable_implies_cyclesFour :
    Spec.StrongFourChoosableMaxDegreeLeTwo → Spec.StrongColouringCyclesFour :=
  fun h => strongColouringMaxDegreeLeTwo_implies_cyclesFour
    (strongFourChoosable_implies_maxDegreeLeTwo h)

/-- Lifting `Spec.ModFiveGraphPolyCertificate` from `ZMod 5` through `ℤ` into `ℚ` and applying
Alon's Combinatorial Nullstellensatz (Slot 1) proves `Spec.StrongFourChoosableMaxDegreeLeTwo`. -/
theorem modFiveCertificate_implies_choosable :
    Spec.Obligations.CombinatorialNullstellensatz →
    Spec.ModFiveGraphPolyCertificate →
    Spec.StrongFourChoosableMaxDegreeLeTwo := by
  intro hCN hCert V _ G _ p hDeg hPart α _ L hL
  classical
  let eV : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let _ : LinearOrder V := LinearOrder.lift' eV eV.injective
  rcases hCert V G p hDeg hPart with ⟨d, hd3, hcoeff5⟩
  -- Lift the nonzero coefficient from `ZMod 5` to `ℤ` and then to `ℚ`.
  have hcoeffZ : (Spec.graphPoly ℤ (G ⊔ Spec.cliquesOf p)).coeff d ≠ 0 := by
    intro hzero
    apply hcoeff5
    have hmap := congrArg (fun P => P.coeff d)
      (Spec.map_graphPoly (Int.castRingHom (ZMod 5)) (G ⊔ Spec.cliquesOf p))
    rw [MvPolynomial.coeff_map, hzero, map_zero] at hmap
    exact hmap.symm
  have hcoeffQ : (Spec.graphPoly ℚ (G ⊔ Spec.cliquesOf p)).coeff d ≠ 0 := by
    have hmap := congrArg (fun P => P.coeff d)
      (Spec.map_graphPoly (Int.castRingHom ℚ) (G ⊔ Spec.cliquesOf p))
    rw [MvPolynomial.coeff_map] at hmap
    rw [← hmap]
    intro hq
    exact hcoeffZ (Int.cast_eq_zero.mp hq)
  have hdegQ : (Spec.graphPoly ℚ (G ⊔ Spec.cliquesOf p)).totalDegree ≤ (d.sum fun _ k => k) :=
    Spec.graphPoly_totalDegree_le_of_coeff_ne_zero hcoeffQ
  -- Inject the finite colour palette `U = ⋃ v, L v` into `ℚ`.
  let U : Finset α := Finset.univ.biUnion L
  let eU : {a // a ∈ U} ≃ Fin U.card := Fintype.equivFinOfCardEq (Fintype.card_coe U)
  let emb : {a // a ∈ U} → ℚ := fun x => ((eU x).val : ℚ)
  have hemb : Function.Injective emb := by
    intro x y hxy
    apply eU.injective
    exact Fin.ext (Nat.cast_injective hxy)
  let L' : V → Finset ℚ := fun v =>
    (L v).attach.image fun x =>
      emb ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩
  have hL'_card : ∀ v, d v < (L' v).card := by
    intro v
    have hinj :
        Function.Injective
          (fun x : {a // a ∈ L v} =>
            emb ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩) := by
      intro x y hxy
      exact Subtype.ext (Subtype.mk.inj (hemb hxy))
    have hcard : (L' v).card = (L v).card := by
      unfold L'
      rw [Finset.card_image_of_injective _ hinj, Finset.card_attach]
    have hv3 : d v ≤ 3 := hd3 v
    have hv4 : 4 ≤ (L v).card := hL v
    omega
  -- Apply Alon's Combinatorial Nullstellensatz over `ℚ`.
  rcases hCN ℚ V (Spec.graphPoly ℚ (G ⊔ Spec.cliquesOf p)) d hcoeffQ hdegQ L' hL'_card with
    ⟨g, hg_mem, hg_eval⟩
  -- Pull back the rational evaluation `g` along the palette injection `emb`.
  have hpre : ∀ v, ∃ x : {a // a ∈ L v},
      emb ⟨x.1, Finset.mem_biUnion.mpr ⟨v, Finset.mem_univ v, x.2⟩⟩ = g v := by
    intro v
    rcases Finset.mem_image.mp (hg_mem v) with ⟨x, _, hgx⟩
    exact ⟨x, hgx⟩
  refine ⟨fun v => (Classical.choose (hpre v)).1, fun v => (Classical.choose (hpre v)).2, ?_⟩
  intro u v hadj heq
  have hguv : g u ≠ g v := Spec.eval_graphPoly_ne_zero_imp_adj_ne hg_eval hadj
  have hu := Classical.choose_spec (hpre u)
  have hv := Classical.choose_spec (hpre v)
  apply hguv
  rw [← hu, ← hv]
  congr 1
  exact Subtype.ext heq

/-! ### Conditional assembly of the 8-slot proof DAG -/

private lemma zmod5_mul_ne_zero : ∀ a b : ZMod 5, a ≠ 0 → b ≠ 0 → a * b ≠ 0 := by
  decide

private lemma zmod5_sign_ne_zero (s : ℤˣ) : (s : ZMod 5) ≠ 0 := by
  rcases Int.units_eq_one_or s with rfl | rfl <;> decide

private lemma zmod5_neg_one_pow_ne_zero (b : ℕ) : ((-1 : ZMod 5) ^ b) ≠ 0 := by
  induction b with
  | zero => decide
  | succ b ih =>
    rw [pow_succ]
    exact zmod5_mul_ne_zero _ _ ih (by decide)

private lemma zmod5_two_or_three_ne_zero {u : ZMod 5} (hu : u = 2 ∨ u = 3) : u ≠ 0 := by
  rcases hu with rfl | rfl <;> decide

/-- Combining Slot 5 (`DigonContraction`) and Slot 6 (`ThreeBaseValues`) proves that every
individual canonical component has nonzero `π`-invariant in `ZMod 5`. -/
theorem canonicalComponent_piGraph_ne_zero
    (hDigon : Spec.Obligations.DigonContraction)
    (hBase : Spec.Obligations.ThreeBaseValues)
    (c : Spec.CanonicalComponent) :
    Spec.piGraph c.toMultigraph ≠ 0 := by
  rcases hDigon with ⟨hNeck, hPrismS, hPrismT, hCorner⟩
  rcases hBase with ⟨hTheta, hK4, hPrism00⟩
  cases c with
  | necklace k =>
    induction k with
    | zero =>
      change Spec.piGraph Spec.thetaGraph ≠ 0
      rw [hTheta]
      decide
    | succ k ih =>
      rcases hNeck k with ⟨u, hu, heq⟩
      change Spec.piGraph (Spec.necklaceGraph (k + 1)) ≠ 0
      rw [heq]
      exact zmod5_mul_ne_zero _ _ (zmod5_two_or_three_ne_zero hu) ih
  | prism s t =>
    induction s with
    | zero =>
      induction t with
      | zero =>
        change Spec.piGraph Spec.prism00Graph ≠ 0
        rw [hPrism00]
        decide
      | succ t iht =>
        rcases hPrismT 0 t with ⟨u, hu, heq⟩
        change Spec.piGraph (Spec.prismGraph 0 (t + 1)) ≠ 0
        rw [heq]
        exact zmod5_mul_ne_zero _ _ (zmod5_two_or_three_ne_zero hu) iht
    | succ s ihs =>
      rcases hPrismS s t with ⟨u, hu, heq⟩
      change Spec.piGraph (Spec.prismGraph (s + 1) t) ≠ 0
      rw [heq]
      exact zmod5_mul_ne_zero _ _ (zmod5_two_or_three_ne_zero hu) ihs
  | cornerK4 s =>
    induction s with
    | zero =>
      change Spec.piGraph Spec.k4Graph ≠ 0
      rw [hK4]
      decide
    | succ s ih =>
      rcases hCorner s with ⟨u, hu, heq⟩
      change Spec.piGraph (Spec.cornerK4Graph (s + 1)) ≠ 0
      rw [heq]
      exact zmod5_mul_ne_zero _ _ (zmod5_two_or_three_ne_zero hu) ih

/-- Combining Slots 4, 5, and 6 proves `piGraph (canonicalUnion cs) ≠ 0` for every list `cs`
of canonical components. -/
theorem canonicalUnion_piGraph_ne_zero
    (hSwap : Spec.Obligations.SwapLemmaAndFactorization)
    (hDigon : Spec.Obligations.DigonContraction)
    (hBase : Spec.Obligations.ThreeBaseValues)
    (cs : List Spec.CanonicalComponent) :
    Spec.piGraph (Spec.canonicalUnion cs) ≠ 0 := by
  induction cs with
  | nil =>
    rw [Spec.piGraph_empty]
    decide
  | cons c cs ih =>
    change Spec.piGraph (c.toMultigraph.disjointUnionEven (Spec.canonicalUnion cs)) ≠ 0
    rw [hSwap.2.2 _ _ _ _ c.toMultigraph_isCubic (Spec.canonicalUnion_isCubic cs)]
    exact zmod5_mul_ne_zero _ _ (canonicalComponent_piGraph_ne_zero hDigon hBase c) ih

/-- Conditional assembly of Slot 7 (`CanonicalNonvanishing`) from Slot 4
(`SwapLemmaAndFactorization`), Slot 5 (`DigonContraction`), and Slot 6 (`ThreeBaseValues`). -/
theorem assemblyCanonicalNonvanishing :
    Spec.Obligations.SwapLemmaAndFactorization →
    Spec.Obligations.DigonContraction →
    Spec.Obligations.ThreeBaseValues →
    Spec.Obligations.CanonicalNonvanishing := by
  intro hSwap hDigon hBase b cs horder σ
  let Γ := (Spec.canonicalUnion cs).castOrder horder
  have hΓ_cubic : Γ.IsCubic := (Spec.canonicalUnion_isCubic cs).castOrder horder
  have hswap_one : Spec.centralCoeff Γ σ = (Equiv.Perm.sign σ : ZMod 5) * Spec.centralCoeff Γ 1 := by
    simpa using hSwap.2.1 b Γ 1 σ hΓ_cubic
  rw [hswap_one, hSwap.1 b Γ 1 hΓ_cubic, Spec.permK4Factor_one]
  have hpiΓ :
      Spec.piGraph (Γ.castOrder (by omega : 4 * b = 2 * (2 * b))) ≠ 0 := by
    have hcast :
        Γ.castOrder (by omega : 4 * b = 2 * (2 * b)) =
          (Spec.canonicalUnion cs).castOrder (by omega) :=
      Spec.OrientedMultigraph.castOrder_castOrder horder (by omega) (Spec.canonicalUnion cs)
    rw [hcast, Spec.piGraph_castOrder]
    exact canonicalUnion_piGraph_ne_zero hSwap hDigon hBase cs
  have hpiH :
      Spec.piGraph ((Spec.standardK4Factor b).castOrder (by omega : 4 * b = 2 * (2 * b))) ≠ 0 := by
    unfold Spec.standardK4Factor
    rw [Spec.OrientedMultigraph.castOrder_castOrder, Spec.piGraph_castOrder]
    exact canonicalUnion_piGraph_ne_zero hSwap hDigon hBase (List.replicate b (.cornerK4 0))
  exact zmod5_mul_ne_zero _ _ (zmod5_sign_ne_zero (Equiv.Perm.sign σ))
    (zmod5_mul_ne_zero _ _
      (zmod5_mul_ne_zero _ _ (zmod5_neg_one_pow_ne_zero b) hpiΓ)
      hpiH)

/-- Conditional assembly of `Spec.ModFiveGraphPolyCertificate` from Slot 2
(`PaddingAndMonotonicity`) and Slot 7 (`CanonicalNonvanishing`). -/
theorem assemblyModFiveCertificate :
    Spec.Obligations.PaddingAndMonotonicity →
    Spec.Obligations.CanonicalNonvanishing →
    Spec.ModFiveGraphPolyCertificate := by
  intro hPad hNonvan V _ _ G _ p hDeg hPart
  rcases hPad.1 V G p hDeg hPart with ⟨b, cs, horder, _, e, σ, hGsub, hPalign⟩
  have hne : Spec.centralCoeff ((Spec.canonicalUnion cs).castOrder horder) σ ≠ 0 :=
    hNonvan b cs horder σ
  exact hPad.2 V G p b ((Spec.canonicalUnion cs).castOrder horder) e σ hGsub
    (fun u v huv => (hPalign u v).mp huv) hne

/-- Proof of Slot 8 (`TopLevelAssembly`): combining Slot 1 (`CombinatorialNullstellensatz`),
Slot 2 (`PaddingAndMonotonicity`), and Slot 7 (`CanonicalNonvanishing`) yields all four frozen
headlines. -/
theorem topLevelAssembly : Spec.Obligations.TopLevelAssembly := by
  intro hCN hPad hNonvan
  have hCert : Spec.ModFiveGraphPolyCertificate :=
    assemblyModFiveCertificate hPad hNonvan
  have hChoose : Spec.StrongFourChoosableMaxDegreeLeTwo :=
    modFiveCertificate_implies_choosable hCN hCert
  have hMax : Spec.StrongColouringMaxDegreeLeTwo :=
    strongFourChoosable_implies_maxDegreeLeTwo hChoose
  have hCycles : Spec.StrongColouringCyclesFour :=
    strongColouringMaxDegreeLeTwo_implies_cyclesFour hMax
  exact ⟨hCert, hChoose, hMax, hCycles⟩

/-- End-to-end conditional assembly of all four frozen headlines from Slots 1, 2, 4, 5, and 6
(allowing Slot 4 to be discharged either via Slot 3's `C_5` rank-`1` factorization or directly). -/
theorem assemblyAllFromCoreSlots :
    Spec.Obligations.CombinatorialNullstellensatz →
    Spec.Obligations.PaddingAndMonotonicity →
    Spec.Obligations.SwapLemmaAndFactorization →
    Spec.Obligations.DigonContraction →
    Spec.Obligations.ThreeBaseValues →
    Spec.ModFiveGraphPolyCertificate ∧
    Spec.StrongFourChoosableMaxDegreeLeTwo ∧
    Spec.StrongColouringMaxDegreeLeTwo ∧
    Spec.StrongColouringCyclesFour :=
  fun hCN hPad hSwap hDigon hBase =>
    topLevelAssembly hCN hPad (assemblyCanonicalNonvanishing hSwap hDigon hBase)

end Conditional
