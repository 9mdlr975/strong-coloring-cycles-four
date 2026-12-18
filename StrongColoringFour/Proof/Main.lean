module

public import StrongColoringFour.Proof.Canonical
public import StrongColoringFour.Proof.Padding

/-!
# Strong four-colouring and list-colouring

The nonzero central coefficient for the cubic completion descends to
a nonzero bounded coefficient for the simple union. Lifting to the
rationals permits arbitrary finite palettes, even ones much larger
than the field used in the coefficient calculation.
-/

@[expose] public section

namespace Proof

/-- The conditional assembly, with the same hypotheses as the specification. -/
theorem topLevelAssembly : Spec.Obligations.TopLevelAssembly :=
  Conditional.topLevelAssembly

/-- A nonzero coefficient with every exponent at most three, modulo five. -/
theorem modFiveGraphPolyCertificate : Spec.ModFiveGraphPolyCertificate :=
  Conditional.assemblyModFiveCertificate paddingAndMonotonicity canonicalNonvanishing

/-- The lists may differ at every vertex. -/
theorem strongFourChoosableMaxDegreeLeTwo : Spec.StrongFourChoosableMaxDegreeLeTwo :=
  Conditional.modFiveCertificate_implies_choosable
    combinatorialNullstellensatz modFiveGraphPolyCertificate

/-- Strong four-colouring for all finite simple graphs of maximum degree at most two. -/
theorem strongColouringMaxDegreeLeTwo : Spec.StrongColouringMaxDegreeLeTwo :=
  Conditional.strongFourChoosable_implies_maxDegreeLeTwo strongFourChoosableMaxDegreeLeTwo

/-- Strong four-colouring for any number of cycles and isolated vertices. -/
theorem strongColouringCyclesFour : Spec.StrongColouringCyclesFour :=
  Conditional.strongColouringMaxDegreeLeTwo_implies_cyclesFour strongColouringMaxDegreeLeTwo

end Proof

/-- Haxell's Problem 3.1 in its unfolded formulation. -/
theorem strong_colouring_cycles_four : Conditional.UnfoldedStrongColouringCyclesFour :=
  Proof.strongColouringCyclesFour
