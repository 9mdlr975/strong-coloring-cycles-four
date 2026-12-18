module

public import StrongColoringFour.Proof.Bases
public import StrongColoringFour.Proof.Swap
public import StrongColoringFour.Spec.Conditional

/-! # Nonvanishing for every canonical union and every block order -/

@[expose] public section

namespace Proof

theorem canonicalNonvanishing : Spec.Obligations.CanonicalNonvanishing :=
  Conditional.assemblyCanonicalNonvanishing swapLemmaAndFactorization
    digonContraction threeBaseValues

end Proof
