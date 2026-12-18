import StrongColoringFour.Proof.Bases
import StrongColoringFour.Proof.Swap
import StrongColoringFour.Spec.Conditional

/-! # Nonvanishing for every canonical union and every block order -/

namespace Proof

theorem canonicalNonvanishing : Spec.Obligations.CanonicalNonvanishing :=
  Conditional.assemblyCanonicalNonvanishing swapLemmaAndFactorization
    digonContraction threeBaseValues

end Proof
