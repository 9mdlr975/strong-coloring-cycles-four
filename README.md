# StrongColoringFour

Formal Lean 4.37.1 proof of unrestricted $d = 2$ strong colouring (Haxell's Problem 3.1, `FormalConjectures/Arxiv/2511.02892/StrongColouring.lean`) and its Alon-Tarsi and list-colouring strengthenings ($\mathrm{AT}(G \cup H) \le 4$ and strong 4-choosability for every finite simple graph $G$ with $\Delta(G) \le 2$, with no restriction on the number of cycles or triangles).

**Author:** Chris Heddon

## Headline Theorems

All four headlines live in `StrongColoringFour/Proof/Main.lean` and depend exclusively on Lean's three standard axioms (`[propext, Classical.choice, Quot.sound]`):

- `strong_colouring_cycles_four` - matches `FormalConjectures/Arxiv/2511.02892/StrongColouring.lean` definitionally (`Iff.rfl`).
- `Proof.strongColouringMaxDegreeLeTwo` - every finite simple graph $G$ with $\Delta(G) \le 2$ satisfies $\mathrm{s}\chi(G) \le 4$.
- `Proof.strongFourChoosableMaxDegreeLeTwo` - every finite simple graph $G$ with $\Delta(G) \le 2$ is strongly 4-choosable.
- `Proof.modFiveGraphPolyCertificate` - nonvanishing modulo 5 graph polynomial certificate $[x^d]\,P_{G \cup H}^{\mathbb{F}_5} \ne 0$ with $d(v) \le 3$ for all $v$.

## Proof Structure

The proof uses no graph census, native evaluation, or proof placeholders. The three main steps are as follows.

1. **Canonical padding** (`StrongColoringFour/Proof/Padding.lean`) embeds any $\Delta \le 2$ graph into necklaces, decorated triangular prisms, and at most one corner graph.
2. **$C_5$-orthogonality in $\mathrm{SL}_2(\mathbb{F}_5)$** (`StrongColoringFour/Proof/{Orbits,Frame,RankOne,Swap}.lean`) establishes $V \otimes V = \mathbb{F}_5 e \oplus N$ with $N \cong \mathbb{F}_5[C_5]^{\oplus 3}$ free, yielding rank-1 factorization $\langle x, y \rangle_{2m} = (-1)^m \pi(x)\pi(y) \pmod 5$, the mod-5 Swap Lemma, and disjoint-union multiplicativity.
3. **Digon contraction and three hand-computed base values** (`StrongColoringFour/Proof/{Evaluation,Moments,Bases,Canonical}.lean`) give single-digon contraction by $+2 \pmod 5$ and reduce all components to $\pi(\theta) \equiv 1$, $\pi(K_4) \equiv 4$, and $\pi(P[0,0]) \equiv 4 \pmod 5$.

## Local Verification

The Palomar submission uses Lean 4.37.1 and Mathlib `v4.37.1` (`58f6e1abecd1dd1ec62c854c5c1d0aa266502bcf`). The three statements in `StrongColoringFour/Challenge.lean` intentionally have placeholder proofs. The comparator checks them against the proofs in `StrongColoringFour/Solution.lean`.

Run `lake comparator` as an unprivileged user on Linux with `bubblewrap` installed. The builds and `leanchecker` also run on macOS.

```sh
lake exe cache get
lake build --wfail StrongColoringFour StrongColoringFour.Solution
lake build StrongColoringFour.Challenge
lake comparator
lake env leanchecker -v StrongColoringFour.Solution
```

Quick statement and axiom check:

```sh
lake env lean --stdin <<'LEAN'
import StrongColoringFour
#check strong_colouring_cycles_four
#print axioms strong_colouring_cycles_four
#print axioms Proof.strongFourChoosableMaxDegreeLeTwo
#check Proof.threeBaseValues
LEAN
```

## Original verification

The paper used Lean 4.34.1 and Mathlib `d13f23b7`. The following cold runs were recorded on proof revision `d43e1b33f28367a59274956c1d177e376f8f95ba` (source archive SHA-256 `4ea25e182242a893f3df9c34a42dc21465b94744e3e78ffed8774edf37edcf5b`).

| Check | Wall Time | Result |
|---|---:|---|
| Clean build (`lake clean && lake build`, 30 modules, 1,733 jobs) | 328.91 s | PASS |
| Cold `lean4checker` | 56.51 s | PASS |
| Cold `comparator` (15 exact types + negative control) | 70.27 s | PASS |
| Cold `lean4lean` (304,142 declarations from empty) | 137.53 s | PASS |
