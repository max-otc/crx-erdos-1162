# Erdős Problem #1162: Lean 4 proof of the lower-tail law for the order of a random subgroup of S_n

A large-deviation theorem at scale n² for the order of a uniformly random subgroup of the symmetric group. It does not prove the asymptotic formula for f(n) or the typical order of a subgroup.

## Theorem

Let f(n) be the number of subgroups of the symmetric group S_n, and F(x, n) the number of subgroups H ≤ S_n with |H| ≤ 2^(xn). Then, for every real x ≥ 0,

  (1/n²) · log₂( F(x, n) / f(n) ) → −( max{1/4 − x, 0} )²  as n → ∞.

Equivalently, for H uniform among the subgroups of S_n, log₂ Pr(|H| ≤ 2^(xn)) = −(max{1/4 − x, 0})² n² + o(n²).

In Lean this is `Erdos1162b.theorem1_noKP : Erdos1162b.Theorem1_noKP` (file `Erdos1162b/Main.lean`; statement in `Erdos1162b/Statement.lean`). The definition of f is copied verbatim from Formal Conjectures, `FormalConjectures/ErdosProblems/1162.lean`.

## Hypotheses

The theorem is proved from two results of Roney-Dougal and Tracey (C. M. Roney-Dougal and G. Tracey, *Subgroups of symmetric groups: enumeration and asymptotic properties*, arXiv:2503.05416, 2025, preprint). They enter as hypotheses of the statement, not as axioms:

- `RDT_Thm1_upper`: the upper half of their Theorem 1. There is a constant β with f(n) ≤ 2^(n²/16 + β n^(3/2)) for all n > 1.
- `RDT_Prop87`: their Proposition 8.7. For every ε > 0 there are C and κ, depending only on ε, such that for every subgroup- and quotient-closed property Q and every non-decreasing g: if every direct product of transitive groups of degrees less than C and total degree n has at most 2^(ε n² + g(n)) nilpotent subgroups with property Q, then S_n has at most 2^(ε n² + g(n) + κ n^(3/2)) subgroups with property Q, for n ≥ 16. The choice of C and κ before Q and g follows the constants in their proof.

The Kovács–Praeger bound is not a hypothesis: `Erdos1162b/KP.lean` proves the section bound that the proof uses. `Erdos1162b.theorem1 : Erdos1162b.Theorem1` is the same result with the Kovács–Praeger statement as an extra, unused hypothesis.

## Axioms

`Check.lean` pins each theorem to its statement by type and runs `#print axioms` on it. Recorded result (build of 4 December 2026): `Erdos1162b.theorem1_noKP` and `Erdos1162b.theorem1` each depend on exactly the axioms

    [propext, Classical.choice, Quot.sound]

These are the standard axioms of Lean and Mathlib. The sources contain no `sorry`, no `axiom` declaration and no `native_decide`.

## Build

Toolchain `leanprover/lean4:v4.36.0` (file `lean-toolchain`); Mathlib at commit `fc4f59e` (files `lakefile.toml`, `lake-manifest.json`).

    lake exe cache get
    lake build
    lake env lean Check.lean

The full build of the 11 files (2,211 lines) took about 25 minutes on one machine after the Mathlib cache was fetched.

## Files

`Statement.lean` (definitions, the two hypotheses, the statements), `Lower.lean` (lower bound), `HomCount.lean` (homomorphism counts), `KP.lean` (Kovács–Praeger, section form), `Section.lean`, `Goursat.lean`, `Embed.lean`, `Peel.lean` (block-by-block count), `BlockCount.lean`, `Upper.lean` (Proposition 8.7 applied to the property |G| ≤ 2^(xN)), `Main.lean` (the limit).


## Paper (draft)

`paper/erdos-1162-draft-2026-12-05.pdf`: draft of 5 December 2026, not yet refereed. It proves the lower-tail law above, an explicit lower bound for the number of subgroups of typical order, and, assuming the upper half of Sarid's count of subgroups, that log₂|H| = 3n/8 + O(√n) with probability tending to 1. Authors: Max Guillabert and C. Camelo (University of Warwick).

## License

Apache License 2.0 (see `LICENSE`). The definition of f in `Erdos1162b/Statement.lean` is copied from [Formal Conjectures](https://github.com/google-deepmind/formal-conjectures) (Apache-2.0, © The Formal Conjectures Authors).
