import Mathlib

/-!
# Erdős Problem 1162: a lower-tail law for the order of a random subgroup

Theorem 1 (the lower-tail law of the accompanying paper). Let `H` be uniform
on the subgroups of `S_n`. For every fixed real `x ≥ 0`,
`(1/n²) · log₂ Pr(|H| ≤ 2^(x n)) → -(max (1/4 - x) 0)²` as `n → ∞`.

`f` is copied verbatim from Formal Conjectures `FormalConjectures/ErdosProblems/1162.lean`.
`F x n` counts the subgroups `H ≤ S_n` with `|H| ≤ 2^(x n)`, so `Pr(|H| ≤ 2^(x n)) = F x n / f n`.

The outside inputs that are not in Mathlib enter as named hypotheses (`Prop`s below), never
as `axiom`s:
* `RDT_Thm1_upper`: the upper half of Roney-Dougal–Tracey [RoTr25, Theorem 1].
* `RDT_Prop87`: Roney-Dougal–Tracey [RoTr25, Proposition 8.7].
* `KovacsPraeger_pGroup`: Kovács–Praeger [KP89] for p-groups ([RoTr25, Theorem 2.8]).

`Theorem1_noKP` drops the third input: `KP.lean` proves the section bound it supplies.

References:
* [RoTr25] C. M. Roney-Dougal and G. Tracey, *Subgroups of symmetric groups: enumeration and
  asymptotic properties*, arXiv:2503.05416 (2025), preprint.
* [KP89] L. G. Kovács and C. E. Praeger, *Finite permutation groups with large abelian
  quotients*, Pacific J. Math. 136 (1989), 283–292.
-/

open Filter Topology

namespace Erdos1162b

/-- `f n` is the number of subgroups of the symmetric group `S_n`, realised as
`Equiv.Perm (Fin n)`. Verbatim from Formal Conjectures `Erdos1162.f`. -/
noncomputable def f (n : ℕ) : ℕ := Nat.card (Subgroup (Equiv.Perm (Fin n)))

/-- `F x n` is the number of subgroups `H` of `S_n` with `|H| ≤ 2^(x n)`. -/
noncomputable def F (x : ℝ) (n : ℕ) : ℕ :=
  Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // (Nat.card H : ℝ) ≤ (2 : ℝ) ^ (x * n)}

/-- Upper half of [RoTr25, Theorem 1]: there is an absolute constant `β` with
`f n ≤ 2^(n²/16 + β n^(3/2))` for all `n > 1`. The form is that of Formal Conjectures
`Erdos1162.erdos_1162.variants.roney_dougal_tracey_bounds`, upper inequality only. -/
def RDT_Thm1_upper : Prop :=
  ∃ β : ℝ, ∀ n : ℕ, 1 < n →
    (f n : ℝ) ≤ (2 : ℝ) ^ ((n : ℝ) ^ 2 / 16 + β * (n : ℝ) ^ ((3 : ℝ) / 2))

/-- A property `Q` of groups is *subgroup- and quotient-closed* (on finite groups, the setting of
[RoTr25]) if it is invariant under isomorphism and passes to subgroups and to quotients. -/
structure SubQuotClosed (Q : ∀ (G : Type) [Group G], Prop) : Prop where
  iso : ∀ {G H : Type} [Group G] [Group H], Finite G → (G ≃* H) → Q G → Q H
  sub : ∀ {G : Type} [Group G], Finite G → Q G → ∀ K : Subgroup G, Q K
  quot : ∀ {G : Type} [Group G], Finite G → Q G → ∀ (N : Subgroup G) [N.Normal], Q (G ⧸ N)

/-- [RoTr25, Proposition 8.7]. Let `ε > 0`. There are `C` and `κ = κ(ε)`, depending only on `ε`,
such that for every subgroup- and quotient-closed property `Q` and every non-decreasing
`g : ℕ → ℝ` the following holds. If for all partitions `n = n_1 + ⋯ + n_t` into parts of size
less than `C` and all transitive subgroups `G_i ≤ S_{n_i}`, the product `G_1 × ⋯ × G_t` has at
most `2^(ε n² + g(n))` nilpotent subgroups with property `Q`, then `S_n` has at most
`2^(ε n² + g(n) + κ n^(3/2))` subgroups with property `Q`.

Quantifier order: `C` and `κ` come before `Q` and `g` (the paper writes `κ = κ(ε)`, and its proof
gives `κ = 19 + 4C (log 24)² √(log 3) / (9 √3)` with `C = C(ε)`). The conclusion is claimed only
for `n ≥ 16`, where the paper's absorption `18 n log n ≤ 18 n^(3/2)` holds. -/
def RDT_Prop87 : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ, ∃ κ : ℝ,
    ∀ Q : (∀ (G : Type) [Group G], Prop), SubQuotClosed Q →
    ∀ g : ℕ → ℝ, Monotone g →
      (∀ (t : ℕ) (d : Fin t → ℕ), (∀ i, 0 < d i ∧ d i < C) →
        ∀ G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i))),
          (∀ i, MulAction.IsPretransitive (G i) (Fin (d i))) →
          (Nat.card {K : Subgroup ((i : Fin t) → G i) // Group.IsNilpotent K ∧ Q K} : ℝ) ≤
            (2 : ℝ) ^ (ε * ((∑ i, d i : ℕ) : ℝ) ^ 2 + g (∑ i, d i))) →
      ∀ n : ℕ, 16 ≤ n →
        (Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Q H} : ℝ) ≤
          (2 : ℝ) ^ (ε * (n : ℝ) ^ 2 + g n + κ * (n : ℝ) ^ ((3 : ℝ) / 2))

/-- Kovács–Praeger [KP89] for p-groups: a p-subgroup `P` of `S_n` has `|P/P'| ≤ p^(n/p)`.
[RoTr25, Theorem 2.8] quotes the general form: every `G ≤ S_n` with `G ≠ G'` has a prime
`p ∣ |G/G'|` with `|G/G'| ≤ p^(n/p)`. For a p-group `G/G'` is a p-group, so that prime is `p`. -/
def KovacsPraeger_pGroup : Prop :=
  ∀ (p n : ℕ), p.Prime → ∀ P : Subgroup (Equiv.Perm (Fin n)), IsPGroup p P →
    (Nat.card (Group.Abelianization P) : ℝ) ≤ (p : ℝ) ^ ((n : ℝ) / p)

/-- **Theorem 1** (lower-tail law), with the outside inputs as hypotheses. -/
def Theorem1 : Prop :=
  RDT_Thm1_upper → RDT_Prop87 → KovacsPraeger_pGroup →
    ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ => (1 / (n : ℝ) ^ 2) * Real.logb 2 ((F x n : ℝ) / (f n : ℝ)))
        atTop (𝓝 (-((max (1 / 4 - x) 0) ^ 2)))

/-- **Theorem 1** with the two Roney-Dougal–Tracey inputs only. The Kovács–Praeger input is
proved in `KP.lean` in the section form the proof uses. -/
def Theorem1_noKP : Prop :=
  RDT_Thm1_upper → RDT_Prop87 →
    ∀ x : ℝ, 0 ≤ x →
      Tendsto (fun n : ℕ => (1 / (n : ℝ) ^ 2) * Real.logb 2 ((F x n : ℝ) / (f n : ℝ)))
        atTop (𝓝 (-((max (1 / 4 - x) 0) ^ 2)))

end Erdos1162b
