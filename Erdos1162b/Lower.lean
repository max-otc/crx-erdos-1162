import Erdos1162b.Statement

/-! Lower bound: `2^(k m)` subgroups of order `2^k` in `S_n` when `2(k+m) ≤ n`
(graphs of linear maps `F₂^k → F₂^m` on disjoint transpositions). -/

namespace Erdos1162b

open Equiv

/-- The graph vector `(v, v A)` of `v : F₂^k` under the matrix `A`. -/
def lowerGraph {k m : ℕ} (A : Fin k → Fin m → ZMod 2) (v : Fin k → ZMod 2) :
    (Fin k ⊕ Fin m) → ZMod 2 :=
  Sum.elim v (fun j => ∑ i, v i * A i j)

lemma lowerGraph_zero {k m : ℕ} (A : Fin k → Fin m → ZMod 2) : lowerGraph A 0 = 0 := by
  funext x; cases x <;> simp [lowerGraph]

lemma lowerGraph_add {k m : ℕ} (A : Fin k → Fin m → ZMod 2) (v w : Fin k → ZMod 2) :
    lowerGraph A (v + w) = lowerGraph A v + lowerGraph A w := by
  funext x; cases x <;> simp [lowerGraph, Finset.sum_add_distrib, add_mul]

/-- `v ↦` the permutation `(x, b) ↦ (x, b + graph(v) x)` of `(Fin k ⊕ Fin m) × ZMod 2`. -/
def lowerShift {k m : ℕ} (A : Fin k → Fin m → ZMod 2) :
    Multiplicative (Fin k → ZMod 2) →* Perm ((Fin k ⊕ Fin m) × ZMod 2) where
  toFun v := Equiv.prodCongrRight (fun x => Equiv.addRight (lowerGraph A v.toAdd x))
  map_one' := by
    ext ⟨x, b⟩ <;> simp [lowerGraph_zero]
  map_mul' v w := by
    ext ⟨x, b⟩ <;> simp [lowerGraph_add, Perm.mul_apply]
    ring

lemma lowerShift_apply {k m : ℕ} (A : Fin k → Fin m → ZMod 2) (v : Multiplicative (Fin k → ZMod 2))
    (x : Fin k ⊕ Fin m) (b : ZMod 2) :
    lowerShift A v (x, b) = (x, b + lowerGraph A v.toAdd x) := rfl

lemma lowerShift_injective {k m : ℕ} (A : Fin k → Fin m → ZMod 2) :
    Function.Injective (lowerShift A) := by
  intro v w hvw
  apply Multiplicative.toAdd.injective
  funext i
  have := congrArg (fun σ : Perm ((Fin k ⊕ Fin m) × ZMod 2) => (σ (Sum.inl i, 0)).2) hvw
  simpa [lowerShift_apply, lowerGraph] using this

/-- An embedding `(Fin k ⊕ Fin m) × ZMod 2 ↪ Fin n` when `2 (k + m) ≤ n`. -/
noncomputable def lowerEmb {n k m : ℕ} (h : 2 * (k + m) ≤ n) :
    (Fin k ⊕ Fin m) × ZMod 2 ↪ Fin n :=
  (Fintype.equivFin _).toEmbedding.trans (Fin.castLEEmb (by simp; omega))

/-- The subgroup `H_A ≤ S_n`: the graph of `A` acting on `k + m` disjoint transpositions. -/
noncomputable def lowerHom {n k m : ℕ} (h : 2 * (k + m) ≤ n) (A : Fin k → Fin m → ZMod 2) :
    Multiplicative (Fin k → ZMod 2) →* Perm (Fin n) :=
  (Perm.viaEmbeddingHom (lowerEmb h)).comp (lowerShift A)

lemma lowerHom_injective {n k m : ℕ} (h : 2 * (k + m) ≤ n) (A : Fin k → Fin m → ZMod 2) :
    Function.Injective (lowerHom h A) :=
  (Perm.viaEmbeddingHom_injective _).comp (lowerShift_injective A)

lemma card_range_lowerHom {n k m : ℕ} (h : 2 * (k + m) ≤ n) (A : Fin k → Fin m → ZMod 2) :
    Nat.card (lowerHom h A).range = 2 ^ k := by
  rw [← Nat.card_congr (MonoidHom.ofInjective (lowerHom_injective h A)).toEquiv,
    Nat.card_congr Multiplicative.toAdd]
  simp [Nat.card_eq_fintype_card, ZMod.card]

lemma lowerHom_range_injective {n k m : ℕ} (h : 2 * (k + m) ≤ n) :
    Function.Injective (fun A : Fin k → Fin m → ZMod 2 => (lowerHom h A).range) := by
  intro A B hAB
  funext i j
  set e : Multiplicative (Fin k → ZMod 2) := Multiplicative.ofAdd (Pi.single i 1) with he
  have hmem : lowerHom h A e ∈ (lowerHom h B).range := by
    have hAB' : (lowerHom h A).range = (lowerHom h B).range := hAB
    rw [← hAB']
    exact ⟨e, rfl⟩
  obtain ⟨w, hw⟩ := hmem
  have hw' : lowerShift B w = lowerShift A e := Perm.viaEmbeddingHom_injective _ hw
  have hwe : w = e := by
    apply Multiplicative.toAdd.injective
    funext i'
    have := congrArg (fun σ : Perm ((Fin k ⊕ Fin m) × ZMod 2) => (σ (Sum.inl i', 0)).2) hw'
    simpa [lowerShift_apply, lowerGraph] using this
  rw [hwe] at hw'
  have := congrArg (fun σ : Perm ((Fin k ⊕ Fin m) × ZMod 2) => (σ (Sum.inr j, 0)).2) hw'
  simp [lowerShift_apply, lowerGraph, he, Pi.single_apply] at this
  exact this.symm

lemma card_matrices (k m : ℕ) : Nat.card (Fin k → Fin m → ZMod 2) = 2 ^ (k * m) := by
  simp [Nat.card_eq_fintype_card, ZMod.card, ← pow_mul, mul_comm]

theorem two_pow_le_card_subgroups_order (n k m : ℕ) (h : 2 * (k + m) ≤ n) :
    2 ^ (k * m) ≤ Nat.card {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H = 2 ^ k} := by
  have hinj : Function.Injective (fun A : Fin k → Fin m → ZMod 2 =>
      (⟨(lowerHom h A).range, card_range_lowerHom h A⟩ :
        {H : Subgroup (Equiv.Perm (Fin n)) // Nat.card H = 2 ^ k})) := by
    intro A B hAB
    exact lowerHom_range_injective h (congrArg Subtype.val hAB)
  have := Nat.card_le_card_of_injective _ hinj
  rwa [card_matrices] at this

end Erdos1162b
