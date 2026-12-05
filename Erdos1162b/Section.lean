import Erdos1162b.Statement

/-! An elementary abelian p-subgroup of a section `B/K` of `S_h` has order at most `p^(h/2)`,
from Kovács–Praeger for p-groups. -/

namespace Erdos1162b

/-- A subgroup of exponent dividing `p` is a `p`-group. -/
theorem isPGroup_of_pow_eq_one {G : Type*} [Group G] {p : ℕ} (E : Subgroup G)
    (hexp : ∀ a ∈ E, a ^ p = 1) : IsPGroup p E := by
  intro g
  refine ⟨1, Subtype.ext ?_⟩
  simp [hexp _ g.2]

/-- A surjective homomorphism from a group onto a commutative group bounds the target by the
abelianization of the source. -/
theorem card_le_card_abelianization_of_surjective {S A : Type*} [Group S] [Finite S] [Group A]
    [IsMulCommutative A] (g : S →* A) (hg : Function.Surjective g) :
    Nat.card A ≤ Nat.card (Group.Abelianization S) := by
  have : Finite (Group.Abelianization S) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of S)
  refine Nat.card_le_card_of_surjective (Group.Abelianization.lift g) ?_
  intro a
  obtain ⟨x, rfl⟩ := hg a
  exact ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of g x⟩

theorem card_elemAbelian_section_le (hKP : KovacsPraeger_pGroup) {h : ℕ}
    (B : Subgroup (Equiv.Perm (Fin h))) (K : Subgroup B) [K.Normal] (p : ℕ) (hp : p.Prime)
    (E : Subgroup (B ⧸ K)) (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hexp : ∀ a ∈ E, a ^ p = 1) :
    (Nat.card E : ℝ) ≤ (p : ℝ) ^ ((h : ℝ) / 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have : IsMulCommutative E :=
    isMulCommutative_iff.mpr fun a b => Subtype.ext (hcomm a a.2 b b.2)
  set π : B →* B ⧸ K := QuotientGroup.mk' K
  set ρ : E.comap π →* E := π.subgroupComap E
  have hρ : Function.Surjective ρ := π.subgroupComap_surjective E (QuotientGroup.mk'_surjective K)
  obtain ⟨S⟩ : Nonempty (Sylow p (E.comap π)) := inferInstance
  have hT : (⊤ : Subgroup E) = (S : Subgroup (E.comap π)).map ρ :=
    (S.mapSurjective hρ).maximal_isPGroup.eq_of_ge
      ((isPGroup_of_pow_eq_one E hexp).to_subgroup ⊤) le_top
  have hg : Function.Surjective (ρ.comp (S : Subgroup (E.comap π)).subtype) := by
    intro e
    have he : e ∈ (S : Subgroup (E.comap π)).map ρ := hT ▸ Subgroup.mem_top e
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp he
    exact ⟨⟨x, hx⟩, rfl⟩
  have h1 := card_le_card_abelianization_of_surjective _ hg
  set ι : E.comap π →* Equiv.Perm (Fin h) := B.subtype.comp (E.comap π).subtype
  have hι : Function.Injective ι := B.subtype_injective.comp (E.comap π).subtype_injective
  set S' : Subgroup (Equiv.Perm (Fin h)) := (S : Subgroup (E.comap π)).map ι
  have hS' : IsPGroup p S' := S.isPGroup.map ι
  have h2 : Nat.card (Group.Abelianization S) = Nat.card (Group.Abelianization S') :=
    Nat.card_congr ((S : Subgroup (E.comap π)).equivMapOfInjective ι hι).abelianizationCongr.toEquiv
  have h3 := hKP p h hp S' hS'
  have h4 : (p : ℝ) ^ ((h : ℝ) / p) ≤ (p : ℝ) ^ ((h : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hp.one_lt.le
    · apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      exact_mod_cast hp.two_le
  calc (Nat.card E : ℝ) ≤ Nat.card (Group.Abelianization S) := by exact_mod_cast h1
    _ = Nat.card (Group.Abelianization S') := by rw [h2]
    _ ≤ (p : ℝ) ^ ((h : ℝ) / p) := h3
    _ ≤ (p : ℝ) ^ ((h : ℝ) / 2) := h4

end Erdos1162b
