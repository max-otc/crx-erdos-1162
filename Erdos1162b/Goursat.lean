import Erdos1162b.Statement

/-! Goursat count: subgroups of `A × G` with first projection `P` inject into triples
`(B ≤ G, K ⊴ B, φ : P →* B ⧸ K)`. -/

namespace Erdos1162b

namespace GoursatCount

variable {A G : Type} [Group A] [Group G]

/-- The class in `B ⧸ K` of some `b ∈ B` with `(a, b) ∈ H` (the class of `1` if none). -/
noncomputable def gfun (H : Subgroup (A × G)) (B : Subgroup G) (K : Subgroup B) (a : A) :
    B ⧸ K := by
  classical
  exact if h : ∃ b : B, (a, (b : G)) ∈ H then QuotientGroup.mk (Classical.choose h)
    else QuotientGroup.mk 1

theorem gfun_spec {H : Subgroup (A × G)} {B : Subgroup G} {K : Subgroup B}
    (hK : ∀ k : B, k ∈ K ↔ ((1 : A), (k : G)) ∈ H) {a : A} {b : B}
    (hab : (a, (b : G)) ∈ H) : gfun H B K a = QuotientGroup.mk b := by
  have h : ∃ b : B, (a, (b : G)) ∈ H := ⟨b, hab⟩
  unfold gfun
  rw [dite_eq_left h, QuotientGroup.eq, hK]
  have hc := Classical.choose_spec h
  have e : ((1 : A), (((Classical.choose h)⁻¹ * b : B) : G)) =
      (a, ((Classical.choose h : B) : G))⁻¹ * (a, (b : G)) := by
    ext <;> simp
  rw [e]
  exact H.mul_mem (H.inv_mem hc) hab

theorem exists_of_mem {H : Subgroup (A × G)} {P : Subgroup A} {B : Subgroup G}
    (hP : H.map (MonoidHom.fst A G) = P) (hB : H.map (MonoidHom.snd A G) ≤ B) {a : A}
    (ha : a ∈ P) : ∃ b : B, (a, (b : G)) ∈ H := by
  rw [← hP] at ha
  obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.1 ha
  exact ⟨⟨x.2, hB (Subgroup.mem_map.2 ⟨x, hx, rfl⟩)⟩, by simpa using hx⟩

theorem le_of_gfun_eq {H1 H2 : Subgroup (A × G)} {P : Subgroup A} {B : Subgroup G}
    {K : Subgroup B}
    (hK1 : ∀ k : B, k ∈ K ↔ ((1 : A), (k : G)) ∈ H1)
    (hK2 : ∀ k : B, k ∈ K ↔ ((1 : A), (k : G)) ∈ H2)
    (hP1 : H1.map (MonoidHom.fst A G) = P) (hP2 : H2.map (MonoidHom.fst A G) = P)
    (hB1 : H1.map (MonoidHom.snd A G) ≤ B) (hB2 : H2.map (MonoidHom.snd A G) ≤ B)
    (heq : ∀ a ∈ P, gfun H1 B K a = gfun H2 B K a) : H1 ≤ H2 := by
  rintro ⟨a, b⟩ hx
  have ha : a ∈ P := by
    rw [← hP1]
    exact Subgroup.mem_map.2 ⟨_, hx, rfl⟩
  have hb : b ∈ B := hB1 (Subgroup.mem_map.2 ⟨_, hx, rfl⟩)
  obtain ⟨b', h2⟩ := exists_of_mem hP2 hB2 ha
  have e := heq a ha
  rw [gfun_spec hK1 (b := ⟨b, hb⟩) hx, gfun_spec hK2 h2, QuotientGroup.eq, hK2] at e
  have hm := H2.mul_mem h2 (H2.inv_mem e)
  convert hm using 1
  ext <;> simp

theorem mem_K_iff {H : Subgroup (A × G)} {B K0 : Subgroup G}
    (hK : H.comap (MonoidHom.inr A G) = K0) (k : B) :
    k ∈ K0.subgroupOf B ↔ ((1 : A), (k : G)) ∈ H := by
  rw [Subgroup.mem_subgroupOf, ← hK, Subgroup.mem_comap]
  rfl

theorem normal_of {H : Subgroup (A × G)} {B K0 : Subgroup G}
    (hB : H.map (MonoidHom.snd A G) = B) (hK : H.comap (MonoidHom.inr A G) = K0) :
    (K0.subgroupOf B).Normal := by
  refine ⟨fun n hn g => ?_⟩
  rw [mem_K_iff hK] at hn ⊢
  have hg : (g : G) ∈ H.map (MonoidHom.snd A G) := by
    rw [hB]
    exact g.2
  obtain ⟨⟨x1, x2⟩, hx, hxg⟩ := Subgroup.mem_map.1 hg
  simp only [MonoidHom.coe_snd] at hxg
  subst hxg
  have hm := H.mul_mem (H.mul_mem hx hn) (H.inv_mem hx)
  convert hm using 1
  ext <;> simp

theorem card_fiber_le {P : Subgroup A} [Finite A] [Finite G] (M : ℕ)
    (hM : ∀ (B : Subgroup G) (K : Subgroup B) [K.Normal], Nat.card (P →* B ⧸ K) ≤ M)
    (B K0 : Subgroup G) :
    Nat.card {H : {H : Subgroup (A × G) // H.map (MonoidHom.fst A G) = P} //
      (H.1.map (MonoidHom.snd A G), H.1.comap (MonoidHom.inr A G)) = (B, K0)} ≤ M := by
  rcases isEmpty_or_nonempty {H : {H : Subgroup (A × G) // H.map (MonoidHom.fst A G) = P} //
      (H.1.map (MonoidHom.snd A G), H.1.comap (MonoidHom.inr A G)) = (B, K0)} with h | ⟨⟨H0, hH0⟩⟩
  · rw [Nat.card_of_isEmpty]; exact Nat.zero_le M
  have hN : (K0.subgroupOf B).Normal :=
    normal_of (Prod.mk.inj hH0).1 (Prod.mk.inj hH0).2
  let f : {H : {H : Subgroup (A × G) // H.map (MonoidHom.fst A G) = P} //
      (H.1.map (MonoidHom.snd A G), H.1.comap (MonoidHom.inr A G)) = (B, K0)} →
      (P →* B ⧸ K0.subgroupOf B) := fun H =>
    MonoidHom.mk' (fun a => gfun H.1.1 B (K0.subgroupOf B) a) (by
      intro a1 a2
      have hK := mem_K_iff (B := B) (Prod.mk.inj H.2).2
      have hB := (Prod.mk.inj H.2).1.le
      obtain ⟨b1, h1⟩ := exists_of_mem H.1.2 hB a1.2
      obtain ⟨b2, h2⟩ := exists_of_mem H.1.2 hB a2.2
      have h12 : (((a1 * a2 : P) : A), ((b1 * b2 : B) : G)) ∈ H.1.1 := by
        simpa using H.1.1.mul_mem h1 h2
      show gfun H.1.1 B (K0.subgroupOf B) ((a1 * a2 : P) : A) =
        gfun H.1.1 B (K0.subgroupOf B) a1 * gfun H.1.1 B (K0.subgroupOf B) a2
      rw [gfun_spec hK h12, gfun_spec hK h1, gfun_spec hK h2]
      rfl)
  have hf : Function.Injective f := by
    intro H1 H2 h
    have heq : ∀ a ∈ P, gfun H1.1.1 B (K0.subgroupOf B) a = gfun H2.1.1 B (K0.subgroupOf B) a :=
      fun a ha => DFunLike.congr_fun h ⟨a, ha⟩
    have hK1 := mem_K_iff (B := B) (Prod.mk.inj H1.2).2
    have hK2 := mem_K_iff (B := B) (Prod.mk.inj H2.2).2
    have hB1 := (Prod.mk.inj H1.2).1.le
    have hB2 := (Prod.mk.inj H2.2).1.le
    apply Subtype.ext
    apply Subtype.ext
    exact le_antisymm (le_of_gfun_eq hK1 hK2 H1.1.2 H2.1.2 hB1 hB2 heq)
      (le_of_gfun_eq hK2 hK1 H2.1.2 H1.1.2 hB2 hB1 fun a ha => (heq a ha).symm)
  have hfin : Finite (P →* B ⧸ K0.subgroupOf B) :=
    Finite.of_injective (fun φ : P →* B ⧸ K0.subgroupOf B => (φ : P → B ⧸ K0.subgroupOf B))
      DFunLike.coe_injective
  exact (Nat.card_le_card_of_injective f hf).trans (hM B (K0.subgroupOf B))

theorem card_subgroup_le [Finite G] : Nat.card (Subgroup G) ≤ 2 ^ Nat.card G := by
  classical
  have : Fintype G := Fintype.ofFinite G
  calc Nat.card (Subgroup G) ≤ Nat.card (Set G) :=
        Nat.card_le_card_of_injective _ SetLike.coe_injective
    _ = 2 ^ Nat.card G := by
        rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

end GoursatCount

theorem card_subgroups_prod_fst_le {A G : Type} [Group A] [Group G] [Finite A] [Finite G]
    (P : Subgroup A) (M : ℕ)
    (hM : ∀ (B : Subgroup G) (K : Subgroup B) [K.Normal], Nat.card (P →* B ⧸ K) ≤ M) :
    Nat.card {H : Subgroup (A × G) // H.map (MonoidHom.fst A G) = P} ≤ 4 ^ Nat.card G * M := by
  classical
  have : Fintype (Subgroup G) := Fintype.ofFinite _
  let g : {H : Subgroup (A × G) // H.map (MonoidHom.fst A G) = P} → Subgroup G × Subgroup G :=
    fun H => (H.1.map (MonoidHom.snd A G), H.1.comap (MonoidHom.inr A G))
  calc Nat.card {H : Subgroup (A × G) // H.map (MonoidHom.fst A G) = P}
      = ∑ y : Subgroup G × Subgroup G, Nat.card {H // g H = y} := by
        rw [← Nat.card_sigma]
        exact Nat.card_congr (Equiv.sigmaFiberEquiv g).symm
    _ ≤ ∑ _y : Subgroup G × Subgroup G, M :=
        Finset.sum_le_sum fun y _ => GoursatCount.card_fiber_le M hM y.1 y.2
    _ = Nat.card (Subgroup G) ^ 2 * M := by
        rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card,
          Nat.card_prod, sq]
    _ ≤ (2 ^ Nat.card G) ^ 2 * M := by
        gcongr
        exact GoursatCount.card_subgroup_le
    _ = 4 ^ Nat.card G * M := by
        rw [← pow_mul, mul_comm (Nat.card G) 2, pow_mul]
        norm_num

end Erdos1162b
