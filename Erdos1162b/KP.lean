import Erdos1162b.Statement

/-!
# Elementary abelian sections of permutation groups (Kovács–Praeger, section form)

A `p`-group `H` acting on a finite set `Δ`, with `N ≤ H`, `H/N` elementary abelian and every
element of `H` that fixes `Δ` pointwise in `N`, has `[H : N]^p ≤ p^|Δ|` (`T`). The induction
also proves `Q`: in a transitive `p`-group `H`, an intransitive normal `W` with `W/U` central
elementary abelian has `(p·[W : U])^p ≤ p^|Δ|`.

Consequence: `card_elemAbelian_section_le_noKP`, the bound of `card_elemAbelian_section_le`
without the Kovács–Praeger hypothesis.
-/

namespace Erdos1162b
namespace KP

open MulAction

section General

variable {G Ω : Type*} [Group G] [MulAction G Ω]

/-- The elements of `G` that map `Δ` onto itself. -/
def presSubgroup (Δ : Finset Ω) : Subgroup G where
  carrier := {g | ∀ x, x ∈ Δ ↔ g • x ∈ Δ}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    rw [mul_smul]
    exact (hb x).trans (ha _)
  inv_mem' := by
    intro a ha x
    have := ha (a⁻¹ • x)
    rw [smul_inv_smul] at this
    exact this.symm

lemma mem_presSubgroup {Δ : Finset Ω} {g : G} :
    g ∈ presSubgroup Δ ↔ ∀ x, x ∈ Δ ↔ g • x ∈ Δ := Iff.rfl

lemma pres_iff {H : Subgroup G} {Δ : Finset Ω} (hH : H ≤ presSubgroup Δ) {g : G} (hg : g ∈ H)
    (z : Ω) : z ∈ Δ ↔ g • z ∈ Δ :=
  mem_presSubgroup.mp (hH hg) z

variable (p : ℕ)

/-- An admissible section `H/N` on `Δ`. -/
structure Adm (Δ : Finset Ω) (H N : Subgroup G) : Prop where
  le : N ≤ H
  pg : IsPGroup p H
  pres : H ≤ presSubgroup Δ
  comm : ∀ a ∈ H, ∀ b ∈ H, a * b * a⁻¹ * b⁻¹ ∈ N
  pow : ∀ a ∈ H, a ^ p ∈ N
  fix : ∀ h ∈ H, (∀ x ∈ Δ, h • x = x) → h ∈ N

/-- The hypotheses of Lemma Q on `Δ`. -/
structure QTriple (Δ : Finset Ω) (H W U : Subgroup G) : Prop where
  pg : IsPGroup p H
  pres : H ≤ presSubgroup Δ
  trans : ∀ x ∈ Δ, ∀ y ∈ Δ, ∃ h ∈ H, h • x = y
  UW : U ≤ W
  WH : W ≤ H
  norm : ∀ h ∈ H, ∀ w ∈ W, h * w * h⁻¹ ∈ W
  comm : ∀ w ∈ W, ∀ h ∈ H, w * h * w⁻¹ * h⁻¹ ∈ U
  pow : ∀ w ∈ W, w ^ p ∈ U
  fix : ∀ w ∈ W, (∀ x ∈ Δ, w • x = x) → w ∈ U
  intrans : ∃ x ∈ Δ, ∃ y ∈ Δ, ∀ w ∈ W, w • x ≠ y

variable (G Ω) in
/-- Theorem T for sets of size `k`. -/
def TT (k : ℕ) : Prop :=
  ∀ (Δ : Finset Ω) (H N : Subgroup G), Δ.card = k → Adm p Δ H N → N.relIndex H ^ p ≤ p ^ k

variable (G Ω) in
/-- Lemma Q for sets of size `k`. -/
def QQ (k : ℕ) : Prop :=
  ∀ (Δ : Finset Ω) (H W U : Subgroup G), Δ.card = k → QTriple p Δ H W U →
    (p * U.relIndex W) ^ p ≤ p ^ k

/-- Relative second isomorphism theorem for indices. -/
lemma relIndex_sup_eq {A B : Subgroup G} (hn : ∀ b ∈ B, ∀ a ∈ A, b * a * b⁻¹ ∈ A) :
    A.relIndex (B ⊔ A) = A.relIndex B := by
  have hB : B ≤ (Subgroup.normalizer (A : Set G)) := fun b hb => Subgroup.mem_normalizer_iff.mpr fun x =>
    ⟨fun ha => hn b hb x ha, fun ha => by
      have := hn b⁻¹ (inv_mem hb) _ ha
      simpa [mul_assoc] using this⟩
  have hA : A ≤ (Subgroup.normalizer (A : Set G)) := Subgroup.le_normalizer
  have key := Subgroup.relIndex_sup_right (B.subgroupOf (Subgroup.normalizer (A : Set G))) (A.subgroupOf (Subgroup.normalizer (A : Set G)))
  rwa [← Subgroup.subgroupOf_sup hB hA, Subgroup.relIndex_subgroupOf (sup_le hB hA),
    Subgroup.relIndex_subgroupOf hB] at key

/-- Elements of `H` conjugate `N` into itself when `N` contains the commutators `[w, h]`. -/
lemma conj_mem_of_comm {H W U : Subgroup G} (hUW : U ≤ W)
    (hc : ∀ w ∈ W, ∀ h ∈ H, w * h * w⁻¹ * h⁻¹ ∈ U) :
    ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U := by
  intro h hh u hu
  have h2 := mul_mem (inv_mem (hc u (hUW hu) h hh)) hu
  have e : (u * h * u⁻¹ * h⁻¹)⁻¹ * u = h * u * h⁻¹ := by group
  rwa [e] at h2

/-- In a finite `p`-group, a proper subgroup lies in a subgroup of index `p`. -/
lemma exists_relIndex_eq_p [Finite G] [Fact p.Prime] {H L : Subgroup G} (hH : IsPGroup p H)
    (hLH : L ≤ H) (hL : L ≠ H) : ∃ M : Subgroup G, L ≤ M ∧ M ≤ H ∧ M.relIndex H = p := by
  have hL' : L.subgroupOf H ≠ ⊤ := fun e =>
    hL (le_antisymm hLH (Subgroup.subgroupOf_eq_top.mp e))
  obtain ⟨M', hM', hLM'⟩ := (eq_top_or_exists_le_coatom (L.subgroupOf H)).resolve_left hL'
  have := hH.isNilpotent
  have hidx : M'.index = p := hH.isCoatom_iff_index_eq_prime.mp hM'
  refine ⟨M'.map H.subtype, fun l hl => ⟨⟨l, hLH hl⟩, hLM' (Subgroup.mem_subgroupOf.mpr hl), rfl⟩,
    Subgroup.map_subtype_le M', ?_⟩
  rw [Subgroup.relIndex, Subgroup.subgroupOf,
    Subgroup.comap_map_eq_self_of_injective H.subtype_injective]
  exact hidx

lemma Q_step [Finite G] [Fact p.Prime] (k : ℕ) (hT : ∀ j < k, TT G Ω p j)
    (hQi : ∀ j < k, QQ G Ω p j) : QQ G Ω p k := by
  intro Δ H W U hk hQ
  classical
  have hp := (Fact.out : p.Prime)
  obtain ⟨α, hα, y₀, hy₀, hny⟩ := hQ.intrans
  obtain ⟨g, hgH, hgα⟩ := hQ.trans α hα y₀ hy₀
  have hWH := hQ.WH
  have hWpres : W ≤ presSubgroup Δ := hWH.trans hQ.pres
  obtain ⟨Δ₁, mem1⟩ : ∃ Δ₁ : Finset Ω, ∀ z, z ∈ Δ₁ ↔ z ∈ Δ ∧ ∃ w ∈ W, w • α = z :=
    ⟨Δ.filter (fun z => ∃ w ∈ W, w • α = z), fun z => Finset.mem_filter⟩
  set Γ := Δ \ Δ₁ with hΓ
  have hsub : Δ₁ ⊆ Δ := fun z hz => ((mem1 z).mp hz).1
  have hα1 : α ∈ Δ₁ := (mem1 α).mpr ⟨hα, 1, one_mem _, one_smul _ _⟩
  have hy₀Γ : y₀ ∈ Γ := Finset.mem_sdiff.mpr ⟨hy₀, fun hy1 => by
    obtain ⟨-, w, hw, e⟩ := (mem1 y₀).mp hy1
    exact hny w hw e⟩
  have hle : Δ₁.card ≤ k := hk ▸ Finset.card_le_card hsub
  have hcΓ : Γ.card = k - Δ₁.card := by rw [hΓ, Finset.card_sdiff_of_subset hsub, hk]
  have h1pos : 0 < Δ₁.card := Finset.card_pos.mpr ⟨α, hα1⟩
  have hΓpos : 0 < Γ.card := Finset.card_pos.mpr ⟨y₀, hy₀Γ⟩
  have hpres1 : W ≤ presSubgroup Δ₁ := by
    intro w hw z
    rw [mem1, mem1]
    constructor
    · rintro ⟨hz, w', hw', rfl⟩
      exact ⟨(pres_iff hWpres hw _).mp hz, w * w', W.mul_mem hw hw', mul_smul _ _ _⟩
    · rintro ⟨hz, w', hw', e⟩
      exact ⟨(pres_iff hWpres hw z).mpr hz, w⁻¹ * w', W.mul_mem (W.inv_mem hw) hw', by
        rw [mul_smul, e, inv_smul_smul]⟩
  have hpresΓ : W ≤ presSubgroup Γ := by
    intro w hw z
    rw [hΓ, Finset.mem_sdiff, Finset.mem_sdiff, pres_iff hWpres hw z, pres_iff hpres1 hw z]
  have hsplit : ∀ z ∈ Δ, z ∈ Δ₁ ∨ z ∈ Γ := fun z hz => by
    by_cases h1 : z ∈ Δ₁
    · exact Or.inl h1
    · exact Or.inr (Finset.mem_sdiff.mpr ⟨hz, h1⟩)
  set K : Subgroup G := W ⊓ fixingSubgroup G (Γ : Set Ω) with hK
  have hKW : K ≤ W := inf_le_left
  have hKfix : ∀ c ∈ K, ∀ z ∈ Γ, c • z = z := fun c hc z hz =>
    (mem_fixingSubgroup_iff G).mp (Subgroup.mem_inf.mp hc).2 z hz
  have hconjU : ∀ h ∈ H, ∀ u ∈ U, h * u * h⁻¹ ∈ U := conj_mem_of_comm hQ.UW hQ.comm
  have hUK : U ⊔ K ≤ W := sup_le hQ.UW hKW
  have e1 : U.relIndex W = U.relIndex (U ⊔ K) * (U ⊔ K).relIndex W :=
    (Subgroup.relIndex_mul_relIndex U (U ⊔ K) W le_sup_left hUK).symm
  have e2 : U.relIndex (U ⊔ K) = (U ⊓ K).relIndex K := by
    rw [sup_comm, relIndex_sup_eq (fun b hb a ha => hconjU b (hWH (hKW hb)) a ha),
      Subgroup.inf_relIndex_right]
  have hadmB : Adm p Δ₁ K (U ⊓ K) := by
    refine ⟨inf_le_right, hQ.pg.to_le (hKW.trans hWH), hKW.trans hpres1, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact Subgroup.mem_inf.mpr ⟨hQ.comm a (hKW ha) b (hWH (hKW hb)),
        K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)⟩
    · intro a ha
      exact Subgroup.mem_inf.mpr ⟨hQ.pow a (hKW ha), K.pow_mem ha p⟩
    · intro c hc hfix
      refine Subgroup.mem_inf.mpr ⟨hQ.fix c (hKW hc) fun z hz => ?_, hc⟩
      rcases hsplit z hz with h1 | h2
      · exact hfix z h1
      · exact hKfix c hc z h2
  by_cases hKtr : ∀ x ∈ Δ₁, ∀ y ∈ Δ₁, ∃ c ∈ K, c • x = y
  · -- Case 2: `K` is transitive on `Δ₁`.
    have bB : (U ⊓ K).relIndex K ^ p ≤ p ^ Δ₁.card := hT _ (by omega) Δ₁ K (U ⊓ K) rfl hadmB
    set Wβ : Subgroup G := W ⊓ stabilizer G y₀ with hWβ
    have hWβW : Wβ ≤ W := inf_le_left
    have hcover : W ≤ Wβ ⊔ (U ⊔ K) := by
      intro w hw
      have hw' : g⁻¹ * w * g ∈ W := by
        have := hQ.norm g⁻¹ (H.inv_mem hgH) w hw
        simpa using this
      have hmem : (g⁻¹ * w * g) • α ∈ Δ₁ :=
        (mem1 _).mpr ⟨(pres_iff hWpres hw' α).mp hα, _, hw', rfl⟩
      obtain ⟨c₀, hc₀, e⟩ := hKtr α hα1 _ hmem
      have hc : g * c₀ * g⁻¹ ∈ U ⊔ K := by
        have h1 : g * c₀ * g⁻¹ * c₀⁻¹ ∈ U := by
          have := U.inv_mem (hQ.comm c₀ (hKW hc₀) g hgH)
          simpa [mul_assoc] using this
        have := Subgroup.mul_mem _ (Subgroup.mem_sup_left h1 : _ ∈ U ⊔ K)
          (Subgroup.mem_sup_right hc₀ : c₀ ∈ U ⊔ K)
        simpa using this
      have hcW : g * c₀ * g⁻¹ ∈ W := hUK hc
      have hstab : (g * c₀ * g⁻¹)⁻¹ * w ∈ Wβ := by
        refine Subgroup.mem_inf.mpr ⟨W.mul_mem (W.inv_mem hcW) hw, mem_stabilizer_iff.mpr ?_⟩
        have eg : (g * c₀ * g⁻¹)⁻¹ * w * g = g * (c₀⁻¹ * (g⁻¹ * w * g)) := by group
        rw [← hgα, ← mul_smul, eg, mul_smul, mul_smul, ← e, inv_smul_smul]
      have := Subgroup.mul_mem _ (Subgroup.mem_sup_right hc : _ ∈ Wβ ⊔ (U ⊔ K))
        (Subgroup.mem_sup_left hstab : _ ∈ Wβ ⊔ (U ⊔ K))
      rwa [mul_inv_cancel_left] at this
    have hWeq : Wβ ⊔ (U ⊔ K) = W := le_antisymm (sup_le hWβW hUK) hcover
    have hnB : ∀ b ∈ Wβ, ∀ a ∈ U ⊔ K, b * a * b⁻¹ ∈ U ⊔ K := by
      intro b hb a ha
      have h1 := hQ.comm b (hWβW hb) a (hWH (hUK ha))
      have := Subgroup.mul_mem _ (Subgroup.mem_sup_left h1 : _ ∈ U ⊔ K) ha
      simpa using this
    have e3 : (U ⊔ K).relIndex W = ((U ⊔ K) ⊓ Wβ).relIndex Wβ := by
      have := relIndex_sup_eq hnB
      rw [hWeq] at this
      rw [this, Subgroup.inf_relIndex_right]
    have hadmC : Adm p (Γ.erase y₀) Wβ ((U ⊔ K) ⊓ Wβ) := by
      refine ⟨inf_le_right, hQ.pg.to_le (hWβW.trans hWH), ?_, ?_, ?_, ?_⟩
      · intro w hw z
        have hw' := Subgroup.mem_inf.mp hw
        have hfix : w • y₀ = y₀ := mem_stabilizer_iff.mp hw'.2
        rw [Finset.mem_erase, Finset.mem_erase, pres_iff hpresΓ hw'.1 z]
        constructor
        · rintro ⟨hne, hz⟩
          exact ⟨fun e => hne ((smul_left_cancel_iff w).mp (e.trans hfix.symm)), hz⟩
        · rintro ⟨hne, hz⟩
          exact ⟨fun e => hne (by rw [e, hfix]), hz⟩
      · intro a ha b hb
        exact Subgroup.mem_inf.mpr
          ⟨Subgroup.mem_sup_left (hQ.comm a (hWβW ha) b (hWH (hWβW hb))),
            Wβ.mul_mem (Wβ.mul_mem (Wβ.mul_mem ha hb) (Wβ.inv_mem ha)) (Wβ.inv_mem hb)⟩
      · intro a ha
        exact Subgroup.mem_inf.mpr ⟨Subgroup.mem_sup_left (hQ.pow a (hWβW ha)), Wβ.pow_mem ha p⟩
      · intro w hw hfix
        refine Subgroup.mem_inf.mpr ⟨Subgroup.mem_sup_right (Subgroup.mem_inf.mpr
          ⟨hWβW hw, (mem_fixingSubgroup_iff G).mpr fun z hz => ?_⟩), hw⟩
        by_cases hzy : z = y₀
        · rw [hzy]
          exact mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hw).2
        · exact hfix z (Finset.mem_erase.mpr ⟨hzy, hz⟩)
    have hcardC : (Γ.erase y₀).card = Γ.card - 1 := Finset.card_erase_of_mem hy₀Γ
    have bC : ((U ⊔ K) ⊓ Wβ).relIndex Wβ ^ p ≤ p ^ (Γ.card - 1) :=
      hT _ (by omega) _ _ _ hcardC hadmC
    have hk1 : U.relIndex W ^ p ≤ p ^ (k - 1) := by
      calc U.relIndex W ^ p = (U ⊓ K).relIndex K ^ p * ((U ⊔ K) ⊓ Wβ).relIndex Wβ ^ p := by
            rw [e1, e2, e3, mul_pow]
        _ ≤ p ^ Δ₁.card * p ^ (Γ.card - 1) := Nat.mul_le_mul bB bC
        _ = p ^ (k - 1) := by rw [← pow_add]; congr 1; omega
    have hdvd : p ∣ k := by
      have horb : orbit H α = (Δ : Set Ω) := by
        ext z
        constructor
        · rintro ⟨h, rfl⟩
          exact (pres_iff hQ.pres h.2 α).mp hα
        · intro hz
          obtain ⟨h, hh, e⟩ := hQ.trans α hα z hz
          exact ⟨⟨h, hh⟩, e⟩
      have : Finite (orbit H α) := by rw [horb]; infer_instance
      obtain ⟨n, hn⟩ := hQ.pg.card_orbit α
      rw [horb, Nat.card_coe_set_eq, Set.ncard_coe_finset, hk] at hn
      rcases n with _ | n
      · rw [pow_zero] at hn
        omega
      · rw [hn, pow_succ]
        exact dvd_mul_left _ _
    obtain ⟨d, hd⟩ := (hQ.pg.to_le hWH).index (U.subgroupOf W)
    have hd' : U.relIndex W = p ^ d := hd
    rw [hd', ← pow_mul] at hk1
    have h2 : d * p ≤ k - 1 := (Nat.pow_le_pow_iff_right hp.one_lt).mp hk1
    obtain ⟨k', rfl⟩ := hdvd
    have h3 : d * p < k' * p := by
      have : k' * p = p * k' := mul_comm _ _
      omega
    have h4 : d + 1 ≤ k' := Nat.lt_of_mul_lt_mul_right h3
    rw [hd', ← pow_succ', ← pow_mul]
    apply Nat.pow_le_pow_right hp.pos
    calc (d + 1) * p ≤ k' * p := Nat.mul_le_mul_right p h4
      _ = p * k' := mul_comm _ _
  · -- Case 1: `K` is not transitive on `Δ₁`.
    push Not at hKtr
    obtain ⟨x, hx, y, hy, hxy⟩ := hKtr
    have hadmA : Adm p Γ W (U ⊔ K) := by
      refine ⟨hUK, hQ.pg.to_le hWH, hpresΓ, ?_, ?_, ?_⟩
      · exact fun a ha b hb => Subgroup.mem_sup_left (hQ.comm a ha b (hWH hb))
      · exact fun a ha => Subgroup.mem_sup_left (hQ.pow a ha)
      · intro w hw hfix
        exact Subgroup.mem_sup_right (Subgroup.mem_inf.mpr
          ⟨hw, (mem_fixingSubgroup_iff G).mpr fun z hz => hfix z hz⟩)
    have bA : (U ⊔ K).relIndex W ^ p ≤ p ^ Γ.card := hT _ (by omega) Γ W (U ⊔ K) rfl hadmA
    set S : Subgroup G := H ⊓ presSubgroup Δ₁ with hS
    have hSH : S ≤ H := inf_le_left
    have hWS : W ≤ S := le_inf hWH hpres1
    have hSΓ : S ≤ presSubgroup Γ := by
      intro s hs z
      have hs' := Subgroup.mem_inf.mp hs
      rw [hΓ, Finset.mem_sdiff, Finset.mem_sdiff, pres_iff hQ.pres hs'.1 z,
        mem_presSubgroup.mp hs'.2 z]
    have hKnorm : ∀ s ∈ S, ∀ c ∈ K, s * c * s⁻¹ ∈ K := by
      intro s hs c hc
      refine Subgroup.mem_inf.mpr ⟨hQ.norm s (hSH hs) c (hKW hc),
        (mem_fixingSubgroup_iff G).mpr fun z hz => ?_⟩
      have hz' : s⁻¹ • z ∈ Γ := (pres_iff hSΓ (S.inv_mem hs) z).mp hz
      rw [mul_smul, mul_smul, hKfix c hc _ hz', smul_inv_smul]
    have hQ1 : QTriple p Δ₁ S K (U ⊓ K) := by
      refine ⟨hQ.pg.to_le hSH, inf_le_right, ?_, inf_le_right, hKW.trans hWS, hKnorm, ?_, ?_, ?_,
        ⟨x, hx, y, hy, hxy⟩⟩
      · intro a ha b hb
        obtain ⟨-, w₁, hw₁, rfl⟩ := (mem1 a).mp ha
        obtain ⟨-, w₂, hw₂, rfl⟩ := (mem1 b).mp hb
        exact ⟨w₂ * w₁⁻¹, hWS (W.mul_mem hw₂ (W.inv_mem hw₁)), by rw [mul_smul, inv_smul_smul]⟩
      · intro c hc s hs
        refine Subgroup.mem_inf.mpr ⟨hQ.comm c (hKW hc) s (hSH hs), ?_⟩
        have := K.mul_mem hc (hKnorm s hs _ (K.inv_mem hc))
        simpa [mul_assoc] using this
      · intro c hc
        exact Subgroup.mem_inf.mpr ⟨hQ.pow c (hKW hc), K.pow_mem hc p⟩
      · exact hadmB.fix
    have bQ := hQi Δ₁.card (by omega) Δ₁ S K (U ⊓ K) rfl hQ1
    calc (p * U.relIndex W) ^ p = (p * (U ⊓ K).relIndex K) ^ p * (U ⊔ K).relIndex W ^ p := by
          rw [e1, e2, ← mul_assoc, mul_pow]
      _ ≤ p ^ Δ₁.card * p ^ Γ.card := Nat.mul_le_mul bQ bA
      _ = p ^ k := by rw [← pow_add]; congr 1; omega

lemma T_intrans [Finite G] [Fact p.Prime] (k : ℕ) (hT : ∀ j < k, TT G Ω p j)
    (Δ : Finset Ω) (H N : Subgroup G) (hk : Δ.card = k) (hA : Adm p Δ H N)
    (x y : Ω) (hx : x ∈ Δ) (hy : y ∈ Δ) (hxy : ∀ h ∈ H, h • x ≠ y) :
    N.relIndex H ^ p ≤ p ^ k := by
  classical
  obtain ⟨Δ₁, mem1⟩ : ∃ Δ₁ : Finset Ω, ∀ z, z ∈ Δ₁ ↔ z ∈ Δ ∧ ∃ h ∈ H, h • x = z :=
    ⟨Δ.filter (fun z => ∃ h ∈ H, h • x = z), fun z => Finset.mem_filter⟩
  have hsub : Δ₁ ⊆ Δ := fun z hz => ((mem1 z).mp hz).1
  have hx1 : x ∈ Δ₁ := (mem1 x).mpr ⟨hx, 1, one_mem _, one_smul _ _⟩
  have hy2 : y ∈ Δ \ Δ₁ := Finset.mem_sdiff.mpr ⟨hy, fun hy1 => by
    obtain ⟨-, h, hh, e⟩ := (mem1 y).mp hy1
    exact hxy h hh e⟩
  have hc : (Δ \ Δ₁).card = k - Δ₁.card := by rw [Finset.card_sdiff_of_subset hsub, hk]
  have hle : Δ₁.card ≤ k := hk ▸ Finset.card_le_card hsub
  have h1pos : 0 < Δ₁.card := Finset.card_pos.mpr ⟨x, hx1⟩
  have h2pos : 0 < (Δ \ Δ₁).card := Finset.card_pos.mpr ⟨y, hy2⟩
  have hpres1 : H ≤ presSubgroup Δ₁ := by
    intro h hh z
    rw [mem1, mem1]
    constructor
    · rintro ⟨hz, g, hg, rfl⟩
      exact ⟨(pres_iff hA.pres hh _).mp hz, h * g, H.mul_mem hh hg, mul_smul _ _ _⟩
    · rintro ⟨hz, g, hg, e⟩
      exact ⟨(pres_iff hA.pres hh z).mpr hz, h⁻¹ * g, H.mul_mem (H.inv_mem hh) hg, by
        rw [mul_smul, e, inv_smul_smul]⟩
  have hpres2 : H ≤ presSubgroup (Δ \ Δ₁) := by
    intro h hh z
    rw [Finset.mem_sdiff, Finset.mem_sdiff, pres_iff hA.pres hh z, pres_iff hpres1 hh z]
  set K : Subgroup G := H ⊓ fixingSubgroup G (Δ₁ : Set Ω) with hK
  have hKH : K ≤ H := inf_le_left
  have hconj : ∀ b ∈ H, ∀ a ∈ N, b * a * b⁻¹ ∈ N := conj_mem_of_comm hA.le hA.comm
  have e1 : N.relIndex H = N.relIndex (N ⊔ K) * (N ⊔ K).relIndex H :=
    (Subgroup.relIndex_mul_relIndex N (N ⊔ K) H le_sup_left (sup_le hA.le hKH)).symm
  have e2 : N.relIndex (N ⊔ K) = (N ⊓ K).relIndex K := by
    rw [sup_comm, relIndex_sup_eq (fun b hb a ha => hconj b (hKH hb) a ha),
      Subgroup.inf_relIndex_right]
  have b1 : (N ⊔ K).relIndex H ^ p ≤ p ^ Δ₁.card := by
    refine hT _ (by omega) Δ₁ H (N ⊔ K) rfl ⟨sup_le hA.le hKH, hA.pg, hpres1, ?_, ?_, ?_⟩
    · exact fun a ha b hb => Subgroup.mem_sup_left (hA.comm a ha b hb)
    · exact fun a ha => Subgroup.mem_sup_left (hA.pow a ha)
    · intro h hh hfix
      exact Subgroup.mem_sup_right (Subgroup.mem_inf.mpr
        ⟨hh, (mem_fixingSubgroup_iff G).mpr fun z hz => hfix z hz⟩)
  have b2 : (N ⊓ K).relIndex K ^ p ≤ p ^ (Δ \ Δ₁).card := by
    refine hT _ (by omega) (Δ \ Δ₁) K (N ⊓ K) rfl
      ⟨inf_le_right, hA.pg.to_le hKH, hKH.trans hpres2, ?_, ?_, ?_⟩
    · intro a ha b hb
      exact Subgroup.mem_inf.mpr ⟨hA.comm a (hKH ha) b (hKH hb),
        K.mul_mem (K.mul_mem (K.mul_mem ha hb) (K.inv_mem ha)) (K.inv_mem hb)⟩
    · intro a ha
      exact Subgroup.mem_inf.mpr ⟨hA.pow a (hKH ha), K.pow_mem ha p⟩
    · intro h hh hfix
      refine Subgroup.mem_inf.mpr ⟨hA.fix h (hKH hh) fun z hz => ?_, hh⟩
      by_cases hz1 : z ∈ Δ₁
      · exact (mem_fixingSubgroup_iff G).mp (Subgroup.mem_inf.mp hh).2 z hz1
      · exact hfix z (Finset.mem_sdiff.mpr ⟨hz, hz1⟩)
  calc N.relIndex H ^ p = (N ⊓ K).relIndex K ^ p * (N ⊔ K).relIndex H ^ p := by
        rw [e1, e2, mul_pow]
    _ ≤ p ^ (Δ \ Δ₁).card * p ^ Δ₁.card := Nat.mul_le_mul b2 b1
    _ = p ^ k := by rw [← pow_add]; congr 1; omega

lemma T_trans [Finite G] [Fact p.Prime] (k : ℕ) (hT : ∀ j < k, TT G Ω p j) (hQk : QQ G Ω p k)
    (Δ : Finset Ω) (H N : Subgroup G) (hk : Δ.card = k) (hA : Adm p Δ H N)
    (α : Ω) (hα : α ∈ Δ) (htr : ∀ x ∈ Δ, ∀ y ∈ Δ, ∃ h ∈ H, h • x = y) :
    N.relIndex H ^ p ≤ p ^ k := by
  classical
  have hp := (Fact.out : p.Prime)
  set Hα : Subgroup G := H ⊓ stabilizer G α with hHα
  have hHαH : Hα ≤ H := inf_le_left
  have hconj : ∀ b ∈ H, ∀ a ∈ N, b * a * b⁻¹ ∈ N := conj_mem_of_comm hA.le hA.comm
  have hk1 : 1 ≤ k := hk ▸ Finset.card_pos.mpr ⟨α, hα⟩
  by_cases hL : Hα ⊔ N = H
  · have e : N.relIndex H = (N ⊓ Hα).relIndex Hα := by
      have := relIndex_sup_eq (A := N) (B := Hα) (fun b hb a ha => hconj b (hHαH hb) a ha)
      rw [hL] at this
      rw [this, Subgroup.inf_relIndex_right]
    have hcard : (Δ.erase α).card = k - 1 := by rw [Finset.card_erase_of_mem hα, hk]
    have hadm : Adm p (Δ.erase α) Hα (N ⊓ Hα) := by
      refine ⟨inf_le_right, hA.pg.to_le hHαH, ?_, ?_, ?_, ?_⟩
      · intro h hh z
        have hh' := Subgroup.mem_inf.mp hh
        have hfixα : h • α = α := mem_stabilizer_iff.mp hh'.2
        rw [Finset.mem_erase, Finset.mem_erase, pres_iff hA.pres hh'.1 z]
        constructor
        · rintro ⟨hne, hz⟩
          exact ⟨fun e => hne ((smul_left_cancel_iff h).mp (e.trans hfixα.symm)), hz⟩
        · rintro ⟨hne, hz⟩
          exact ⟨fun e => hne (by rw [e, hfixα]), hz⟩
      · intro a ha b hb
        exact Subgroup.mem_inf.mpr ⟨hA.comm a (hHαH ha) b (hHαH hb),
          Hα.mul_mem (Hα.mul_mem (Hα.mul_mem ha hb) (Hα.inv_mem ha)) (Hα.inv_mem hb)⟩
      · intro a ha
        exact Subgroup.mem_inf.mpr ⟨hA.pow a (hHαH ha), Hα.pow_mem ha p⟩
      · intro h hh hfix
        refine Subgroup.mem_inf.mpr ⟨hA.fix h (hHαH hh) fun z hz => ?_, hh⟩
        by_cases hzα : z = α
        · rw [hzα]
          exact mem_stabilizer_iff.mp (Subgroup.mem_inf.mp hh).2
        · exact hfix z (Finset.mem_erase.mpr ⟨hzα, hz⟩)
    calc N.relIndex H ^ p = (N ⊓ Hα).relIndex Hα ^ p := by rw [e]
      _ ≤ p ^ (k - 1) := hT (k - 1) (by omega) _ _ _ hcard hadm
      _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos (by omega)
  · obtain ⟨M, hLM, hMH, hMidx⟩ := exists_relIndex_eq_p p hA.pg (sup_le hHαH hA.le) hL
    have hNM : N ≤ M := le_sup_right.trans hLM
    have hHαM : Hα ≤ M := le_sup_left.trans hLM
    have hMH' : M ≠ H := by
      intro e
      rw [e, Subgroup.relIndex_self] at hMidx
      exact hp.one_lt.ne hMidx
    obtain ⟨g, hgH, hgM⟩ : ∃ g ∈ H, g ∉ M := by
      by_contra hcon
      push Not at hcon
      exact hMH' (le_antisymm hMH hcon)
    have hQT : QTriple p Δ H M N := by
      refine ⟨hA.pg, hA.pres, htr, hNM, hMH, ?_, fun w hw h hh => hA.comm w (hMH hw) h hh,
        fun w hw => hA.pow w (hMH hw), fun w hw hfix => hA.fix w (hMH hw) hfix,
        ⟨α, hα, g • α, (pres_iff hA.pres hgH α).mp hα, ?_⟩⟩
      · intro h hh w hw
        have := M.mul_mem (hNM (hA.comm h hh w (hMH hw))) hw
        simpa using this
      · intro w hw e
        apply hgM
        have hs : w⁻¹ * g ∈ Hα := Subgroup.mem_inf.mpr
          ⟨H.mul_mem (H.inv_mem (hMH hw)) hgH,
            mem_stabilizer_iff.mpr (by rw [mul_smul, ← e, inv_smul_smul])⟩
        have := M.mul_mem hw (hHαM hs)
        simpa using this
    have hq := hQk Δ H M N hk hQT
    rw [← Subgroup.relIndex_mul_relIndex N M H hNM hMH, hMidx, mul_comm]
    exact hq

lemma T_step [Finite G] [Fact p.Prime] (k : ℕ) (hT : ∀ j < k, TT G Ω p j) (hQk : QQ G Ω p k) :
    TT G Ω p k := by
  intro Δ H N hk hA
  classical
  by_cases hΔ : Δ = ∅
  · have hHN : H ≤ N := fun h hh => hA.fix h hh (by simp [hΔ])
    rw [Subgroup.relIndex_eq_one.mpr hHN, one_pow]
    exact Nat.one_le_pow _ _ (Fact.out : p.Prime).pos
  by_cases htr : ∀ x ∈ Δ, ∀ y ∈ Δ, ∃ h ∈ H, h • x = y
  · obtain ⟨α, hα⟩ := Finset.nonempty_iff_ne_empty.mpr hΔ
    exact T_trans p k hT hQk Δ H N hk hA α hα htr
  · push Not at htr
    obtain ⟨x, hx, y, hy, hxy⟩ := htr
    exact T_intrans p k hT Δ H N hk hA x y hx hy hxy

theorem TT_all [Finite G] [Fact p.Prime] (k : ℕ) : TT G Ω p k ∧ QQ G Ω p k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    have hQ : QQ G Ω p k := Q_step p k (fun j hj => (ih j hj).1) (fun j hj => (ih j hj).2)
    exact ⟨T_step p k (fun j hj => (ih j hj).1) hQ, hQ⟩

end General

end KP

/-- The sectional bound of `card_elemAbelian_section_le`, with no Kovács–Praeger hypothesis:
an elementary abelian `p`-subgroup of a section `B/K` of `S_h` has order at most `p^(h/2)`. -/
theorem card_elemAbelian_section_le_noKP {h : ℕ}
    (B : Subgroup (Equiv.Perm (Fin h))) (K : Subgroup B) [K.Normal] (p : ℕ) (hp : p.Prime)
    (E : Subgroup (B ⧸ K)) (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hexp : ∀ a ∈ E, a ^ p = 1) :
    (Nat.card E : ℝ) ≤ (p : ℝ) ^ ((h : ℝ) / 2) := by
  have hpf : Fact p.Prime := ⟨hp⟩
  have hEp : IsPGroup p E := fun g => ⟨1, Subtype.ext (by simp [hexp _ g.2])⟩
  set π : B →* B ⧸ K := QuotientGroup.mk' K
  set ρ : E.comap π →* E := π.subgroupComap E
  have hρ : Function.Surjective ρ := π.subgroupComap_surjective E (QuotientGroup.mk'_surjective K)
  obtain ⟨S⟩ : Nonempty (Sylow p (E.comap π)) := inferInstance
  have hT : (⊤ : Subgroup E) = (S : Subgroup (E.comap π)).map ρ :=
    (S.mapSurjective hρ).maximal_isPGroup.eq_of_ge (hEp.to_subgroup ⊤) le_top
  set f : (S : Subgroup (E.comap π)) →* E := ρ.comp (S : Subgroup (E.comap π)).subtype
  have hf : Function.Surjective f := by
    intro e
    have he : e ∈ (S : Subgroup (E.comap π)).map ρ := hT ▸ Subgroup.mem_top e
    obtain ⟨x, hx, rfl⟩ := Subgroup.mem_map.mp he
    exact ⟨⟨x, hx⟩, rfl⟩
  set ι : (S : Subgroup (E.comap π)) →* Equiv.Perm (Fin h) :=
    (B.subtype.comp (E.comap π).subtype).comp (S : Subgroup (E.comap π)).subtype
  have hι : Function.Injective ι :=
    (B.subtype_injective.comp (E.comap π).subtype_injective).comp
      (S : Subgroup (E.comap π)).subtype_injective
  let _ : MulAction (S : Subgroup (E.comap π)) (Fin h) := MulAction.compHom (Fin h) ι
  have hadm : KP.Adm p (Finset.univ : Finset (Fin h)) ⊤ f.ker := by
    refine ⟨le_top, S.isPGroup.to_subgroup ⊤, fun g _ => KP.mem_presSubgroup.mpr fun x => by simp,
      ?_, ?_, ?_⟩
    · intro a _ b _
      have hab : f a * f b = f b * f a := Subtype.ext (hcomm _ (f a).2 _ (f b).2)
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_mul, map_inv, map_inv, hab]
      group
    · intro a _
      rw [MonoidHom.mem_ker, map_pow]
      exact Subtype.ext (by simp [hexp _ (f a).2])
    · intro g _ hfix
      have h1 : ι g = 1 := Equiv.ext fun x => hfix x (Finset.mem_univ x)
      have h2 : g = 1 := hι (h1.trans (map_one ι).symm)
      rw [h2]
      exact one_mem _
  have hTT := (KP.TT_all (G := (S : Subgroup (E.comap π))) (Ω := Fin h) p h).1
    Finset.univ ⊤ f.ker (by simp) hadm
  rw [Subgroup.relIndex_top_right, Subgroup.index_ker, MonoidHom.range_eq_top.mpr hf,
    Subgroup.card_top] at hTT
  have hpos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have h1 : (Nat.card E : ℝ) ≤ (p : ℝ) ^ ((h : ℝ) / p) := by
    have hc : (Nat.card E : ℝ) ^ p ≤ (p : ℝ) ^ h := by exact_mod_cast hTT
    have := Real.rpow_le_rpow (by positivity) hc (by positivity : (0 : ℝ) ≤ (p : ℝ)⁻¹)
    rwa [Real.pow_rpow_inv_natCast (by positivity) hp.ne_zero, ← Real.rpow_natCast,
      ← Real.rpow_mul hpos.le, ← div_eq_mul_inv] at this
  have h4 : (p : ℝ) ^ ((h : ℝ) / p) ≤ (p : ℝ) ^ ((h : ℝ) / 2) := by
    apply Real.rpow_le_rpow_of_exponent_le
    · exact_mod_cast hp.one_lt.le
    · apply div_le_div_of_nonneg_left (by positivity) (by norm_num)
      exact_mod_cast hp.two_le
  exact h1.trans h4

end Erdos1162b
