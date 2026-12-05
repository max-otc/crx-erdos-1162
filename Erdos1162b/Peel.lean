import Erdos1162b.HomCount
import Erdos1162b.Section
import Erdos1162b.KP
import Erdos1162b.Goursat
import Erdos1162b.Embed

/-! Block-by-block count: the factors with index `≥ s` are added one at a time (Goursat + Hom
bound); the factors with index `< s` are counted by `f` of their total degree. -/

namespace Erdos1162b

/-- Cost of adding one block of degree `h` to a solvable group of order `≤ 2^X`. -/
noncomputable def blockCost (h : ℕ) (X : ℝ) : ℝ :=
  (4 : ℝ) ^ h.factorial * ((⌊X⌋₊ + 1 : ℕ) : ℝ) ^ Nat.log 2 h.factorial *
    (h.factorial : ℝ) ^ Nat.log 2 h.factorial * (2 : ℝ) ^ (X * h / 2)

/-- Peel the last factor off a finite product of groups. -/
def piSnocMulEquiv {t : ℕ} (M : Fin (t + 1) → Type) [∀ i, Group (M i)] :
    ((i : Fin (t + 1)) → M i) ≃* ((i : Fin t) → M (Fin.castSucc i)) × M (Fin.last t) where
  toFun x := (fun i => x (Fin.castSucc i), x (Fin.last t))
  invFun y := Fin.snoc y.1 y.2
  left_inv x := Fin.snoc_init_self x
  right_inv _ := Prod.ext (funext fun i => Fin.snoc_castSucc _ _ i) (Fin.snoc_last _ _)
  map_mul' _ _ := rfl

/-- A group isomorphism does not decrease the count of small solvable subgroups. -/
lemma card_solvSub_le_of_mulEquiv {M N : Type} [Group M] [Group N] [Finite N] (e : M ≃* N)
    (X : ℝ) :
    Nat.card {H : Subgroup M // Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ X} ≤
      Nat.card {H : Subgroup N // Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ X} := by
  refine Nat.card_le_card_of_injective
    (fun H => ⟨H.1.map (e : M →* N), ?_⟩) ?_
  · obtain ⟨H, hs, hc⟩ := H
    refine ⟨Group.isSolvable_of_surjective
      (MonoidHom.subgroupMap_surjective (e : M →* N) H), ?_⟩
    rwa [Subgroup.card_map_of_injective e.injective]
  · intro H K hHK
    exact Subtype.ext (Subgroup.map_injective e.injective (congrArg Subtype.val hHK))

lemma log_card_le_floor {n : ℕ} (hn : n ≠ 0) {X : ℝ} (h : (n : ℝ) ≤ 2 ^ X) :
    Nat.log 2 n ≤ ⌊X⌋₊ := by
  apply Nat.le_floor
  have h1 : ((2 ^ Nat.log 2 n : ℕ) : ℝ) ≤ n := by exact_mod_cast Nat.pow_log_le_self 2 hn
  have h2 : (2 : ℝ) ^ ((Nat.log 2 n : ℕ) : ℝ) ≤ 2 ^ X := by
    rw [Real.rpow_natCast]; push_cast at h1; linarith
  exact (Real.rpow_le_rpow_left_iff (by norm_num)).1 h2

/-- Section bound (Kovács–Praeger form, proved in `KP.lean`) for a section `B/K` with `B ≤ G' ≤ S_h`. -/
lemma card_elemAbelian_sub_section_le {h : ℕ}
    (G' : Subgroup (Equiv.Perm (Fin h))) (B : Subgroup G') (K : Subgroup B) [K.Normal]
    (p : ℕ) (hp : p.Prime) (E : Subgroup (B ⧸ K)) (hcomm : ∀ a ∈ E, ∀ b ∈ E, a * b = b * a)
    (hexp : ∀ a ∈ E, a ^ p = 1) :
    (Nat.card E : ℝ) ≤ (p : ℝ) ^ ((h : ℝ) / 2) := by
  let e : B ≃* B.map G'.subtype := B.equivMapOfInjective G'.subtype G'.subtype_injective
  let K' : Subgroup (B.map G'.subtype) := K.map (e : B →* B.map G'.subtype)
  have : K'.Normal := Subgroup.Normal.map inferInstance _ e.surjective
  let φ : (B ⧸ K) ≃* (B.map G'.subtype ⧸ K') := QuotientGroup.congr K K' e rfl
  have := card_elemAbelian_section_le_noKP (B.map G'.subtype) K' p hp
    (E.map (φ : B ⧸ K →* B.map G'.subtype ⧸ K')) ?_ ?_
  · rwa [Subgroup.card_map_of_injective (f := (φ : B ⧸ K →* B.map G'.subtype ⧸ K')) φ.injective] at this
  · rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    rw [← map_mul, ← map_mul, hcomm a ha b hb]
  · rintro _ ⟨a, ha, rfl⟩
    rw [← map_pow, hexp a ha, map_one]

/-- Hom count into a section of `G' ≤ S_h`, from a solvable group of order `≤ 2^X`. -/
lemma card_hom_section_le {A : Type} [Group A] [Finite A]
    (X : ℝ) (P : Subgroup A) (hPs : Group.IsSolvable P) (hP : (Nat.card P : ℝ) ≤ 2 ^ X)
    {h : ℕ} (G' : Subgroup (Equiv.Perm (Fin h))) (B : Subgroup G') (K : Subgroup B)
    [K.Normal] :
    (Nat.card (P →* B ⧸ K) : ℝ) ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) ^ Nat.log 2 h.factorial *
        (h.factorial : ℝ) ^ Nat.log 2 h.factorial * (2 : ℝ) ^ (X * h / 2) := by
  have hc : (0 : ℝ) ≤ (h : ℝ) / 2 := by positivity
  have H := card_hom_le_of_isSolvable (P := P) (Q := B ⧸ K) ((h : ℝ) / 2) hc
    (fun p hp E hcomm hexp => card_elemAbelian_sub_section_le G' B K p hp E hcomm hexp)
  have hQpos : 0 < Nat.card (B ⧸ K) := Nat.card_pos
  have hQ : Nat.card (B ⧸ K) ≤ h.factorial := by
    calc Nat.card (B ⧸ K) ≤ Nat.card B :=
          Nat.card_le_card_of_surjective _ QuotientGroup.mk_surjective
      _ ≤ Nat.card G' := Subgroup.card_le_card_group B
      _ ≤ Nat.card (Equiv.Perm (Fin h)) := Subgroup.card_le_card_group G'
      _ = h.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hb : Nat.log 2 (Nat.card (B ⧸ K)) ≤ Nat.log 2 h.factorial := Nat.log_mono_right hQ
  have hPpos : 0 < Nat.card P := Nat.card_pos
  have hlogP : Nat.log 2 (Nat.card P) ≤ ⌊X⌋₊ := log_card_le_floor hPpos.ne' hP
  have h1 : ((Nat.log 2 (Nat.card P) + 1 : ℕ) : ℝ) ^ Nat.log 2 (Nat.card (B ⧸ K)) ≤
      ((⌊X⌋₊ + 1 : ℕ) : ℝ) ^ Nat.log 2 h.factorial := by
    calc _ ≤ ((⌊X⌋₊ + 1 : ℕ) : ℝ) ^ Nat.log 2 (Nat.card (B ⧸ K)) := by
          gcongr
      _ ≤ _ := pow_le_pow_right₀ (by norm_cast; omega) hb
  have h2 : (Nat.card (B ⧸ K) : ℝ) ^ Nat.log 2 (Nat.card (B ⧸ K)) ≤
      (h.factorial : ℝ) ^ Nat.log 2 h.factorial := by
    calc _ ≤ (Nat.card (B ⧸ K) : ℝ) ^ Nat.log 2 h.factorial :=
          pow_le_pow_right₀ (by exact_mod_cast hQpos) hb
      _ ≤ _ := by gcongr
  have h3 : (Nat.card P : ℝ) ^ ((h : ℝ) / 2) ≤ (2 : ℝ) ^ (X * h / 2) := by
    calc _ ≤ ((2 : ℝ) ^ X) ^ ((h : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hP hc
      _ = _ := by rw [← Real.rpow_mul (by norm_num)]; ring_nf
  calc _ ≤ _ := H
    _ ≤ _ := by gcongr

/-- One block step: subgroups of `A × G'` against subgroups of `A`. -/
lemma card_solvable_subgroups_prod_le (X : ℝ)
    {A : Type} [Group A] [Finite A] {h : ℕ} (G' : Subgroup (Equiv.Perm (Fin h))) :
    (Nat.card {H : Subgroup (A × G') // Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ X} : ℝ) ≤
      (Nat.card {P : Subgroup A // Group.IsSolvable P ∧ (Nat.card P : ℝ) ≤ 2 ^ X} : ℝ) *
        blockCost h X := by
  classical
  set Bnd : ℝ := ((⌊X⌋₊ + 1 : ℕ) : ℝ) ^ Nat.log 2 h.factorial *
    (h.factorial : ℝ) ^ Nat.log 2 h.factorial * (2 : ℝ) ^ (X * h / 2) with hBnd
  have hBnd0 : 0 ≤ Bnd := by positivity
  let S := {H : Subgroup (A × G') // Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ X}
  let T := {P : Subgroup A // Group.IsSolvable P ∧ (Nat.card P : ℝ) ≤ 2 ^ X}
  let g : S → T := fun H => ⟨H.1.map (MonoidHom.fst A G'), by
    obtain ⟨H, hs, hc⟩ := H
    refine ⟨Group.isSolvable_of_surjective
      (MonoidHom.subgroupMap_surjective (MonoidHom.fst A G') H), ?_⟩
    have : Nat.card (H.map (MonoidHom.fst A G')) ≤ Nat.card H :=
      Nat.card_le_card_of_surjective _ (MonoidHom.subgroupMap_surjective _ H)
    exact le_trans (by exact_mod_cast this) hc⟩
  have hfib : ∀ P : T, Nat.card {x : S // g x = P} ≤ 4 ^ Nat.card G' * ⌊Bnd⌋₊ := by
    intro P
    have hG := card_subgroups_prod_fst_le (G := G') P.1 ⌊Bnd⌋₊
      (fun B K _ => Nat.le_floor (card_hom_section_le X P.1 P.2.1 P.2.2 G' B K))
    refine le_trans (Nat.card_le_card_of_injective
      (fun x => (⟨x.1.1, congrArg Subtype.val x.2⟩ :
        {H : Subgroup (A × G') // H.map (MonoidHom.fst A G') = P.1})) ?_) hG
    intro x y hxy
    have hv := congrArg Subtype.val hxy
    exact Subtype.ext (Subtype.ext hv)
  have hcount : Nat.card S ≤ Nat.card T * (4 ^ Nat.card G' * ⌊Bnd⌋₊) := by
    have : Fintype T := Fintype.ofFinite T
    rw [← Nat.card_congr (Equiv.sigmaFiberEquiv g), Nat.card_sigma]
    calc ∑ P, Nat.card {x // g x = P} ≤ ∑ _P : T, 4 ^ Nat.card G' * ⌊Bnd⌋₊ :=
          Finset.sum_le_sum fun P _ => hfib P
      _ = _ := by rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, ← Nat.card_eq_fintype_card]
  have hG' : Nat.card G' ≤ h.factorial := by
    calc Nat.card G' ≤ Nat.card (Equiv.Perm (Fin h)) := Subgroup.card_le_card_group G'
      _ = h.factorial := by rw [Nat.card_perm, Nat.card_eq_fintype_card, Fintype.card_fin]
  have hstep : (4 : ℝ) ^ Nat.card G' * (⌊Bnd⌋₊ : ℝ) ≤ blockCost h X := by
    calc (4 : ℝ) ^ Nat.card G' * (⌊Bnd⌋₊ : ℝ) ≤ (4 : ℝ) ^ h.factorial * Bnd := by
          gcongr
          · norm_num
          · exact Nat.floor_le hBnd0
      _ = blockCost h X := by rw [hBnd, blockCost]; ring
  calc (Nat.card S : ℝ) ≤ (Nat.card T : ℝ) * ((4 : ℝ) ^ Nat.card G' * (⌊Bnd⌋₊ : ℝ)) := by
        exact_mod_cast hcount
    _ ≤ (Nat.card T : ℝ) * blockCost h X := by gcongr

lemma blockCost_nonneg (h : ℕ) (X : ℝ) : 0 ≤ blockCost h X := by
  unfold blockCost; positivity

theorem card_solvable_subgroups_pi_le (X : ℝ) (hX : 0 ≤ X)
    (s t : ℕ) (hst : s ≤ t) (d : Fin t → ℕ) (G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i)))) :
    (Nat.card {H : Subgroup ((i : Fin t) → G i) // Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ X} : ℝ) ≤
      (f (∑ i : Fin t with i.val < s, d i) : ℝ) *
        ∏ i : Fin t with s ≤ i.val, blockCost (d i) X := by
  revert d G
  induction t, hst using Nat.le_induction with
  | base =>
    intro d G
    have hsum : (∑ i : Fin s with i.val < s, d i) = ∑ i, d i := by
      rw [Finset.filter_true_of_mem (fun i _ => i.isLt)]
    have hprod : (∏ i : Fin s with s ≤ i.val, blockCost (d i) X) = 1 := by
      rw [Finset.filter_false_of_mem (fun i _ => by have := i.isLt; omega), Finset.prod_empty]
    rw [hsum, hprod, mul_one]
    exact_mod_cast (Finite.card_subtype_le _).trans (card_subgroup_pi_le_f d G)
  | succ t hst ih =>
    intro d G
    have h1 := card_solvSub_le_of_mulEquiv (piSnocMulEquiv (fun i => G i)) X
    have h2 := card_solvable_subgroups_prod_le X
      (A := (i : Fin t) → G (Fin.castSucc i)) (G (Fin.last t))
    have h3 := ih (fun i => d (Fin.castSucc i)) (fun i => G (Fin.castSucc i))
    have hsum : (∑ i : Fin (t + 1) with i.val < s, d i) =
        ∑ i : Fin t with i.val < s, d (Fin.castSucc i) := by
      rw [Finset.sum_filter, Finset.sum_filter, Fin.sum_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ite_eq_right (by omega), add_zero]
    have hprod : (∏ i : Fin (t + 1) with s ≤ i.val, blockCost (d i) X) =
        (∏ i : Fin t with s ≤ i.val, blockCost (d (Fin.castSucc i)) X) *
          blockCost (d (Fin.last t)) X := by
      rw [Finset.prod_filter, Finset.prod_filter, Fin.prod_univ_castSucc]
      simp only [Fin.val_castSucc, Fin.val_last]
      rw [ite_eq_left hst]
    rw [hsum, hprod, ← mul_assoc]
    calc _ ≤ _ := Nat.cast_le.mpr h1
      _ ≤ _ := h2
      _ ≤ _ := by gcongr; exact blockCost_nonneg _ _

end Erdos1162b
