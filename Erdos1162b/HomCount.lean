import Erdos1162b.Statement

/-! Hom bound: for finite solvable `P` and finite `Q` whose elementary abelian p-subgroups have
order at most `p^c`, `|Hom(P,Q)| ≤ (log₂|P| + 1)^b |Q|^b |P|^c`, `b = ⌊log₂|Q|⌋`. -/

namespace Erdos1162b

namespace HomCount

/-- A finite normal subgroup of prime index in a nontrivial finite solvable group. -/
theorem exists_normal_index_prime {P : Type} [Group P] [Finite P] [Group.IsSolvable P]
    [Nontrivial P] : ∃ N : Subgroup P, N.Normal ∧ N.index.Prime := by
  have hlt := Group.IsSolvable.commutator_lt_top_of_nontrivial P
  have : Finite (Group.Abelianization P) :=
    Finite.of_surjective _ (Group.Abelianization.surjective_of P)
  obtain ⟨x, -, hx⟩ := IsConcreteLE.exists_of_lt hlt
  have : Nontrivial (Group.Abelianization P) := by
    refine ⟨⟨Group.Abelianization.of x, 1, fun h => hx ?_⟩⟩
    exact (QuotientGroup.eq_one_iff (N := commutator P) x).mp h
  obtain ⟨M, hM, -⟩ := (IsCoatomic.eq_top_or_exists_le_coatom
    (⊥ : Subgroup (Group.Abelianization P))).resolve_left bot_ne_top
  refine ⟨M.comap Group.Abelianization.of, Subgroup.Normal.comap inferInstance _, ?_⟩
  rw [Subgroup.index_comap_of_surjective _ (Group.Abelianization.surjective_of P)]
  exact (Subgroup.isCoatom_iff_index_prime M).mp hM

/-- A subgroup containing a subgroup `N` of prime index and an element outside `N` is `⊤`. -/
theorem eq_top_of_index_prime {P : Type} [Group P] {N H : Subgroup P} (hN : N.index.Prime)
    (hle : N ≤ H) {g : P} (hgH : g ∈ H) (hgN : g ∉ N) : H = ⊤ := by
  rw [← Subgroup.relIndex_mul_index hle] at hN
  rcases Nat.prime_mul_iff.mp hN with ⟨-, h⟩ | ⟨-, h⟩
  · exact Subgroup.index_eq_one.mp h
  · exact absurd (Subgroup.relIndex_eq_one.mp h hgH) hgN

/-- A homomorphism on `P` is determined by its restriction to `N` and its value at `g ∉ N`. -/
theorem hom_ext_of_index_prime {P Q : Type} [Group P] [Group Q] {N : Subgroup P}
    (hN : N.index.Prime) {g : P} (hg : g ∉ N) {φ φ' : P →* Q}
    (h1 : φ.comp N.subtype = φ'.comp N.subtype) (h2 : φ g = φ' g) : φ = φ' := by
  have hH : MonoidHom.eqLocus φ φ' = ⊤ :=
    eq_top_of_index_prime hN (fun n hn => by exact DFunLike.congr_fun h1 ⟨n, hn⟩) h2 hg
  ext x
  have hx : x ∈ MonoidHom.eqLocus φ φ' := hH ▸ Subgroup.mem_top x
  exact hx

/-- The range of a restriction lies in the range. -/
theorem range_comp_subtype_le {P Q : Type} [Group P] [Group Q] (N : Subgroup P) (φ : P →* Q) :
    (φ.comp N.subtype).range ≤ φ.range := by
  rintro _ ⟨n, rfl⟩
  exact ⟨n.1, rfl⟩

/-- A proper subgroup of a finite group has at most half the order. -/
theorem log_card_succ_le_of_lt {Q : Type} [Group Q] [Finite Q] {H K : Subgroup Q} (h : H < K) :
    Nat.log 2 (Nat.card H) + 1 ≤ Nat.log 2 (Nat.card K) := by
  obtain ⟨m, hm⟩ := Subgroup.card_dvd_of_le h.le
  have hH : 0 < Nat.card H := Nat.card_pos
  have hK : 0 < Nat.card K := Nat.card_pos
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hm
    omega
  have hm1 : m ≠ 1 := by
    rintro rfl
    rw [mul_one] at hm
    exact h.ne (Subgroup.eq_of_le_of_card_ge h.le hm.le)
  rw [← Nat.log_mul_base (by norm_num) hH.ne']
  refine Nat.log_mono_right ?_
  rw [hm]
  exact Nat.mul_le_mul_left _ (by omega)

/-- The elements of `J` that are central in `J` and have exponent dividing `p`. -/
def elemCenter {Q : Type} [Group Q] (J : Subgroup Q) (p : ℕ) : Subgroup Q where
  carrier := {z | z ∈ J ∧ (∀ j ∈ J, z * j = j * z) ∧ z ^ p = 1}
  mul_mem' := by
    rintro a b ⟨haJ, hac, hap⟩ ⟨hbJ, hbc, hbp⟩
    refine ⟨J.mul_mem haJ hbJ, fun j hj => ?_, ?_⟩
    · rw [mul_assoc, hbc j hj, ← mul_assoc, hac j hj, mul_assoc]
    · rw [(show Commute a b from hac b hbJ).mul_pow, hap, hbp, one_mul]
  one_mem' := ⟨J.one_mem, fun j _ => by rw [one_mul, mul_one], one_pow p⟩
  inv_mem' := by
    rintro a ⟨haJ, hac, hap⟩
    refine ⟨J.inv_mem haJ, fun j hj => ?_, by rw [inv_pow, hap, inv_one]⟩
    exact (show Commute a j from hac j hj).inv_left

theorem mem_elemCenter {Q : Type} [Group Q] {J : Subgroup Q} {p : ℕ} {z : Q} :
    z ∈ elemCenter J p ↔ z ∈ J ∧ (∀ j ∈ J, z * j = j * z) ∧ z ^ p = 1 := Iff.rfl

/-- Two stationary extensions of one restriction differ by an element of `elemCenter`. -/
theorem inv_mul_mem_elemCenter {P Q : Type} [Group P] [Group Q] {N : Subgroup P} [N.Normal]
    {p : ℕ} {g : P} (hgp : g ^ p ∈ N) {φ φ' : P →* Q}
    (hres : φ.comp N.subtype = φ'.comp N.subtype)
    (hφ : φ.range ≤ (φ.comp N.subtype).range) (hφ' : φ'.range ≤ (φ'.comp N.subtype).range) :
    (φ g)⁻¹ * φ' g ∈ elemCenter (φ.comp N.subtype).range p := by
  set J := (φ.comp N.subtype).range with hJ
  have hy : φ g ∈ J := hφ ⟨g, rfl⟩
  have hy' : φ' g ∈ J := by
    rw [hJ, hres]
    exact hφ' ⟨g, rfl⟩
  have hagree : ∀ n ∈ N, φ n = φ' n := fun n hn => DFunLike.congr_fun hres ⟨n, hn⟩
  have hcomm : ∀ j ∈ J, (φ g)⁻¹ * φ' g * j = j * ((φ g)⁻¹ * φ' g) := by
    rintro _ ⟨n, rfl⟩
    have hm : g * (n : P) * g⁻¹ ∈ N := (inferInstance : N.Normal).conj_mem _ n.2 g
    have h := hagree _ hm
    simp only [map_mul, map_inv] at h
    rw [← hagree n n.2] at h
    show (φ g)⁻¹ * φ' g * φ n = φ n * ((φ g)⁻¹ * φ' g)
    generalize φ g = y at h ⊢
    generalize φ' g = y' at h ⊢
    generalize φ n = j at h ⊢
    calc y⁻¹ * y' * j = y⁻¹ * (y' * j * y'⁻¹) * y' := by group
      _ = y⁻¹ * (y * j * y⁻¹) * y' := by rw [h]
      _ = j * (y⁻¹ * y') := by group
  have hpow : ((φ g)⁻¹ * φ' g) ^ p = 1 := by
    have h1 : φ (g ^ p) = φ' (g ^ p) := hagree _ hgp
    rw [map_pow, map_pow] at h1
    have hy'eq : φ' g = φ g * ((φ g)⁻¹ * φ' g) := by rw [mul_inv_cancel_left]
    have hc : Commute (φ g) ((φ g)⁻¹ * φ' g) := (hcomm (φ g) hy).symm
    rw [hy'eq, hc.mul_pow] at h1
    exact mul_left_cancel (h1.symm.trans (mul_one _).symm)
  exact ⟨J.mul_mem (J.inv_mem hy) hy', hcomm, hpow⟩

/-- Homomorphisms `P →* Q` whose image has `⌊log₂ |image|⌋ ≤ s`. -/
noncomputable def A (P Q : Type) [Group P] [Group Q] (s : ℕ) : ℕ :=
  Nat.card {φ : P →* Q // Nat.log 2 (Nat.card φ.range) ≤ s}

/-- Homomorphisms `P →* Q` whose image has `⌊log₂ |image|⌋ + 1 ≤ s`. -/
noncomputable def B (P Q : Type) [Group P] [Group Q] (s : ℕ) : ℕ :=
  Nat.card {φ : P →* Q // Nat.log 2 (Nat.card φ.range) + 1 ≤ s}

/-- One step: restrict to a normal subgroup of prime index. -/
theorem step {P Q : Type} [Group P] [Group Q] [Finite P] [Finite Q] (N : Subgroup P) [N.Normal]
    (hN : N.index.Prime) (c : ℝ)
    (hE : ∀ p : ℕ, p.Prime → ∀ E : Subgroup Q, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → (Nat.card E : ℝ) ≤ (p : ℝ) ^ c) (s : ℕ) :
    (A P Q s : ℝ) ≤ (N.index : ℝ) ^ c * A N Q s + (Nat.card Q : ℝ) * B N Q s := by
  classical
  have : Finite (P →* Q) := Finite.of_injective _ DFunLike.coe_injective
  have : Finite (N →* Q) := Finite.of_injective _ DFunLike.coe_injective
  let : Fintype (P →* Q) := Fintype.ofFinite _
  let : Fintype (N →* Q) := Fintype.ofFinite _
  let : Fintype Q := Fintype.ofFinite _
  have hNtop : N ≠ ⊤ := fun h => by
    rw [h, Subgroup.index_top] at hN
    exact Nat.not_prime_one hN
  obtain ⟨g, hg⟩ : ∃ g, g ∉ N := by
    by_contra h
    apply hNtop
    ext x
    simp only [Subgroup.mem_top, iff_true]
    by_contra hx
    exact h ⟨x, hx⟩
  have hgp : g ^ N.index ∈ N := by
    rw [← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow, Subgroup.index_eq_card]
    exact pow_card_eq_one'
  set p := N.index with hp
  set SP := Finset.univ.filter (fun φ : P →* Q => Nat.log 2 (Nat.card φ.range) ≤ s) with hSP
  set SN := Finset.univ.filter (fun ψ : N →* Q => Nat.log 2 (Nat.card ψ.range) ≤ s) with hSN
  set BN := Finset.univ.filter (fun ψ : N →* Q => Nat.log 2 (Nat.card ψ.range) + 1 ≤ s)
    with hBN
  set T := SP.filter (fun φ => φ.range ≤ (φ.comp N.subtype).range) with hT
  set G := SP.filter (fun φ => ¬ φ.range ≤ (φ.comp N.subtype).range) with hG
  have hA : A P Q s = SP.card := by
    rw [A, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hAN : A N Q s = SN.card := by
    rw [A, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hBN' : B N Q s = BN.card := by
    rw [B, Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hsplit : T.card + G.card = SP.card := Finset.card_filter_add_card_filter_not _
  -- growth: injective into (restriction, value at g)
  have hGc : G.card ≤ BN.card * Nat.card Q := by
    have key := Finset.card_le_card_of_injOn (s := G) (t := BN ×ˢ (Finset.univ : Finset Q))
      (fun φ => (φ.comp N.subtype, φ g)) ?_ ?_
    · rw [Finset.card_product, Finset.card_univ, ← Nat.card_eq_fintype_card] at key
      exact key
    · intro φ hφ
      obtain ⟨hφSP, hgrow⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hφ)
      have hL := (Finset.mem_filter.mp hφSP).2
      have hlt : (φ.comp N.subtype).range < φ.range :=
        lt_of_le_not_ge (range_comp_subtype_le N φ) hgrow
      refine Finset.mem_coe.mpr (Finset.mem_product.mpr ⟨?_, Finset.mem_univ _⟩)
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (log_card_succ_le_of_lt hlt).trans hL⟩
    · intro φ1 _ φ2 _ heq
      simp only [Prod.mk.injEq] at heq
      exact hom_ext_of_index_prime hN hg heq.1 heq.2
  -- stationary: at most `p ^ c` extensions per restriction
  have hTc : T.card ≤ ⌊(p : ℝ) ^ c⌋₊ * SN.card := by
    calc T.card ≤ ⌊(p : ℝ) ^ c⌋₊ * (T.image (fun φ => φ.comp N.subtype)).card := by
          refine Finset.card_le_mul_card_image T _ ?_
          intro ψ hψ
          obtain ⟨φ0, hφ0, rfl⟩ := Finset.mem_image.mp hψ
          have hφ0' := Finset.mem_filter.mp hφ0
          refine Nat.le_floor ?_
          have hcard : (T.filter (fun φ => φ.comp N.subtype = φ0.comp N.subtype)).card ≤
              Nat.card (elemCenter (φ0.comp N.subtype).range p) := by
            rw [← Nat.card_eq_finsetCard]
            refine Nat.card_le_card_of_injective (fun φ => ⟨(φ0 g)⁻¹ * φ.1 g, ?_⟩) ?_
            · obtain ⟨hφT, hφeq⟩ := Finset.mem_filter.mp φ.2
              exact inv_mul_mem_elemCenter hgp hφeq.symm hφ0'.2 (Finset.mem_filter.mp hφT).2
            · rintro ⟨φ1, h1⟩ ⟨φ2, h2⟩ heq
              simp only [Subtype.mk.injEq, mul_right_inj] at heq
              have e1 := (Finset.mem_filter.mp h1).2
              have e2 := (Finset.mem_filter.mp h2).2
              exact Subtype.ext (hom_ext_of_index_prime hN hg (e1.trans e2.symm) heq)
          calc ((T.filter (fun φ => φ.comp N.subtype = φ0.comp N.subtype)).card : ℝ)
              ≤ Nat.card (elemCenter (φ0.comp N.subtype).range p) := by exact_mod_cast hcard
            _ ≤ (p : ℝ) ^ c :=
              hE p hN _ (fun a ha b hb => (mem_elemCenter.mp ha).2.1 b (mem_elemCenter.mp hb).1)
                (fun a ha => (mem_elemCenter.mp ha).2.2)
      _ ≤ ⌊(p : ℝ) ^ c⌋₊ * SN.card := by
          refine Nat.mul_le_mul_left _ (Finset.card_le_card ?_)
          intro ψ hψ
          obtain ⟨φ, hφ, rfl⟩ := Finset.mem_image.mp hψ
          obtain ⟨hφSP, hstat⟩ := Finset.mem_filter.mp hφ
          have hL := (Finset.mem_filter.mp hφSP).2
          have heq : (φ.comp N.subtype).range = φ.range :=
            le_antisymm (range_comp_subtype_le N φ) hstat
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by rw [heq]; exact hL⟩
  rw [hA, hAN, hBN', ← hsplit]
  have hfl : (⌊(p : ℝ) ^ c⌋₊ : ℝ) ≤ (p : ℝ) ^ c :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg _) _)
  have h1 : (T.card : ℝ) ≤ (p : ℝ) ^ c * SN.card := by
    calc (T.card : ℝ) ≤ ((⌊(p : ℝ) ^ c⌋₊ * SN.card : ℕ) : ℝ) := by exact_mod_cast hTc
      _ = (⌊(p : ℝ) ^ c⌋₊ : ℝ) * SN.card := by push_cast; ring
      _ ≤ (p : ℝ) ^ c * SN.card := mul_le_mul_of_nonneg_right hfl (Nat.cast_nonneg _)
  have h2 : (G.card : ℝ) ≤ Nat.card Q * BN.card := by
    have : ((G.card : ℕ) : ℝ) ≤ ((BN.card * Nat.card Q : ℕ) : ℝ) := by exact_mod_cast hGc
    push_cast at this
    linarith
  push_cast
  linarith

/-- The bound for every `s`, by strong induction on `|P|`. -/
theorem A_le {Q : Type} [Group Q] [Finite Q] (c : ℝ) (hc : 0 ≤ c)
    (hE : ∀ p : ℕ, p.Prime → ∀ E : Subgroup Q, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → (Nat.card E : ℝ) ≤ (p : ℝ) ^ c) :
    ∀ (n : ℕ) (P : Type) [Group P] [Finite P] [Group.IsSolvable P], Nat.card P = n →
      ∀ s : ℕ, (A P Q s : ℝ) ≤ ((Nat.log 2 (Nat.card P) + 1 : ℕ) : ℝ) ^ s *
        (Nat.card Q : ℝ) ^ s * (Nat.card P : ℝ) ^ c := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro P _ _ _ hn s
  have hQ1 : (1 : ℝ) ≤ Nat.card Q := by exact_mod_cast (Nat.card_pos (α := Q))
  rcases subsingleton_or_nontrivial P with hP | hP
  · have hcardP : Nat.card P = 1 := Nat.card_unique
    have hA1 : A P Q s ≤ 1 := by
      have hsub : ∀ a b : {φ : P →* Q // Nat.log 2 (Nat.card φ.range) ≤ s}, a = b := by
        intro a b
        refine Subtype.ext ?_
        ext x
        rw [Subsingleton.elim x 1, map_one, map_one]
      calc A P Q s ≤ Nat.card Unit :=
            Nat.card_le_card_of_injective (fun _ => ()) (fun a b _ => hsub a b)
        _ = 1 := Nat.card_unique
    rw [hcardP]
    simp only [Nat.log_one_right, zero_add, Nat.cast_one, one_pow, one_mul, Nat.cast_one,
      Real.one_rpow, mul_one]
    calc (A P Q s : ℝ) ≤ 1 := by exact_mod_cast hA1
      _ ≤ (Nat.card Q : ℝ) ^ s := one_le_pow₀ hQ1
  · obtain ⟨N, hNn, hNp⟩ := exists_normal_index_prime (P := P)
    have hmul := Subgroup.card_mul_index N
    have hN0 : 0 < Nat.card N := Nat.card_pos
    have hNlt : Nat.card N < n := by
      rw [← hn, ← hmul]
      have := hNp.two_le
      nlinarith
    have ihN := ih _ hNlt N rfl
    have hstep := step N hNp c hE s
    have hkK : Nat.log 2 (Nat.card N) + 1 ≤ Nat.log 2 (Nat.card P) := by
      rw [← hmul, ← Nat.log_mul_base (by norm_num) hN0.ne']
      exact Nat.log_mono_right (Nat.mul_le_mul_left _ hNp.two_le)
    have hPc : (Nat.card P : ℝ) ^ c = (Nat.card N : ℝ) ^ c * (N.index : ℝ) ^ c := by
      rw [← hmul, Nat.cast_mul, Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _)]
    have hx : (1 : ℝ) ≤ (N.index : ℝ) ^ c :=
      Real.one_le_rpow (by exact_mod_cast hNp.one_lt.le) hc
    have hNc : 0 ≤ (Nat.card N : ℝ) ^ c := Real.rpow_nonneg (Nat.cast_nonneg _) c
    have hq0 : (0 : ℝ) ≤ Nat.card Q := by linarith
    rw [hPc]
    set x := (N.index : ℝ) ^ c with hxdef
    set q := (Nat.card Q : ℝ) with hqdef
    set Nc := (Nat.card N : ℝ) ^ c with hNcdef
    set a : ℝ := ((Nat.log 2 (Nat.card N) + 1 : ℕ) : ℝ) with ha
    set b : ℝ := ((Nat.log 2 (Nat.card P) + 1 : ℕ) : ℝ) with hb
    have ha1 : (1 : ℝ) ≤ a := by
      rw [ha]
      exact_mod_cast Nat.succ_pos _
    have hab : a + 1 ≤ b := by
      rw [ha, hb]
      exact_mod_cast Nat.succ_le_succ hkK
    rcases s with _ | t
    · have hB0 : B N Q 0 = 0 := by
        rw [B]
        have : IsEmpty {φ : N →* Q // Nat.log 2 (Nat.card φ.range) + 1 ≤ 0} :=
          ⟨fun φ => absurd φ.2 (by omega)⟩
        exact Nat.card_of_isEmpty
      have ih0 := ihN 0
      rw [hB0] at hstep
      simp only [pow_zero, one_mul, Nat.cast_zero, mul_zero, add_zero] at hstep ih0 ⊢
      calc (A P Q 0 : ℝ) ≤ x * A N Q 0 := hstep
        _ ≤ x * Nc := mul_le_mul_of_nonneg_left ih0 (by linarith)
        _ = Nc * x := mul_comm _ _
    · have hB : B N Q (t + 1) = A N Q t := by
        rw [A, B]
        exact Nat.card_congr (Equiv.subtypeEquivRight fun φ => by omega)
      rw [hB] at hstep
      have ih1 := ihN (t + 1)
      have ih2 := ihN t
      have hpow : a ^ t * (a + 1) ≤ b ^ (t + 1) :=
        calc a ^ t * (a + 1) ≤ (a + 1) ^ t * (a + 1) := by
              gcongr
              linarith
          _ = (a + 1) ^ (t + 1) := (pow_succ _ _).symm
          _ ≤ b ^ (t + 1) := pow_le_pow_left₀ (by linarith) hab _
      have hat : 0 ≤ a ^ t := pow_nonneg (by linarith) t
      have hm : x * (a ^ t * a) + a ^ t ≤ x * (a ^ t * (a + 1)) := by nlinarith
      have hQN : 0 ≤ q ^ (t + 1) * Nc := mul_nonneg (pow_nonneg hq0 _) hNc
      calc (A P Q (t + 1) : ℝ) ≤ x * A N Q (t + 1) + q * A N Q t := hstep
        _ ≤ x * (a ^ (t + 1) * q ^ (t + 1) * Nc) + q * (a ^ t * q ^ t * Nc) := by
            gcongr
        _ = q ^ (t + 1) * Nc * (x * (a ^ t * a) + a ^ t) := by ring
        _ ≤ q ^ (t + 1) * Nc * (x * (a ^ t * (a + 1))) := mul_le_mul_of_nonneg_left hm hQN
        _ ≤ q ^ (t + 1) * Nc * (x * b ^ (t + 1)) := by
            gcongr
        _ = b ^ (t + 1) * q ^ (t + 1) * (Nc * x) := by ring

end HomCount

theorem card_hom_le_of_isSolvable {P Q : Type} [Group P] [Group Q] [Finite P] [Finite Q]
    [Group.IsSolvable P] (c : ℝ) (hc : 0 ≤ c)
    (hE : ∀ p : ℕ, p.Prime → ∀ E : Subgroup Q, (∀ a ∈ E, ∀ b ∈ E, a * b = b * a) →
      (∀ a ∈ E, a ^ p = 1) → (Nat.card E : ℝ) ≤ (p : ℝ) ^ c) :
    (Nat.card (P →* Q) : ℝ) ≤
      ((Nat.log 2 (Nat.card P) + 1 : ℕ) : ℝ) ^ Nat.log 2 (Nat.card Q) *
        (Nat.card Q : ℝ) ^ Nat.log 2 (Nat.card Q) * (Nat.card P : ℝ) ^ c := by
  have h := HomCount.A_le c hc hE _ P rfl (Nat.log 2 (Nat.card Q))
  have hA : HomCount.A P Q (Nat.log 2 (Nat.card Q)) = Nat.card (P →* Q) := by
    rw [HomCount.A]
    exact Nat.card_congr (Equiv.subtypeUnivEquiv fun φ =>
      Nat.log_mono_right (Subgroup.card_le_card_group φ.range))
  rw [hA] at h
  exact h

end Erdos1162b
