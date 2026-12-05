import Erdos1162b.Peel

/-! Uniform bound for one degree-`N` cutoff: for `0 ≤ x ≤ 1/4`, every product of transitive...
(any) blocks of size `< C` and total degree `≤ N` has at most
`2^((x/2 - x²) N² + K (N+1)^(3/2))` solvable subgroups of order `≤ 2^(x N)`. -/

namespace Erdos1162b

namespace BlockCount

/-- A finite group has at most `2^|G|` subgroups. -/
lemma natCard_subgroup_le_two_pow (G : Type*) [Group G] [Finite G] :
    Nat.card (Subgroup G) ≤ 2 ^ Nat.card G := by
  classical
  have := Fintype.ofFinite G
  calc Nat.card (Subgroup G) ≤ Nat.card (Set G) :=
        Nat.card_le_card_of_injective (fun H : Subgroup G => (H : Set G)) SetLike.coe_injective
    _ = 2 ^ Nat.card G := by
        rw [Nat.card_eq_fintype_card, Fintype.card_set, Nat.card_eq_fintype_card]

lemma f_le_two_pow_factorial (n : ℕ) : f n ≤ 2 ^ n.factorial := by
  unfold f
  calc Nat.card (Subgroup (Equiv.Perm (Fin n))) ≤ 2 ^ Nat.card (Equiv.Perm (Fin n)) :=
        natCard_subgroup_le_two_pow _
    _ = 2 ^ n.factorial := by rw [Nat.card_perm, Nat.card_fin]

/-- `f m ≤ 2^(m²/16 + β N^(3/2) + 1)` for `m ≤ N`, with `β ≥ 0`. -/
lemma f_le_rpow (hThm1 : RDT_Thm1_upper) : ∃ β : ℝ, 0 ≤ β ∧ ∀ m N : ℕ, m ≤ N →
    (f m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + β * (N : ℝ) ^ ((3 : ℝ) / 2) + 1) := by
  obtain ⟨β, hβ⟩ := hThm1
  refine ⟨|β|, abs_nonneg β, fun m N hmN => ?_⟩
  have hN32 : (0 : ℝ) ≤ (N : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  have hm32 : (m : ℝ) ^ ((3 : ℝ) / 2) ≤ (N : ℝ) ^ ((3 : ℝ) / 2) :=
    Real.rpow_le_rpow (by positivity) (by exact_mod_cast hmN) (by norm_num)
  have hm32' : (0 : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 2) := by positivity
  rcases Nat.lt_or_ge 1 m with h1 | h1
  · calc (f m : ℝ) ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + β * (m : ℝ) ^ ((3 : ℝ) / 2)) := hβ m h1
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : β * (m : ℝ) ^ ((3 : ℝ) / 2) ≤ |β| * (N : ℝ) ^ ((3 : ℝ) / 2) :=
          (mul_le_mul_of_nonneg_right (le_abs_self β) hm32').trans
            (mul_le_mul_of_nonneg_left hm32 (abs_nonneg β))
        linarith
  · have hf : f m ≤ 2 := by
      have h := f_le_two_pow_factorial m
      rwa [Nat.factorial_eq_one.mpr h1, pow_one] at h
    calc (f m : ℝ) ≤ 2 := by exact_mod_cast hf
      _ = (2 : ℝ) ^ (1 : ℝ) := (Real.rpow_one 2).symm
      _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        have : 0 ≤ |β| * (N : ℝ) ^ ((3 : ℝ) / 2) := mul_nonneg (abs_nonneg β) hN32
        have : 0 ≤ (m : ℝ) ^ 2 / 16 := by positivity
        linarith

/-- `y ≤ 2^(4 √y)` for `y > 0`. -/
lemma le_two_rpow_four_sqrt (y : ℝ) (hy : 0 < y) : y ≤ (2 : ℝ) ^ (4 * Real.sqrt y) := by
  rw [Real.le_rpow_iff_log_le hy (by norm_num)]
  have hs : 0 < Real.sqrt y := Real.sqrt_pos.mpr hy
  have h1 : Real.log (Real.sqrt y) ≤ Real.sqrt y - 1 := Real.log_le_sub_one_of_pos hs
  have h2 : Real.log (Real.sqrt y) = Real.log y / 2 := Real.log_sqrt hy.le
  have h3 := Real.log_two_gt_d9
  nlinarith

/-- Degree-independent part of `blockCost` for blocks of degree `≤ C` and `X ≤ N`. -/
def blockM (C N : ℕ) : ℕ :=
  4 ^ C.factorial * (N + 1) ^ Nat.log 2 C.factorial * C.factorial ^ Nat.log 2 C.factorial

lemma blockCost_nonneg (h : ℕ) (X : ℝ) : 0 ≤ blockCost h X := by
  unfold blockCost; positivity

lemma blockCost_le_blockM {h C N : ℕ} {X : ℝ} (hhC : h ≤ C) (hXN : X ≤ N) :
    blockCost h X ≤ (blockM C N : ℝ) * (2 : ℝ) ^ (X * h / 2) := by
  unfold blockCost
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  have hfl : ⌊X⌋₊ ≤ N := Nat.floor_le_of_le hXN
  have hfac : h.factorial ≤ C.factorial := Nat.factorial_le hhC
  have hlog : Nat.log 2 h.factorial ≤ Nat.log 2 C.factorial := Nat.log_mono_right hfac
  have key : 4 ^ h.factorial * (⌊X⌋₊ + 1) ^ Nat.log 2 h.factorial *
      h.factorial ^ Nat.log 2 h.factorial ≤ blockM C N := by
    unfold blockM
    apply Nat.mul_le_mul
    · apply Nat.mul_le_mul
      · exact Nat.pow_le_pow_right (by norm_num) hfac
      · calc (⌊X⌋₊ + 1) ^ Nat.log 2 h.factorial ≤ (N + 1) ^ Nat.log 2 h.factorial :=
            Nat.pow_le_pow_left (by omega) _
          _ ≤ (N + 1) ^ Nat.log 2 C.factorial := Nat.pow_le_pow_right (by omega) hlog
    · calc h.factorial ^ Nat.log 2 h.factorial ≤ C.factorial ^ Nat.log 2 h.factorial :=
          Nat.pow_le_pow_left hfac _
        _ ≤ C.factorial ^ Nat.log 2 C.factorial :=
          Nat.pow_le_pow_right (Nat.factorial_pos C) hlog
  calc (4 : ℝ) ^ h.factorial * ((⌊X⌋₊ + 1 : ℕ) : ℝ) ^ Nat.log 2 h.factorial *
        (h.factorial : ℝ) ^ Nat.log 2 h.factorial
      = ((4 ^ h.factorial * (⌊X⌋₊ + 1) ^ Nat.log 2 h.factorial *
          h.factorial ^ Nat.log 2 h.factorial : ℕ) : ℝ) := by push_cast; ring
    _ ≤ _ := by exact_mod_cast key

lemma one_le_blockM (C N : ℕ) : 1 ≤ blockM C N := by
  have : 0 < blockM C N := by
    unfold blockM
    have := Nat.factorial_pos C
    positivity
  omega

lemma blockM_le (C N : ℕ) :
    (blockM C N : ℝ) ≤ (2 : ℝ) ^ (((2 * C.factorial + C.factorial * Nat.log 2 C.factorial : ℕ) : ℝ)
      + 4 * (Nat.log 2 C.factorial : ℝ) * Real.sqrt ((N : ℝ) + 1)) := by
  set A := C.factorial with hA
  set L := Nat.log 2 A with hL
  have hnat : 4 ^ A * A ^ L ≤ 2 ^ (2 * A + A * L) := by
    calc 4 ^ A * A ^ L ≤ 4 ^ A * (2 ^ A) ^ L :=
          Nat.mul_le_mul_left _ (Nat.pow_le_pow_left Nat.lt_two_pow_self.le L)
      _ = 2 ^ (2 * A + A * L) := by rw [pow_add, pow_mul, pow_mul]; norm_num
  have hy : (N : ℝ) + 1 ≤ (2 : ℝ) ^ (4 * Real.sqrt ((N : ℝ) + 1)) :=
    le_two_rpow_four_sqrt _ (by positivity)
  have hyL : ((N : ℝ) + 1) ^ L ≤ (2 : ℝ) ^ (4 * (L : ℝ) * Real.sqrt ((N : ℝ) + 1)) := by
    calc ((N : ℝ) + 1) ^ L ≤ ((2 : ℝ) ^ (4 * Real.sqrt ((N : ℝ) + 1))) ^ L :=
          pow_le_pow_left₀ (by positivity) hy L
      _ = _ := by
          rw [← Real.rpow_mul_natCast (by norm_num)]
          congr 1
          ring
  calc (blockM C N : ℝ) = ((4 ^ A * A ^ L : ℕ) : ℝ) * ((N : ℝ) + 1) ^ L := by
        unfold blockM; push_cast; ring
    _ ≤ ((2 ^ (2 * A + A * L) : ℕ) : ℝ) * (2 : ℝ) ^ (4 * (L : ℝ) * Real.sqrt ((N : ℝ) + 1)) := by
        apply mul_le_mul _ hyL (by positivity) (by positivity)
        exact_mod_cast hnat
    _ = _ := by
        rw [Real.rpow_add (by norm_num), Real.rpow_natCast]
        push_cast
        ring

lemma prod_blockCost_le {t C N : ℕ} (d : Fin t → ℕ) (hd : ∀ i, d i ≤ C) (S : Finset (Fin t))
    {X : ℝ} (hXN : X ≤ N) :
    ∏ i ∈ S, blockCost (d i) X ≤
      (blockM C N : ℝ) ^ S.card * (2 : ℝ) ^ (X * ((∑ i ∈ S, d i : ℕ) : ℝ) / 2) := by
  calc ∏ i ∈ S, blockCost (d i) X
      ≤ ∏ i ∈ S, ((blockM C N : ℝ) * (2 : ℝ) ^ (X * (d i : ℝ) / 2)) :=
        Finset.prod_le_prod₀ (fun i _ => blockCost_nonneg _ _)
          (fun i _ => blockCost_le_blockM (hd i) hXN)
    _ = (blockM C N : ℝ) ^ S.card * ∏ i ∈ S, (2 : ℝ) ^ (X * (d i : ℝ) / 2) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const]
    _ = _ := by
        rw [← Real.rpow_sum_of_pos (by norm_num)]
        congr 2
        push_cast
        rw [Finset.mul_sum, Finset.sum_div]

lemma prefix_sum_succ {t : ℕ} (d : Fin t → ℕ) (s : ℕ) (hs : s < t) :
    ∑ i : Fin t with i.val < s + 1, d i = (∑ i : Fin t with i.val < s, d i) + d ⟨s, hs⟩ := by
  classical
  have e : d ⟨s, hs⟩ = ∑ x : Fin t, if x = ⟨s, hs⟩ then d x else 0 := by simp
  rw [e, Finset.sum_filter, Finset.sum_filter, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl (fun x _ => ?_)
  simp only [Fin.ext_iff]
  split_ifs <;> omega

lemma prefix_add_suffix {t : ℕ} (d : Fin t → ℕ) (s : ℕ) :
    (∑ i : Fin t with i.val < s, d i) + (∑ i : Fin t with s ≤ i.val, d i) = ∑ i, d i := by
  classical
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : Fin t => i.val < s) d]
  congr 1
  apply Finset.sum_congr _ (fun _ _ => rfl)
  apply Finset.filter_congr
  intro i _
  exact Nat.not_lt.symm

lemma card_suffix_le {t N : ℕ} (d : Fin t → ℕ) (hd : ∀ i, 0 < d i) (hj : ∑ i, d i ≤ N)
    (s : ℕ) : (Finset.univ.filter (fun i : Fin t => s ≤ i.val)).card ≤ N := by
  calc _ ≤ (Finset.univ : Finset (Fin t)).card := Finset.card_filter_le _ _
    _ = ∑ _i : Fin t, 1 := by simp
    _ ≤ ∑ i, d i := Finset.sum_le_sum (fun i _ => hd i)
    _ ≤ N := hj

/-- The cut point `s`: the largest prefix with total degree `≤ B`. -/
lemma exists_prefix_split {t C : ℕ} (d : Fin t → ℕ) (hd : ∀ i, d i < C) (B : ℝ) (hB : 0 ≤ B) :
    ∃ s ≤ t, ((∑ i : Fin t with i.val < s, d i : ℕ) : ℝ) ≤ B ∧
      ((∑ i : Fin t with s ≤ i.val, d i) = 0 ∨
        B < ((∑ i : Fin t with i.val < s, d i : ℕ) : ℝ) + C) := by
  classical
  let P : ℕ → Prop := fun s => ((∑ i : Fin t with i.val < s, d i : ℕ) : ℝ) ≤ B
  have h0 : P 0 := by simp [P, hB]
  have hst : Nat.findGreatest P t ≤ t := Nat.findGreatest_le t
  refine ⟨Nat.findGreatest P t, hst, Nat.findGreatest_spec (Nat.zero_le t) h0, ?_⟩
  rcases hst.lt_or_eq with hlt | heq
  · right
    have hn : ¬ P (Nat.findGreatest P t + 1) :=
      Nat.findGreatest_is_greatest (Nat.lt_succ_self _) hlt
    simp only [P, not_le] at hn
    rw [prefix_sum_succ d _ hlt, Nat.cast_add] at hn
    have hdC : (d ⟨Nat.findGreatest P t, hlt⟩ : ℝ) < C := by exact_mod_cast hd _
    linarith
  · left
    apply Finset.sum_eq_zero
    intro i hi
    have h1 := (Finset.mem_filter.mp hi).2
    have h2 := i.isLt
    omega

/-- The quadratic part of the exponent. -/
lemma main_exponent_le {x N m u c : ℝ} (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) (hN : 0 ≤ N)
    (hm0 : 0 ≤ m) (hm : m ≤ 4 * x * N) (hu0 : 0 ≤ u) (hmu : m + u ≤ N)
    (hcase : u = 0 ∨ 4 * x * N < m + c) :
    m ^ 2 / 16 + x * N * u / 2 ≤ (x / 2 - x ^ 2) * N ^ 2 + c ^ 2 / 16 := by
  rcases hcase with h | h
  · subst h
    have h1 : m ^ 2 ≤ (4 * x * N) ^ 2 := pow_le_pow_left₀ hm0 hm 2
    have h2 : 0 ≤ x * (1 / 4 - x) * N ^ 2 := by
      have : 0 ≤ 1 / 4 - x := by linarith
      positivity
    have h3 : 0 ≤ c ^ 2 := sq_nonneg c
    nlinarith
  · have hxN : 0 ≤ x * N := mul_nonneg hx0 hN
    have h1 : x * N * u ≤ x * N * (N - m) := mul_le_mul_of_nonneg_left (by linarith) hxN
    have hδ0 : 0 ≤ 4 * x * N - m := by linarith
    have hδc : 4 * x * N - m ≤ c := by linarith
    have h2 : (4 * x * N - m) ^ 2 ≤ c ^ 2 := pow_le_pow_left₀ hδ0 hδc 2
    nlinarith

/-- Lower-order terms: everything below is at most a constant times `(N+1)^(3/2)`. -/
lemma rpow_three_halves_facts (N : ℕ) :
    ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) = ((N : ℝ) + 1) * Real.sqrt ((N : ℝ) + 1) ∧
      1 ≤ Real.sqrt ((N : ℝ) + 1) ∧
      (N : ℝ) ^ ((3 : ℝ) / 2) ≤ ((N : ℝ) + 1) ^ ((3 : ℝ) / 2) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add (by positivity), Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  · rw [Real.one_le_sqrt]
    have : (0 : ℝ) ≤ N := Nat.cast_nonneg N
    linarith
  · exact Real.rpow_le_rpow (Nat.cast_nonneg N) (by linarith) (by norm_num)

end BlockCount

theorem card_solvable_subgroups_block_le (hThm1 : RDT_Thm1_upper)
    (C : ℕ) (x : ℝ) (hx0 : 0 ≤ x) (hx : x ≤ 1 / 4) :
    ∃ K : ℝ, ∀ N : ℕ, ∀ (t : ℕ) (d : Fin t → ℕ), (∀ i, 0 < d i ∧ d i < C) → ∑ i, d i ≤ N →
      ∀ G : (i : Fin t) → Subgroup (Equiv.Perm (Fin (d i))),
        (Nat.card {H : Subgroup ((i : Fin t) → G i) //
            Group.IsSolvable H ∧ (Nat.card H : ℝ) ≤ 2 ^ (x * N)} : ℝ) ≤
          (2 : ℝ) ^ ((x / 2 - x ^ 2) * (N : ℝ) ^ 2 + K * ((N : ℝ) + 1) ^ ((3 : ℝ) / 2)) := by
  classical
  obtain ⟨β, hβ0, hf⟩ := BlockCount.f_le_rpow hThm1
  refine ⟨β + 1 + ((2 * C.factorial + C.factorial * Nat.log 2 C.factorial : ℕ) : ℝ)
    + 4 * (Nat.log 2 C.factorial : ℝ) + (C : ℝ) ^ 2 / 16, ?_⟩
  intro N t d hd hj G
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  have hX0 : 0 ≤ x * (N : ℝ) := mul_nonneg hx0 hN0
  have hXN : x * (N : ℝ) ≤ N := by nlinarith
  obtain ⟨s, hst, hms, hcase⟩ :=
    BlockCount.exists_prefix_split d (fun i => (hd i).2) (4 * x * N) (by nlinarith)
  have hpeel := card_solvable_subgroups_pi_le (x * N) hX0 s t hst d G
  have hsplit := BlockCount.prefix_add_suffix d s
  have hcard := BlockCount.card_suffix_le d (fun i => (hd i).1) hj s
  have hprod := BlockCount.prod_blockCost_le (C := C) (N := N) d (fun i => (hd i).2.le)
    (Finset.univ.filter (fun i : Fin t => s ≤ i.val)) hXN
  have hprodnn : 0 ≤ ∏ i ∈ Finset.univ.filter (fun i : Fin t => s ≤ i.val),
      blockCost (d i) (x * N) := Finset.prod_nonneg (fun i _ => BlockCount.blockCost_nonneg _ _)
  have hM1 : (1 : ℝ) ≤ (BlockCount.blockM C N : ℝ) := by exact_mod_cast BlockCount.one_le_blockM C N
  have hMle := BlockCount.blockM_le C N
  obtain ⟨hP, hr1, hN32⟩ := BlockCount.rpow_three_halves_facts N
  set m := ∑ i : Fin t with i.val < s, d i with hm
  set u := ∑ i : Fin t with s ≤ i.val, d i with hu
  have hmuN : m + u ≤ N := by omega
  have hmN : m ≤ N := by omega
  have hfm := hf m N hmN
  have hmain := BlockCount.main_exponent_le (x := x) (N := N) (m := (m : ℝ)) (u := (u : ℝ)) (c := C)
    hx0 hx hN0 (Nat.cast_nonneg _) hms (Nat.cast_nonneg _) (by exact_mod_cast hmuN)
    (by
      rcases hcase with h | h
      · left; exact_mod_cast h
      · right; exact h)
  set cA : ℝ := ((2 * C.factorial + C.factorial * Nat.log 2 C.factorial : ℕ) : ℝ) with hcA
  set L : ℝ := (Nat.log 2 C.factorial : ℝ) with hL
  set M : ℝ := (BlockCount.blockM C N : ℝ) with hM
  set r := Real.sqrt ((N : ℝ) + 1) with hr
  have hcA0 : 0 ≤ cA := Nat.cast_nonneg _
  have hL0 : 0 ≤ L := Nat.cast_nonneg _
  have hMN : M ^ (Finset.univ.filter (fun i : Fin t => s ≤ i.val)).card ≤
      (2 : ℝ) ^ ((cA + 4 * L * r) * N) := by
    calc _ ≤ M ^ N := pow_le_pow_right₀ hM1 hcard
      _ ≤ ((2 : ℝ) ^ (cA + 4 * L * r)) ^ N := pow_le_pow_left₀ (by positivity) hMle N
      _ = _ := (Real.rpow_mul_natCast (by norm_num) _ _).symm
  calc _ ≤ (f m : ℝ) * ∏ i ∈ Finset.univ.filter (fun i : Fin t => s ≤ i.val),
        blockCost (d i) (x * N) := hpeel
    _ ≤ (2 : ℝ) ^ ((m : ℝ) ^ 2 / 16 + β * (N : ℝ) ^ ((3 : ℝ) / 2) + 1) *
          ((2 : ℝ) ^ ((cA + 4 * L * r) * N) * (2 : ℝ) ^ (x * N * (u : ℝ) / 2)) := by
        apply mul_le_mul hfm _ hprodnn (by positivity)
        exact hprod.trans (mul_le_mul_of_nonneg_right hMN (by positivity))
    _ = (2 : ℝ) ^ (((m : ℝ) ^ 2 / 16 + β * (N : ℝ) ^ ((3 : ℝ) / 2) + 1) +
          (cA + 4 * L * r) * N + x * N * (u : ℝ) / 2) := by
        rw [← Real.rpow_add (by norm_num), ← Real.rpow_add (by norm_num)]
        congr 1
        ring
    _ ≤ _ := by
        apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
        rw [hP]
        rw [hP] at hN32
        have e1 : β * (N : ℝ) ^ ((3 : ℝ) / 2) ≤ β * (((N : ℝ) + 1) * r) :=
          mul_le_mul_of_nonneg_left hN32 hβ0
        have e2 : cA * N ≤ cA * (((N : ℝ) + 1) * r) :=
          mul_le_mul_of_nonneg_left (by nlinarith) hcA0
        have e3 : 4 * L * (r * N) ≤ 4 * L * (((N : ℝ) + 1) * r) :=
          mul_le_mul_of_nonneg_left (by nlinarith) (by positivity)
        have e5 : 1 ≤ ((N : ℝ) + 1) * r := by nlinarith
        have e4 : (C : ℝ) ^ 2 / 16 ≤ (C : ℝ) ^ 2 / 16 * (((N : ℝ) + 1) * r) :=
          le_mul_of_one_le_right (by positivity) e5
        linarith

end Erdos1162b
