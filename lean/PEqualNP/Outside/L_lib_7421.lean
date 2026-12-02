import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_7421

def step3 (x : Fin 3) (b : Bool) : Fin 3 :=
  if b then ⟨(x.val + 1) % 3, Nat.mod_lt _ (by omega)⟩
  else ⟨(x.val + 2) % 3, Nat.mod_lt _ (by omega)⟩

def sgn (b : Bool) : ℤ := if b then 1 else -1

def sigC (b : Bool) : ℂ := if b then 1 else -1

lemma sgn_cast (b : Bool) : (sgn b : ℂ) = sigC b := by
  cases b <;> simp [sgn, sigC]

lemma step3_ne (x : Fin 3) (b : Bool) : step3 x b ≠ x := by
  fin_cases x <;> cases b <;> decide

lemma step3_eq_of_ne (x y : Fin 3) (h : x ≠ y) :
    step3 x (decide (step3 x true = y)) = y := by
  fin_cases x <;> fin_cases y
  · exact absurd rfl h
  · decide
  · decide
  · decide
  · exact absurd rfl h
  · decide
  · decide
  · decide
  · exact absurd rfl h

lemma step3_inj_bool (x : Fin 3) (b₁ b₂ : Bool)
    (h : step3 x b₁ = step3 x b₂) : b₁ = b₂ := by
  fin_cases x <;> cases b₁ <;> cases b₂
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl
  · rfl
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · rfl

lemma step3_step3_eq (x : Fin 3) (b₁ b₂ : Bool) :
    (if x = step3 (step3 x b₁) b₂ then (1 : ℤ) else -1) = -(sgn b₁ * sgn b₂) := by
  fin_cases x <;> cases b₁ <;> cases b₂ <;> decide

def psum {n : ℕ} (d : ZMod n → Bool) (k : ℕ) : ℕ :=
  (Finset.range k).sum (fun m => if d (m : ZMod n) then 1 else 2)

lemma psum_zero {n : ℕ} (d : ZMod n → Bool) : psum d 0 = 0 := rfl

lemma psum_succ {n : ℕ} (d : ZMod n → Bool) (k : ℕ) :
    psum d (k + 1) = psum d k + (if d (k : ZMod n) then 1 else 2) := by
  simp [psum, Finset.sum_range_succ]

lemma psum_eq_univ {n : ℕ} [NeZero n] (d : ZMod n → Bool) :
    psum d n = (Finset.univ : Finset (ZMod n)).sum (fun j => if d j then 1 else 2) := by
  unfold psum
  refine Finset.sum_bij (fun m _ => (m : ZMod n)) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro a ha b hb hab
    rw [Finset.mem_range] at ha hb
    have ha' : (a : ZMod n).val = a := ZMod.val_natCast_of_lt ha
    have hb' : (b : ZMod n).val = b := ZMod.val_natCast_of_lt hb
    rw [← ha', ← hb', hab]
  · intro j _
    exact ⟨j.val, Finset.mem_range.mpr (ZMod.val_lt j), ZMod.natCast_zmod_val j⟩
  · intro _ _; rfl

def recon {n : ℕ} [NeZero n] (c0 : Fin 3) (d : ZMod n → Bool) (i : ZMod n) : Fin 3 :=
  ⟨(c0.val + psum d i.val) % 3, Nat.mod_lt _ (by omega)⟩

lemma recon_zero {n : ℕ} [NeZero n] (c0 : Fin 3) (d : ZMod n → Bool) :
    recon c0 d 0 = c0 := by
  apply Fin.ext
  simp [recon, ZMod.val_zero, psum_zero, Nat.mod_eq_of_lt c0.isLt]

lemma recon_succ {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c0 : Fin 3) (d : ZMod n → Bool)
    (h0 : psum d n % 3 = 0) (i : ZMod n) :
    recon c0 d (i + 1) = step3 (recon c0 d i) (d i) := by
  have hi : i.val < n := ZMod.val_lt i
  have h1val : (1 : ZMod n).val = 1 := by
    rw [← Nat.cast_one, ZMod.val_natCast_of_lt (by omega)]
  have hdi : d (i.val : ZMod n) = d i := by rw [ZMod.natCast_zmod_val]
  by_cases hlt : i.val + 1 < n
  · have hval : (i + 1).val = i.val + 1 := by
      rw [ZMod.val_add, h1val, Nat.mod_eq_of_lt hlt]
    apply Fin.ext
    simp only [recon, hval, psum_succ, hdi]
    cases hbit : d i
    · simp only [step3, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [step3, ↓reduceIte]
      omega
  · have heq : i.val + 1 = n := by omega
    have hval : (i + 1).val = 0 := by
      rw [ZMod.val_add, h1val, heq, Nat.mod_self]
    have hp : psum d n = psum d i.val + (if d i then 1 else 2) := by
      rw [← heq, psum_succ, hdi]
    apply Fin.ext
    simp only [recon, hval, psum_zero, add_zero]
    cases hbit : d i <;> simp only [hbit, Bool.false_eq_true, ↓reduceIte] at hp ⊢
    · simp only [step3, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [step3, ↓reduceIte]
      omega

lemma recon_proper {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c0 : Fin 3) (d : ZMod n → Bool)
    (h0 : psum d n % 3 = 0) :
    ∀ i : ZMod n, recon c0 d i ≠ recon c0 d (i + 1) := by
  intro i
  rw [recon_succ hn c0 d h0 i]
  exact (step3_ne _ _).symm

def dOf {n : ℕ} (c : ZMod n → Fin 3) (i : ZMod n) : Bool :=
  decide (step3 (c i) true = c (i + 1))

lemma proper_walk {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (hc : ∀ i : ZMod n, c i ≠ c (i + 1))
    (k : ℕ) :
    c (k : ZMod n) = ⟨((c 0).val + psum (dOf c) k) % 3, Nat.mod_lt _ (by omega)⟩ := by
  induction k with
  | zero =>
    apply Fin.ext
    simp [Nat.cast_zero, psum_zero, Nat.mod_eq_of_lt (c 0).isLt]
  | succ k ih =>
    have hstep : c ((k + 1 : ℕ) : ZMod n) = step3 (c (k : ZMod n)) (dOf c (k : ZMod n)) := by
      rw [Nat.cast_succ]
      exact (step3_eq_of_ne _ _ (hc (k : ZMod n))).symm
    rw [hstep, ih]
    apply Fin.ext
    simp only [psum_succ]
    cases dOf c (k : ZMod n)
    · simp only [step3, Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [step3, ↓reduceIte]
      omega

lemma proper_psum_mod3 {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (hc : ∀ i : ZMod n, c i ≠ c (i + 1)) :
    psum (dOf c) n % 3 = 0 := by
  have h := proper_walk c hc n
  rw [ZMod.natCast_self] at h
  have hv : (c 0).val = ((c 0).val + psum (dOf c) n) % 3 := congrArg Fin.val h
  have hlt : (c 0).val < 3 := (c 0).isLt
  omega

lemma recon_dOf {n : ℕ} [NeZero n] (c : ZMod n → Fin 3) (hc : ∀ i : ZMod n, c i ≠ c (i + 1)) :
    recon (c 0) (dOf c) = c := by
  funext i
  have h := proper_walk c hc i.val
  rw [ZMod.natCast_zmod_val] at h
  exact h.symm

lemma dOf_recon {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c0 : Fin 3) (d : ZMod n → Bool)
    (h0 : psum d n % 3 = 0) :
    dOf (recon c0 d) = d := by
  funext i
  simp only [dOf, recon_succ hn c0 d h0 i]
  cases hdi : d i
  · rw [decide_eq_false_iff_not]
    intro heq
    exact Bool.noConfusion (step3_inj_bool _ _ _ heq)
  · exact decide_eq_true rfl

lemma corner_eq_of_recon {n : ℕ} [NeZero n] (hn : 2 ≤ n) (c0 : Fin 3) (d : ZMod n → Bool)
    (h0 : psum d n % 3 = 0) (i : ZMod n) :
    (if recon c0 d (i - 1) = recon c0 d (i + 1) then (1 : ℤ) else -1) =
      -(sgn (d (i - 1)) * sgn (d i)) := by
  have h1 : recon c0 d i = step3 (recon c0 d (i - 1)) (d (i - 1)) := by
    have := recon_succ hn c0 d h0 (i - 1)
    simpa [sub_add_cancel] using this
  have h2 : recon c0 d (i + 1) = step3 (step3 (recon c0 d (i - 1)) (d (i - 1))) (d i) := by
    rw [recon_succ hn c0 d h0 i, h1]
  rw [h2]
  exact step3_step3_eq _ _ _

lemma prod_S_eq_prod_EB {n : ℕ} [NeZero n] (S : Finset (ZMod n)) (d : ZMod n → Bool) :
    S.prod (fun i => sgn (d (i - 1)) * sgn (d i)) =
      (Finset.univ.filter (fun j : ZMod n => j ∈ S ∧ j + 1 ∉ S) ∪
       Finset.univ.filter (fun j : ZMod n => j ∉ S ∧ j + 1 ∈ S)).prod (fun j => sgn (d j)) := by
  let E : Finset (ZMod n) := Finset.univ.filter (fun j => j ∈ S ∧ j + 1 ∉ S)
  let B : Finset (ZMod n) := Finset.univ.filter (fun j => j ∉ S ∧ j + 1 ∈ S)
  rw [Finset.prod_mul_distrib]
  have hR : S.prod (fun i => sgn (d i)) = ∏ j : ZMod n, (if j ∈ S then sgn (d j) else 1) :=
    (Finset.prod_ite_mem_eq S (fun j => sgn (d j))).symm
  have hL : S.prod (fun i => sgn (d (i - 1))) = ∏ j : ZMod n, (if j + 1 ∈ S then sgn (d j) else 1) := by
    have h1 : (∏ i : ZMod n, if i ∈ S then sgn (d (i - 1)) else 1) = S.prod (fun i => sgn (d (i - 1))) :=
      Finset.prod_ite_mem_eq S (fun i => sgn (d (i - 1)))
    rw [← h1]
    have h2 := ((Equiv.addRight (1 : ZMod n)).prod_comp (fun i => if i ∈ S then sgn (d (i - 1)) else 1)).symm
    refine h2.trans ?_
    apply Finset.prod_congr rfl
    intro j _
    simp [add_sub_cancel_right]
  rw [hL, hR, ← Finset.prod_mul_distrib]
  have hEB : (E ∪ B).prod (fun j => sgn (d j)) = ∏ j : ZMod n, (if j ∈ E ∪ B then sgn (d j) else 1) :=
    (Finset.prod_ite_mem_eq (E ∪ B) (fun j => sgn (d j))).symm
  rw [hEB]
  apply Finset.prod_congr rfl
  intro j _
  by_cases h1 : j ∈ S <;> by_cases h2 : j + 1 ∈ S <;> cases hdj : d j <;>
    simp [E, B, sgn, h1, h2, hdj]

lemma B_card_eq_E_card {n : ℕ} [NeZero n] (S : Finset (ZMod n)) :
    (Finset.univ.filter (fun j : ZMod n => j ∉ S ∧ j + 1 ∈ S)).card =
      (Finset.univ.filter (fun j : ZMod n => j ∈ S ∧ j + 1 ∉ S)).card := by
  let E : Finset (ZMod n) := Finset.univ.filter (fun j => j ∈ S ∧ j + 1 ∉ S)
  let B : Finset (ZMod n) := Finset.univ.filter (fun j => j ∉ S ∧ j + 1 ∈ S)
  let T : Finset (ZMod n) := Finset.univ.filter (fun j => j + 1 ∈ S)
  have hT_card : T.card = S.card := by
    refine Finset.card_bij (fun j _ => j + 1) ?_ ?_ ?_
    · intro j hj
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and] at hj
      exact hj
    · intro a _ b _ hab
      exact add_right_cancel hab
    · intro i hi
      refine ⟨i - 1, ?_, sub_add_cancel i 1⟩
      simp only [T, Finset.mem_filter, Finset.mem_univ, true_and, sub_add_cancel]
      exact hi
  have hE_union : E ∪ (S ∩ T) = S := by
    ext j
    by_cases h1 : j ∈ S <;> by_cases h2 : j + 1 ∈ S <;>
      simp [E, T, h1, h2]
  have hE_disj : Disjoint E (S ∩ T) := by
    rw [Finset.disjoint_left]
    intro j hjE hjST
    simp only [E, T, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hjE hjST
    exact hjE.2 hjST.2
  have hB_union : B ∪ (S ∩ T) = T := by
    ext j
    by_cases h1 : j ∈ S <;> by_cases h2 : j + 1 ∈ S <;>
      simp [B, T, h1, h2]
  have hB_disj : Disjoint B (S ∩ T) := by
    rw [Finset.disjoint_left]
    intro j hjB hjST
    simp only [B, T, Finset.mem_filter, Finset.mem_inter, Finset.mem_univ, true_and] at hjB hjST
    exact hjB.1 hjST.1
  have hcE : E.card + (S ∩ T).card = S.card := by
    rw [← Finset.card_union_of_disjoint hE_disj, hE_union]
  have hcB : B.card + (S ∩ T).card = T.card := by
    rw [← Finset.card_union_of_disjoint hB_disj, hB_union]
  omega

noncomputable def om : ℂ := ⟨-(1 : ℝ) / 2, Real.sqrt 3 / 2⟩
noncomputable def om2 : ℂ := ⟨-(1 : ℝ) / 2, -(Real.sqrt 3 / 2)⟩

lemma om_add_om2 : om + om2 = -1 := by
  apply Complex.ext <;> simp only [Complex.add_re, Complex.add_im, Complex.neg_re, Complex.neg_im,
    Complex.one_re, Complex.one_im, om, om2] <;> norm_num

lemma om_mul_om : om * om = om2 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, om, om2]
    ring_nf
    linarith [hsq]
  · simp only [Complex.mul_im, om, om2]
    ring

lemma om_mul_om2 : om * om2 = 1 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, Complex.one_re, om, om2]
    ring_nf
    linarith [hsq]
  · simp only [Complex.mul_im, Complex.one_im, om, om2]
    ring

lemma om2_mul_om2 : om2 * om2 = om := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  apply Complex.ext
  · simp only [Complex.mul_re, om, om2]
    ring_nf
    linarith [hsq]
  · simp only [Complex.mul_im, om, om2]
    ring

lemma om_cube : om ^ 3 = 1 := by
  calc om ^ 3 = om * om * om := by ring
    _ = om2 * om := by rw [om_mul_om]
    _ = om * om2 := by ring
    _ = 1 := om_mul_om2

lemma om2_cube : om2 ^ 3 = 1 := by
  calc om2 ^ 3 = om2 * om2 * om2 := by ring
    _ = om * om2 := by rw [om2_mul_om2]
    _ = 1 := om_mul_om2

lemma om_sub_sq : (om - om2) ^ 2 = -3 := by
  calc (om - om2) ^ 2 = om * om - 2 * (om * om2) + om2 * om2 := by ring
    _ = om2 - 2 * 1 + om := by rw [om_mul_om, om_mul_om2, om2_mul_om2]
    _ = (om + om2) - 2 := by ring
    _ = -1 - 2 := by rw [om_add_om2]
    _ = -3 := by norm_num

lemma om2_sub_sq : (om2 - om) ^ 2 = -3 := by
  calc (om2 - om) ^ 2 = (om - om2) ^ 2 := by ring
    _ = -3 := om_sub_sq

lemma indicator_mod3 (k : ℕ) :
    (1 : ℂ) + om ^ k + om2 ^ k = if k % 3 = 0 then 3 else 0 := by
  have hk : k = 3 * (k / 3) + k % 3 := (Nat.div_add_mod k 3).symm
  have h1 : om ^ k = om ^ (k % 3) := by
    conv_lhs => rw [hk, pow_add, pow_mul, om_cube, one_pow, one_mul]
  have h2 : om2 ^ k = om2 ^ (k % 3) := by
    conv_lhs => rw [hk, pow_add, pow_mul, om2_cube, one_pow, one_mul]
  rw [h1, h2]
  have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
  rcases hmod with h | h | h
  · simp [h]
    norm_num
  · simp only [h, Nat.one_ne_zero, ↓reduceIte, pow_one]
    rw [add_assoc, om_add_om2]
    norm_num
  · simp only [h, OfNat.ofNat_ne_zero, ↓reduceIte]
    rw [sq, om_mul_om, sq, om2_mul_om2, add_assoc, add_comm om2 om, om_add_om2]
    norm_num

lemma sum_prod_bool {α : Type*} [Fintype α] [DecidableEq α] (f : α → Bool → ℂ) :
    (∑ d : α → Bool, ∏ j : α, f j (d j)) = ∏ j : α, (f j true + f j false) := by
  rw [(Fintype.prod_sum (fun j b => f j b)).symm]
  apply Finset.prod_congr rfl
  intro j _
  exact Fintype.sum_bool (f j)

lemma zeta_sum {n : ℕ} [NeZero n] (T : Finset (ZMod n)) (r : ℕ)
    (hT : T.card = 2 * r) (hle : 2 * r ≤ n)
    (ζ ξ : ℂ) (hsq : ζ ^ 2 = ξ) (hsum : ζ + ξ = -1) (hdiff : (ζ - ξ) ^ 2 = -3) :
    (∑ d : ZMod n → Bool, ζ ^ psum d n * T.prod (fun j => sigC (d j))) =
      (-1 : ℂ) ^ (n + r) * (3 : ℂ) ^ r := by
  have hrewrite : ∀ d : ZMod n → Bool,
      ζ ^ psum d n * T.prod (fun j => sigC (d j)) =
        ∏ j : ZMod n, (if d j then ζ else ξ) * (if j ∈ T then sigC (d j) else 1) := by
    intro d
    have hpow : ζ ^ psum d n = ∏ j : ZMod n, (if d j then ζ else ξ) := by
      rw [psum_eq_univ, ← Finset.prod_pow_eq_pow_sum Finset.univ _ ζ]
      apply Finset.prod_congr rfl
      intro j _
      cases hdj : d j <;> simp [hdj, hsq]
    have hTprod : T.prod (fun j => sigC (d j)) = ∏ j : ZMod n, (if j ∈ T then sigC (d j) else 1) :=
      (Finset.prod_ite_mem_eq T (fun j => sigC (d j))).symm
    rw [hpow, hTprod, ← Finset.prod_mul_distrib]
  simp_rw [hrewrite]
  rw [sum_prod_bool (fun j b => (if b then ζ else ξ) * (if j ∈ T then sigC b else 1))]
  have hfac : ∏ j : ZMod n, ((if true then ζ else ξ) * (if j ∈ T then sigC true else 1) +
        (if false then ζ else ξ) * (if j ∈ T then sigC false else 1)) =
      ∏ j : ZMod n, (if j ∈ T then ζ - ξ else ζ + ξ) := by
    apply Finset.prod_congr rfl
    intro j _
    by_cases hj : j ∈ T <;> simp [hj, sigC, sub_eq_add_neg]
  rw [hfac, Finset.prod_ite]
  have hf1 : Finset.univ.filter (fun j : ZMod n => j ∈ T) = T := by
    ext j; simp
  have hf2 : Finset.univ.filter (fun j : ZMod n => j ∉ T) = Finset.univ \ T := by
    ext j; simp [Finset.mem_sdiff]
  have hcard_sdiff : (Finset.univ \ T).card = n - 2 * r := by
    have hu : (Finset.univ \ T) ∪ T = (Finset.univ : Finset (ZMod n)) :=
      Finset.sdiff_union_of_subset (Finset.subset_univ T)
    have hdj : Disjoint (Finset.univ \ T) T := Finset.disjoint_sdiff_self_left
    have hc := Finset.card_union_of_disjoint hdj
    rw [hu, Finset.card_univ, ZMod.card n, hT] at hc
    omega
  rw [hf1, hf2, Finset.prod_const, Finset.prod_const, hT, hcard_sdiff, hsum]
  rw [pow_mul (ζ - ξ) 2 r, hdiff]
  have h3 : (-3 : ℂ) = (-1 : ℂ) * 3 := by norm_num
  rw [h3, mul_pow]
  have hexp : n + r = (r + (n - 2 * r)) + 2 * r := by omega
  calc (-1 : ℂ) ^ r * (3 : ℂ) ^ r * (-1 : ℂ) ^ (n - 2 * r)
      = (-1 : ℂ) ^ (r + (n - 2 * r)) * (3 : ℂ) ^ r := by rw [pow_add]; ring
    _ = ((-1 : ℂ) ^ (r + (n - 2 * r)) * ((-1 : ℂ) ^ 2) ^ r) * (3 : ℂ) ^ r := by
          rw [show (-1 : ℂ) ^ 2 = 1 by norm_num, one_pow, mul_one]
    _ = (-1 : ℂ) ^ ((r + (n - 2 * r)) + 2 * r) * (3 : ℂ) ^ r := by rw [← pow_mul, ← pow_add]
    _ = (-1 : ℂ) ^ (n + r) * (3 : ℂ) ^ r := by rw [← hexp]

lemma sum_mod3_eval {n : ℕ} [NeZero n] (T : Finset (ZMod n)) (r : ℕ)
    (hT : T.card = 2 * r) (hle : 2 * r ≤ n) :
    ((Finset.univ : Finset (ZMod n → Bool)).filter (fun d => psum d n % 3 = 0)).sum
      (fun d => (3 : ℤ) * T.prod (fun j => sgn (d j))) =
    (if r = 0 then (2 : ℤ) ^ n else 0) + (-1 : ℤ) ^ (n + r) * 2 * (3 : ℤ) ^ r := by
  have hC :
      ((Finset.univ : Finset (ZMod n → Bool)).filter (fun d => psum d n % 3 = 0)).sum
        (fun d => (3 : ℂ) * T.prod (fun j => sigC (d j))) =
      (if r = 0 then (2 : ℂ) ^ n else 0) + (-1 : ℂ) ^ (n + r) * 2 * (3 : ℂ) ^ r := by
    rw [Finset.sum_filter]
    have hsplit : ∀ d : ZMod n → Bool,
        (if psum d n % 3 = 0 then (3 : ℂ) * T.prod (fun j => sigC (d j)) else 0) =
          T.prod (fun j => sigC (d j)) +
          om ^ psum d n * T.prod (fun j => sigC (d j)) +
          om2 ^ psum d n * T.prod (fun j => sigC (d j)) := by
      intro d
      have hind := indicator_mod3 (psum d n)
      calc (if psum d n % 3 = 0 then (3 : ℂ) * T.prod (fun j => sigC (d j)) else 0)
          = (if psum d n % 3 = 0 then (3 : ℂ) else 0) * T.prod (fun j => sigC (d j)) := by
              split_ifs <;> ring
        _ = (1 + om ^ psum d n + om2 ^ psum d n) * T.prod (fun j => sigC (d j)) := by rw [← hind]
        _ = T.prod (fun j => sigC (d j)) +
            om ^ psum d n * T.prod (fun j => sigC (d j)) +
            om2 ^ psum d n * T.prod (fun j => sigC (d j)) := by ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    have hS1 : (∑ d : ZMod n → Bool, T.prod (fun j => sigC (d j))) =
        if r = 0 then (2 : ℂ) ^ n else 0 := by
      have hrw : ∀ d : ZMod n → Bool,
          T.prod (fun j => sigC (d j)) = ∏ j : ZMod n, (if j ∈ T then sigC (d j) else 1) :=
        fun d => (Finset.prod_ite_mem_eq T (fun j => sigC (d j))).symm
      simp_rw [hrw]
      rw [sum_prod_bool (fun j b => if j ∈ T then sigC b else 1)]
      have hfac : ∏ j : ZMod n, ((if j ∈ T then sigC true else 1) +
            (if j ∈ T then sigC false else 1)) =
          ∏ j : ZMod n, (if j ∈ T then (0 : ℂ) else 2) := by
        apply Finset.prod_congr rfl
        intro j _
        by_cases hj : j ∈ T <;> simp [hj, sigC]
      rw [hfac]
      by_cases h0 : r = 0
      · subst h0
        have hTe : T = ∅ := Finset.card_eq_zero.mp (by omega)
        subst hTe
        simp [Finset.prod_const, Finset.card_univ, ZMod.card n]
      · simp only [h0, ↓reduceIte]
        have hne : T.Nonempty := Finset.card_pos.mp (by omega)
        obtain ⟨j0, hj0⟩ := hne
        exact Finset.prod_eq_zero (Finset.mem_univ j0) (by simp [hj0])
    have hS2 := zeta_sum T r hT hle om om2 (by rw [sq, om_mul_om]) om_add_om2 om_sub_sq
    have hS3 := zeta_sum T r hT hle om2 om (by rw [sq, om2_mul_om2])
      (by rw [add_comm, om_add_om2]) om2_sub_sq
    rw [hS1, hS2, hS3]
    ring
  apply Int.cast_injective (α := ℂ)
  convert hC using 1
  · simp [Int.cast_sum, Int.cast_prod, sgn_cast]
  · split_ifs <;> push_cast <;> norm_num

theorem main :
∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ S : Finset (ZMod n),
  let r : ℕ := ((Finset.univ : Finset (ZMod n)).filter (fun i => i ∈ S ∧ i + 1 ∉ S)).card
  ((Finset.univ : Finset (ZMod n → Fin 3)).filter
      (fun c => ∀ i : ZMod n, c i ≠ c (i + 1))).sum
    (fun c => S.prod (fun i => if c (i - 1) = c (i + 1) then (1 : ℤ) else -1)) =
  (if r = 0 then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ n else 0) +
    (-1 : ℤ) ^ (S.card + n + r) * 2 * (3 : ℤ) ^ r := by
  intro n _ hn S
  have hn2 : 2 ≤ n := by omega
  let E : Finset (ZMod n) := Finset.univ.filter (fun j => j ∈ S ∧ j + 1 ∉ S)
  let B : Finset (ZMod n) := Finset.univ.filter (fun j => j ∉ S ∧ j + 1 ∈ S)
  let Dgood : Finset (ZMod n → Bool) := Finset.univ.filter (fun d => psum d n % 3 = 0)
  have hbij :
      ((Finset.univ : Finset (ZMod n → Fin 3)).filter
          (fun c => ∀ i : ZMod n, c i ≠ c (i + 1))).sum
        (fun c => S.prod (fun i => if c (i - 1) = c (i + 1) then (1 : ℤ) else -1)) =
      ((Finset.univ : Finset (Fin 3)) ×ˢ Dgood).sum
        (fun p => (-1 : ℤ) ^ S.card * (E ∪ B).prod (fun j => sgn (p.2 j))) := by
    refine Finset.sum_bij'
      (fun c _ => (c 0, dOf c))
      (fun p _ => recon p.1 p.2)
      ?_ ?_ ?_ ?_ ?_
    · intro c hc
      rw [Finset.mem_filter] at hc
      rw [Finset.mem_product]
      exact ⟨Finset.mem_univ _, Finset.mem_filter.mpr ⟨Finset.mem_univ _, proper_psum_mod3 c hc.2⟩⟩
    · intro p hp
      rw [Finset.mem_product] at hp
      have hp2 := (Finset.mem_filter.mp hp.2).2
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, recon_proper hn2 p.1 p.2 hp2⟩
    · intro c hc
      rw [Finset.mem_filter] at hc
      exact recon_dOf c hc.2
    · intro p hp
      rw [Finset.mem_product] at hp
      have hp2 := (Finset.mem_filter.mp hp.2).2
      exact Prod.ext (recon_zero p.1 p.2) (dOf_recon hn2 p.1 p.2 hp2)
    · intro c hc
      rw [Finset.mem_filter] at hc
      have h0 : psum (dOf c) n % 3 = 0 := proper_psum_mod3 c hc.2
      have hcr : ∀ i : ZMod n,
          (if c (i - 1) = c (i + 1) then (1 : ℤ) else -1) =
            -(sgn (dOf c (i - 1)) * sgn (dOf c i)) := by
        intro i
        have := corner_eq_of_recon hn2 (c 0) (dOf c) h0 i
        rwa [recon_dOf c hc.2] at this
      calc S.prod (fun i => if c (i - 1) = c (i + 1) then (1 : ℤ) else -1)
          = S.prod (fun i => -(sgn (dOf c (i - 1)) * sgn (dOf c i))) := Finset.prod_congr rfl (fun i _ => hcr i)
        _ = (-1 : ℤ) ^ S.card * S.prod (fun i => sgn (dOf c (i - 1)) * sgn (dOf c i)) := Finset.prod_neg
        _ = (-1 : ℤ) ^ S.card * (E ∪ B).prod (fun j => sgn (dOf c j)) := by rw [prod_S_eq_prod_EB S (dOf c)]
  rw [hbij, Finset.sum_product]
  have hconst : (Finset.univ : Finset (Fin 3)).sum
      (fun _ => Dgood.sum (fun d => (-1 : ℤ) ^ S.card * (E ∪ B).prod (fun j => sgn (d j)))) =
      Dgood.sum (fun d => (-1 : ℤ) ^ S.card * ((3 : ℤ) * (E ∪ B).prod (fun j => sgn (d j)))) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro d _
    ring
  rw [hconst, ← Finset.mul_sum]
  have hEB_disj : Disjoint E B := by
    rw [Finset.disjoint_left]
    intro j hjE hjB
    simp only [E, B, Finset.mem_filter, Finset.mem_univ, true_and] at hjE hjB
    exact hjB.1 hjE.1
  have hB_card : B.card = E.card := B_card_eq_E_card S
  have hEB_card : (E ∪ B).card = 2 * E.card := by
    rw [Finset.card_union_of_disjoint hEB_disj, hB_card]
    omega
  have hEB_le : 2 * E.card ≤ n := by
    have hle := Finset.card_le_univ (E ∪ B)
    rw [ZMod.card n, hEB_card] at hle
    exact hle
  have heval := sum_mod3_eval (E ∪ B) E.card hEB_card hEB_le
  change (-1 : ℤ) ^ S.card * Dgood.sum (fun d => (3 : ℤ) * (E ∪ B).prod (fun j => sgn (d j))) =
    (if E.card = 0 then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ n else 0) +
      (-1 : ℤ) ^ (S.card + n + E.card) * 2 * (3 : ℤ) ^ E.card
  rw [heval]
  by_cases hE0 : E.card = 0
  · simp only [hE0, ↓reduceIte, add_zero, mul_add]
    rw [← mul_assoc ((-1 : ℤ) ^ S.card), ← mul_assoc ((-1 : ℤ) ^ S.card), ← pow_add]
  · simp only [hE0, ↓reduceIte, mul_add, mul_zero, zero_add]
    rw [← mul_assoc ((-1 : ℤ) ^ S.card), ← mul_assoc ((-1 : ℤ) ^ S.card), ← pow_add, add_assoc]

end PEqualNP.Outside.L_lib_7421

theorem PEqualNP.Outside.L_lib_7421 :
∀ (n : ℕ) [NeZero n], 3 ≤ n → ∀ S : Finset (ZMod n),
  let r : ℕ := ((Finset.univ : Finset (ZMod n)).filter (fun i => i ∈ S ∧ i + 1 ∉ S)).card
  ((Finset.univ : Finset (ZMod n → Fin 3)).filter
      (fun c => ∀ i : ZMod n, c i ≠ c (i + 1))).sum
    (fun c => S.prod (fun i => if c (i - 1) = c (i + 1) then (1 : ℤ) else -1)) =
  (if r = 0 then (-1 : ℤ) ^ S.card * (2 : ℤ) ^ n else 0) +
    (-1 : ℤ) ^ (S.card + n + r) * 2 * (3 : ℤ) ^ r :=
  PEqualNP.Outside.L_lib_7421.main
