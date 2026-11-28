import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1503

abbrev Pair (q : ℕ) := Finset (Fin q) × Finset (Fin q)

def P1 {q : ℕ} (F : Finset (Pair q)) (a : Fin q) : Finset (Pair q) :=
  F.filter (fun x => a ∈ x.1)

def P2 {q : ℕ} (F : Finset (Pair q)) (b : Fin q) : Finset (Pair q) :=
  F.filter (fun x => b ∈ x.2)

def cone1 {q : ℕ} (S : Finset (Pair q)) : Finset (Fin q) :=
  Finset.univ.filter (fun a => ∀ x ∈ S, a ∈ x.1)

def cone2 {q : ℕ} (S : Finset (Pair q)) : Finset (Fin q) :=
  Finset.univ.filter (fun b => ∀ x ∈ S, b ∈ x.2)

def L1 {q : ℕ} (F S : Finset (Pair q)) : Finset (Fin q) :=
  Finset.univ.filter (fun a => P1 F a = S)

def L2 {q : ℕ} (F S : Finset (Pair q)) : Finset (Fin q) :=
  Finset.univ.filter (fun b => P2 F b = S)

def upsets {q : ℕ} (F S : Finset (Pair q)) : Finset (Finset (Pair q)) :=
  F.powerset.filter (fun T => S ⊆ T)

def strictUpsets {q : ℕ} (F S : Finset (Pair q)) : Finset (Finset (Pair q)) :=
  (upsets F S).erase S

theorem mem_P1 {q : ℕ} (F : Finset (Pair q)) (a : Fin q) (x : Pair q) :
    x ∈ P1 F a ↔ x ∈ F ∧ a ∈ x.1 := by
  simp [P1]

theorem mem_P2 {q : ℕ} (F : Finset (Pair q)) (b : Fin q) (x : Pair q) :
    x ∈ P2 F b ↔ x ∈ F ∧ b ∈ x.2 := by
  simp [P2]

theorem P1_subset {q : ℕ} (F : Finset (Pair q)) (a : Fin q) : P1 F a ⊆ F :=
  fun _ hx => ((mem_P1 F a _).1 hx).1

theorem P2_subset {q : ℕ} (F : Finset (Pair q)) (b : Fin q) : P2 F b ⊆ F :=
  fun _ hx => ((mem_P2 F b _).1 hx).1

theorem nonempty_inter_mem {q : ℕ} (F : Finset (Pair q))
    (hstab : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F,
      (∀ c : Fin q, c ∈ z.1 ↔ c ∈ x.1 ∧ c ∈ y.1) ∧
      (∀ c : Fin q, c ∈ z.2 ↔ c ∈ x.2 ∧ c ∈ y.2)) :
    ∀ S : Finset (Pair q), S ⊆ F → S.Nonempty →
      ∃ z ∈ F, (∀ a : Fin q, a ∈ z.1 ↔ a ∈ cone1 S) ∧ (∀ b : Fin q, b ∈ z.2 ↔ b ∈ cone2 S) := by
  intro S
  induction S using Finset.induction_on with
  | empty =>
    intro _ hne
    exact absurd hne Finset.not_nonempty_empty
  | @insert y S' hy ih =>
    intro hSF _
    have hyF : y ∈ F := hSF (Finset.mem_insert_self y S')
    have hS'F : S' ⊆ F := fun x hx => hSF (Finset.mem_insert_of_mem hx)
    by_cases hS'ne : S'.Nonempty
    · obtain ⟨z', hz'F, hz'1, hz'2⟩ := ih hS'F hS'ne
      obtain ⟨z, hzF, hz1, hz2⟩ := hstab y hyF z' hz'F
      refine ⟨z, hzF, fun a => ?_, fun b => ?_⟩
      · rw [hz1 a, hz'1 a]
        simp only [cone1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hay, haS'⟩ x (rfl | hx)
          · exact hay
          · exact haS' x hx
        · intro h
          exact ⟨h y (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩
      · rw [hz2 b, hz'2 b]
        simp only [cone2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · rintro ⟨hby, hbS'⟩ x (rfl | hx)
          · exact hby
          · exact hbS' x hx
        · intro h
          exact ⟨h y (Or.inl rfl), fun x hx => h x (Or.inr hx)⟩
    · refine ⟨y, hyF, fun a => ?_, fun b => ?_⟩
      · simp only [cone1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hay x hmem
          rcases hmem with rfl | hx
          · exact hay
          · exact absurd ⟨x, hx⟩ hS'ne
        · intro h
          exact h y (Or.inl rfl)
      · simp only [cone2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
        constructor
        · intro hby x hmem
          rcases hmem with rfl | hx
          · exact hby
          · exact absurd ⟨x, hx⟩ hS'ne
        · intro h
          exact h y (Or.inl rfl)

theorem cone_card_eq {q : ℕ} (F : Finset (Pair q))
    (hstab : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F,
      (∀ c : Fin q, c ∈ z.1 ↔ c ∈ x.1 ∧ c ∈ y.1) ∧
      (∀ c : Fin q, c ∈ z.2 ↔ c ∈ x.2 ∧ c ∈ y.2))
    (hrank : ∀ x ∈ F, x.1.card = x.2.card)
    (S : Finset (Pair q)) (hSF : S ⊆ F) :
    (cone1 S).card = (cone2 S).card := by
  by_cases hSne : S.Nonempty
  · obtain ⟨z, hzF, hz1, hz2⟩ := nonempty_inter_mem F hstab S hSF hSne
    have e1 : z.1 = cone1 S := Finset.ext hz1
    have e2 : z.2 = cone2 S := Finset.ext hz2
    rw [← e1, ← e2]
    exact hrank z hzF
  · have hc1 : cone1 S = Finset.univ := by
      apply Finset.ext
      intro a
      simp only [cone1, Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
      intro x hx
      exact absurd ⟨x, hx⟩ hSne
    have hc2 : cone2 S = Finset.univ := by
      apply Finset.ext
      intro b
      simp only [cone2, Finset.mem_filter, Finset.mem_univ, iff_true, true_and]
      intro x hx
      exact absurd ⟨x, hx⟩ hSne
    rw [hc1, hc2]

theorem cone1_eq_biUnion {q : ℕ} (F S : Finset (Pair q)) (hSF : S ⊆ F) :
    cone1 S = (upsets F S).biUnion (L1 F) := by
  apply Finset.ext
  intro a
  simp only [cone1, upsets, L1, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_powerset]
  constructor
  · intro ha
    refine ⟨P1 F a, ⟨P1_subset F a, fun x hx => (mem_P1 F a x).2 ⟨hSF hx, ha x hx⟩⟩, rfl⟩
  · rintro ⟨T, ⟨_, hST⟩, rfl⟩ x hx
    exact ((mem_P1 F a x).1 (hST hx)).2

theorem cone2_eq_biUnion {q : ℕ} (F S : Finset (Pair q)) (hSF : S ⊆ F) :
    cone2 S = (upsets F S).biUnion (L2 F) := by
  apply Finset.ext
  intro b
  simp only [cone2, upsets, L2, Finset.mem_biUnion, Finset.mem_filter, Finset.mem_univ, true_and,
    Finset.mem_powerset]
  constructor
  · intro hb
    refine ⟨P2 F b, ⟨P2_subset F b, fun x hx => (mem_P2 F b x).2 ⟨hSF hx, hb x hx⟩⟩, rfl⟩
  · rintro ⟨T, ⟨_, hST⟩, rfl⟩ x hx
    exact ((mem_P2 F b x).1 (hST hx)).2

theorem cone1_card_decomp {q : ℕ} (F S : Finset (Pair q)) (hSF : S ⊆ F) :
    (cone1 S).card = (L1 F S).card + (strictUpsets F S).sum (fun T => (L1 F T).card) := by
  rw [cone1_eq_biUnion F S hSF]
  rw [Finset.card_biUnion]
  · have hSin : S ∈ upsets F S :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSF, Finset.Subset.rfl⟩
    change (upsets F S).sum (fun T => (L1 F T).card) = _
    rw [← Finset.insert_erase hSin, Finset.sum_insert (fun h => (Finset.mem_erase.1 h).1 rfl)]
    rfl
  · intro T1 _ T2 _ hne
    rw [Finset.disjoint_left]
    intro a ha1 ha2
    simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and] at ha1 ha2
    exact hne (ha1.symm.trans ha2)

theorem cone2_card_decomp {q : ℕ} (F S : Finset (Pair q)) (hSF : S ⊆ F) :
    (cone2 S).card = (L2 F S).card + (strictUpsets F S).sum (fun T => (L2 F T).card) := by
  rw [cone2_eq_biUnion F S hSF]
  rw [Finset.card_biUnion]
  · have hSin : S ∈ upsets F S :=
      Finset.mem_filter.2 ⟨Finset.mem_powerset.2 hSF, Finset.Subset.rfl⟩
    change (upsets F S).sum (fun T => (L2 F T).card) = _
    rw [← Finset.insert_erase hSin, Finset.sum_insert (fun h => (Finset.mem_erase.1 h).1 rfl)]
    rfl
  · intro T1 _ T2 _ hne
    rw [Finset.disjoint_left]
    intro b hb1 hb2
    simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and] at hb1 hb2
    exact hne (hb1.symm.trans hb2)

theorem fiber_card_eq_aux {q : ℕ} (F : Finset (Pair q))
    (hstab : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F,
      (∀ c : Fin q, c ∈ z.1 ↔ c ∈ x.1 ∧ c ∈ y.1) ∧
      (∀ c : Fin q, c ∈ z.2 ↔ c ∈ x.2 ∧ c ∈ y.2))
    (hrank : ∀ x ∈ F, x.1.card = x.2.card) :
    ∀ d : ℕ, ∀ S : Finset (Pair q), S ⊆ F → F.card - S.card ≤ d →
      (L1 F S).card = (L2 F S).card := by
  intro d
  induction d with
  | zero =>
    intro S hSF hd
    have h1 := cone1_card_decomp F S hSF
    have h2 := cone2_card_decomp F S hSF
    have hc := cone_card_eq F hstab hrank S hSF
    have hsum : (strictUpsets F S).sum (fun T => (L1 F T).card) =
        (strictUpsets F S).sum (fun T => (L2 F T).card) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTe := Finset.mem_erase.1 hT
      have hTup := Finset.mem_filter.1 hTe.2
      have hTF : T ⊆ F := Finset.mem_powerset.1 hTup.1
      have hST : S ⊆ T := hTup.2
      have hlt : S.card < T.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, hTe.1.symm⟩)
      have hle : T.card ≤ F.card := Finset.card_le_card hTF
      omega
    omega
  | succ d ih =>
    intro S hSF hd
    have h1 := cone1_card_decomp F S hSF
    have h2 := cone2_card_decomp F S hSF
    have hc := cone_card_eq F hstab hrank S hSF
    have hsum : (strictUpsets F S).sum (fun T => (L1 F T).card) =
        (strictUpsets F S).sum (fun T => (L2 F T).card) := by
      apply Finset.sum_congr rfl
      intro T hT
      have hTe := Finset.mem_erase.1 hT
      have hTup := Finset.mem_filter.1 hTe.2
      have hTF : T ⊆ F := Finset.mem_powerset.1 hTup.1
      have hST : S ⊆ T := hTup.2
      have hlt : S.card < T.card :=
        Finset.card_lt_card (Finset.ssubset_iff_subset_ne.2 ⟨hST, hTe.1.symm⟩)
      exact ih T hTF (by omega)
    omega

theorem fiber_card_eq {q : ℕ} (F : Finset (Pair q))
    (hstab : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F,
      (∀ c : Fin q, c ∈ z.1 ↔ c ∈ x.1 ∧ c ∈ y.1) ∧
      (∀ c : Fin q, c ∈ z.2 ↔ c ∈ x.2 ∧ c ∈ y.2))
    (hrank : ∀ x ∈ F, x.1.card = x.2.card)
    (S : Finset (Pair q)) :
    (L1 F S).card = (L2 F S).card := by
  by_cases hSF : S ⊆ F
  · exact fiber_card_eq_aux F hstab hrank (F.card - S.card) S hSF le_rfl
  · have h1 : L1 F S = ∅ := by
      apply Finset.ext
      intro a
      simp only [L1, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro ha
      exact hSF (ha ▸ P1_subset F a)
    have h2 : L2 F S = ∅ := by
      apply Finset.ext
      intro b
      simp only [L2, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]
      intro hb
      exact hSF (hb ▸ P2_subset F b)
    rw [h1, h2]

theorem exists_perm_of_stable_ranked {q : ℕ} (F : Finset (Pair q))
    (hstab : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F,
      (∀ c : Fin q, c ∈ z.1 ↔ c ∈ x.1 ∧ c ∈ y.1) ∧
      (∀ c : Fin q, c ∈ z.2 ↔ c ∈ x.2 ∧ c ∈ y.2))
    (hrank : ∀ x ∈ F, x.1.card = x.2.card) :
    ∃ e : Equiv.Perm (Fin q), ∀ x ∈ F, ∀ b : Fin q, (∃ a ∈ x.1, e a = b) ↔ b ∈ x.2 := by
  let φ : ∀ S : Finset (Pair q), {a : Fin q // a ∈ L1 F S} ≃ {b : Fin q // b ∈ L2 F S} :=
    fun S => Fintype.equivOfCardEq (by simpa using fiber_card_eq F hstab hrank S)
  let fwdAt : Finset (Pair q) → Fin q → Fin q := fun S a =>
    if h : a ∈ L1 F S then (φ S ⟨a, h⟩).1 else a
  let bwdAt : Finset (Pair q) → Fin q → Fin q := fun S b =>
    if h : b ∈ L2 F S then ((φ S).symm ⟨b, h⟩).1 else b
  let fwd : Fin q → Fin q := fun a => fwdAt (P1 F a) a
  let bwd : Fin q → Fin q := fun b => bwdAt (P2 F b) b
  have ha_mem : ∀ a : Fin q, a ∈ L1 F (P1 F a) := fun a =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hb_mem : ∀ b : Fin q, b ∈ L2 F (P2 F b) := fun b =>
    Finset.mem_filter.2 ⟨Finset.mem_univ _, rfl⟩
  have hfwd_L2 : ∀ a : Fin q, fwd a ∈ L2 F (P1 F a) := by
    intro a
    change fwdAt (P1 F a) a ∈ L2 F (P1 F a)
    simp only [fwdAt, dif_pos (ha_mem a)]
    exact (φ (P1 F a) ⟨a, ha_mem a⟩).2
  have hfwd_P2 : ∀ a : Fin q, P2 F (fwd a) = P1 F a := by
    intro a
    exact (Finset.mem_filter.1 (hfwd_L2 a)).2
  have hbwd_L1 : ∀ b : Fin q, bwd b ∈ L1 F (P2 F b) := by
    intro b
    change bwdAt (P2 F b) b ∈ L1 F (P2 F b)
    simp only [bwdAt, dif_pos (hb_mem b)]
    exact ((φ (P2 F b)).symm ⟨b, hb_mem b⟩).2
  have hbwd_P1 : ∀ b : Fin q, P1 F (bwd b) = P2 F b := by
    intro b
    exact (Finset.mem_filter.1 (hbwd_L1 b)).2
  have hleft : Function.LeftInverse bwd fwd := by
    intro a
    change bwdAt (P2 F (fwd a)) (fwd a) = a
    rw [hfwd_P2 a]
    simp only [bwdAt, dif_pos (hfwd_L2 a)]
    have hsub : (⟨fwd a, hfwd_L2 a⟩ : {b : Fin q // b ∈ L2 F (P1 F a)}) =
        φ (P1 F a) ⟨a, ha_mem a⟩ := by
      apply Subtype.ext
      change fwdAt (P1 F a) a = (φ (P1 F a) ⟨a, ha_mem a⟩).1
      simp only [fwdAt, dif_pos (ha_mem a)]
    rw [hsub, Equiv.symm_apply_apply]
  have hright : Function.RightInverse bwd fwd := by
    intro b
    change fwdAt (P1 F (bwd b)) (bwd b) = b
    rw [hbwd_P1 b]
    simp only [fwdAt, dif_pos (hbwd_L1 b)]
    have hsub : (⟨bwd b, hbwd_L1 b⟩ : {a : Fin q // a ∈ L1 F (P2 F b)}) =
        (φ (P2 F b)).symm ⟨b, hb_mem b⟩ := by
      apply Subtype.ext
      change bwdAt (P2 F b) b = ((φ (P2 F b)).symm ⟨b, hb_mem b⟩).1
      simp only [bwdAt, dif_pos (hb_mem b)]
    rw [hsub, Equiv.apply_symm_apply]
  let e : Equiv.Perm (Fin q) := ⟨fwd, bwd, hleft, hright⟩
  refine ⟨e, fun x hx b => ?_⟩
  have hiff : ∀ a : Fin q, a ∈ x.1 ↔ e a ∈ x.2 := by
    intro a
    have heq : x ∈ P2 F (e a) ↔ x ∈ P1 F a := by rw [hfwd_P2 a]
    simpa [P1, P2, hx] using heq
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact (hiff a).1 ha
  · intro hb
    refine ⟨e.symm b, ?_, e.apply_symm_apply b⟩
    have := (hiff (e.symm b)).2
    rw [e.apply_symm_apply b] at this
    exact this hb

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    ∀ q : Nat,
    let V := Finset (Fin q)
    let stable := fun (F : Finset (V × V)) =>
      ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1,x.2 ∩ y.2) ∈ F
    let ranked := fun (F : Finset (V × V)) => ∀ x ∈ F, x.1.card=x.2.card
    (∀ F : Finset (V × V), stable F → ranked F →
      ∃ e : Equiv.Perm (Fin q), ∀ x ∈ F, x.1.image e=x.2) ∧
    ∀ M : Nat,
    (∃ U : Fin M → Finset (V × V), (∀ i, stable (U i) ∧ ranked (U i)) ∧
      ∀ A B : V, A.card=B.card → ∃ i, (A,B) ∈ U i) ↔
    ∃ e : Fin M → Equiv.Perm (Fin q), ∀ A B : V, A.card=B.card → ∃ i, A.image (e i)=B := by
  intro q V stable ranked
  have hPart1 : ∀ F : Finset (V × V), stable F → ranked F →
      ∃ e : Equiv.Perm (Fin q), ∀ x ∈ F, x.1.image e = x.2 := by
    intro F hstab hrank
    have hstab' : ∀ x ∈ F, ∀ y ∈ F, ∃ z ∈ F,
        (∀ c : Fin q, c ∈ z.1 ↔ c ∈ x.1 ∧ c ∈ y.1) ∧
        (∀ c : Fin q, c ∈ z.2 ↔ c ∈ x.2 ∧ c ∈ y.2) :=
      fun x hx y hy => ⟨(x.1 ∩ y.1, x.2 ∩ y.2), hstab x hx y hy,
        fun _ => Finset.mem_inter, fun _ => Finset.mem_inter⟩
    obtain ⟨e, he⟩ := exists_perm_of_stable_ranked F hstab' hrank
    refine ⟨e, fun x hx => ?_⟩
    apply Finset.ext
    intro b
    rw [Finset.mem_image]
    exact he x hx b
  refine ⟨hPart1, fun M => ⟨?_, ?_⟩⟩
  · rintro ⟨U, hU, hcov⟩
    refine ⟨fun i => Classical.choose (hPart1 (U i) (hU i).1 (hU i).2), fun A B hAB => ?_⟩
    obtain ⟨i, hi⟩ := hcov A B hAB
    exact ⟨i, Classical.choose_spec (hPart1 (U i) (hU i).1 (hU i).2) (A, B) hi⟩
  · rintro ⟨e, he⟩
    let U : Fin M → Finset (V × V) :=
      fun i => Finset.univ.image (fun A : V => (A, A.image (e i)))
    refine ⟨U, fun i => ⟨?_, ?_⟩, fun A B hAB => ?_⟩
    · intro x hx y hy
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and] at hx hy ⊢
      rcases hx with ⟨A, rfl⟩
      rcases hy with ⟨C, rfl⟩
      refine ⟨A ∩ C, ?_⟩
      apply Prod.ext
      · rfl
      · apply Finset.ext
        intro z
        simp only [Finset.mem_inter, Finset.mem_image]
        constructor
        · rintro ⟨⟨a1, ha1, rfl⟩, ⟨a2, ha2, h2⟩⟩
          have heq : a2 = a1 := (e i).injective h2
          subst heq
          exact ⟨a1, Finset.mem_inter.2 ⟨ha1, ha2⟩, rfl⟩
        · rintro ⟨a, ha, rfl⟩
          rcases Finset.mem_inter.1 ha with ⟨ha1, ha2⟩
          exact ⟨⟨a, ha1, rfl⟩, ⟨a, ha2, rfl⟩⟩
    · intro x hx
      simp only [U, Finset.mem_image, Finset.mem_univ, true_and] at hx
      rcases hx with ⟨A, rfl⟩
      exact (Finset.card_image_of_injective A (e i).injective).symm
    · obtain ⟨i, hi⟩ := he A B hAB
      refine ⟨i, Finset.mem_image.2 ⟨A, Finset.mem_univ _, ?_⟩⟩
      apply Prod.ext
      · rfl
      · exact hi

end PEqualNP.Outside.L_lib_1503

theorem PEqualNP.Outside.L_lib_1503 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
∀ q : Nat,
let V := Finset (Fin q)
let stable := fun (F : Finset (V × V)) =>
  ∀ x ∈ F, ∀ y ∈ F, (x.1 ∩ y.1,x.2 ∩ y.2) ∈ F
let ranked := fun (F : Finset (V × V)) => ∀ x ∈ F, x.1.card=x.2.card
(∀ F : Finset (V × V), stable F → ranked F →
  ∃ e : Equiv.Perm (Fin q), ∀ x ∈ F, x.1.image e=x.2) ∧
∀ M : Nat,
(∃ U : Fin M → Finset (V × V), (∀ i, stable (U i) ∧ ranked (U i)) ∧
  ∀ A B : V, A.card=B.card → ∃ i, (A,B) ∈ U i) ↔
∃ e : Fin M → Equiv.Perm (Fin q), ∀ A B : V, A.card=B.card → ∃ i, A.image (e i)=B :=
  PEqualNP.Outside.L_lib_1503.main
