import Mathlib
import PEqualNP.Defs

namespace PEqualNP.Outside.L_lib_1481

open PEqualNP.CircuitLowerBounds PEqualNP.MetaComplexity
open PEqualNP.MetaComplexity.NestedCover PEqualNP.NotBracket

def wf (gs : List Gate) (w : List Bool) : List Bool :=
  gs.foldl (fun acc g => acc ++ [g.op.eval (g.inputs.map fun i => acc.getD i false)]) w

theorem wf_nil (w : List Bool) : wf [] w = w := rfl

theorem wf_cons (g : Gate) (gs : List Gate) (w : List Bool) :
    wf (g :: gs) w = wf gs (w ++ [g.op.eval (g.inputs.map fun i => w.getD i false)]) := rfl

theorem wf_append (gs1 gs2 : List Gate) (w : List Bool) :
    wf (gs1 ++ gs2) w = wf gs2 (wf gs1 w) := by
  simp [wf, List.foldl_append]

theorem wf_len (gs : List Gate) (w : List Bool) : (wf gs w).length = w.length + gs.length := by
  induction gs generalizing w with
  | nil => simp [wf]
  | cons g gs ih =>
    rw [wf_cons, ih]
    simp
    omega

theorem wf_getD_old (gs : List Gate) (w : List Bool) (i : ℕ) (hi : i < w.length) :
    (wf gs w).getD i false = w.getD i false := by
  induction gs generalizing w with
  | nil => rfl
  | cons g gs ih =>
    rw [wf_cons, ih _ (by simp; omega)]
    exact List.getD_append _ _ false i hi

theorem notCount_append (gs1 gs2 : List Gate) (o1 o2 : ℕ) :
    notCount ⟨gs1 ++ gs2, o1⟩ = notCount ⟨gs1, o2⟩ + notCount ⟨gs2, o2⟩ := by
  simp [notCount, List.filter_append]

theorem filter_map_len {α : Type} (f : α → α) (q : α → Bool) (hq : ∀ x, q (f x) = q x) :
    ∀ l : List α, ((l.map f).filter q).length = (l.filter q).length
  | [] => rfl
  | x :: xs => by
    rw [List.map_cons, List.filter_cons, List.filter_cons, hq x]
    cases q x <;> simp [filter_map_len f q hq xs]

theorem notCount_remap (N B : ℕ) (m : ℕ → ℕ) (gs : List Gate) (o : ℕ) :
    notCount ⟨gs.map (remapGate N B m), o⟩ = notCount ⟨gs, o⟩ := by
  unfold notCount
  exact filter_map_len (remapGate N B m) _ (fun _ => rfl) gs

theorem notCount_pair (a b c o : ℕ) :
    notCount ⟨([Gate.mk GateOp.and [a, b], Gate.mk GateOp.not [c]] : List Gate), o⟩ = 1 := rfl

def fanOK (gs : List Gate) : Prop :=
  ∀ g ∈ gs,
    g.op ∈ ({GateOp.and, GateOp.or, GateOp.not} : Set GateOp) ∧ g.inputs.length ≤ 2

theorem fanOK_append {gs1 gs2 : List Gate} (h1 : fanOK gs1) (h2 : fanOK gs2) :
    fanOK (gs1 ++ gs2) := by
  intro g hg
  rcases List.mem_append.1 hg with h | h
  · exact h1 g h
  · exact h2 g h

def rbOK (N : ℕ) (gs : List Gate) : Prop :=
  ∀ j < gs.length, ∀ i ∈ (gs.getD j (Gate.mk GateOp.or [])).inputs, i < N + j

def remapIdx (N B : ℕ) (m : ℕ → ℕ) (w : ℕ) : ℕ :=
  if w < N then m w else B + (w - N)

def remapGate (N B : ℕ) (m : ℕ → ℕ) (g : Gate) : Gate :=
  ⟨g.op, g.inputs.map (remapIdx N B m)⟩

theorem fanOK_map_remap (N B : ℕ) (m : ℕ → ℕ) {gs : List Gate} (h : fanOK gs) :
    fanOK (gs.map (remapGate N B m)) := by
  intro g hg
  rcases List.mem_map.1 hg with ⟨g0, hg0, rfl⟩
  have h0 := h g0 hg0
  exact ⟨h0.1, by simp [remapGate, h0.2]⟩

theorem rbOK_append_map (N : ℕ) (gs1 gs2 : List Gate) (m : ℕ → ℕ)
    (h1 : rbOK N gs1) (h2 : rbOK N gs2) (hm : ∀ p < N, m p < N + gs1.length) :
    rbOK N (gs1 ++ gs2.map (remapGate N (N + gs1.length) m)) := by
  intro j hj i hi
  rcases Nat.lt_or_ge j gs1.length with hj1 | hj1
  · rw [List.getD_append _ _ _ j hj1] at hi
    exact h1 j hj1 i hi
  · rw [List.getD_append_right _ _ _ j hj1] at hi
    set j2 := j - gs1.length
    have hj2 : j2 < gs2.length := by
      simp only [List.length_append, List.length_map] at hj
      omega
    have hget : (gs2.map (remapGate N (N + gs1.length) m)).getD j2 (Gate.mk GateOp.or []) =
        remapGate N (N + gs1.length) m (gs2.getD j2 (Gate.mk GateOp.or [])) := by
      simp [List.getD_eq_getElem?_getD, hj2]
    rw [hget] at hi
    rcases List.mem_map.1 hi with ⟨w, hw, rfl⟩
    have hwlt := h2 j2 hj2 w hw
    dsimp [remapIdx]
    split
    · next hwn => exact Nat.lt_of_lt_of_le (hm w hwn) (by omega)
    · next _ => omega

theorem splice_eval_step (N : ℕ) (gs : List Gate) (B : ℕ) (m : ℕ → ℕ)
    (hm : ∀ p < N, m p < B)
    (ws0 : List Bool) (hws0 : ws0.length = B)
    (virt : List Bool) (hvirtlen : virt.length = N)
    (hvirt : ∀ p < N, virt.getD p false = ws0.getD (m p) false)
    (hrb : rbOK N gs) :
    ∀ r ≤ gs.length, ∀ w < N + r,
      (wf ((gs.take r).map (remapGate N B m)) ws0).getD (remapIdx N B m w) false =
        (wf (gs.take r) virt).getD w false := by
  intro r hr
  induction r with
  | zero =>
    intro w hw
    simp only [List.take_zero, List.map_nil, wf_nil]
    have hwn : w < N := by omega
    simp only [remapIdx, hwn, ↓reduceIte]
    exact (hvirt w hwn).symm
  | succ r ih =>
    intro w hw
    have hr' : r < gs.length := by omega
    have IH := ih (by omega)
    have htake : gs.take (r + 1) = gs.take r ++ [gs[r]] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hr', Option.toList_some]
    rw [htake, List.map_append, List.map_singleton, wf_append, wf_append]
    set wsR := wf ((gs.take r).map (remapGate N B m)) ws0
    set vR := wf (gs.take r) virt
    have hwsR_len : wsR.length = B + r := by
      simp [wsR, wf_len, hws0, List.length_take]
      omega
    have hvR_len : vR.length = N + r := by
      simp [vR, wf_len, hvirtlen, List.length_take]
      omega
    have h_gate_val :
        ((remapGate N B m gs[r]).op.eval
          ((remapGate N B m gs[r]).inputs.map fun i => wsR.getD i false)) =
        (gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)) := by
      congr 1
      dsimp [remapGate]
      rw [List.map_map]
      apply List.map_congr_left
      intro a ha
      have ha_lt : a < N + r := by
        have hg := hrb r hr' a
        have hget : gs.getD r (Gate.mk GateOp.or []) = gs[r] := by
          simp [List.getD_eq_getElem?_getD, hr']
        rw [hget] at hg
        exact hg ha
      exact IH a ha_lt
    have hws1 : wf [remapGate N B m gs[r]] wsR =
        wsR ++ [gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)] := by
      rw [wf_cons, wf_nil, h_gate_val]
    have hv1 : wf [gs[r]] vR =
        vR ++ [gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)] := by
      rw [wf_cons, wf_nil]
    rw [hws1, hv1]
    rcases Nat.lt_or_ge w (N + r) with hlt | hge
    · have hleft_v : (vR ++ [gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)]).getD w false =
          vR.getD w false := List.getD_append _ _ false w (by omega)
      have hleft_w : (wsR ++ [gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)]).getD (remapIdx N B m w) false =
          wsR.getD (remapIdx N B m w) false := by
        by_cases hwn : w < N
        · have hm0 : remapIdx N B m w = m w := by simp [remapIdx, hwn]
          rw [hm0]
          exact List.getD_append _ _ false (m w) (by have := hm w hwn; omega)
        · have hm1 : remapIdx N B m w = B + (w - N) := by simp [remapIdx, hwn]
          rw [hm1]
          exact List.getD_append _ _ false _ (by omega)
      rw [hleft_w, hleft_v]
      exact IH w hlt
    · have hweq : w = N + r := by omega
      subst hweq
      have hrn : ¬ (N + r < N) := by omega
      have hidx : remapIdx N B m (N + r) = B + r := by
        simp [remapIdx, hrn]
      have hL : (wsR ++ [gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)]).getD (B + r) false =
          gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false) := by
        rw [← hwsR_len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      have hR : (vR ++ [gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false)]).getD (N + r) false =
          gs[r].op.eval (gs[r].inputs.map fun i => vR.getD i false) := by
        rw [← hvR_len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
      rw [hidx, hL, hR]

theorem splice_eval (N : ℕ) (E : Circuit) (B : ℕ) (m : ℕ → ℕ)
    (hm : ∀ p < N, m p < B)
    (ws0 : List Bool) (hws0 : ws0.length = B)
    (virt : List Bool) (hvirtlen : virt.length = N)
    (hvirt : ∀ p < N, virt.getD p false = ws0.getD (m p) false)
    (hrb : rbOK N E.gates) (hout : E.output < N + E.gates.length) :
    (wf (E.gates.map (remapGate N B m)) ws0).getD (remapIdx N B m E.output) false =
      (wf E.gates virt).getD E.output false := by
  have h := splice_eval_step N E.gates B m hm ws0 hws0 virt hvirtlen hvirt hrb E.gates.length le_rfl E.output hout
  simpa using h

def stepMap (k t : ℕ) (oneW zeroW : ℕ → ℕ) (p : ℕ) : ℕ :=
  if p < k then
    if p < t then oneW p else if p = t then 2 * k else p
  else if p < 2 * k then
    let i := p - k
    if i < t then zeroW i else if i = t then 2 * k + 1 else p
  else p

def build (k : ℕ) (E : Circuit) : ℕ → List Gate × (ℕ → ℕ) × (ℕ → ℕ)
  | 0 => (E.gates, fun _ => 0, fun _ => 0)
  | t + 1 =>
    let prev := build k E t
    let gs := prev.1
    let oneW := prev.2.1
    let zeroW := prev.2.2
    let N := 2 * k + 2
    let B := N + gs.length
    let m := stepMap k t oneW zeroW
    let ansW := remapIdx N B m E.output
    let B' := B + E.gates.length
    let gs' := gs ++ E.gates.map (remapGate N B m) ++ ([Gate.mk GateOp.and [ansW, k + t], Gate.mk GateOp.not [B']] : List Gate)
    let zeroW' := Function.update zeroW t B'
    let oneW' := Function.update oneW t (B' + 1)
    (gs', oneW', zeroW')

theorem build_wire_lt (k : ℕ) (E : Circuit) : ∀ t : ℕ, ∀ i < t,
    (build k E t).2.1 i < 2 * k + 2 + (build k E t).1.length ∧
    (build k E t).2.2 i < 2 * k + 2 + (build k E t).1.length := by
  intro t
  induction t with
  | zero => intro _ hi; omega
  | succ t ih =>
    intro i hi
    set st := build k E t
    set N := 2 * k + 2
    set B := N + st.1.length
    set B' := B + E.gates.length
    change Function.update st.2.1 t (B' + 1) i < _ ∧ Function.update st.2.2 t B' i < _
    have hlen : N + (build k E (t + 1)).1.length = B' + 2 := by
      change N + (st.1 ++ E.gates.map (remapGate N B _) ++ [_, _]).length = B' + 2
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil]
      omega
    rw [hlen]
    by_cases hit : i = t
    · subst hit
      simp only [Function.update_self]
      omega
    · rw [Function.update_of_ne hit, Function.update_of_ne hit]
      have hprev := ih i (by omega)
      omega

theorem stepMap_lt (k : ℕ) (E : Circuit) (t : ℕ) :
    ∀ p < 2 * k + 2,
      stepMap k t (build k E t).2.1 (build k E t).2.2 p < 2 * k + 2 + (build k E t).1.length := by
  intro p hp
  unfold stepMap
  split
  · next hpk =>
    split
    · next hpt => exact (build_wire_lt k E t p hpt).1
    · split <;> omega
  · split
    · next hpk2 =>
      split
      · next hit => exact (build_wire_lt k E t (p - k) hit).2
      · split <;> omega
    · omega

theorem build_props (k : ℕ) (E : Circuit)
    (hfan : fanOK E.gates) (hrb : rbOK (2 * k + 2) E.gates)
    (hout : E.output < 2 * k + 2 + E.gates.length) (hnot : notCount E = 0) :
    ∀ t ≤ k,
      let st := build k E t
      st.1.length = (t + 1) * E.gates.length + 2 * t ∧
      notCount ⟨st.1, 0⟩ = t ∧
      fanOK st.1 ∧
      rbOK (2 * k + 2) st.1 := by
  intro t ht
  induction t with
  | zero =>
    refine ⟨by simp [build], ?_, hfan, hrb⟩
    simpa [build, notCount] using hnot
  | succ t ih =>
    obtain ⟨hlen, hnot_t, hfan_t, hrb_t⟩ := ih (by omega)
    set st := build k E t
    set N := 2 * k + 2
    set B := N + st.1.length
    set m := stepMap k t st.2.1 st.2.2
    set ansW := remapIdx N B m E.output
    set B' := B + E.gates.length
    have hm_bound : ∀ p < N, m p < B := stepMap_lt k E t
    have hansW : ansW < B' := by
      dsimp [ansW, remapIdx]
      split
      · next he => exact Nat.lt_of_lt_of_le (hm_bound _ he) (by omega)
      · omega
    have hlen_next : (build k E (t + 1)).1.length = (t + 1 + 1) * E.gates.length + 2 * (t + 1) := by
      change (st.1 ++ E.gates.map (remapGate N B m) ++ ([Gate.mk GateOp.and [ansW, k + t], Gate.mk GateOp.not [B']] : List Gate)).length = _
      simp only [List.length_append, List.length_map, List.length_cons, List.length_nil, hlen]
      ring
    have hnot_next : notCount ⟨(build k E (t + 1)).1, 0⟩ = t + 1 := by
      change notCount ⟨(st.1 ++ E.gates.map (remapGate N B m)) ++ ([Gate.mk GateOp.and [ansW, k + t], Gate.mk GateOp.not [B']] : List Gate), 0⟩ = t + 1
      rw [notCount_append _ _ 0 0, notCount_append _ _ 0 0,
        notCount_remap N B m E.gates 0,
        notCount_pair ansW (k + t) B' 0]
      have hnotE : notCount ⟨E.gates, 0⟩ = 0 := by simpa [notCount] using hnot
      omega
    have hfan_next : fanOK (build k E (t + 1)).1 := by
      change fanOK (st.1 ++ E.gates.map (remapGate N B m) ++ ([Gate.mk GateOp.and [ansW, k + t], Gate.mk GateOp.not [B']] : List Gate))
      apply fanOK_append (fanOK_append hfan_t (fanOK_map_remap N B m hfan))
      intro g hg
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hg
      rcases hg with rfl | rfl <;> simp
    have hrb_next : rbOK N (build k E (t + 1)).1 := by
      change rbOK N (st.1 ++ E.gates.map (remapGate N B m) ++ ([Gate.mk GateOp.and [ansW, k + t], Gate.mk GateOp.not [B']] : List Gate))
      have hrb1 := rbOK_append_map N st.1 E.gates m hrb_t hrb hm_bound
      intro j hj i hi
      set pre := st.1 ++ E.gates.map (remapGate N B m)
      have hpre_len : pre.length = st.1.length + E.gates.length := by simp [pre]
      have hB'_eq : B' = N + pre.length := by change N + st.1.length + E.gates.length = N + pre.length; omega
      rcases Nat.lt_or_ge j pre.length with hjp | hjp
      · rw [List.getD_append _ _ _ j hjp] at hi
        exact hrb1 j hjp i hi
      · rw [List.getD_append_right _ _ _ j hjp] at hi
        have hrem : j - pre.length = 0 ∨ j - pre.length = 1 := by
          simp only [List.length_append, List.length_cons, List.length_nil] at hj
          omega
        rcases hrem with h0 | h1
        · rw [h0] at hi
          simp only [List.getD_cons_zero, List.mem_cons, List.not_mem_nil, or_false] at hi
          rcases hi with rfl | rfl
          · omega
          · omega
        · rw [h1] at hi
          simp only [List.getD_cons_succ, List.getD_cons_zero, List.mem_singleton] at hi
          subst hi
          omega
    exact ⟨hlen_next, hnot_next, hfan_next, hrb_next⟩

theorem build_wires_stable (k : ℕ) (E : Circuit) (w : List Bool) (hw : w.length = 2 * k + 2) :
    ∀ t : ℕ, ∀ s ≤ t,
      (∀ i < s,
        (wf (build k E t).1 w).getD ((build k E t).2.1 i) false =
          (wf (build k E s).1 w).getD ((build k E s).2.1 i) false ∧
        (wf (build k E t).1 w).getD ((build k E t).2.2 i) false =
          (wf (build k E s).1 w).getD ((build k E s).2.2 i) false) ∧
      ∀ p < 2 * k + 2 + E.gates.length,
        (wf (build k E t).1 w).getD p false = (wf E.gates w).getD p false := by
  intro t
  induction t with
  | zero =>
    intro s hs
    have hs0 : s = 0 := by omega
    subst hs0
    exact ⟨fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  | succ t ih =>
    intro s hs
    have hsplit_gs : (build k E (t + 1)).1 = (build k E t).1 ++
        (E.gates.map (remapGate (2 * k + 2) (2 * k + 2 + (build k E t).1.length)
          (stepMap k t (build k E t).2.1 (build k E t).2.2)) ++
        ([Gate.mk GateOp.and [remapIdx (2 * k + 2) (2 * k + 2 + (build k E t).1.length)
          (stepMap k t (build k E t).2.1 (build k E t).2.2) E.output, k + t],
          Gate.mk GateOp.not [2 * k + 2 + (build k E t).1.length + E.gates.length]] : List Gate)) := by
      simp [build, List.append_assoc]
    have hlenE : 2 * k + 2 + E.gates.length ≤ (wf (build k E t).1 w).length := by
      rw [wf_len, hw]
      clear ih hs s
      induction t with
      | zero => simp [build]
      | succ t' iht' =>
        simp [build, List.length_append]
        omega
    have hbase : ∀ p < 2 * k + 2 + E.gates.length,
        (wf (build k E (t + 1)).1 w).getD p false = (wf E.gates w).getD p false := by
      intro p hp
      rw [hsplit_gs, wf_append, wf_getD_old _ _ p (by omega)]
      exact (ih t le_rfl).2 p hp
    refine ⟨?_, hbase⟩
    intro i hi
    rcases Nat.lt_or_ge s (t + 1) with hst | hst
    · have hst' : s ≤ t := by omega
      have hpre := (ih s hst').1 i hi
      have hne : i ≠ t := by omega
      change (wf (build k E (t + 1)).1 w).getD (Function.update (build k E t).2.1 t _ i) false = _ ∧
        (wf (build k E (t + 1)).1 w).getD (Function.update (build k E t).2.2 t _ i) false = _
      rw [Function.update_of_ne hne, Function.update_of_ne hne]
      have hlt := build_wire_lt k E t i (by omega)
      have hlen_t : (wf (build k E t).1 w).length = 2 * k + 2 + (build k E t).1.length := by
        rw [wf_len, hw]
      rw [hsplit_gs, wf_append, wf_getD_old _ _ _ (by omega), wf_getD_old _ _ _ (by omega)]
      exact hpre
    · have hseq : s = t + 1 := by omega
      subst hseq
      exact ⟨rfl, rfl⟩

theorem main :
    letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
    let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
      PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
    let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
    let word := fun {k : Nat} (ones zeros : Finset (Fin k)) =>
      List.ofFn (fun j : Fin k => decide (j ∈ ones)) ++
      List.ofFn (fun j : Fin k => decide (j ∈ zeros)) ++ [false,true]
    let fits := fun {k : Nat} (X I O : Finset (Fin k)) => X ⊆ I ∧ Finset.univ \ X ⊆ O
    ∀ (k : Nat) (W : Finset (Finset (Fin k))) (E : PEqualNP.CircuitLowerBounds.Circuit),
      pos (2*k) E →
      (∀ I O : Finset (Fin k), I ∪ O=Finset.univ →
        ((E.wires (word I O)).getD E.output false=true ↔ ∃ X ∈ W, fits X I O)) →
      ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat), valid (2*k) D ∧
        D.size ≤ (k+1)*E.size+2*k ∧ PEqualNP.NotBracket.notCount D ≤ k ∧
        (∀ j, tap j<2*k+2+D.size) ∧
        ∀ I O : Finset (Fin k), I ∪ O=Finset.univ →
          let ws := D.wires (word I O)
          let X := Finset.univ.filter (fun j : Fin k => ws.getD (tap j) false=true)
          (ws.getD D.output false=true ↔ ∃ Y ∈ W, fits Y I O) ∧
          (ws.getD D.output false=true → X ∈ W ∧ fits X I O ∧
            ∀ Y ∈ W, fits Y I O → Y ≠ X →
              ∃ j : Fin k, j ∉ X ∧ j ∈ Y ∧ ∀ i : Fin k, i<j → (i ∈ X ↔ i ∈ Y)) := by
  intro valid pos word fits k W E hEpos hE
  obtain ⟨⟨hEfan, hErb, hEout⟩, hEnot⟩ := hEpos
  have hEfan' : fanOK E.gates := hEfan
  have hErb' : rbOK (2 * k + 2) E.gates := hErb
  have hEout' : E.output < 2 * k + 2 + E.gates.length := hEout
  have hEprops := build_props k E hEfan' hErb' hEout' hEnot k le_rfl
  set stK := build k E k
  let D : Circuit := ⟨stK.1, E.output⟩
  let tap : Fin k → ℕ := fun j => stK.2.1 j.val
  refine ⟨D, tap, ⟨hEprops.2.2.1, hEprops.2.2.2, ?_⟩, ?_, ?_, ?_, ?_⟩
  · show E.output < 2 * k + 2 + stK.1.length
    rw [hEprops.1]; omega
  · show stK.1.length ≤ (k + 1) * E.gates.length + 2 * k
    exact Nat.le_of_eq hEprops.1
  · show notCount ⟨stK.1, E.output⟩ ≤ k
    change notCount ⟨stK.1, 0⟩ ≤ k
    exact Nat.le_of_eq hEprops.2.1
  · intro j
    exact (build_wire_lt k E k j.val j.isLt).1
  · intro I O hIO
    let w0 := word I O
    have hw0_len : w0.length = 2 * k + 2 := by
      simp [w0, word]
      omega
    have hD_out : (D.wires w0).getD D.output false = (E.wires w0).getD E.output false := by
      change (wf stK.1 w0).getD E.output false = (wf E.gates w0).getD E.output false
      exact (build_wires_stable k E w0 hw0_len k k le_rfl).2 E.output hEout'
    refine ⟨?_, ?_⟩
    · rw [hD_out]
      exact hE I O hIO
    · intro hsat
      rw [hD_out, hE I O hIO] at hsat
      have hInv : ∀ t ≤ k,
          let st := build k E t
          let ws := wf st.1 w0
          let b1 := fun i : Fin k => ws.getD (st.2.1 i.val) false
          let b0 := fun i : Fin k => ws.getD (st.2.2 i.val) false
          (∀ i : Fin k, i.val < t →
            (b1 i = !b0 i) ∧ (b1 i = true → i ∈ I) ∧ (b0 i = true → i ∈ O)) ∧
          (∃ Z ∈ W, fits Z I O ∧ ∀ i : Fin k, i.val < t → decide (i ∈ Z) = b1 i) ∧
          (∀ Y ∈ W, fits Y I O →
            (∀ i : Fin k, i.val < t → (i ∈ Y ↔ b1 i = true)) ∨
            (∃ j : Fin k, j.val < t ∧ b1 j = false ∧ j ∈ Y ∧
              ∀ i : Fin k, i < j → (i ∈ Y ↔ b1 i = true))) := by
        intro t ht
        induction t with
        | zero =>
          refine ⟨fun _ hi => by omega, ?_, fun Y _ _ => Or.inl (fun _ hi => by omega)⟩
          exact hsat
        | succ t ih =>
          obtain ⟨hpair_t, ⟨Z, hZW, hZfits, hZeq⟩, hlex_t⟩ := ih (by omega)
          set st := build k E t
          set ws := wf st.1 w0
          set N := 2 * k + 2
          set B := N + st.1.length
          set m := stepMap k t st.2.1 st.2.2
          set ansW := remapIdx N B m E.output
          set B' := B + E.gates.length
          set gsE := E.gates.map (remapGate N B m)
          have hws_len : ws.length = B := by rw [wf_len, hw0_len]
          let b1_t : Fin k → Bool := fun i => ws.getD (st.2.1 i.val) false
          let b0_t : Fin k → Bool := fun i => ws.getD (st.2.2 i.val) false
          let I_t : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
            if i.val < t then b1_t i = true else (i.val ≠ t ∧ i ∈ I)
          let O_t : Finset (Fin k) := Finset.univ.filter fun i : Fin k =>
            if i.val < t then b0_t i = true else (if i.val = t then True else i ∈ O)
          have hIO_t : I_t ∪ O_t = Finset.univ := by
            apply Finset.ext
            intro i
            simp only [Finset.mem_union, Finset.mem_univ, iff_true, Finset.mem_filter, true_and, I_t, O_t]
            by_cases hit : i.val < t
            · simp only [hit, ↓reduceIte]
              have hp := (hpair_t i hit).1
              cases h0v : b0_t i <;> simp [h0v] at hp ⊢
              · right; rfl
              · left; exact hp
            · by_cases heq : i.val = t
              · right; simp [hit, heq]
              · simp only [hit, ↓reduceIte, heq, ne_eq, not_false_eq_true, true_and]
                have hio := Finset.ext_iff.1 hIO i
                simpa [Finset.mem_union, Finset.mem_univ] using hio
          have hw0_getD_L : ∀ p : Fin k, w0.getD p.val false = decide (p ∈ I) := by
            intro p
            simp [w0, word, List.getD_eq_getElem?_getD, List.getElem?_append_left, p.isLt]
          have hw0_getD_R : ∀ p : Fin k, w0.getD (k + p.val) false = decide (p ∈ O) := by
            intro p
            have h2 : k + p.val < (List.ofFn fun j : Fin k => decide (j ∈ I)).length +
                (List.ofFn fun j : Fin k => decide (j ∈ O)).length := by
              simp; omega
            have h3 : (List.ofFn fun j : Fin k => decide (j ∈ I)).length = k := by simp
            simp [w0, word, List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
              List.getElem?_append_right (by omega : k ≤ k + p.val), h3]
          have hw0_2k : w0.getD (2 * k) false = false := by
            have h1 : (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
                List.ofFn (fun j : Fin k => decide (j ∈ O))).length = 2 * k := by simp; omega
            rw [show w0 = (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
                List.ofFn (fun j : Fin k => decide (j ∈ O))) ++ [false, true] by rfl]
            rw [List.getD_append_right _ _ _ _ (by omega), h1, Nat.sub_self]
          have hw0_2k1 : w0.getD (2 * k + 1) false = true := by
            have h1 : (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
                List.ofFn (fun j : Fin k => decide (j ∈ O))).length = 2 * k := by simp; omega
            rw [show w0 = (List.ofFn (fun j : Fin k => decide (j ∈ I)) ++
                List.ofFn (fun j : Fin k => decide (j ∈ O))) ++ [false, true] by rfl]
            rw [List.getD_append_right _ _ _ _ (by omega), h1]
            have : 2 * k + 1 - 2 * k = 1 := by omega
            rw [this]
          let virt := word I_t O_t
          have hvirt_len : virt.length = N := by simp [virt, word, N]; omega
          have hvirt : ∀ p < N, virt.getD p false = ws.getD (m p) false := by
            intro p hp
            by_cases hpk : p < k
            · let pF : Fin k := ⟨p, hpk⟩
              have hvL : virt.getD p false = decide (pF ∈ I_t) := by
                simp [virt, word, List.getD_eq_getElem?_getD, List.getElem?_append_left, hpk, pF]
              rw [hvL]
              dsimp [m, stepMap]
              simp only [hpk, ↓reduceIte]
              by_cases hpt : p < t
              · simp only [hpt, ↓reduceIte]
                have hmem : pF ∈ I_t ↔ b1_t pF = true := by
                  simp [I_t, pF, hpt]
                by_cases hb : b1_t pF = true
                · have : pF ∈ I_t := hmem.2 hb
                  simp [this, hb, b1_t, pF]
                · have hbf : b1_t pF = false := Bool.eq_false_iff.2 hb
                  have : pF ∉ I_t := by rw [hmem]; exact hb
                  simp [this, hbf, b1_t, pF]
              · simp only [hpt, ↓reduceIte]
                by_cases heq : p = t
                · simp only [heq, ↓reduceIte]
                  have hnotmem : pF ∉ I_t := by
                    simp [I_t, pF, hpt, heq]
                  have h2klt : 2 * k < w0.length := by rw [hw0_len]; omega
                  have hold : ws.getD (2 * k) false = false := by
                    rw [wf_getD_old _ _ _ h2klt, hw0_2k]
                  simp [hnotmem, hold]
                · simp only [heq, ↓reduceIte]
                  have hplt : p < w0.length := by rw [hw0_len]; omega
                  have hold : ws.getD p false = w0.getD p false := wf_getD_old _ _ _ hplt
                  rw [hold, hw0_getD_L pF]
                  have hmem : pF ∈ I_t ↔ pF ∈ I := by
                    simp [I_t, pF, hpt, heq]
                  by_cases hpI : pF ∈ I
                  · simp [hmem.2 hpI, hpI]
                  · simp [mt hmem.1 hpI, hpI]
            · by_cases hpk2 : p < 2 * k
              · have hik : p - k < k := by omega
                let iF : Fin k := ⟨p - k, hik⟩
                have hvR : virt.getD p false = decide (iF ∈ O_t) := by
                  have h2 : p < (List.ofFn fun j : Fin k => decide (j ∈ I_t)).length +
                      (List.ofFn fun j : Fin k => decide (j ∈ O_t)).length := by
                    simp; omega
                  have h3 : (List.ofFn fun j : Fin k => decide (j ∈ I_t)).length = k := by simp
                  simp [virt, word, List.getD_eq_getElem?_getD, List.getElem?_append_left h2,
                    List.getElem?_append_right (by omega : k ≤ p), h3, iF]
                rw [hvR]
                dsimp [m, stepMap]
                simp only [hpk, ↓reduceIte, hpk2]
                by_cases hit : p - k < t
                · simp only [hit, ↓reduceIte]
                  have hmem : iF ∈ O_t ↔ b0_t iF = true := by
                    simp [O_t, iF, hit]
                  by_cases hb : b0_t iF = true
                  · simp [hmem.2 hb, hb, b0_t, iF]
                  · have hbf : b0_t iF = false := Bool.eq_false_iff.2 hb
                    simp [mt hmem.1 hb, hbf, b0_t, iF]
                · simp only [hit, ↓reduceIte]
                  by_cases heq : p - k = t
                  · simp only [heq, ↓reduceIte]
                    have hmem : iF ∈ O_t := by simp [O_t, iF, hit, heq]
                    have h2k1lt : 2 * k + 1 < w0.length := by rw [hw0_len]; omega
                    have hold : ws.getD (2 * k + 1) false = true := by
                      rw [wf_getD_old _ _ _ h2k1lt, hw0_2k1]
                    simp [hmem, hold]
                  · simp only [heq, ↓reduceIte]
                    have hplt : p < w0.length := by rw [hw0_len]; omega
                    have hold : ws.getD p false = w0.getD p false := wf_getD_old _ _ _ hplt
                    have hpk_eq : k + iF.val = p := by change k + (p - k) = p; omega
                    rw [hold, ← hpk_eq, hw0_getD_R iF]
                    have hmem : iF ∈ O_t ↔ iF ∈ O := by
                      simp [O_t, iF, hit, heq]
                    by_cases hiO : iF ∈ O
                    · simp [hmem.2 hiO, hiO]
                    · simp [mt hmem.1 hiO, hiO]
              · have hp_cases : p = 2 * k ∨ p = 2 * k + 1 := by omega
                dsimp [m, stepMap]
                simp only [hpk, ↓reduceIte, hpk2]
                rcases hp_cases with rfl | rfl
                · have hlt : 2 * k < w0.length := by rw [hw0_len]; omega
                  rw [wf_getD_old _ _ _ hlt, hw0_2k]
                  have hlen1 : (List.ofFn (fun j : Fin k => decide (j ∈ I_t)) ++
                      List.ofFn (fun j : Fin k => decide (j ∈ O_t))).length = 2 * k := by simp; omega
                  rw [show virt = (List.ofFn (fun j : Fin k => decide (j ∈ I_t)) ++
                      List.ofFn (fun j : Fin k => decide (j ∈ O_t))) ++ [false, true] by rfl]
                  rw [List.getD_append_right _ _ _ _ (by omega), hlen1, Nat.sub_self]
                · have hlt : 2 * k + 1 < w0.length := by rw [hw0_len]; omega
                  rw [wf_getD_old _ _ _ hlt, hw0_2k1]
                  have hlen1 : (List.ofFn (fun j : Fin k => decide (j ∈ I_t)) ++
                      List.ofFn (fun j : Fin k => decide (j ∈ O_t))).length = 2 * k := by simp; omega
                  rw [show virt = (List.ofFn (fun j : Fin k => decide (j ∈ I_t)) ++
                      List.ofFn (fun j : Fin k => decide (j ∈ O_t))) ++ [false, true] by rfl]
                  rw [List.getD_append_right _ _ _ _ (by omega), hlen1]
                  have : 2 * k + 1 - 2 * k = 1 := by omega
                  rw [this]
          have hans_eq : (wf gsE ws).getD ansW false = (E.wires virt).getD E.output false :=
            splice_eval N E B m (stepMap_lt k E t) ws hws_len virt hvirt_len hvirt hErb' hEout'
          set wsE := wf gsE ws
          have hwsE_len : wsE.length = B' := by
            rw [wf_len, hws_len]
            simp [gsE, B']
          have hkt_w0 : k + t < w0.length := by rw [hw0_len]; omega
          let tF : Fin k := ⟨t, by omega⟩
          have hkt_val : wsE.getD (k + t) false = decide (tF ∈ O) := by
            have h1 : wsE.getD (k + t) false = ws.getD (k + t) false :=
              wf_getD_old gsE ws (k + t) (by rw [hws_len]; dsimp [B, N]; omega)
            have h2 : ws.getD (k + t) false = w0.getD (k + t) false := wf_getD_old st.1 w0 (k + t) hkt_w0
            rw [h1, h2, hw0_getD_R tF]
          have hstep_split : (build k E (t + 1)).1 =
              st.1 ++ gsE ++ ([Gate.mk GateOp.and [ansW, k + t], Gate.mk GateOp.not [B']] : List Gate) := by
            simp [build, st, gsE, B, N, m, ansW, B', List.append_assoc]
          set ws_next := wf (build k E (t + 1)).1 w0
          set ansVal := wsE.getD ansW false
          set zeroVal := ansVal && decide (tF ∈ O)
          have hstep_B' : ws_next.getD B' false = zeroVal := by
            have hws_next_eq : ws_next = wf ([Gate.mk GateOp.not [B']] : List Gate) (wf ([Gate.mk GateOp.and [ansW, k + t]] : List Gate) wsE) := by
              simp [ws_next, hstep_split, wf_append, wsE, gsE, ws]
            have hlen1 : (wf ([Gate.mk GateOp.and [ansW, k + t]] : List Gate) wsE).length = B' + 1 := by
              rw [wf_len, hwsE_len]
              simp only [List.length_cons, List.length_nil]
            rw [hws_next_eq, wf_getD_old _ _ B' (by omega), wf_cons, wf_nil]
            rw [← hwsE_len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
            simp [GateOp.eval, hkt_val, zeroVal, ansVal]
          have hstep_B'1 : ws_next.getD (B' + 1) false = !zeroVal := by
            have hws_next_eq : ws_next = wf ([Gate.mk GateOp.not [B']] : List Gate) (wf ([Gate.mk GateOp.and [ansW, k + t]] : List Gate) wsE) := by
              simp [ws_next, hstep_split, wf_append, wsE, gsE, ws]
            have hB'val : (wf ([Gate.mk GateOp.and [ansW, k + t]] : List Gate) wsE).getD B' false = zeroVal := by
              rw [wf_cons, wf_nil, ← hwsE_len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
              simp [GateOp.eval, hkt_val, zeroVal, ansVal]
            have hlen1 : (wf ([Gate.mk GateOp.and [ansW, k + t]] : List Gate) wsE).length = B' + 1 := by
              rw [wf_len, hwsE_len]
              simp only [List.length_cons, List.length_nil]
            rw [hws_next_eq, wf_cons, wf_nil]
            have hB'len : B' + 1 = (wf ([Gate.mk GateOp.and [ansW, k + t]] : List Gate) wsE).length := by omega
            conv_lhs => rw [hB'len, List.getD_append_right _ _ _ _ le_rfl, Nat.sub_self]
            simp [GateOp.eval, hB'val]
          have hstab : ∀ i : Fin k, i.val < t →
              ws_next.getD ((build k E (t + 1)).2.1 i.val) false = b1_t i ∧
              ws_next.getD ((build k E (t + 1)).2.2 i.val) false = b0_t i := by
            intro i hi
            exact (build_wires_stable k E w0 hw0_len (t + 1) t (by omega)).1 i.val hi
          have hnew_t :
              ws_next.getD ((build k E (t + 1)).2.1 t) false = !zeroVal ∧
              ws_next.getD ((build k E (t + 1)).2.2 t) false = zeroVal := by
            change ws_next.getD (Function.update st.2.1 t (B' + 1) t) false = !zeroVal ∧
              ws_next.getD (Function.update st.2.2 t B' t) false = zeroVal
            rw [Function.update_self, Function.update_self]
            exact ⟨hstep_B'1, hstep_B'⟩
          have fits_to_IO : ∀ Y : Finset (Fin k), fits Y I O →
              (∀ i : Fin k, i.val < t → (i ∈ Y ↔ b1_t i = true)) → tF ∉ Y → fits Y I_t O_t := by
            intro Y hYfits hYeq htY
            refine ⟨?_, ?_⟩
            · intro i hiY
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, I_t]
              by_cases hit : i.val < t
              · simp only [hit, ↓reduceIte]
                exact (hYeq i hit).1 hiY
              · have hne : i.val ≠ t := by
                  intro heq
                  exact htY ((Fin.ext heq) ▸ hiY)
                simp only [hit, ↓reduceIte, hne, ne_eq, not_false_eq_true, true_and]
                exact hYfits.1 hiY
            · intro i hiNY
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiNY
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, O_t]
              by_cases hit : i.val < t
              · simp only [hit, ↓reduceIte]
                have hf : b1_t i = false := Bool.eq_false_iff.2 (fun h1 => hiNY ((hYeq i hit).2 h1))
                have hp := (hpair_t i hit).1
                rw [hf] at hp
                cases h0v : b0_t i <;> simp [h0v] at hp ⊢
              · by_cases heq : i.val = t
                · simp [hit, heq]
                · simp only [hit, ↓reduceIte, heq, ↓reduceIte]
                  exact hYfits.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiNY⟩)
          have fits_from_IO_t : ∀ Z' : Finset (Fin k), fits Z' I_t O_t → tF ∈ O →
              fits Z' I O ∧ ∀ i : Fin k, i.val < t → decide (i ∈ Z') = b1_t i := by
            intro Z' hZ'fits htO
            have hlt : ∀ i : Fin k, i.val < t → decide (i ∈ Z') = b1_t i := by
              intro i hit
              by_cases hiZ : i ∈ Z'
              · have hI := hZ'fits.1 hiZ
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, I_t, hit, ↓reduceIte] at hI
                simp [hiZ, hI]
              · have hO := hZ'fits.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiZ⟩)
                simp only [Finset.mem_filter, Finset.mem_univ, true_and, O_t, hit, ↓reduceIte] at hO
                have hp := (hpair_t i hit).1
                rw [hO] at hp
                simp [hiZ, hp]
            refine ⟨⟨?_, ?_⟩, hlt⟩
            · intro i hiZ
              have hI := hZ'fits.1 hiZ
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, I_t] at hI
              by_cases hit : i.val < t
              · simp only [hit, ↓reduceIte] at hI
                exact (hpair_t i hit).2.1 hI
              · simp only [hit, ↓reduceIte] at hI
                exact hI.2
            · intro i hiNZ
              simp only [Finset.mem_sdiff, Finset.mem_univ, true_and] at hiNZ
              have hO := hZ'fits.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, hiNZ⟩)
              simp only [Finset.mem_filter, Finset.mem_univ, true_and, O_t] at hO
              by_cases hit : i.val < t
              · simp only [hit, ↓reduceIte] at hO
                exact (hpair_t i hit).2.2 hO
              · by_cases heq : i.val = t
                · exact (Fin.ext heq).symm ▸ htO
                · simp only [hit, ↓reduceIte, heq, ↓reduceIte] at hO
                  exact hO
          have hZ_lt : ∀ i : Fin k, i.val < t → (i ∈ Z ↔ b1_t i = true) := by
            intro i hit
            have hz := hZeq i hit
            by_cases hiZ : i ∈ Z <;> simp [hiZ] at hz ⊢ <;> exact hz.symm
          have htF_in_I_of_zf : zeroVal = false → tF ∈ I := by
            intro hz0
            by_contra htNI
            have htNZ : tF ∉ Z := fun h => htNI (hZfits.1 h)
            have hZIOt : fits Z I_t O_t := fits_to_IO Z hZfits hZ_lt htNZ
            have hansT : ansVal = true := by
              change (wf gsE ws).getD ansW false = true
              rw [hans_eq]
              exact (hE I_t O_t hIO_t).2 ⟨Z, hZW, hZIOt⟩
            have hio := Finset.ext_iff.1 hIO tF
            have htO : tF ∈ O := by
              have : tF ∈ I ∨ tF ∈ O := by simpa [Finset.mem_union, Finset.mem_univ] using hio
              exact this.resolve_left htNI
            have hz1 : zeroVal = true := by simp [zeroVal, hansT, htO]
            rw [hz0] at hz1
            cases hz1
          have htF_in_O_of_zt : zeroVal = true → tF ∈ O := by
            intro hz1
            change (ansVal && decide (tF ∈ O)) = true at hz1
            cases htO : decide (tF ∈ O)
            · simp [htO] at hz1
            · exact decide_eq_true_iff.1 htO
          refine ⟨?_, ?_, ?_⟩
          · intro i hi
            rcases Nat.lt_or_ge i.val t with hit | hit
            · have hs := hstab i hit
              rw [hs.1, hs.2]
              exact hpair_t i hit
            · have heq : i.val = t := by omega
              have htie : i = tF := Fin.ext heq
              subst htie
              change ws_next.getD ((build k E (t + 1)).2.1 t) false = _ ∧ _
              rw [hnew_t.1, hnew_t.2]
              refine ⟨rfl, ?_, ?_⟩
              · intro hb1
                have hz0 : zeroVal = false := by cases hzv : zeroVal <;> simp [hzv] at hb1 ⊢
                exact htF_in_I_of_zf hz0
              · intro hz1
                exact htF_in_O_of_zt hz1
          · cases hzv : zeroVal
            · refine ⟨Z, hZW, hZfits, fun i hi => ?_⟩
              rcases Nat.lt_or_ge i.val t with hit | hit
              · rw [(hstab i hit).1]
                exact hZeq i hit
              · have heq : i.val = t := by omega
                have htie : i = tF := Fin.ext heq
                subst htie
                change decide (tF ∈ Z) = ws_next.getD ((build k E (t + 1)).2.1 t) false
                rw [hnew_t.1, hzv]
                simp only [Bool.not_false]
                have htZ : tF ∈ Z := by
                  by_contra htNZ
                  have hZIOt : fits Z I_t O_t := fits_to_IO Z hZfits hZ_lt htNZ
                  have hansT : ansVal = true := by
                    change (wf gsE ws).getD ansW false = true
                    rw [hans_eq]
                    exact (hE I_t O_t hIO_t).2 ⟨Z, hZW, hZIOt⟩
                  have htNO : tF ∉ O := fun htO => by
                    have hz1 : zeroVal = true := by simp [zeroVal, hansT, htO]
                    rw [hzv] at hz1
                    cases hz1
                  exact htNO (hZfits.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, htNZ⟩))
                simp [htZ]
            · have hansT : ansVal = true := by
                change (ansVal && decide (tF ∈ O)) = true at hzv
                cases ha : ansVal <;> simp [ha] at hzv ⊢
              have htO : tF ∈ O := htF_in_O_of_zt hzv
              have hE_virt : (E.wires virt).getD E.output false = true := by
                rw [← hans_eq]
                exact hansT
              obtain ⟨Z', hZ'W, hZ'IOt⟩ := (hE I_t O_t hIO_t).1 hE_virt
              obtain ⟨hZ'fits, hZ'lt⟩ := fits_from_IO_t Z' hZ'IOt htO
              refine ⟨Z', hZ'W, hZ'fits, fun i hi => ?_⟩
              rcases Nat.lt_or_ge i.val t with hit | hit
              · rw [(hstab i hit).1]
                exact hZ'lt i hit
              · have heq : i.val = t := by omega
                have htie : i = tF := Fin.ext heq
                subst htie
                change decide (tF ∈ Z') = ws_next.getD ((build k E (t + 1)).2.1 t) false
                rw [hnew_t.1, hzv]
                simp only [Bool.not_true]
                have htNZ' : tF ∉ Z' := fun h => by
                  have hI := hZ'IOt.1 h
                  simp [I_t] at hI
                simp [htNZ']
          · intro Y hYW hYfits
            rcases hlex_t Y hYW hYfits with hYeq | ⟨j, hjt, hj0, hjY, hjl⟩
            · have hY_lt : ∀ i : Fin k, i.val < t → (i ∈ Y ↔ b1_t i = true) := hYeq
              cases hzv : zeroVal
              · left
                intro i hi
                rcases Nat.lt_or_ge i.val t with hit | hit
                · rw [(hstab i hit).1]
                  exact hY_lt i hit
                · have heq : i.val = t := by omega
                  have htie : i = tF := Fin.ext heq
                  subst htie
                  change tF ∈ Y ↔ ws_next.getD ((build k E (t + 1)).2.1 t) false = true
                  rw [hnew_t.1, hzv]
                  simp only [Bool.not_false, iff_true]
                  by_contra htNY
                  have hYIOt : fits Y I_t O_t := fits_to_IO Y hYfits hY_lt htNY
                  have hansT : ansVal = true := by
                    change (wf gsE ws).getD ansW false = true
                    rw [hans_eq]
                    exact (hE I_t O_t hIO_t).2 ⟨Y, hYW, hYIOt⟩
                  have htNO : tF ∉ O := fun htO => by
                    have hz1 : zeroVal = true := by simp [zeroVal, hansT, htO]
                    rw [hzv] at hz1
                    cases hz1
                  exact htNO (hYfits.2 (Finset.mem_sdiff.2 ⟨Finset.mem_univ _, htNY⟩))
              · by_cases htY : tF ∈ Y
                · right
                  refine ⟨tF, by change t < t + 1; omega, ?_, htY, ?_⟩
                  · change ws_next.getD ((build k E (t + 1)).2.1 t) false = false
                    rw [hnew_t.1, hzv]
                  · intro i hi
                    have hit : i.val < t := Fin.lt_def.1 hi
                    rw [(hstab i hit).1]
                    exact hY_lt i hit
                · left
                  intro i hi
                  rcases Nat.lt_or_ge i.val t with hit | hit
                  · rw [(hstab i hit).1]
                    exact hY_lt i hit
                  · have heq : i.val = t := by omega
                    have htie : i = tF := Fin.ext heq
                    subst htie
                    change tF ∈ Y ↔ ws_next.getD ((build k E (t + 1)).2.1 t) false = true
                    rw [hnew_t.1, hzv]
                    simp [htY]
            · right
              refine ⟨j, by omega, ?_, hjY, ?_⟩
              · rw [(hstab j hjt).1]
                exact hj0
              · intro i hi
                have hit : i.val < t := Nat.lt_trans (Fin.lt_def.1 hi) hjt
                rw [(hstab i hit).1]
                exact hjl i hi
      obtain ⟨hpair_K, ⟨Z, hZW, hZfits, hZeq⟩, hlex_K⟩ := hInv k le_rfl
      let X := Finset.univ.filter (fun j : Fin k => (D.wires (word I O)).getD (tap j) false = true)
      have hXZ : Z = X := by
        apply Finset.ext
        intro j
        have hz := hZeq j j.isLt
        change decide (j ∈ Z) = (D.wires w0).getD (tap j) false at hz
        simp only [X, Finset.mem_filter, Finset.mem_univ, true_and]
        by_cases hjZ : j ∈ Z
        · simp [hjZ] at hz ⊢
          exact hz.symm
        · simp [hjZ] at hz ⊢
          intro hT
          rw [hT] at hz
          cases hz
      rw [← hXZ]
      refine ⟨hZW, hZfits, ?_⟩
      intro Y hYW hYfits hYX
      rcases hlex_K Y hYW hYfits with hYeq | ⟨j, _, hj0, hjY, hjl⟩
      · exfalso
        apply hYX
        apply Finset.ext
        intro i
        have h1 := hYeq i i.isLt
        have h2 := hZeq i i.isLt
        change decide (i ∈ Z) = (D.wires w0).getD (tap i) false at h2
        rw [h1]
        by_cases hiZ : i ∈ Z
        · simp [hiZ] at h2 ⊢; exact h2.symm
        · simp [hiZ] at h2 ⊢; intro hT; rw [hT] at h2; cases h2
      · refine ⟨j, ?_, hjY, ?_⟩
        · intro hjZ
          have h2 := hZeq j j.isLt
          change decide (j ∈ Z) = (D.wires w0).getD (tap j) false at h2
          rw [hj0] at h2
          simp [hjZ] at h2
        · intro i hi
          have h1 := hjl i hi
          have h2 := hZeq i i.isLt
          change decide (i ∈ Z) = (D.wires w0).getD (tap i) false at h2
          rw [h1]
          by_cases hiZ : i ∈ Z
          · simp [hiZ] at h2 ⊢; exact h2.symm
          · simp [hiZ] at h2 ⊢; intro hT; rw [hT] at h2; cases h2

end PEqualNP.Outside.L_lib_1481

theorem PEqualNP.Outside.L_lib_1481 :
letI : ∀ Q : Prop, Decidable Q := Classical.propDecidable
let valid := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => PEqualNP.MetaComplexity.FanInTwo D ∧
  PEqualNP.MetaComplexity.NestedCover.ReadsBack (h+2) D ∧ D.output < h+2+D.size
let pos := fun (h : Nat) (D : PEqualNP.CircuitLowerBounds.Circuit) => valid h D ∧ PEqualNP.NotBracket.notCount D=0
let word := fun {k : Nat} (ones zeros : Finset (Fin k)) =>
  List.ofFn (fun j : Fin k => decide (j ∈ ones)) ++
  List.ofFn (fun j : Fin k => decide (j ∈ zeros)) ++ [false,true]
let fits := fun {k : Nat} (X I O : Finset (Fin k)) => X ⊆ I ∧ Finset.univ \ X ⊆ O
∀ (k : Nat) (W : Finset (Finset (Fin k))) (E : PEqualNP.CircuitLowerBounds.Circuit),
  pos (2*k) E →
  (∀ I O : Finset (Fin k), I ∪ O=Finset.univ →
    ((E.wires (word I O)).getD E.output false=true ↔ ∃ X ∈ W, fits X I O)) →
  ∃ (D : PEqualNP.CircuitLowerBounds.Circuit) (tap : Fin k → Nat), valid (2*k) D ∧
    D.size ≤ (k+1)*E.size+2*k ∧ PEqualNP.NotBracket.notCount D ≤ k ∧
    (∀ j, tap j<2*k+2+D.size) ∧
    ∀ I O : Finset (Fin k), I ∪ O=Finset.univ →
      let ws := D.wires (word I O)
      let X := Finset.univ.filter (fun j : Fin k => ws.getD (tap j) false=true)
      (ws.getD D.output false=true ↔ ∃ Y ∈ W, fits Y I O) ∧
      (ws.getD D.output false=true → X ∈ W ∧ fits X I O ∧
        ∀ Y ∈ W, fits Y I O → Y ≠ X →
          ∃ j : Fin k, j ∉ X ∧ j ∈ Y ∧ ∀ i : Fin k, i<j → (i ∈ X ↔ i ∈ Y)) :=
  PEqualNP.Outside.L_lib_1481.main
