module

public import ProverAsm.Bus.X64.Sort.DriftB.Down
public import ProverAsm.Bus.X64.Sort.Cells.Fn
public import ProverAsm.Bus.X64.Sort.Cells.Seg
public meta import ProverAsm.Bus.X64.Sort.Cells.Ev
public meta import Bridge.ProverX64V3Clmul.Code.Bus.LeafLeafBlockClosure04

import ProverAsm.Heavy

/-!
# `drift::sort<&LeafBlock>`: the merge of two runs

From directive 337 to 255: the shorter run is copied to the scratch, the merge loop runs from the front or from the back, and what is left in the scratch is copied back. `merge_step`: the two sorted runs of a stable segment become one sorted run.
-/

namespace ProverAsm.Bus.X64.Sort.DriftB

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Bus.X64.Sort.Cells
open ProverX64V3Clmul.Bus.LeafLeafBlockClosure04

public section

/-- The words of the frame up to `64(%rsp)`, and those from `72(%rsp)`; `memcpy`'s GOT slot. -/
@[expose] def rsM : List Rg := [{ c := 9, al := [(.reg .rsp, 8), (.bin .sub .W64 (.reg .rsp) (.lit 8), 0)] },
  { c := 7, al := [(.bin .add .W64 (.reg .rsp) (.lit 80), 8), (.bin .add .W64 (.reg .rsp) (.lit 112), 40)] }, { ro := true, al := [(.label "memcpy@GOTPCREL", 0)] }]

sym_walk wM1 := run code jumpTargets [255] 337 (S0 rsM)
sym_walk wM2 := run code jumpTargets [360, 385] 354 (S0 rsM)
sym_walk wM3 := run code jumpTargets [255] 247 (S0 rsM)
sym_walk wM4 := run code jumpTargets [255] 251 (S0 rsM)

/-- The frame of `drift::sort`: the flag at `68(%rsp)`, the runs' depths from `134(%rsp)`. -/
structure DFrame (Z : Ctx) : Prop where
  F : Z.F = 792
  h1 : Z.h1 = 142
  h2 : Z.h2 = 208
  q : Z.q = 76

variable [Host] {k : Nat} {Z : Ctx} {A B : Abs} {m d : MachineData}

omit [Host] in
/-- The regions of the frame. -/
theorem dframe_ok (hf : DFrame Z) : OkAll Z [.f 0, .f 80, .g] rsM := by
  simp only [rsM, OkAll, Ctx.OkR, Loc.sz, Loc.wr, hf.F, hf.h1, hf.h2, hf.q]
  simp

theorem dframe_al {ls : List Loc} (hg : Z.got = (Kraken.label! "memcpy@GOTPCREL").toBitVec) (hsp : A.r .rsp = Z.fb + 8#64) : AlAll Z A ls [.f 0, .f 80, .g] rsM := by
  simp only [rsM, AlAll, AlOne, and_true]
  cells []
  simp only [Ctx.addr, hsp, hg, oi_zero, and_true]
  simp only [show BitVec.ofInt 64 8 = BitVec.ofNat 64 8 from rfl, show BitVec.ofInt 64 40 = BitVec.ofNat 64 40 from rfl]
  exact ⟨⟨by adr, by adr⟩, by adr, by adr⟩

/-- What a merge of the `n` words from `lo` keeps: every cell but these, the scratch and the word that a call pushes. -/
@[expose] def Kp (Z : Ctx) (lo n : Nat) (A B : Abs) : Prop := ∀ l, Z.OkR l 1 → (∀ i, l ≠ .b i) → (∀ i < n, l ≠ .v (lo + i)) → l ≠ .f 0 → B.M l = A.M l

/-- At the copy back (directive 247): what is left in the scratch goes to the slice's word `t`; then the run from `lo` is `L`. -/
structure Rest (Z : Ctx) (lo : Nat) (L : List (BitVec 64)) (A : Abs) (s t n : Nat) : Prop where
  rsi : A.r .rsi = Z.b + BitVec.ofNat 64 (8 * s)
  r13 : A.r .r13 = Z.v + BitVec.ofNat 64 (8 * t)
  rdx : A.r .rdx = Z.b + BitVec.ofNat 64 (8 * (s + n))
  hs : s + n ≤ Z.NB
  ht : t + n ≤ Z.N
  lot : lo ≤ t
  tL : t + n ≤ lo + L.length
  v : ∀ i (h : i < L.length), (if t ≤ lo + i ∧ lo + i < t + n then A.M (.b (s + (lo + i - t))) else A.M (.v (lo + i))) = L[i]

omit [Host] in
/-- The merge from the front ends at the copy back. -/
theorem Up.toRest {K : BitVec 64 → BitVec 64} {lo a c : Nat} {l r : List (BitVec 64)} {A0 : Abs} (h : Up Z K lo l r A0 A a c) (he : a = l.length ∨ c = r.length) (hlo : lo + l.length + r.length ≤ Z.N) (hb : l.length ≤ Z.NB) :
    Rest Z lo (l.merge r (le K)) A a (lo + a + c) (l.length - a) := by
  have hlen : (l.merge r (le K)).length = l.length + r.length := List.length_merge ..
  have ha := h.ha
  have hc := h.hc
  refine ⟨h.rsi, h.r13, by rw [h.rdx, show a + (l.length - a) = l.length by omega], by omega, by omega, by omega, by omega, fun i hi ↦ ?_⟩
  by_cases hd : i < a + c
  · rw [ite_eq_right (by omega)]; exact h.done i hd hi
  · have hrest := congrArg (fun L : List (BitVec 64) ↦ L[i - (a + c)]?) h.rest
    simp only [List.getElem?_drop, show a + c + (i - (a + c)) = i by omega, List.getElem?_eq_getElem hi] at hrest
    rcases he with he | he
    · rw [ite_eq_right (by omega), show lo + i = lo + l.length + (i - l.length) by omega, h.right (i - l.length) (by omega) (by omega)]
      rw [List.drop_eq_nil_of_le (Nat.le_of_eq he.symm), List.nil_merge, List.getElem?_drop, show c + (i - (a + c)) = i - l.length by omega, List.getElem?_eq_getElem (by omega)] at hrest
      exact (Option.some.inj hrest).symm
    · rw [ite_eq_left (by omega), h.left _ (by omega)]
      rw [show List.drop c r = [] from List.drop_eq_nil_of_le (Nat.le_of_eq he.symm), List.merge_right, List.getElem?_drop, List.getElem?_eq_getElem (by omega)] at hrest
      rw [Option.some.inj hrest]
      congr 1; omega

omit [Host] in
/-- The merge from the back ends at the copy back. -/
theorem Down.toRest {K : BitVec 64 → BitVec 64} {lo a c : Nat} {l r : List (BitVec 64)} {A0 : Abs} (h : Down Z K lo l r A0 A a c) (he : a = 0 ∨ c = 0) (h13 : A.r .r13 = Z.v + BitVec.ofNat 64 (8 * (lo + a))) (hsi : A.r .rsi = Z.b)
    (hlo : lo + l.length + r.length ≤ Z.N) (hb : r.length ≤ Z.NB) : Rest Z lo (l.merge r (le K)) A 0 (lo + a) c := by
  have hlen : (l.merge r (le K)).length = l.length + r.length := List.length_merge ..
  have ha := h.ha
  have hc := h.hc
  refine ⟨by rw [hsi]; simp, h13, by rw [h.rdx, Nat.zero_add], by omega, by omega, by omega, by omega, fun i hi ↦ ?_⟩
  by_cases hd : a + c ≤ i
  · rw [ite_eq_right (by omega)]; exact h.done i hd hi
  · have hrest := congrArg (fun L : List (BitVec 64) ↦ L[i]?) h.rest
    simp only [List.getElem?_take, ite_eq_left (show i < a + c by omega), List.getElem?_eq_getElem hi] at hrest
    rcases he with rfl | rfl
    · rw [ite_eq_left (by omega), h.right _ (by omega)]
      rw [List.take_zero, List.nil_merge, List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)] at hrest
      rw [Option.some.inj hrest]
      congr 1; omega
    · rw [ite_eq_right (by omega), h.left _ (by omega) (by omega)]
      rw [List.take_zero, List.merge_right, List.getElem?_take, ite_eq_left (by omega), List.getElem?_eq_getElem (by omega)] at hrest
      exact (Option.some.inj hrest).symm

variable {rt : Runtime} {S Sc : Nat} {R : BitVec 64} {Q : MachineState → Prop}

omit [Host] in
theorem dframe_ap : ApAll [.f 0, .f 80, .g] rsM := by simp [rsM, ApAll, ApOne, Loc.Apart]

/-- **The copy back** (247 to 255). -/
theorem copy_back (hp : Placed code k) (hb : Body rt S 784 Z R m) (hf : DFrame Z) (hcp : MemcpySpec rt Sc) (hS : Sc + 784 ≤ S) {lo s t n : Nat} {L : List (BitVec 64)} (hL : lo + L.length ≤ Z.N) (h : Rest Z lo L A s t n) (hsp : A.r .rsp = Z.fb + 8#64)
    (hg : A.M .g = (Kraken.label! "memcpy").toBitVec) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 247))
    (cont : ∀ B st', Rel Z B m st'.data → st'.pc = Host.addrOf (k + 255) → (∀ i (h : i < L.length), B.M (.v (lo + i)) = L[i]) → Kp Z lo L.length A B → B.r .rsp = Z.fb + 8#64 → B.r .r12 = A.r .r12 → B.r .r15 = A.r .r15 → B.r .rbp = A.r .rbp →
      B.r .r11 = B.M (.f 32) → B.r .r9 = B.M (.f 64) → B.r .r8 = B.M (.f 48) → B.r .rdx = B.M (.f 88) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have ho := hb.base.ok
  have hok := dframe_ok hf
  have hvs := ho.vs
  have hbs := ho.bs
  have h1 := h.hs; have h2 := h.ht; have h3 := h.lot; have h4 := h.tL
  refine go (ri := 251) (A := A.ret (k + 251)) (ls := [.f 0, .f 80, .g]) hp wM3 (by decide +kernel) ho rfl (hR.ret _) hpc hok dframe_ap (dframe_al hb.base.gotl hsp) ?_
  refine ⟨fun st1 hR1 _ hs1 ↦ ?_, trivial⟩
  generalize hB : next _ _ _ = B at hR1
  have hM : ∀ l, B.M l = if l = .f 0 then (Host.addrOf (k + 251)).toBitVec else A.M l := fun l ↦ by rw [← hB]; states; cells [Abs.ret]
  have hpc1 : st1.pc = Kraken.label! "memcpy" := by
    have := hs1.1
    cells [Abs.ret, hg] at this
    rw [this]; exact Int64.ofBitVec_toBitVec _
  have hret : retOf st1.data = Host.addrOf (k + 251) := hs1.2
  refine hb.copy hcp hS (by decide) hR1 (by rw [← hB]; states; cells [Abs.ret, hsp]; adr) hpc1 (t := .v t) (s := .b s) (n := n) h.ht h.hs (.inl ⟨_, _, rfl, rfl⟩) (by rw [← hB]; states; cells [Abs.ret]; exact h.r13) (by rw [← hB]; states; cells [Abs.ret]; exact h.rsi)
    (by rw [← hB]; states; cells [Abs.ret, h.rdx, h.rsi]; adr) fun A2 st2 hR2 hpc2 hsp2 hsv2 hcp2 hk2 ↦ ?_
  refine go (ri := 0) (A := A2.ret (k + 0)) (ls := [.f 0, .f 80, .g]) hp wM4 (by decide +kernel) ho rfl (hR2.ret _) (hpc2.trans hret) hok dframe_ap (dframe_al hb.base.gotl hsp2) ?_
  refine ⟨fun st3 hR3 _ hs3 ↦ ?_, trivial⟩
  generalize hC : next _ _ _ = C at hR3
  have hMC : ∀ l, C.M l = A2.M l := fun l ↦ by rw [← hC]; states; cells [Abs.ret]
  have keep : ∀ l, Z.OkR l 1 → (∀ i < n, l ≠ .v (t + i)) → l ≠ .f 0 → C.M l = A.M l := fun l hl n1 n2 ↦ by
    rw [hMC, hk2 l hl (fun j hj he ↦ n1 j hj he.symm) n2 (fun i hi he ↦ by subst he; have := hl.2.1; rw [hf.q] at this; omega) (fun i hi he ↦ by subst he; have := hl.1; rw [hf.h1] at this; omega), hM, ite_eq_right n2]
  have sv : ∀ r, calleeSaved r = true → A2.r r = B.r r := hsv2
  refine cont C st3 hR3 hs3 (fun i hi ↦ ?_) (fun l hl _ n2 n3 ↦ keep l hl (fun i hi he ↦ n2 (t + i - lo) (by omega) (by rw [he]; congr 1; omega)) n3) (by rw [← hC]; states; cells [Abs.ret, hsp2])
    (by rw [← hC]; states; cells [Abs.ret]; rw [sv _ rfl, ← hB]; states; cells [Abs.ret]) (by rw [← hC]; states; cells [Abs.ret]; rw [sv _ rfl, ← hB]; states; cells [Abs.ret]) (by rw [← hC]; states; cells [Abs.ret]; rw [sv _ rfl, ← hB]; states; cells [Abs.ret])
    (by rw [hMC, ← hC]; states; cells [Abs.ret]) (by rw [hMC, ← hC]; states; cells [Abs.ret]) (by rw [hMC, ← hC]; states; cells [Abs.ret]) (by rw [hMC, ← hC]; states; cells [Abs.ret])
  rw [← h.v i hi]
  by_cases hin : t ≤ lo + i ∧ lo + i < t + n
  · rw [ite_eq_left hin, hMC]
    have := hcp2 (lo + i - t) (by omega)
    simp only [Loc.add, show t + (lo + i - t) = lo + i by omega] at this
    rw [this, hM, ite_eq_right (by simp)]
  · rw [ite_eq_right hin]
    exact keep _ (show lo + i + 1 ≤ Z.N by omega) (fun j hj he ↦ hin (by simp only [Loc.v.injEq] at he; omega)) (by simp)

omit [Host] in
/-- The order by the keys of an abstract state is the order by the keys `K` on the blocks. -/
theorem srt_keys {K K' : BitVec 64 → BitVec 64} {l : List (BitVec 64)} (hP : ∀ x ∈ l, K' x = K x) (h : Srt K l) : Srt K' l :=
  List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ by unfold Lt' at h ⊢; rw [hP x hx, hP y hy]; exact h) h

set_option maxHeartbeats 2000000 in
/-- **The merge of two runs** (337 to 255): `a` words from `lo` and `c` words after them. -/
theorem merge_step (hp : Placed code k) (hb : Body rt S 784 Z R m) (hf : DFrame Z) (hcp : MemcpySpec rt Sc) (hS : Sc + 784 ≤ S) {K : BitVec 64 → BitVec 64} {lo a c : Nat} (ha : 0 < a) (hc : 0 < c) (hN : lo + a + c ≤ Z.N) (hB : min a c ≤ Z.NB)
    (hsp : A.r .rsp = Z.fb + 8#64) (h12 : A.r .r12 = BitVec.ofNat 64 a) (hbp : A.r .rbp = BitVec.ofNat 64 c) (h11 : A.r .r11 = BitVec.ofNat 64 Z.NB) (h13 : A.r .r13 = Z.v + BitVec.ofNat 64 (8 * lo))
    (m1 : A.M (.f 56) = Z.b) (m2 : A.M (.f 8) = Z.v + BitVec.ofNat 64 (8 * (lo + a + c))) (m3 : A.M (.f 120) = Z.v + BitVec.ofNat 64 (8 * (lo + a + c - 1)))
    (hg : A.M .g = (Kraken.label! "memcpy").toBitVec) (hK : ∀ p ∈ Z.P, A.M (.k p) = K p) (hP : ∀ i < a + c, A.M (.v (lo + i)) ∈ Z.P)
    (hst : Stb K (seg A.M .v lo (a + c))) (sl : Srt K (seg A.M .v lo a)) (sr : Srt K (seg A.M .v (lo + a) c)) {st : MachineState} (hR : Rel Z A m st.data) (hpc : st.pc = Host.addrOf (k + 337))
    (cont : ∀ B st', Rel Z B m st'.data → st'.pc = Host.addrOf (k + 255) → Srt K (seg B.M .v lo (a + c)) → (seg B.M .v lo (a + c)).Perm (seg A.M .v lo (a + c)) → Kp Z lo (a + c) A B → B.r .rsp = Z.fb + 8#64 →
      B.r .r12 = A.r .r12 → B.r .r15 = A.r .r15 → B.r .rbp = A.r .rbp → B.r .r11 = B.M (.f 32) → B.r .r9 = B.M (.f 64) → B.r .r8 = B.M (.f 48) → B.r .rdx = B.M (.f 88) → Eventually (step1 Host.exe) Q st') : Eventually (step1 Host.exe) Q st := by
  have ho := hb.base.ok
  have hok := dframe_ok hf
  have hvs := ho.vs
  have hbs := ho.bs
  have hl : (seg A.M .v lo a).length = a := seg_length
  have hr : (seg A.M .v (lo + a) c).length = c := seg_length
  have hadd : seg A.M .v lo (a + c) = seg A.M .v lo a ++ seg A.M .v (lo + a) c := seg_add
  have memP : ∀ x ∈ seg A.M .v lo (a + c), x ∈ Z.P := fun x hx ↦ by obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx; exact hP i (List.mem_range.mp hi)
  have hPl : ∀ x ∈ seg A.M .v lo a, x ∈ Z.P := fun x hx ↦ memP x (by rw [hadd]; exact List.mem_append_left _ hx)
  have hPr : ∀ x ∈ seg A.M .v (lo + a) c, x ∈ Z.P := fun x hx ↦ memP x (by rw [hadd]; exact List.mem_append_right _ hx)
  -- the end: from the copy back
  have fin : ∀ (K' : BitVec 64 → BitVec 64), (∀ x ∈ Z.P, K' x = K x) → ∀ (C : Abs) (stc : MachineState) (s t n : Nat), Rest Z lo ((seg A.M .v lo a).merge (seg A.M .v (lo + a) c) (le K')) C s t n → Rel Z C m stc.data → stc.pc = Host.addrOf (k + 247) → Kp Z lo (a + c) A C → C.r .rsp = Z.fb + 8#64 →
      C.r .r12 = A.r .r12 → C.r .r15 = A.r .r15 → C.r .rbp = A.r .rbp → Eventually (step1 Host.exe) Q stc := fun K' hK' C stc s t n h hRc hpcc hk q1 q2 q3 q4 ↦ by
    obtain ⟨g1, g2⟩ := merge_srt (K := K') (by rw [← hadd]; exact List.Pairwise.imp_of_mem (fun {x y} hx hy h ↦ by unfold Cells.Ord at h ⊢; rw [hK' x (memP x hx), hK' y (memP y hy)]; exact h) hst) (srt_keys (fun x hx ↦ hK' x (hPl x hx)) sl) (srt_keys (fun x hx ↦ hK' x (hPr x hx)) sr)
    rw [← hadd] at g2
    have hlen : ((seg A.M .v lo a).merge (seg A.M .v (lo + a) c) (le K')).length = a + c := by rw [List.length_merge, hl, hr]
    refine copy_back hp hb hf hcp hS (by rw [hlen]; omega) h q1 ((hk .g rfl (by simp) (by simp) (by simp)).trans hg) hRc hpcc fun B st' w1 w2 w3 w4 w5 w6 w7 w8 w9 w10 w11 w12 ↦ ?_
    have e : seg B.M .v lo (a + c) = (seg A.M .v lo a).merge (seg A.M .v (lo + a) c) (le K') := seg_eq hlen w3
    rw [hlen] at w4
    exact cont B st' w1 w2 (by rw [e]; exact srt_keys (fun x hx ↦ (hK' x (memP x (g2.subset hx))).symm) g1) (by rw [e]; exact g2) (fun l h1 h2 h3 h4 ↦ (w4 l h1 h2 h3 h4).trans (hk l h1 h2 h3 h4)) w5 (w6.trans q2) (w7.trans q3) (w8.trans q4) w9 w10 w11 w12
  have n1 : (BitVec.ofNat 64 a).toNat = a := by rw [BitVec.toNat_ofNat]; omega
  have n2 : (BitVec.ofNat 64 c).toNat = c := by rw [BitVec.toNat_ofNat]; omega
  have n3 : (BitVec.ofNat 64 Z.NB).toNat = Z.NB := by rw [BitVec.toNat_ofNat]; omega
  refine go (ri := 354) (A := A.ret (k + 354)) (ls := [.f 0, .f 80, .g]) hp wM1 (by decide +kernel) ho rfl (hR.ret _) hpc hok dframe_ap (dframe_al hb.base.gotl hsp) ?_
  refine ⟨fun st1 _ hc1 _ ↦ ?_, fun st1 _ hc1 _ ↦ ?_, fun st1 hR1 _ hs1 ↦ ?_, trivial⟩
  · cells [Abs.ret, h12, BitVec.and_self] at hc1
    have := congrArg BitVec.toNat hc1
    rw [n1] at this
    exact absurd this (by show a ≠ 0; omega)
  · cells [Abs.ret, h12, hbp, h11, n1, n2, n3] at hc1
    have h := hc1.1
    exact absurd h (by split <;> simp only [n1, n2] <;> omega)
  generalize hB' : next _ _ _ = B at hR1
  have hM : ∀ l, B.M l = if l = .f 0 then (Host.addrOf (k + 354)).toBitVec else A.M l := fun l ↦ by rw [← hB']; states; cells [Abs.ret]
  have hpc1 : st1.pc = Kraken.label! "memcpy" := by
    have := hs1.1
    cells [Abs.ret, hg] at this
    rw [this]; exact Int64.ofBitVec_toBitVec _
  have hret : retOf st1.data = Host.addrOf (k + 354) := hs1.2
  have br : ∀ r ∈ [Reg64.r12, .r13, .r15, .rbp], B.r r = A.r r := by
    simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (rw [← hB']; states; cells [Abs.ret])
  have bsp : B.r .rsp = Z.fb := by rw [← hB']; states; cells [Abs.ret, hsp]; adr
  have b14 : B.r .r14 = Z.v + BitVec.ofNat 64 (8 * (lo + a)) := by rw [← hB']; states; cells [Abs.ret, h12, h13]; adr
  have bdi : B.r .rdi = Z.addr (.b 0) := by rw [← hB']; states; cells [Abs.ret, m1, Ctx.addr, BitVec.add_zero]
  have nac : BitVec.ofNat 64 a = BitVec.ofNat 64 c ↔ a = c := ⟨fun h ↦ by have := congrArg BitVec.toNat h; rwa [n1, n2] at this, congrArg _⟩
  have bsi : B.r .rsi = if c < a then Z.v + BitVec.ofNat 64 (8 * (lo + a)) else Z.v + BitVec.ofNat 64 (8 * lo) := by
    rw [← hB']; states; cells [Abs.ret, h12, h13, hbp, n1, n2, nac]
    by_cases hac : c < a
    · first
      | (simp only [show ¬(a < c ∨ a = c) by omega, ↓reduceIte]; adr)
      | (simp only [hac, show ¬a < c by omega, show ¬a = c by omega, and_self,not_false_eq_true, ↓reduceIte]; adr)
    · first
      | (simp only [show a < c ∨ a = c by omega, ↓reduceIte]; done)
      | (rcases Nat.lt_or_eq_of_le (Nat.le_of_not_lt hac) with h | h <;> simp [hac, h])
  have bdx : B.r .rdx = BitVec.ofNat 64 (8 * if c < a then c else a) := by rw [← hB']; states; cells [Abs.ret, h12, hbp, n1, n2]; by_cases hac : c < a <;> simp only [hac, ↓reduceIte] <;> adr
  -- after the copy, and the jump to a loop
  have after : ∀ (s n : Nat), B.r .rsi = Z.addr (.v s) → B.r .rdx = BitVec.ofNat 64 (8 * n) → s + n ≤ Z.N → n ≤ Z.NB → (∀ C st2, Rel Z C m st2.data → (∀ i < n, C.M (.b i) = A.M (.v (s + i))) → (∀ l, Z.OkR l 1 → (∀ i, l ≠ .b i) → l ≠ .f 0 → C.M l = A.M l) →
      (∀ r ∈ keepR, r ≠ .rsp → C.r r = A.r r) → C.r .rsp = Z.fb + 8#64 → C.r .r13 = A.r .r13 → C.r .r14 = B.r .r14 → C.r .rdx = Z.b + BitVec.ofNat 64 (8 * if c < a then c else a) →
      (if c < a then st2.pc = Host.addrOf (k + 360) ∧ C.r .rax = A.M (.f 120) ∧ C.r .r10 = Z.b else st2.pc = Host.addrOf (k + 385) ∧ C.r .rsi = Z.b ∧ C.r .r10 = A.M (.f 8)) → Eventually (step1 Host.exe) Q st2) → Eventually (step1 Host.exe) Q st1 := by
    intro s n e1 e2 e3 e4 kont
    refine hb.copy hcp hS (by decide) hR1 bsp hpc1 (t := .b 0) (s := .v s) (n := n) (by show 0 + n ≤ Z.NB; omega) e3 (.inr ⟨_, _, rfl, rfl⟩) bdi e1 e2 fun A2 st2 hR2 hpc2 hsp2 hsv2 hcp2 hk2 ↦ ?_
    have sv : ∀ r ∈ [Reg64.r12, .r13, .r15, .rbp], A2.r r = A.r r := fun r hr ↦ (hsv2 r (by simp only [List.mem_cons, List.not_mem_nil, or_false] at hr; rcases hr with rfl | rfl | rfl | rfl <;> rfl)).trans (br r hr)
    have s12 := (sv .r12 (by simp)).trans h12
    have sbp := (sv .rbp (by simp)).trans hbp
    have keep : ∀ l, Z.OkR l 1 → (∀ i, l ≠ .b i) → l ≠ .f 0 → A2.M l = A.M l := fun l hl n1 n2 ↦ by
      rw [hk2 l hl (fun j hj he ↦ n1 _ he.symm) n2 (fun i hi he ↦ by subst he; have := hl.2.1; rw [hf.q] at this; omega) (fun i hi he ↦ by subst he; have := hl.1; rw [hf.h1] at this; omega), hM, ite_eq_right n2]
    have f1 : A2.M (.f 56) = Z.b := (keep _ (by simp only [Ctx.OkR, hf.F, hf.h1, hf.h2, hf.q]; decide) (by simp) (by simp)).trans m1
    have f2 : A2.M (.f 8) = A.M (.f 8) := keep _ (by simp only [Ctx.OkR, hf.F, hf.h1, hf.h2, hf.q]; decide) (by simp) (by simp)
    have f3 : A2.M (.f 120) = A.M (.f 120) := keep _ (by simp only [Ctx.OkR, hf.F, hf.h1, hf.h2, hf.q]; decide) (by simp) (by simp)
    have rbx : A2.r .rbx = BitVec.ofNat 64 (if c < a then c else a) := (hsv2 .rbx rfl).trans (by rw [← hB']; states; cells [Abs.ret, h12, hbp, n1, n2]; split <;> rfl)
    refine go (ri := 0) (A := A2.ret (k + 0)) (ls := [.f 0, .f 80, .g]) hp wM2 (by decide +kernel) ho rfl (hR2.ret _) (hpc2.trans hret) hok dframe_ap (dframe_al hb.base.gotl hsp2) ?_
    refine ⟨fun st3 hR3 hc3 hs3 ↦ ?_, fun st3 hR3 hc3 hs3 ↦ ?_, trivial⟩
    all_goals
      cells [Abs.ret, s12, sbp, n1, n2, nac] at hc3
      generalize hC : next _ _ _ = C at hR3
      refine kont C st3 hR3 (fun i hi ↦ ?_) (fun l h1 h2 h3 ↦ by rw [← hC]; states; cells [Abs.ret]; exact keep l h1 h2 h3) ?_ (by rw [← hC]; states; cells [Abs.ret, hsp2]) (by rw [← hC]; states; cells [Abs.ret]; exact sv _ (by simp))
        (by rw [← hC]; states; cells [Abs.ret]; exact hsv2 _ rfl) (by rw [← hC]; states; cells [Abs.ret, f1, rbx]; by_cases hac : c < a <;> simp only [hac, ↓reduceIte] <;> adr) ?_
      · have := hcp2 i hi
        simp only [Loc.add, Nat.zero_add] at this
        rw [← hC]; states; cells [Abs.ret]; rw [this, hM, ite_eq_right (by simp)]
      · simp only [keepR, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, ne_eq, not_true_eq_false, false_implies, true_and]
        refine ⟨fun _ ↦ ?_, fun _ ↦ ?_, fun _ ↦ ?_⟩ <;> (rw [← hC]; states; cells [Abs.ret]; exact sv _ (by simp))
      · simp only [StopA] at hs3
        first
        | (have hac : c < a := by clear kont; omega
           rw [ite_eq_left hac]
           exact ⟨hs3, by rw [← hC]; states; cells [Abs.ret, f3], by rw [← hC]; states; cells [Abs.ret, f1]⟩)
        | (have hac : ¬c < a := by clear kont; omega
           rw [ite_eq_right hac]
           exact ⟨hs3, by rw [← hC]; states; cells [Abs.ret, f1], by rw [← hC]; states; cells [Abs.ret, f2]⟩)
  have mk : ∀ (C : Abs) (st2 : MachineState), Rel Z C m st2.data → (∀ l, Z.OkR l 1 → (∀ i, l ≠ .b i) → l ≠ .f 0 → C.M l = A.M l) → (∀ x ∈ Z.P, C.M (.k x) = K x) := fun C _ _ h x hx ↦ (h (.k x) ⟨rfl, hx⟩ (by simp) (by simp)).trans (hK x hx)
  by_cases hac : c < a
  · simp only [hac, ↓reduceIte] at bsi bdx after
    refine after (lo + a) c bsi bdx (by omega) (by omega) fun C st2 hR2 cb ck cr csp c13 c14 cdx ⟨cpc, cax, c10⟩ ↦ ?_
    have hk := mk C st2 hR2 ck
    refine down_loop (K := fun p ↦ C.M (.k p)) (A0 := C) (lo := lo) (l := seg A.M .v lo a) (r := seg A.M .v (lo + a) c) hp ho (by rw [hl, hr]; exact hN) (by rw [hr]; omega) hPl hPr (fun _ ↦ rfl)
      ((Srt.key (srt_keys (fun x hx ↦ hk x (hPl x hx)) sl)).imp decide_eq_true) ((Srt.key (srt_keys (fun x hx ↦ hk x (hPr x hx)) sr)).imp decide_eq_true) (fun D st3 a' c' hD he d13 dsi hR3 hpc3 ↦ ?_) _ C st2 a c rfl ha hc ?_ (c14.trans b14) (c13.trans h13) (cax.trans m3) hR2 cpc
    · have kr := fun r hr ↦ hD.rsp r hr
      refine fin _ hk D st3 _ _ _ (hD.toRest he d13 dsi (by rw [hl, hr]; exact hN) (by rw [hr]; omega)) hR3 hpc3 (fun l h1 h2 h3 h4 ↦ ?_) ((kr _ (by simp [keepR])).trans csp) ((kr _ (by simp [keepR])).trans (cr _ (by simp [keepR]) (by simp))) ((kr _ (by simp [keepR])).trans (cr _ (by simp [keepR]) (by simp)))
        ((kr _ (by simp [keepR])).trans (cr _ (by simp [keepR]) (by simp)))
      rw [← ck l h1 h2 h4]
      by_cases hv : ∃ i, l = .v i
      · obtain ⟨i, rfl⟩ := hv
        exact hD.out i (by rw [hl, hr]; have := fun h ↦ h3 (i - lo) h; simp only [ne_eq, Loc.v.injEq] at this; omega)
      · exact hD.others l fun i h ↦ hv ⟨i, h⟩
    · exact {
        ha := Nat.le_of_eq hl.symm
        hc := Nat.le_of_eq hr.symm
        rdx := cdx
        r10 := c10
        left := fun i h _ ↦ by rw [hl] at h; rw [seg_get]; exact ck (.v (lo + i)) (show lo + i + 1 ≤ Z.N by omega) (by simp) (by simp)
        right := fun i h ↦ by rw [hr] at h; rw [seg_get]; exact cb i h
        done := fun i h1 h2 ↦ by rw [List.length_merge, hl, hr] at h2; omega
        rest := by rw [List.take_of_length_le (Nat.le_of_eq (by rw [List.length_merge, hl, hr])), List.take_of_length_le (Nat.le_of_eq hl), List.take_of_length_le (Nat.le_of_eq hr)]
        out := fun _ _ ↦ rfl
        others := fun _ _ ↦ rfl
        rsp := fun _ _ ↦ rfl }
  · simp only [hac, ↓reduceIte] at bsi bdx after
    refine after lo a bsi bdx (by omega) (by omega) fun C st2 hR2 cb ck cr csp c13 c14 cdx ⟨cpc, csi, c10⟩ ↦ ?_
    have hk := mk C st2 hR2 ck
    refine up_loop (K := fun p ↦ C.M (.k p)) (A0 := C) (lo := lo) (l := seg A.M .v lo a) (r := seg A.M .v (lo + a) c) hp ho (by rw [hl, hr]; exact hN) (by rw [hl]; omega) hPl hPr (fun _ ↦ rfl) (fun D st3 a' c' hD he hR3 hpc3 ↦ ?_) _ C st2 0 0 rfl (by rw [hl]; exact ha) (by rw [hr]; exact hc) ?_
      (by rw [hl]; exact c14.trans b14) (by rw [hl, hr]; exact c10.trans m2) hR2 cpc
    · have kr := fun r hr ↦ hD.rsp r hr
      refine fin _ hk D st3 _ _ _ (hD.toRest he (by rw [hl, hr]; exact hN) (by rw [hl]; omega)) hR3 hpc3 (fun l h1 h2 h3 h4 ↦ ?_) ((kr _ (by simp [keepR])).trans csp) ((kr _ (by simp [keepR])).trans (cr _ (by simp [keepR]) (by simp))) ((kr _ (by simp [keepR])).trans (cr _ (by simp [keepR]) (by simp)))
        ((kr _ (by simp [keepR])).trans (cr _ (by simp [keepR]) (by simp)))
      rw [← ck l h1 h2 h4]
      by_cases hv : ∃ i, l = .v i
      · obtain ⟨i, rfl⟩ := hv
        exact hD.out i (by rw [hl, hr]; have := fun h ↦ h3 (i - lo) h; simp only [ne_eq, Loc.v.injEq] at this; omega)
      · exact hD.others l fun i h ↦ hv ⟨i, h⟩
    · exact {
        ha := Nat.zero_le _
        hc := Nat.zero_le _
        rsi := by rw [csi]; simp
        r13 := by rw [c13, h13]; simp
        rdx := by rw [hl]; exact cdx
        left := fun i h ↦ by rw [hl] at h; rw [seg_get]; exact cb i h
        right := fun i h _ ↦ by rw [hr] at h; rw [seg_get, hl]; exact ck (.v (lo + a + i)) (show lo + a + i + 1 ≤ Z.N by omega) (by simp) (by simp)
        done := fun i h1 h2 ↦ by omega
        rest := by simp
        out := fun _ _ ↦ rfl
        others := fun _ _ ↦ rfl
        rsp := fun _ _ ↦ rfl }

end

#guard_axioms dframe_al
#guard_axioms Up.toRest
#guard_axioms Down.toRest
#guard_axioms copy_back
#guard_axioms merge_step

end ProverAsm.Bus.X64.Sort.DriftB
