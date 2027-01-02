module

public import ProverX64V3Clmul.KeccakGkr.OpenFn.SlotSend
public import ProverX64V3Clmul.KeccakGkr.OpenFn.GrowCall
import ProverAsm.Heavy

/-!
# `open`: the challenge of a round over the slot is the point's next element (x86-64)

`slot_push`: from `2997` to `3023`. A point without room grows first by `grow_one`, which may end at a refused allocation.
-/

namespace ProverX64V3Clmul.KeccakGkr.OpenFn

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime hiding Disp eq_add_of_inRange line_pos
open ProverAsm.Runtime.X64.GrowOneCopies (f192GrowOneSym)
open ProverAsm.Statement.TranscriptTier (Region VecHdr InRegions psSize)
open ProverX64V3Clmul.DispKit hiding eq_add_of_inRange inRange_of_lt
open ProverX64V3Clmul.Mle.EqEval (EAt)
open ProverX64V3Clmul.Runtime (GrowOneAbortFor GrowFits)
open ProverX64V3Clmul.KeccakGkr.OpenOpen (jumpTargets)
open ProverX64V3Clmul.KeccakGkr.Prove (eq_add_of_inRange inRange_of_lt vecBlock)
open LeanVM.Parameters LeanVM.Protocol.Compile

set_option Elab.async false

@[expose] public section

/-- The block of a vector, which has none without capacity. -/
def ptBlock (np : BitVec 64 × Nat) : List Region := if np.2 = 0 then [] else [vecBlock np]

/-- The ranges of the frame that the push writes. -/
abbrev slDu : List (Nat × Nat) := [(0, 16), (104, 128), (272, 312)]

/-- **The point has the challenge** (directive `3023`): `np` is its block, `n` its length now, `keep` the other blocks. The registers are the first fold's arguments. -/
structure SlPushed [Host] (k : Nat) (c : OCall) (lines : Nat → BitVec 64 × Nat) (keep : List Region) (sp : Sponge) (pf : List UInt8) (pv : VecHdr) (σ : RtState) (sl : BitVec 64) (np : BitVec 64 × Nat) (xs : List E) (ch : E) (s st : MachineState) : Prop where
  at_ : AtL k c lines (vecBlock np :: keep) sp pf pv σ 3023 st
  stay : Stay c keep slDu s.data.dmem st.data.dmem
  cap : xs.length ≤ np.2
  al : np.1.toNat % 8 = 0
  ws : FWs c st.data.dmem (Wpt np xs.length)
  point : EsF st.data.dmem np.1 xs.length fun i ↦ xs.getD i 0
  ch : EAt st.data.dmem (c.l + BitVec.ofNat 64 288) ch
  saved : ∀ r ∈ slK5, reg st.data r = reg s.data r
  r14 : reg st.data .r14 = sl
  rdi : reg st.data .rdi = c.l + BitVec.ofNat 64 512
  rsi : reg st.data .rsi = sl
  rdx : reg st.data .rdx = reg s.data .r15
  rcx : reg st.data .rcx = c.l + BitVec.ofNat 64 288

end

public section

section
variable {c : OCall} {d : DataMem} {o : Nat} {x : E}

/-- An element in the frame, as three words. -/
theorem fws_of_eAt (h : EAt d (c.l + BitVec.ofNat 64 o) x) : FWs c d [(o, (lE x).c0), (o + 8, (lE x).c1), (o + 16, (lE x).c2)] := by
  obtain ⟨h0, h1, h2⟩ := h.at3
  rw [Prove.add_add_ofNat] at h0 h1 h2
  exact .cons h0 (.cons h1 (.cons h2 .nil))

theorem eAt_of_fws (h : FWs c d [(o, (lE x).c0), (o + 8, (lE x).c1), (o + 16, (lE x).c2)]) : EAt d (c.l + BitVec.ofNat 64 o) x := by
  refine eAt_of3 ?_ ?_ ?_ <;> rw [Prove.add_add_ofNat]
  · exact h (o, _) (by simp)
  · exact h (o + 8, _) (by simp)
  · exact h (o + 16, _) (by simp)

end

section
variable [Host] {k S r : Nat} {c : OCall} {lines : Nat → BitVec 64 × Nat} {bl bl' keep : List Region} {sp : Sponge} {pf : List UInt8} {pv : VecHdr} {σ : RtState} {s st : MachineState} {sl : BitVec 64} {np : BitVec 64 × Nat} {rs : List E} {ch : E}

/-- The blocks of a place in another order. -/
theorem AtL.perm {i : Nat} (H : AtL k c lines bl sp pf pv σ i st) (p : bl'.Perm bl) : AtL k c lines bl' sp pf pv σ i st := ⟨⟨H.rsp, H.df, H.saved, H.run.perm p⟩, H.pc⟩

/-- **The point has room**: `3004` to `3023`. -/
theorem slot_store (hp : Placed openCode k) (he : OEntry c) (H : AtL k c lines (vecBlock np :: keep) sp pf pv σ 3004 st) (hl : rs.length = r) (hr : r < 6) (hn : r < np.2) (hal : np.1.toNat % 8 = 0) (fw : FWs c st.data.dmem [(104, BitVec.ofNat 64 np.2), (112, np.1)])
    (rbx : reg st.data .rbx = BitVec.ofNat 64 r) (hc : EAt st.data.dmem (c.l + BitVec.ofNat 64 192) ch) (hpt : EsF st.data.dmem np.1 r fun i ↦ rs.getD i 0) (r14 : reg st.data .r14 = sl) :
    Eventually (step1 Host.exe) (SlPushed k c lines keep sp pf pv σ sl np (rs ++ [ch]) ch st) st := by
  have hb : vecBlock np ∈ vecBlock np :: keep := List.mem_cons_self ..
  have hsl : 24 * r + 24 ≤ (vecBlock np).2 := by show _ ≤ 24 * np.2; omega
  have hreg := (H.run.block_reg he hb).sub (o := 24 * r) (k := 24) (by decide) hsl
  have hnw : NoWrap np.1 (24 * np.2) := (H.run.block_reg he hb).2.2.1
  have fc := fws_of_eAt hc
  have hlen : (rs ++ [ch]).length = r + 1 := by simp [hl]
  refine H.goW hp he [(np.1 + BitVec.ofNat 64 (24 * r), 24)] (vals [np.1, BitVec.ofNat 64 r, (lE ch).c0, (lE ch).c1, (lE ch).c2]) (known := [(.rbx, .var 1)]) (walkOk.ex okslK) ⟨rfl, trivial⟩ rfl ⟨hreg, trivial⟩ (ap_one _ _) ⟨rbx, trivial⟩
    ⟨fw.get 1 rfl, fc.get 0 rfl, fc.get 1 rfl, fc.get 2 rfl, trivial⟩ ⟨?_, trivial⟩ trivial ⟨frAl_ok he, trivial⟩ trivial ⟨fun q hq ↦ .inr ⟨_, hb, inRange_sub (heap1 rfl rfl hq) hsl⟩, trivial⟩ ⟨fun st1 H1 W1 ↦ .done _ ?_, trivial⟩
  · show np.1 + (BitVec.ofNat 64 r + BitVec.ofNat 64 r * BitVec.ofNat 64 2) * BitVec.ofNat 64 8 = (np.1 + BitVec.ofNat 64 (24 * r)) + BitVec.ofInt 64 0
    rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add, ← BitVec.ofNat_mul, show (r + r * 2) * 8 = 24 * r by omega]
    exact (BitVec.add_zero _).symm
  have Y : Stay c keep ((0, 16) :: toSlK.fr) st.data.dmem st1.data.dmem := stay_of he H.run W1.lst (fun _ h ↦ h) (fun _ h ↦ List.mem_cons_of_mem _ h) fun b hb' q hq ↦ ⟨id, fun hT ↦ H.run.head_off he hb' hq (inRange_sub (heap1 rfl rfl hT) hsl)⟩
  have hwr : ∀ {o : Nat} {v : Sym} {x : BitVec 64}, (1, o, v) ∈ toSlK.words → v.eval (VEnv st.data c.dc [(np.1 + BitVec.ofNat 64 (24 * r), 24)] [] (vals [np.1, BitVec.ofNat 64 r, (lE ch).c0, (lE ch).c1, (lE ch).c2])) = x →
      WordAt st1.data.dmem (np.1 + BitVec.ofNat 64 (24 * r) + BitVec.ofNat 64 o) 8 x.toNat := fun {o v x} hm hx ↦ by
    have h := W1.words _ hm
    rw [← hx]
    exact h
  have f1 := W1.fws [(120, .bin .add .W64 (.var 1) (.lit 1), BitVec.ofNat 64 (r + 1)), (288, .var 2, (lE ch).c0), (296, .var 3, (lE ch).c1), (304, .var 4, (lE ch).c2)] (by simp [toSlK]) ⟨ProverX64V3Clmul.Trace.add_ofNat_apply _ _, rfl, rfl, rfl, trivial⟩
  refine ⟨H1, Y.cover, by rw [hlen]; omega, hal, by rw [hlen]; exact (Y.fws fw).append (f1.pick [0] rfl), ?_, eAt_of_fws (f1.pick [1, 2, 3] rfl), fun x hx ↦ W1.sam rfl (by simp only [toSlK, OpenFn.same]; exact List.mem_append_left _ (List.mem_map_of_mem (List.mem_cons_of_mem _ hx))),
    W1.sam r14 (by simp [toSlK, OpenFn.same]), W1.reg (v := .ptr 0 512) (by simp [toSlK]) (ev_vptr 512), W1.reg (v := .reg .r14) (by simp [toSlK]) r14, W1.reg (v := .reg .r15) (by simp [toSlK]) rfl, W1.reg (v := .ptr 0 288) (by simp [toSlK]) (ev_vptr 288)⟩
  rw [hlen]
  intro i hi
  dsimp only
  rcases Nat.lt_or_ge i r with h | h
  · rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by omega), ← List.getD_eq_getElem?_getD]
    refine eAt_move (hpt i h) fun t ht ↦ ?_
    rw [Prove.add_add_ofNat]
    unfold NoWrap at hnw
    exact H.run.block_keep he hb W1.lst (inRange_of_lt _ (by show _ < 24 * np.2; omega)) id fun hT ↦ not_part (o := 24 * r) (k := 24) (.inl (by omega)) (by omega) (by omega) (heap1 rfl rfl hT)
  · obtain rfl : i = r := by omega
    rw [show (rs ++ [ch]).getD i 0 = ch by rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hl, Nat.sub_self]; rfl]
    exact eAt_of3 (hwr (v := .var 2) (by simp [toSlK]) rfl) (hwr (v := .var 3) (by simp [toSlK]) rfl) (hwr (v := .var 4) (by simp [toSlK]) rfl)

/-- **The challenge is pushed**: `2997` to `3023`, or the piece ends at a refused allocation. -/
theorem slot_push (hp : Placed openCode k) (he : OEntry c) (hg : GrowOneAbortFor f192GrowOneSym 24 8 c.rt S) (hSi : Fits c S) (H : AtL k c lines bl sp pf pv σ 2997 st) (pb : (ptBlock np ++ keep).Perm bl) (hl : rs.length = r) (hr : r < 6) (hn : r ≤ np.2)
    (hn' : np.2 < 2 ^ 59) (hal : np.1.toNat % 8 = 0) (fw : FWs c st.data.dmem ((24, sl) :: Wpt np r)) (hc : EAt st.data.dmem (c.l + BitVec.ofNat 64 192) ch) (hpt : EsF st.data.dmem np.1 r fun i ↦ rs.getD i 0) :
    Eventually (step1 Host.exe) (OutL k st fun st' ↦ ∃ np' σ', SlPushed k c lines keep sp pf pv σ' sl np' (rs ++ [ch]) ch st st') st := by
  have H := H.perm pb
  have hdb : VecHdr.block ⟨BitVec.ofNat 64 np.2, np.1⟩ 24 = ptBlock np := by
    have e : (BitVec.ofNat 64 np.2).toNat = np.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    unfold VecHdr.block ptBlock
    by_cases h : np.2 = 0
    · rw [ite_eq_left (by rw [h]; rfl), ite_eq_left h]
    · rw [ite_eq_right (fun h' ↦ h (by rw [← e]; exact congrArg BitVec.toNat h')), ite_eq_right h]
      show [(np.1, 24 * (BitVec.ofNat 64 np.2).toNat)] = _
      rw [e]; rfl
  have hco : ∀ {t st1}, Went k c lines (ptBlock np ++ keep) sp pf pv σ (VEnv st.data c.dc [] [] (vals [sl, BitVec.ofNat 64 r, BitVec.ofNat 64 np.2]) 0) (toSlI (if t then 3004 else 3001) t) st st1 → t = !decide (r = np.2) := fun {t st1} W ↦ by
    have := W.conds _ (List.mem_singleton_self _)
    dsimp only at this
    rw [← this, ev_not, ev_cmp, ev_var, ev_var, env_var, env_var]
    exact congrArg not (ProverX64V3Clmul.Trace.eq_apply (by omega) (by omega))
  refine H.go hp he [] [] (vals [sl, BitVec.ofNat 64 r, BitVec.ofNat 64 np.2]) 0 (known := []) (walkOk.ex okslI) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial ⟨fw.get 0 rfl, fw.get 3 rfl, fw.get 1 rfl, trivial⟩ trivial trivial trivial ⟨trivial, trivial, trivial⟩ ⟨ours0 rfl, ours0 rfl, trivial⟩
    ⟨fun st1 W1 _ ↦ ?_, fun st1 W1 _ ↦ ?_, trivial⟩
  · -- The point is full.
    have hrn : r = np.2 := by simpa using hco (t := false) W1
    have H1 := W1.at he H (ours0 rfl) (j := 3001) (.inl rfl) rfl
    have Y1 := W1.stay he H.run
    refine H1.go hp he [] [] (fun _ ↦ 0) (Host.addrOf (k + 3004)).toBitVec (known := []) (walkOk.ex okslJ) trivial trivial (fun _ _ _ _ h ↦ by cases h) trivial trivial trivial trivial trivial ⟨rfl, trivial⟩ ⟨ours0 rfl, trivial⟩ ⟨fun st2 W2 _ ↦ ?_, trivial⟩
    have H2 := W2.call he H1 (ours0 rfl) (l := f192GrowOneSym) (j := 3004) rfl rfl
    have Y2 := Y1.trans (W2.stay he H1.run)
    have f2 := Y2.fws fw
    have hal := H2.run.blApart
    have hcap : (BitVec.ofNat 64 np.2).toNat = np.2 := by rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine H2.grow hg hSi he (W1.reach.trans W2.reach) slot_calls.2.2.1 (by decide +kernel) (o := 104) (W2.reg (v := .ptr 0 104) (by simp [toSlJ]) (ev_vptr 104)) (by decide) (by decide) (hd := ⟨BitVec.ofNat 64 np.2, np.1⟩)
      ⟨f2.get 1 rfl, by rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat]; exact f2.get 2 rfl⟩ (by rw [hdb]; exact List.sublist_append_left ..) (keep := keep) (List.sublist_append_right ..)
      (fun b hb hk ↦ by rw [hdb] at hb; exact apart_ne ((List.pairwise_append.mp hal).2.2 b hb b hk) (H2.run.blocks b (List.mem_append_left _ hb)).2.1 rfl) (by show 24 * (BitVec.ofNat 64 np.2).toNat < _; rw [hcap]; omega)
      (.of_lt (by decide) (by show (BitVec.ofNat 64 np.2).toNat ≤ _; rw [hcap]; omega)) fun st3 σ3 hd' H3 K3 w3 c3 al3 b3 B3 h3 ↦ ?_
    have hc3 : hd'.cap.toNat = max (2 * np.2) 4 := by rw [c3]; show max (2 * (BitVec.ofNat 64 np.2).toNat) 4 = _; rw [hcap]
    have Y3 : Stay c keep [(0, 16), (104, 120)] st2.data.dmem st3.data.dmem := ⟨fun j hj ho ↦ K3.lst.frame j hj ho, B3⟩
    have Y13 := ((Y2.mono (bl' := keep) (fun _ h ↦ List.mem_append_right _ h) (fun _ h ↦ h)).cover (dr' := [(0, 16), (104, 120)])).trans Y3
    have ec : BitVec.ofNat 64 hd'.cap.toNat = hd'.cap := by rw [BitVec.ofNat_toNat, BitVec.setWidth_eq]
    have w1 : WordAt st3.data.dmem (c.l + BitVec.ofNat 64 112) 8 hd'.ptr.toNat := by have := w3.2; rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, Prove.add_add_ofNat] at this; exact this
    have hpt3 : EsF st3.data.dmem hd'.ptr r fun i ↦ rs.getD i 0 := by
      rcases Nat.eq_zero_or_pos r with h0 | h0
      · subst h0; exact fun _ h ↦ absurd h (Nat.not_lt_zero _)
      have hmb : vecBlock np ∈ ptBlock np ++ keep := by unfold ptBlock; rw [ite_eq_right (by omega)]; simp
      have hp2 : EsF st2.data.dmem np.1 r fun i ↦ rs.getD i 0 := hpt.same Y2.bl (m := 24 * np.2) hmb (by omega)
      have b3 : BytesAt st3.data.dmem hd'.ptr (bytesOf st2.data.dmem np.1 (24 * np.2)) := by have := b3; rw [show (24 * (VecHdr.mk (BitVec.ofNat 64 np.2) np.1).cap.toNat) = 24 * np.2 from congrArg (24 * ·) hcap] at this; exact this
      exact hp2.move fun j hj ↦ copy_get b3 (H2.run.block_reg he hmb).2.1 (by omega)
    have sv : ∀ x ∈ Reg64.r14 :: .rbx :: slK5, reg st3.data x = reg st1.data x := fun x hx ↦ (K3.regs x (by simp only [slK5, List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl | rfl | rfl | rfl <;> rfl)).trans
      (W2.sam rfl (by simp only [toSlJ, OpenFn.same]; exact List.mem_append_left _ (List.mem_map_of_mem hx)))
    refine (slot_store (np := (hd'.ptr, hd'.cap.toNat)) hp he H3 hl hr (by show r < hd'.cap.toNat; omega) al3 (.cons (by rw [ec]; exact w3.1) (.cons w1 .nil)) ((sv .rbx (by simp)).trans (W1.reg (v := .var 1) (by simp [toSlI]) rfl)) (Y13.eAt hc) hpt3
      ((sv .r14 (by simp)).trans (W1.reg (v := .var 0) (by simp [toSlI]) rfl))).mono fun st4 Q ↦ .inl ⟨_, σ3, { Q with
        stay := Y13.cover.trans Q.stay
        saved := fun x hx ↦ (Q.saved x hx).trans ((sv x (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hx))).trans (W1.sam rfl (by simp only [toSlI, OpenFn.same]; exact List.mem_append_left _ (List.mem_map_of_mem hx))))
        rdx := Q.rdx.trans ((sv .r15 (by simp [slK5])).trans (W1.sam rfl (by simp [toSlI, slK5, OpenFn.same]))) }⟩
  · have hrn : r ≠ np.2 := by simpa using hco (t := true) W1
    have H1 := W1.at he H (ours0 rfl) (j := 3004) (.inl rfl) rfl
    have Y1 := W1.stay he H.run
    have eb : ptBlock np ++ keep = vecBlock np :: keep := by unfold ptBlock; rw [ite_eq_right (by omega)]; rfl
    rw [eb] at H1 Y1
    refine (slot_store hp he H1 hl hr (by omega) hal ((Y1.fws fw).pick [1, 2] rfl) (W1.reg (v := .var 1) (by simp [toSlI]) rfl) (Y1.eAt hc) (hpt.same Y1.bl (m := 24 * np.2) (by simp [vecBlock]) (by omega)) (W1.reg (v := .var 0) (by simp [toSlI]) rfl)).mono fun st4 Q ↦ .inl ⟨np, σ, { Q with
        stay := (Y1.mono (fun _ h ↦ List.mem_cons_of_mem _ h) (fun _ h ↦ h)).cover.trans Q.stay
        saved := fun x hx ↦ (Q.saved x hx).trans (W1.sam rfl (by simp only [toSlI, OpenFn.same]; exact List.mem_append_left _ (List.mem_map_of_mem hx)))
        rdx := Q.rdx.trans (W1.sam rfl (by simp [toSlI, slK5, OpenFn.same])) }⟩

end

end

end ProverX64V3Clmul.KeccakGkr.OpenFn

#guard_axioms ProverX64V3Clmul.KeccakGkr.OpenFn.slot_push
