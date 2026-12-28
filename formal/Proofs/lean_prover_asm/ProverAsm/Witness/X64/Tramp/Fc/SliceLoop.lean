module

public import ProverAsm.Witness.X64.Tramp.Fc.SliceBody
public import ProverAsm.Witness.X64.Tramp.Slice.Loop

/-!
# The slice's loops

- `sScatter_spec` (`635 → 181, 174, 653`): the frame's 64 words from `352` stored into the state,
  `64` bytes apart from `RSI − 192`, then the loops' counters;
- `sWord_iter`: a word of the loops, from the word loop's head (`181`, `SWord`) through `sWord_mid`
  and the scatter, to the next word's head, the next lane's head (`174`, `SLane`) or the loops' end
  (`653`), one more state word done;
- `sLane_step` (`174 → 181`), `sPre_step` (`150 → 174`);
- `sLoops_spec`: from `150` the machine reaches `653` with every word done.
-/

namespace ProverAsm.Witness.X64.Tramp.Fc

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Witness.X64.Transpose
open ProverAsm.Witness.X64.Lanes (Tpl)

section
variable [Kraken.Labels]

/-- The scatter's environment: the frame, read only, and the lane's words of the state from
`RSI − 192`. -/
@[expose] public def scEnv (m : MachineData) : Env :=
  scT.env m [(rspOf m, fcFrameBytes), (reg m .rsi - 192#64, 4040)] fun _ ↦ 0

/-- **The scatter's start**: the frame and the lane's words of the state data memory, not
wrapping, apart; RDI `0`. -/
public structure ScPre (m : MachineData) : Prop where
  frame : Mapped m.dmem (rspOf m) fcFrameBytes
  frameNoWrap : NoWrap (rspOf m) fcFrameBytes
  lane : Mapped m.dmem (reg m .rsi - 192#64) 4040
  laneNoWrap : NoWrap (reg m .rsi - 192#64) 4040
  apart : Apart (reg m .rsi - 192#64) 4040 (rspOf m) fcFrameBytes
  rdi : reg m .rdi = 0#64

omit [Kraken.Labels] in
public theorem scEnv_wf {m : MachineData} (h : ScPre m) : (scEnv m).WFRo :=
  Tpl.wf_of (t := scT) (fun e he ↦ by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at he
      rcases he with rfl | rfl
      · exact ⟨h.frame, h.frameNoWrap⟩
      · exact ⟨h.lane, h.laneNoWrap⟩)
    (fun r r' b b' n n' hro hne hb hb' ↦ by
      rcases r with _ | _ | r
      · exact absurd (by simp [scT]) hro
      · rcases r' with _ | _ | r'
        · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq,
            Prod.mk.injEq] at hb hb'
          obtain ⟨rfl, rfl⟩ := hb
          obtain ⟨rfl, rfl⟩ := hb'
          exact h.apart
        · exact absurd rfl hne
        · simp at hb'
      · simp at hb)

public theorem scEnv_match {m : MachineData} (h : ScPre m) : Match (scEnv m) scT.S m := by
  refine Tpl.match_of (t := scT) (by simp [RegionsOk, scT, fcFrameBytes]) (fun p hp ↦ ?_)
    (fun p hp ↦ by simp [scT] at hp) (fun p hp ↦ by simp [scT] at hp)
    (fun p hp ↦ by simp [scT] at hp) (fun w hw ↦ by simp [scT] at hw)
    (fun p hp ↦ by simp [scT] at hp)
  simp only [scT, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl
  · simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, rspOf]
  · simp [Sym.eval, Tpl.env, Env.base, Env.ofMachine, NativeRustcX64.reg]
    exact (BitVec.sub_add_cancel _ _).symm
  · exact h.rdi

omit [Kraken.Labels] in
public theorem scEnv_regions0 (m : MachineData) :
    (scEnv m).regions[0]? = some (rspOf m, fcFrameBytes) := rfl

omit [Kraken.Labels] in
public theorem scEnv_regions1 (m : MachineData) :
    (scEnv m).regions[1]? = some (reg m .rsi - 192#64, 4040) := rfl

end

/-- The 64 words of the state the scatter writes, from `a`. -/
@[expose] public def ScW (a p : BitVec 64) : Prop := ∃ z < 64, InRange (a + BitVec.ofNat 64 (64 * z)) 8 p

section
variable [Host]

/-- What both of the scatter's leaf states say. -/
theorem sc_common {m : MachineData} (h : ScPre m) {S : SState} (hS : S = swS.S0 ∨ S = swS.S1)
    {d : MachineData} (hm : Match (scEnv m) S d) :
    reg d .rsi = reg m .rsi + 8#64 ∧ rspOf d = rspOf m ∧ (∀ r ∈ scKeep, reg d r = reg m r) ∧
    d.df = m.df ∧
    (∀ z < 64, word d.dmem (reg m .rsi - 192#64 + BitVec.ofNat 64 (64 * z)) =
      word m.dmem (rspOf m + BitVec.ofNat 64 (352 + 8 * z))) ∧
    Kept m.dmem d.dmem ∧ SameOutside m.dmem d.dmem (ScW (reg m .rsi - 192#64)) := by
  have hwf := scEnv_wf h
  obtain ⟨hrsi, hrsp, hk, hw, hok⟩ := swS_regs S hS
  refine ⟨?_, ?_, fun r hr ↦ hm.regs r _ (keeps_get hk hr), hm.df, fun z hz ↦ ?_, hm.kept_ro hwf, ?_⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hrsi]
    simp only [Sym.eval, Tpl.env, Env.base, Env.ofMachine, scEnv, List.getElem?_cons_succ,
      List.getElem?_cons_zero, Option.map_some, Option.getD_some]
    rw [show BitVec.ofInt 64 200 = 192#64 + 8#64 by decide, ← BitVec.add_assoc,
      BitVec.sub_add_cancel]
  · rw [rspOf, hm.regs _ _ hrsp]
    simp [Sym.eval, Env.base, scEnv, Tpl.env, Env.ofMachine]
  · have hl := List.all_eq_true.mp hok z (List.mem_range.mpr hz)
    rw [beq_iff_eq] at hl
    rw [word_of_loadInt (hm.loadSym_ro hwf (scEnv_regions1 m) (o := 64 * z) (by omega)
      (by decide)).1, hl]
    exact (word_of_loadInt ((scEnv_match h).load_mem0_ro hwf (scEnv_regions0 m)
      (o := 352 + 8 * z) (by simp only [fcFrameBytes]; omega) (by decide) (fun _ _ _ ↦ rfl)).1).symm
  · refine (hm.sameOutside_within hwf hw).mono fun a hx ↦ ?_
    obtain ⟨p, hp, b, sz, hb, h1, h2⟩ := hx
    simp only [sScatterLim, List.mem_map, List.mem_range] at hp
    obtain ⟨z, hz, rfl⟩ := hp
    rw [scEnv_regions1, Option.some.injEq, Prod.mk.injEq] at hb
    obtain ⟨rfl, rfl⟩ := hb
    have hnw := h.laneNoWrap
    simp only [NoWrap] at hnw
    simp only at h1 h2
    refine ⟨z, hz, Slice.inRange_of_toNat ?_ ?_⟩ <;>
      rw [Slice.toNat_add_ofNat' (by omega)] <;> omega

/-- **The scatter's end**: at the word loop's head (R8 not `8`, RAX kept), the lane loop's head (R8
`8`, RCX not `25`, RAX advanced) or the loops' end (RCX `25`). -/
@[expose] public def ScPost (k : Nat) (m : MachineData) (st : MachineState) : Prop :=
  ((st.pc = Host.addrOf (k + 181) ∧ reg m .r8 ≠ 8#64 ∧ reg st.data .rax = reg m .rax) ∨
    (st.pc = Host.addrOf (k + 174) ∧ reg m .r8 = 8#64 ∧ reg m .rcx ≠ 25#64 ∧
      reg st.data .rax = reg m .rax + 4096#64) ∨
    (st.pc = Host.addrOf (k + 653) ∧ reg m .r8 = 8#64 ∧ reg m .rcx = 25#64)) ∧
  reg st.data .rsi = reg m .rsi + 8#64 ∧ rspOf st.data = rspOf m ∧
  (∀ r ∈ scKeep, reg st.data r = reg m r) ∧ st.data.df = m.df ∧
  (∀ z < 64, word st.data.dmem (reg m .rsi - 192#64 + BitVec.ofNat 64 (64 * z)) =
    word m.dmem (rspOf m + BitVec.ofNat 64 (352 + 8 * z))) ∧
  Kept m.dmem st.data.dmem ∧ SameOutside m.dmem st.data.dmem (ScW (reg m .rsi - 192#64))

/-- **The scatter** (`635 → 181, 174, 653`). -/
public theorem sScatter_spec {Rd Wr : BitVec 64 → Prop} {k : Nat} (hp : Placed fcCode k) {m : MachineData} (h : ScPre m)
    (hf : ∀ i < fcFrameBytes, Rd (rspOf m + BitVec.ofNat 64 i))
    (hl : ∀ i < 4040, Rd (reg m .rsi - 192#64 + BitVec.ofNat 64 i) ∧ Wr (reg m .rsi - 192#64 + BitVec.ofNat 64 i)) :
    Eventually (step1Acc Rd Wr Host.exe) (ScPost k m) ⟨m, Host.addrOf (k + 635)⟩ := by
  have hwf := scEnv_wf h
  refine walk_thenIn hp swS hwf (.of ⟨roIn (show 0 ∈ [0] by decide) hf, rwIn hl, trivial⟩)
    ⟨trivial, trivial, trivial, trivial⟩ rfl (scEnv_match h)
    ⟨fun st hl ↦ ?_, fun st hl ↦ ?_, fun st hl ↦ ?_, trivial⟩
  all_goals
    obtain ⟨hm, hc, hpc⟩ := hl
    simp [CondsOk, AllOf, SBool.eval, CmpOp.apply, Sym.eval, low_W64, scEnv, Tpl.env,
      Env.ofMachine] at hc
    simp only [Stop.Ok] at hpc
  · exact .done _ ⟨.inl ⟨hpc, hc, hm.regs _ _ (keeps_get swS_S0 (by simp))⟩,
      sc_common h (.inl rfl) hm⟩
  all_goals
    have e1 : reg st.data .rax = reg m .rax + 4096#64 := by
      rw [NativeRustcX64.reg, hm.regs _ _ swS_S1]
      simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
      exact BitVec.add_comm _ _
  · exact .done _ ⟨.inr (.inl ⟨hpc, hc.2, hc.1, e1⟩), sc_common h (.inr rfl) hm⟩
  · exact .done _ ⟨.inr (.inr ⟨hpc, hc.2, hc.1⟩), sc_common h (.inr rfl) hm⟩

end

section
variable [Host] {m0 : MachineData} {Rd Wr : BitVec 64 → Prop}

/-- **A word of the loops.** -/
public theorem sWord_iter {k : Nat} (hp : Placed fcCode k) (hpre : SPre m0) (hin : FcSliceIn Rd Wr m0) {l w : Nat}
    (hl : l < 25) (hw : w < 8) {m : MachineData} (h : SWord m0 l w m) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦
      (st.pc = Host.addrOf (k + 181) ∧ w + 1 < 8 ∧ SWord m0 l (w + 1) st.data) ∨
      (st.pc = Host.addrOf (k + 174) ∧ w + 1 = 8 ∧ l + 1 < 25 ∧ SLane m0 (l + 1) st.data) ∨
      (st.pc = Host.addrOf (k + 653) ∧ w + 1 = 8 ∧ l + 1 = 25 ∧ SBase m0 st.data ∧
        SDone m0 200 st.data)) ⟨m, Host.addrOf (k + 181)⟩ := by
  refine (sWord_mid hp hpre hin hl hw h).bindR fun st3 h3 ↦ ?_
  obtain ⟨d3, pc3⟩ := st3
  obtain ⟨hpc3, hB3, hrcx3, hrax3, hrdx3, hrsi3, hr8_3, hrdi3, hdone3, hwords⟩ := h3
  simp only at hpc3 hB3 hrcx3 hrax3 hrdx3 hrsi3 hr8_3 hrdi3 hdone3 hwords
  subst hpc3
  have hst := hpre.stateNoWrap
  have hsf := hpre.stFrame
  have hF := hpre.frameNoWrap
  simp only [NoWrap, Apart, stateBytes, fcFrameBytes] at hst hsf hF
  have hbase : reg d3 .rsi - 192#64 = sSt m0 + BitVec.ofNat 64 (4096 * l + 8 * w) := by
    rw [hrsi3, h.rsi, show 192 + 4096 * l + 8 * w = 192 + (4096 * l + 8 * w) by omega, Slice.sub_192]
  have hbn : (sSt m0 + BitVec.ofNat 64 (4096 * l + 8 * w)).toNat =
      (sSt m0).toNat + (4096 * l + 8 * w) := Slice.toNat_add_ofNat' (by omega)
  have hsc : ScPre d3 :=
    { frame := by rw [hB3.rsp]; exact hpre.frame.of_kept hB3.mem
      frameNoWrap := by rw [hB3.rsp]; exact hpre.frameNoWrap
      lane := by
        rw [hbase]
        refine fun i hi ↦ ?_
        rw [Slice.add_ofNat_add]
        exact hB3.mem _ (hpre.state _ (by simp only [stateBytes]; omega))
      laneNoWrap := by rw [hbase]; simp only [NoWrap]; omega
      apart := by rw [hbase, hB3.rsp]; simp only [Apart, fcFrameBytes]; omega
      rdi := hrdi3 }
  refine (sScatter_spec hp hsc (by rw [hB3.rsp]; exact fun i hi ↦ (hin.frame i hi).1) fun i hi ↦ by
    rw [hbase, Slice.add_ofNat_add]; exact hin.state _ (by simp only [stateBytes]; omega)).monoR fun st4 h4 ↦ ?_
  obtain ⟨hcase, hrsi4, hrsp4, hk4, hdf4, hw4, hkm4, hs4⟩ := h4
  rw [hbase] at hw4 hs4
  rw [hB3.rsp] at hw4
  have hk : ∀ r ∈ scKeep, reg st4.data r = reg d3 r := hk4
  have hB4 : SBase m0 st4.data := hB3.step hrsp4 (hk .rbx (by simp [scKeep]))
    (hk .rbp (by simp [scKeep])) (hk .r10 (by simp [scKeep]))
    (fun p hp ↦ by
      rw [hrsp4]
      simp only [stRegs, swRegs, List.cons_append, List.nil_append, List.mem_cons,
        List.not_mem_nil, or_false] at hp
      rcases hp with rfl | rfl | rfl | rfl <;>
      · show reg st4.data _ = _
        rw [hk _ (by simp [scKeep])]
        exact hB3.regs _ (by simp [stRegs, swRegs]))
    hdf4 hkm4 hs4
    fun p ⟨z, hz, hp⟩ ↦ by
      have := Slice.inRange_toNat (by rw [Slice.toNat_add_ofNat' (by omega), hbn]; omega) hp
      rw [Slice.toNat_add_ofNat' (by omega), hbn] at this
      exact .inl (Slice.inRange_of_toNat (by omega) (by simp only [stateBytes]; omega))
  -- the words done, this one too
  have hdone : SDone m0 (8 * l + w + 1) st4.data := by
    intro l' w' z hlt hw' hz
    by_cases he : 8 * l' + w' = 8 * l + w
    · obtain ⟨h1, h2⟩ : l' = l ∧ w' = w := by omega
      rw [h1, h2]
      rw [show sSlot m0 l w z = sSt m0 + BitVec.ofNat 64 (4096 * l + 8 * w) +
        BitVec.ofNat 64 (64 * z) by rw [sSlot, Slice.add_ofNat_add]; congr 2; omega, hw4 z hz]
      exact hwords z hz
    · rw [Slice.word_same hs4 fun i hi ⟨z2, hz2, hin⟩ ↦ by
        have := Slice.inRange_toNat (by rw [Slice.toNat_add_ofNat' (by omega), hbn]; omega) hin
        rw [Slice.toNat_add_ofNat' (by omega), hbn, sSlot, Slice.add_ofNat_add,
          Slice.toNat_add_ofNat' (by omega)] at this
        omega]
      exact hdone3 l' w' z (by omega) hw' hz
  have hr8 : reg d3 .r8 = 8#64 ↔ w + 1 = 8 := by
    rw [hr8_3, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
      Slice.ofNat_ne_lit (by omega) (by omega)]
  have hrcx : reg d3 .rcx = 25#64 ↔ l + 1 = 25 := by
    rw [hrcx3, h.rcx, show (25#64 : BitVec 64) = BitVec.ofNat 64 25 from rfl,
      Slice.ofNat_ne_lit (by omega) (by omega)]
  have hrcx4 := hk .rcx (by simp [scKeep])
  have hrdx4 := hk .rdx (by simp [scKeep])
  have hr8_4 := hk .r8 (by simp [scKeep])
  rcases hcase with ⟨hpc, hne, hrax⟩ | ⟨hpc, he, hne, hrax⟩ | ⟨hpc, he, hrc⟩
  · have hw1 : w + 1 < 8 := by have := mt hr8.mpr hne; omega
    refine .inl ⟨hpc, hw1, ⟨hB4, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
    · rw [hrcx4, hrcx3, h.rcx]
    · rw [hrax, hrax3, h.rax]
    · rw [hrdx4, hrdx3, h.rdx]
    · rw [hrsi4, hrsi3, h.rsi, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl,
        Slice.add_ofNat_add, show 192 + 4096 * l + 8 * w + 8 = 192 + 4096 * l + 8 * (w + 1) by omega]
    · rw [hr8_4, hr8_3]
    · rw [show 8 * l + (w + 1) = 8 * l + w + 1 by omega]; exact hdone
  · have hw1 := hr8.mp he
    have hl1 : l + 1 < 25 := by have := mt hrcx.mpr hne; omega
    refine .inr (.inl ⟨hpc, hw1, hl1, ⟨hB4, ?_, ?_, ?_⟩⟩)
    · rw [hrcx4, hrcx3, h.rcx]
    · rw [hrax, hrax3, h.rax, show (4096#64 : BitVec 64) = BitVec.ofNat 64 4096 from rfl,
        Slice.add_ofNat_add, show 192 + 4096 * l + 4096 = 192 + 4096 * (l + 1) by omega]
    · rw [show 8 * (l + 1) = 8 * l + w + 1 by omega]; exact hdone
  · have hw1 := hr8.mp he
    have hl1 := hrcx.mp hrc
    exact .inr (.inr ⟨hpc, hw1, hl1, hB4, by rw [show 200 = 8 * l + w + 1 by omega]; exact hdone⟩)

/-- The frame word at `o < 96` at a state the loops reach is the start's. -/
theorem sFrameWord (hpre : SPre m0) {d : MachineData} (hB : SBase m0 d) {o : Nat} (ho : o + 8 ≤ 96) :
    word d.dmem (rspOf m0 + BitVec.ofNat 64 o) = fcPtr m0 o := by
  have hF := hpre.frameNoWrap
  have hsf := hpre.stFrame
  have hst := hpre.stateNoWrap
  simp only [NoWrap, Apart, stateBytes, fcFrameBytes] at hF hsf hst
  rw [Slice.word_same hB.same fun i hi hw ↦ ?_, fcPtr, frameWord, ← Slice.word_eq_wordOf
    (hpre.frame.shift (o := o) (n' := 8) (by simp only [fcFrameBytes]; omega))]
  rw [Slice.add_ofNat_add] at hw
  have he : (rspOf m0 + BitVec.ofNat 64 (o + i)).toNat = (rspOf m0).toNat + (o + i) :=
    Slice.toNat_add_ofNat' (by omega)
  rcases hw with hs | hf | hf
  · have := Slice.inRange_toNat (by simp only [stateBytes]; omega) hs
    simp only [stateBytes] at this
    omega
  · simp only [FrameRange] at hf; omega
  · simp only [FrameRange] at hf; omega

/-- **A lane's start**: from the lane loop's head (`174`) to the word loop's head of its first
word. -/
public theorem sLane_step {k : Nat} (hp : Placed fcCode k) (hpre : SPre m0) (hin : FcSliceIn Rd Wr m0) {l : Nat}
    {m : MachineData} (h : SLane m0 l m) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 181) ∧ SWord m0 l 0 st.data)
      ⟨m, Host.addrOf (k + 174)⟩ := by
  have hp' : Placed fcT.code k := hp
  have hs0 : StageOk fcT m stRegs [] := { sFrameOk hpre h.toSBase with
    regs := h.regs, vregs := fun _ h ↦ by cases h }
  obtain ⟨hrcx, hrdx, hrsi, hr8, hn, hk⟩ := swL_regs
  refine (stage_stepIn hp' swL hn rfl rfl hs0 (by rw [h.rsp]; exact ⟨hin.frame, hin.tables⟩)).monoR fun st h1 ↦ ?_
  obtain ⟨hpc, hm, hst, hrsp, hkr, hs⟩ := h1
  have hkp : ∀ r ∈ [Reg64.rax, .rbx, .rbp, .r10], reg st.data r = reg m r :=
    fun r hr ↦ hkr r (keeps_get hk hr)
  have hB : SBase m0 st.data := h.toSBase.step hrsp (hkp .rbx (by simp)) (hkp .rbp (by simp))
    (hkp .r10 (by simp)) hst.regs hm.df (hm.kept_ro (stage_wf hs0)) hs fun p hp ↦ by
      simp only [FrameRange] at hp; omega
  have hw32 := Transpose.word_start hs0 rfl (o := 32) (by decide)
  rw [h.rsp, sFrameWord hpre h.toSBase (by decide)] at hw32
  refine ⟨hpc, hB, ?_, ?_, ?_, ?_, ?_, fun l' w z ht hw hz ↦ ?_⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hrcx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    show reg m .rcx + 1#64 = _
    rw [h.rcx]
    exact Slice.ofNat_add_lit l 1
  · rw [hkp .rax (by simp), h.rax]
  · rw [NativeRustcX64.reg, hm.regs _ _ hrdx]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [← hw32]
    show sInp m0 + reg m .rcx * 8#64 = _
    rw [h.rcx, show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, ← BitVec.ofNat_mul, Nat.mul_comm]
  · rw [NativeRustcX64.reg, hm.regs _ _ hrsi, show (Sym.reg Reg64.rax).eval (fcT.env m) = reg m .rax
      from rfl, h.rax, Nat.mul_zero, Nat.add_zero]
  · rw [NativeRustcX64.reg, hm.regs _ _ hr8]; rfl
  · rw [Slice.word_same hs fun _ _ h ↦ ?_]
    · exact h.done l' w z (by omega) hw hz
    · simp only [FrameRange] at h; omega

/-- **The loops' start**: from directive `150` to the lane loop's head of lane `0`. -/
public theorem sPre_step {k : Nat} (hp : Placed fcCode k) (hpre : SPre m0) (hin : FcSliceIn Rd Wr m0) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 174) ∧ SLane m0 0 st.data)
      ⟨m0, Host.addrOf (k + 150)⟩ := by
  have hp' : Placed fcT.code k := hp
  obtain ⟨hr15, hr12, hr13⟩ := hpre.swap
  have hs0 : StageOk fcT m0 swRegs [] :=
    { align := hpre.align, frame := hpre.frame, noWrap := hpre.frameNoWrap
      consts := sConsts hpre (SameOutside.refl _ _)
      regs := fun p hp ↦ by
        simp only [swRegs, List.mem_cons, List.not_mem_nil, or_false] at hp
        rcases hp with rfl | rfl | rfl
        · exact hr15
        · exact hr12
        · exact hr13
      vregs := fun _ h ↦ by cases h }
  obtain ⟨hrax, hrbx, hrcx, hr10, hn, hk⟩ := swP_regs
  refine (stage_stepIn hp' swP hn rfl rfl hs0 ⟨hin.frame, hin.tables⟩).monoR fun st h1 ↦ ?_
  obtain ⟨hpc, hm, hst, hrsp, hkr, hs⟩ := h1
  have hw40 := Transpose.word_start hs0 rfl (o := 40) (by decide)
  have hst40 : word m0.dmem (rspOf m0 + BitVec.ofNat 64 40) = sSt m0 := by
    rw [sSt, fcPtr, frameWord, ← Slice.word_eq_wordOf
      (hpre.frame.shift (o := 40) (n' := 8) (by simp only [fcFrameBytes]; omega))]
  have hrbx' : reg st.data .rbx = sSt m0 := by
    rw [NativeRustcX64.reg, hm.regs _ _ hrbx, ← hst40, hw40]; rfl
  refine ⟨hpc, ⟨hrsp, hrbx', hkr .rbp (keeps_get hk (by simp)), ?_, hst.regs, hm.df,
    hm.kept_ro (stage_wf hs0), hs.mono fun p hp ↦ ?_⟩, ?_, ?_, fun l w z ht ↦ absurd ht (by omega)⟩
  · rw [NativeRustcX64.reg, hm.regs _ _ hr10]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rfl
  · simp only [FrameRange] at hp
    simp only [SWritten, FrameRange, fcFrameBytes]
    omega
  · rw [NativeRustcX64.reg, hm.regs _ _ hrcx]; rfl
  · rw [NativeRustcX64.reg, hm.regs _ _ hrax]
    simp only [Sym.eval, BinOp.apply, low_W64, ext_W64]
    rw [← hw40, hst40]

/-- The loops from a word loop's head, `n` words before the last. -/
theorem sLoops_from {k : Nat} (hp : Placed fcCode k) (hpre : SPre m0) (hin : FcSliceIn Rd Wr m0) :
    ∀ n l w m, 8 * l + w + n = 199 → w < 8 → SWord m0 l w m →
      Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 653) ∧ SBase m0 st.data ∧
        SDone m0 200 st.data) ⟨m, Host.addrOf (k + 181)⟩ := by
  intro n
  induction n with
  | zero =>
    intro l w m hn hw h
    refine (sWord_iter hp hpre hin (by omega) hw h).monoR fun st hst ↦ ?_
    rcases hst with ⟨-, hw1, -⟩ | ⟨-, -, hl1, -⟩ | ⟨hpc, -, -, hB, hD⟩
    · omega
    · omega
    · exact ⟨hpc, hB, hD⟩
  | succ n ih =>
    intro l w m hn hw h
    refine (sWord_iter hp hpre hin (by omega) hw h).bindR fun st hst ↦ ?_
    obtain ⟨d, pc⟩ := st
    rcases hst with ⟨hpc, hw1, h'⟩ | ⟨hpc, hw1, hl1, h'⟩ | ⟨-, hw1, hl1, -⟩
    · simp only at hpc; subst hpc
      exact ih l (w + 1) d (by omega) hw1 h'
    · simp only at hpc; subst hpc
      refine (sLane_step hp hpre hin h').bindR fun st2 ⟨hpc2, h2⟩ ↦ ?_
      obtain ⟨d2, pc2⟩ := st2
      simp only at hpc2; subst hpc2
      exact ih (l + 1) 0 d2 (by omega) (by omega) h2
    · omega

/-- **The loops**: from directive `150`, the machine reaches `653` with every word of the state the
model's. -/
public theorem sLoops_spec {k : Nat} (hp : Placed fcCode k) (hpre : SPre m0) (hin : FcSliceIn Rd Wr m0) :
    Eventually (step1Acc Rd Wr Host.exe) (fun st ↦ st.pc = Host.addrOf (k + 653) ∧ SBase m0 st.data ∧
      SDone m0 200 st.data) ⟨m0, Host.addrOf (k + 150)⟩ := by
  refine (sPre_step hp hpre hin).bindR fun st1 ⟨hpc1, h1⟩ ↦ ?_
  obtain ⟨d1, pc1⟩ := st1
  simp only at hpc1; subst hpc1
  refine (sLane_step hp hpre hin h1).bindR fun st2 ⟨hpc2, h2⟩ ↦ ?_
  obtain ⟨d2, pc2⟩ := st2
  simp only at hpc2; subst hpc2
  exact sLoops_from hp hpre hin 199 0 0 d2 rfl (by decide) h2

end

end ProverAsm.Witness.X64.Tramp.Fc
