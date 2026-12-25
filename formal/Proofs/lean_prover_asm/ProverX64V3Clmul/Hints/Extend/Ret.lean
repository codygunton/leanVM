module

public import ProverX64V3Clmul.Hints.Extend.Keep
public import ProverX64V3Clmul.Pool.Basic

/-!
# `GPow::extend`'s return

- `post_of_carry`: what the run keeps, with the callee-saved registers back, is `GPowPost`.
- `ret_step`: from `b2` (the locals released, the pops, `ret`) with RSP at the frame's base plus 8,
  the contract's return.
-/

namespace ProverX64V3Clmul.Hints.ExtendProof

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Statement.TranscriptTier
open ProverAsm.Model.Hints ProverX64V3Clmul.KeccakGkr ProverX64V3Clmul.Calib LeanVM.Parameters
open ProverX64V3Clmul.Execute.GPowExtend

@[expose] public section

/-- **The contract's outcome**: the return, `GPowPost` with `t.extend upto`, or a stop in `c.Stp`. -/
def Fin [Kraken.Labels] (c : Call) (st : MachineState) : Prop :=
  (st.pc = retOf c.m0 ∧ rspOf st.data = rspOf c.m0 + 8#64 ∧
    ∃ σ' h', GPowPost c.rt c.N c.σ0 σ' c.a c.h0 h' c.t0 (c.t0.extend (reg c.m0 .rsi).toNat)
      (fun _ ↦ False) none none c.m0 st.data) ∨ c.Stp st

end

public section

variable [Kraken.Labels] {c : Call}

omit [Kraken.Labels] in
/-- A sound table's blocks are not empty. -/
theorem blocks_pos {h : GPowHdr} {t : GPow} {d : DataMem} {a : BitVec 64} (hg : GPowAt d a h t)
    (hi : t.Inv) {b : Region} (hb : b ∈ h.blocks t) : 0 < b.2 := by
  have hc : h.cap ≠ 0 := hg.2.1
  have hcap : 0 < h.cap.toNat := by
    rcases Nat.eq_zero_or_pos h.cap.toNat with h0 | h0
    · exact absurd (BitVec.eq_of_toNat_eq (by simpa using h0)) hc
    · exact h0
  obtain ⟨e1, he1, hs1⟩ := hi.index_wf.pow
  obtain ⟨e2, he2, hs2⟩ := hi.coarse_wf.pow
  have p1 : 0 < t.index.slots.size := by rw [hs1]; exact Nat.two_pow_pos _
  have p2 : 0 < t.coarse.slots.size := by rw [hs2]; exact Nat.two_pow_pos _
  simp [GPowHdr.blocks, IndexHdr.blocks] at hb
  rcases hb with rfl | rfl | rfl | rfl | rfl <;> dsimp only <;> omega

namespace Carry

variable {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}

/-- **The postcondition**, from what the run keeps, the callee-saved registers back. -/
theorem post (C : Ctx c) (cr : Carry c σ h t d)
    (hsv : ∀ r, calleeSaved r = true → d.regs.get64 r = c.m0.regs.get64 r) (hdf : d.df = false) :
    GPowPost c.rt c.N c.σ0 σ c.a c.h0 h c.t0 t (fun _ ↦ False) none none c.m0 d := by
  obtain ⟨hk, hinv, hla, hso, hown, hgs⟩ := cr.fr
  have hf : Frame c.rt c.σ0 σ (Ww c) (fun p ↦ InRange c.a gpowBytes p ∨ InRegions c.old p ∨ False)
      c.m0 d := by
    refine ⟨hk, hinv, hla, fun p hp ↦ hso p fun h' ↦ hp ?_, fun p hp ↦ ?_, hgs⟩
    · rcases h' with h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inl (.inr h'))
      · exact .inr (.inr (.inr h'))
    · rcases hown p hp with h' | h' | h' | h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inl h'))
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr (.inr (.inl h')))
  refine ⟨hdf, IndexNewProof.rtPost_of_frame hsv hf fun p hp ↦ ?_, cr.own, cr.gp,
    by rw [show tableNew none none = [] from rfl, List.append_nil]; exact cr.swap, .inr fun b hb ↦ ?_,
    fun b hb ↦ by simp [tableNew] at hb, fun b hb ↦ ?_,
    ⟨fun r hr ↦ cr.disj.1 r (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hr)),
      cr.disj.2.of_cons.of_cons⟩, cr.hole⟩
  · rcases hp with hp | hp | hp | hp | hp
    · exact .inl hp
    · exact .inr (.inr (.inr (.inl hp)))
    · exact .inr (.inl hp)
    · exact .inr (.inr (.inl hp))
    · exact .inr (.inr (.inr (.inr (.inl hp))))
  · obtain ⟨hl, hmap, hnw⟩ := cr.live b hb
    refine ⟨hmap, hnw, fun i hi ↦ ⟨?_, hla.1 b hl i hi, fun hs ↦ ?_⟩⟩
    · rcases cr.fresh b hb i hi with h' | h' | h'
      · exact .inl h'
      · exact .inr (.inl h')
      · exact .inr (.inr h')
    · have hap : Apart (stackRegion c.m0 c.N).1 (stackRegion c.m0 c.N).2 b.1 b.2 :=
        List.rel_of_pairwise_cons cr.disj.2 (List.mem_cons_of_mem _ hb)
      exact not_inRange_of_apart (cr.disj.1 _ List.mem_cons_self) hnw hap hs
        (inRange_off0 hi)
  · refine ⟨fun l hl ↦ ?_, ?_⟩
    · obtain ⟨-, -, hnw, -, -⟩ := C.lookupOf hl
      exact apart_of_pred (by decide) (blocks_pos cr.gp cr.inv hb) hnw (P := FreshB c)
        (fun i hi hq ↦ (C.lk_not_gg hl (inRange_off0 hi)).1 (.inr hq)) (cr.fresh b hb)
    · exact apart_of_pred (by decide) (blocks_pos cr.gp cr.inv hb) C.consts.2.2.1 (P := FreshB c)
        (fun i hi hq ↦ C.frob_not_gg (inRange_off0 hi) (.inr hq)) (cr.fresh b hb)

/-- What the run keeps, at memory equal. -/
theorem congr (cr : Carry c σ h t d) {d' : MachineData} (hd : d'.dmem = d.dmem) :
    Carry c σ h t d' where
  fr := cr.fr.congr hd
  saves := hd ▸ cr.saves
  ret := hd ▸ cr.ret
  gp := hd ▸ cr.gp
  inv := cr.inv
  live := hd ▸ cr.live
  disj := cr.disj
  own := cr.own
  swap := cr.swap
  fresh := cr.fresh
  hole := fun p hp hn ↦ by rw [hd]; exact cr.hole p hp hn

end Carry

end

/-! ## The return -/

public section

variable [Host] {c : Call} {k : Nat}

/-- The frame's environment at a state `d`: region 0 the frame. -/
abbrev frEnv (c : Call) (d : MachineData) : Env :=
  Env.ofMachine d [(stackBelow c.m0 extendFrame, 120)]

theorem frEnv_wf (C : Ctx c) {σ : RtState} {h : GPowHdr} {t : GPow} {d : MachineData}
    (cr : Carry c σ h t d) : (frEnv c d).WF := by
  have hs := ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1 (S' := extendFrame)
    (by have := C.N_ge; simp only [extendFrame]; omega)
  exact Env.wf_of ⟨⟨fun i hi ↦ cr.fr.1 _ (hs.2.2 i hi), frame_noWrap hs⟩, trivial⟩
    (.cons (fun _ h ↦ absurd h List.not_mem_nil) .nil)

theorem frEnv_ptr8 {d : MachineData} :
    (Sym.ptr 0 8).eval (frEnv c d) = stackBelow c.m0 extendFrame + 8#64 := by
  simp [Sym.eval, Env.base_ofMachine_eq]

theorem frEnv_match {d : MachineData} (hr : rspOf d = stackBelow c.m0 extendFrame + 8#64) :
    Match (frEnv c d) frS d :=
  match_ofMachine ⟨rfl, trivial⟩ ⟨hr.trans frEnv_ptr8.symm, trivial⟩
    trivial trivial trivial

/-- **A block run** from `st` at its offset, the direction flag kept. -/
theorem run_blk {ds : List Directive} {o : Nat} {S S' : SState} {ex : Exit} {env : Env}
    {st : MachineState} {R : MachineState → Prop} (hdk : DfKept)
    (hk : ds.IsInfixAt Host.prog (k + o)) (hx : exec ds S = some (S', ex)) (hwf : env.WF)
    (hret : ∀ l, ex = .call l → env.ret = (Host.addrOf (k + o + ds.length)).toBitVec)
    (hpc : st.pc = Host.addrOf (k + o)) (hm : Match env S st.data)
    (cont : ∀ st', Match env S' st'.data → PcOk env ex (Host.addrOf (k + o + ds.length)) st' →
      st'.data.df = st.data.df → Eventually (step1 Host.exe) R st') :
    Eventually (step1 Host.exe) R st :=
  ProverX64V3Clmul.Runtime.df_then hdk (exec_at (R := fun st' ↦ Match env S' st'.data ∧
      PcOk env ex (Host.addrOf (k + o + ds.length)) st') hk hx hwf hret hpc hm
    fun _ h1 h2 ↦ .done _ ⟨h1, h2⟩) fun st' ⟨h1, h2⟩ hd ↦ cont st' h1 h2 hd

/-- **The return**, from `b2` with what the run keeps and the table `t.extend upto`. -/
theorem ret_step (hp : Placed code k) (hdk : DfKept) (C : Ctx c) {σ : RtState} {h : GPowHdr}
    {st : MachineState} (cr : Carry c σ h (c.t0.extend (reg c.m0 .rsi).toNat) st.data)
    (hpc : st.pc = Host.addrOf (k + b2Offset))
    (hr : rspOf st.data = stackBelow c.m0 extendFrame + 8#64) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (Fin c) st := by
  have hwf := frEnv_wf C cr
  have hs := ProverX64V3Clmul.Runtime.StackOk.mono C.rtpre.1 (S' := extendFrame)
    (by have := C.N_ge; simp only [extendFrame]; omega)
  refine run_blk hdk (b2_in_code.trans hp.1 (List.cons_ne_nil _ _)) q2.run hwf
    (fun _ h ↦ by rw [q2_exit] at h; cases h) hpc (frEnv_match hr) fun st' hm hpc' hdf' ↦ ?_
  rw [q2_exit] at hpc'
  obtain ⟨hrsp, hsv⟩ := q2_regs
  have hd : st'.data.dmem = st.data.dmem := hm.dmem_eq hwf q2_mem
  have hload : ∀ x ∈ saved, st'.data.regs.get64 x.2 = c.m0.regs.get64 x.2 := fun x hx ↦ by
    rw [hm.regs _ _ (hsv x hx)]
    show (frEnv c st.data).load 0 x.1 8 = _
    rw [ProverX64V3Clmul.Pool.load_eq_wordOf,
      show (frEnv c st.data).base 0 = stackBelow c.m0 extendFrame from rfl, Env.ofMachine_mem0,
      (cr.saves x hx).2,
      BitVec.ofNat_toNat, BitVec.setWidth_eq]
  have hsv' : ∀ r, calleeSaved r = true → st'.data.regs.get64 r = c.m0.regs.get64 r := by
    intro r hr'
    cases r <;> simp only [calleeSaved, Bool.false_eq_true] at hr' <;>
      first
      | exact hload (64, .rbx) (by simp [saved]) | exact hload (72, .r12) (by simp [saved])
      | exact hload (80, .r13) (by simp [saved]) | exact hload (88, .r14) (by simp [saved])
      | exact hload (96, .r15) (by simp [saved]) | exact hload (104, .rbp) (by simp [saved])
  refine .done _ (.inl ⟨?_, ?_, σ, h, (cr.congr hd).post C hsv' (hdf'.trans hdf)⟩)
  · exact hpc'.trans (load_ret (rest := []) hs cr.ret)
  · show st'.data.regs.get64 .rsp = _
    rw [hm.regs _ _ hrsp]
    exact frame_rsp (rest := []) 112 8

end

end ProverX64V3Clmul.Hints.ExtendProof
