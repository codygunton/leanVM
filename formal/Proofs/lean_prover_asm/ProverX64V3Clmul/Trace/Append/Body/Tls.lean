module

public import ProverX64V3Clmul.Trace.Append.Body.Copied
public import ProverX64V3Clmul.Runtime.Publish
public import Elf.X64.Sym.WalkCmd
public import ProverAsm.Runtime.X64.CallRule
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.CopyXor
public meta import ProverX64V3Clmul.Trace.Append.Body.ResizeSeg
public meta import ProverX64V3Clmul.Trace.Append.States
import ProverAsm.Runtime.X64.CallRuleTac

/-!
# The `XOR` table's job's words and its call of `__tls_get_addr` (x86-64)

`append_tls`: from the job (`AtCopied`, `.LBB507_40`, directive 195 of `xorRsz`), `RowSet::append` writes the job's words in the
frame (`dst`'s `Vec` `{C, dp, C}` at `F + 104`, the closure's environment at `F + 136`, its address at `F + 96`), puts the task
count in R15 and calls `__tls_get_addr@PLT` on `IN_TASK`'s `tls_index` (`inTaskTlsld`). It reaches `AtTls`: back from the call,
at directive 208 of `xorRsz` (the first directive of block 46, the instruction `cmpb $0, IN_TASK@DTPOFF(%rax)`), RAX the thread's
block of thread-local storage `C.tbk`: the index's offset word is `0`, so `IN_TASK` is at `C.it = C.tbk + IN_TASK@DTPOFF`.

The publication starts there: the test of `IN_TASK` (blocks 46 and 47), `TOPOLOGY`, the tasks' and the threads' counts
(`.LBB507_42`, blocks 48 and 49), then `POOL`'s test (block 50, `movl POOL+8(%rip)`, directive 28 from the job's label) and the
lock (`.LBB507_45`, block 51). None of it is here.

THE CALL'S PREMISES are proved from the state: the stack and the runtime (`RsRt.rtPre`), the index's 16 bytes data memory and its
offset word `0` (the entry's, kept by the run: `XTls`, among the bytes the resize keeps), the index not wrapping around, the
direction flag. The PLT entry's GOT slot is `RtPre`'s (`TlsGetAddrSpec.plt`).

THE RUNTIME. The call may change the runtime's state, `σ` to `σ'`, with the same live blocks and threads (`TlsStep`). The resize's
and the copy's state (`AState`) is stated at the job's memory and `σ`, as the copy left it: the job's words changed the frame,
which `AState.frame` fixes. What the call changed since is `TlsStep`: memory only in the job's words, the call's stack, the
runtime's bytes and bytes unmapped at the job; what was mapped and not the runtime's still mapped (`KeptOff`, no global `Kept`).
At the memory after the call: what the resize keeps (`RsRt`), `dst`, the frame's words, the tasks, the saved registers.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

-- The job's head, from `.LBB507_40` to the call of `__tls_get_addr@PLT`.
sym_walk wXJob := run xorTab.seg (jumpTable xorTab.seg) cutsXC 195 frS

@[expose] public section

/-! ## The bytes -/

/-- The job's words that the code writes before the call: `F + 96` to `F + 128` and `F + 136` to `F + 152`. -/
def jobW (F : BitVec 64) (q : BitVec 64) : Prop := InRange (slot F 96) 32 q ∨ InRange (slot F 136) 16 q

/-- A call's stack from the frame `F`: the return slot at `F - 8` and the `S` bytes below it. -/
def callSt (F : BitVec 64) (S : Nat) : BitVec 64 → Prop := InRange (F - BitVec.ofNat 64 (S + 8)) (S + 8)

/-- **The job's words in the frame**, memory `d`: the closure's environment's address at `F + 96`; `dst`'s `Vec` `{C, dp, C}` at
`F + 104`; the environment at `F + 136`, the tasks' `Vec`'s address `F + 56` and `dst`'s `F + 104`. -/
structure XWords (F : BitVec 64) (C : Nat) (dp : BitVec 64) (d : DataMem) : Prop where
  data : WordAt d (slot F 96) 8 (slot F 136).toNat
  dcap : WordAt d (slot F 104) 8 C
  dptr : WordAt d (slot F 112) 8 dp.toNat
  dlen : WordAt d (slot F 120) 8 C
  tasks : WordAt d (slot F 136) 8 (slot F 56).toNat
  dst : WordAt d (slot F 144) 8 (slot F 104).toNat

/-- **The job's head and the call of `__tls_get_addr`, from the job's memory `d0` (the runtime at `σ`) to `d` (at `σ'`)**: the
same live blocks and threads; the runtime owning only bytes it owned or that were unmapped in `d0`; every byte of `d0`'s data
memory that was not the runtime's still mapped; memory changed only in the job's words, the call's stack, the runtime's bytes and
bytes unmapped in `d0`; no byte of the hole mapped. -/
structure TlsStep (F : BitVec 64) (S : Nat) (σ σ' : RtState) (d0 d : DataMem) : Prop where
  live : σ'.live = σ.live
  own : ∀ q, σ'.own q → σ.own q ∨ (d0.get? q).isNone
  threads : SameThreads σ σ'
  kept : KeptOff σ.own d0 d
  same : SameOutside d0 d (fun q ↦ jobW F q ∨ callSt F S q ∨ σ.own q ∨ (d0.get? q).isNone)
  hole : ∀ q, InHole q → (d0.get? q).isNone → (d.get? q).isNone

/-! ## The state after the call -/

section
variable [Host]

/-- **Back from `__tls_get_addr` in the `XOR` table's job**, for the caller's values `C` at `RowSet::append`'s entry `m`, the
function placed at `K0`:
- `start`, `loop`, `rsz`: as at the job (`Copied`): the tasks' loop, and the resize's and the copy's state (`AState`) at the job's
  memory `dJ` and the runtime's state `σ` there;
- `call`: from there the job's words and the call (`TlsStep`), to the runtime's state `σ'` and the machine's own memory;
- `rs`, `dst`, `frame`, `words`, `tasks`, `tlive`, `saved`: in the machine's own memory, what the resize keeps at `σ'` (`RsRt`),
  `dst` (`DstOk`), the frame's words, the job's words, the tasks and their live block, the entry's callee-saved registers and
  return address;
- the machine at directive 208 of `xorRsz` (`cmpb $0, IN_TASK@DTPOFF(%rax)`), RSP `F` (`frame`), RAX the thread's block of
  thread-local storage `C.tbk`, R13 the chunks' count, R15 the task count. -/
structure Tlsd (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (dS : DataMem) (σT : RtState) (hv : VecHdr)
    (dT : DataMem) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (σ' : RtState)
    (st : MachineState) : Prop where
  start : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)
  loop : LoopRt rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) σT hv dT
  rsz : AState rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT) σ hc cp (chunksOf (rszCtx C m σT dT).E)
    (chunksOf (rszCtx C m σT dT).E) dJ
  call : TlsStep C.F S σ σ' dJ st.data.dmem
  rs : RsRt rt S m C.F ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT).hb σ' st.data.dmem
  dst : DstOk (rszCtx C m σT dT) σ' hc cp dp st.data.dmem
  frame : TFrame .xor (C.Q .xor) C.F (tls0 C.F m) C.sf hv ((C.Q .xor).idx (C.Q .xor).P 0) (rszCtx C m σT dT).E st.data
  words : XWords C.F (chunksOf (rszCtx C m σT dT).E) dp st.data.dmem
  tasks : DoneAt st.data.dmem hv.ptr (C.Q .xor) (C.start .xor) (C.Q .xor).P 0
  tlive : BlocksLive σ' st.data.dmem (hv.block 32)
  saved : PSaved C.F m st.data.dmem
  pc : st.pc = Host.addrOf (K0 + b11Offset + 208)
  rax : reg st.data .rax = C.tbk
  r13 : reg st.data .r13 = BitVec.ofNat 64 (chunksOf (rszCtx C m σT dT).E)
  r15 : reg st.data .r15 = BitVec.ofNat 64 ((C.Q .xor).idx (C.Q .xor).P 0)

/-- **Back from `__tls_get_addr` in the `XOR` table's job** (`Tlsd`), for some values of the run. -/
def AtTls (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ', Tlsd K0 rt S C m dS σT hv dT σ hc cp dp dJ σ' st

end

end

public section

/-! ## The frame's arithmetic -/

theorem jobW_low {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : jobW F q) : low F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  unfold low
  rw [Sym.inRange_iff (by omega)]
  rcases h with h | h
  · rw [Sym.inRange_iff (by omega)] at h; omega
  · rw [Sym.inRange_iff (by omega)] at h; omega

theorem callSt_low {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : callSt F S q) : low F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  unfold low
  unfold callSt at h
  rw [Sym.inRange_iff (by omega)] at h ⊢
  omega

/-- A byte of `low` is the frame's region (from `F - 8`) or the call's stack. -/
theorem low_split {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (h : low F S q) :
    InRange (F - 8#64) 176 q ∨ callSt F S q := by
  have h1 := hF.fb
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  unfold low at h
  unfold callSt
  rw [Sym.inRange_iff (by omega)] at h
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  omega

/-- The frame's offsets that the job's head writes are the job's words or the return slot. -/
theorem written_w {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hin : InRange (F - 8#64) 176 q)
    (h : ∃ ab ∈ [((0 : Nat), (8 : Nat)), (104, 136), (144, 160)],
      ab.1 ≤ (q - (F - 8#64)).toNat ∧ (q - (F - 8#64)).toNat < ab.2) :
    jobW F q ∨ callSt F S q := by
  have h1 := hF.fb
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have e96 := hF.slot_toNat (o := 96) (by omega)
  have e136 := hF.slot_toNat (o := 136) (by omega)
  have hq := (Sym.inRange_iff (by omega)).mp hin
  have hoff : (q - (F - 8#64)).toNat = q.toNat - (F.toNat - 8) := by
    have := q.isLt
    have := F.isLt
    rw [BitVec.toNat_sub]
    omega
  obtain ⟨ab, hab, ha1, ha2⟩ := h
  rw [hoff] at ha1 ha2
  unfold jobW callSt
  rw [Sym.inRange_iff (by omega), Sym.inRange_iff (by omega), Sym.inRange_iff (by omega)]
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
  rcases hab with rfl | rfl | rfl <;> dsimp only at ha1 ha2 <;> omega

theorem ptr_slot (F : BitVec 64) (o : Nat) {x : Int} (h : x = ((o + 8 : Nat) : Int)) :
    F - 8#64 + BitVec.ofInt 64 x = slot F o := by
  rw [h, BitVec.ofInt_natCast, slot_eq]

end


public section

/-! ## What is left of the entry -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {σ σ' : RtState}
  {d0 d : DataMem}

/-- **What is left of the entry after the call of `__tls_get_addr`.** -/
theorem EntrySince.tls (h : AppendCallPre rt S Sw Sd C m) (e : EntrySince rt S C tb m σ d0) (hc : TlsStep C.F S σ σ' d0 d)
    (hrt : RtAt rt σ' d) : EntrySince rt S C tb m σ' d := by
  have hF := h.frameFit
  have hnone : ∀ {q}, (m.dmem.get? q).isSome → ¬ (m.dmem.get? q).isNone := isSome_not_isNone
  -- A byte the entry has mapped, neither the runtime's nor the old buffer's, is mapped at the job and not the runtime's there.
  have at0 : ∀ {q}, (m.dmem.get? q).isSome → ¬ C.σ.own q → ¬ InRegions ((C.hc0 tb).block 24) q →
      (d0.get? q).isSome ∧ ¬ σ.own q := fun {q} hm ho hb ↦
    ⟨e.kept q (fun hw ↦ hw.elim ho hb) hm, fun hq ↦ (e.own q hq).elim ho fun hw ↦ hw.elim (hnone hm) hb⟩
  refine ⟨hrt, fun q hm ho hr hh hb hi ↦ ?_, fun q hn hm ↦ ?_, fun q hq ↦ ?_, fun b hb hn ↦ ?_, fun b hb hb0 q hq ↦ ?_,
    ⟨hc.threads.1.trans e.threads.1, hc.threads.2.trans e.threads.2⟩⟩
  · obtain ⟨h0, ho0⟩ := at0 hm ho hb
    refine (hc.same q fun hw ↦ ?_).trans (e.same q hm ho hr hh hb hi)
    rcases hw with hw | hw | hw | hw
    · exact hr (h.low_scr (jobW_low hF hw))
    · exact hr (h.low_scr (callSt_low hF hw))
    · exact ho0 hw
    · exact isSome_not_isNone h0 hw
  · have hn' : ¬ C.σ.own q ∧ ¬ InRegions ((C.hc0 tb).block 24) q := ⟨fun h ↦ hn (.inl h), fun h ↦ hn (.inr h)⟩
    obtain ⟨h0, ho0⟩ := at0 hm hn'.1 hn'.2
    exact hc.kept q ho0 h0
  · rcases hc.own q hq with hq | hq
    · exact e.own q hq
    · refine Classical.byContradiction fun hn ↦ ?_
      simp only [not_or] at hn
      obtain ⟨h1, h2, h3⟩ := hn
      have hm : (m.dmem.get? q).isSome := by
        rw [← Option.not_isNone]
        simpa using h2
      exact isSome_not_isNone (at0 hm h1 h3).1 hq
  · rw [hc.live]
    exact e.live b hb hn
  · rw [hc.live] at hb
    exact e.grow b hb hb0 q hq

end

/-! ## The run -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- **`RowSet::append`'s `XOR` job calls `__tls_get_addr`** (x86-64): from the job (`AtCopied`), for a call with
`AppendCallPre`, the pinned code, placed at `K0`, writes the job's words and calls `__tls_get_addr@PLT` on `IN_TASK`'s
`tls_index`, and is back from it (`AtTls`), RAX the thread's block `C.tbk`. `htls` is the contract on the calling thread, whose
block of thread-local storage is `C.tbk`, at the stack `S` that the body's other calls have; `hplt` says that the PLT entry jumps
through its GOT slot. The call returns, so there is no stop. -/
theorem append_tls (hcode : Placed code K0) (htls : TlsGetAddrSpec rt S C.tbk) (hplt : PltJmp "__tls_get_addr")
    (h : AppendCallPre rt S Sw Sd C m) {st : MachineState} (hs : AtCopied K0 rt S C m st) :
    Eventually (step1 Host.exe) (AtTls K0 rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, r⟩ := hs
  have hp : Placed xorTab.seg (K0 + b11Offset) := (xorTab_at hcode).seg
  have hF : FrameFit S C.F := h.frameFit
  have ht := (append_call_pre h).rtab .xor
  have hy := (append_call_pre h).thyp .xor
  have hx := (append_call_pre h).xtls
  have hry : RHyp S (rszCtx C m σT dT).F ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT).hb :=
    ⟨hy.frame, hy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hy.keepLow q (hy.zKeep q (ht.zHdr q hq)),
      fun q hq ↦ hy.keepLow q (hy.zKeep q (ht.zKr q hq)), ht.keepHdr⟩
  have hla := r.rsz.rs.rt.2.1
  have hC64 : chunksOf (rszCtx C m σT dT).E < 2 ^ 64 := by
    have := r.rsz.capC
    have := hc.cap.isLt
    omega
  -- The job's head: region 0 the frame.
  let env : Env :=
    Env.ofMachine st.data [(C.F - 8#64, 176)] (fun _ ↦ 0) (Host.addrOf (K0 + b11Offset + 208)).toBitVec
  have hfm : Mapped st.data.dmem (C.F - 8#64) 176 := fun i hi ↦ (r.rsz.rs.lowOk _ (frame_low hF hi)).1
  have hwf : env.WF := Env.wf_of ⟨⟨hfm, hF.noWrap⟩, trivial⟩ (List.pairwise_singleton _ _)
  have hb0 : env.regions[0]? = some (C.F - 8#64, 176) := rfl
  have hm0 : Match env frS st.data := by
    refine match_ofMachine ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
    rw [r.frame.rsp, fb_add8]
  refine walk_then hp wXJob hwf.toWFRo ⟨rfl, trivial⟩ r.pc hm0 ⟨?_, trivial⟩
  rintro ⟨d1, pc1⟩ ⟨hm1, -, hpc1, hret1⟩
  have hpc1' : pc1 = Kraken.label! "__tls_get_addr@PLT" := hpc1
  subst hpc1'
  have hwi : writesIn [0] wXJob.S0 = true := by decide
  have hko : keepsOff 0 176 [(0, 8), (104, 136), (144, 160)] wXJob.S0.mem = true := by decide
  have hrsp1 : rspOf d1 = C.F - 8#64 := (hm1.regs .rsp (.ptr 0 0) rfl).trans (add_ofInt_zero _)
  have hdf1 : d1.df = false := hm1.df.trans r.frame.df
  have hrdi1 : reg d1 .rdi = addrOf inTaskTlsld := hm1.regs .rdi (.label inTaskTlsld) rfl
  have hk01 : Kept st.data.dmem d1.dmem := hm1.kept hwf
  -- The walk wrote the frame's region only.
  have hout : ∀ q, ¬ InRange (C.F - 8#64) 176 q → d1.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    get?_of_unwritten hm1 hwf.toWFRo (rs := [0]) hwi fun r' hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb0] at hb
      cases hb
      exact hq hin
  have hrs1 : RsRt rt S m C.F ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT).hb σ d1.dmem :=
    r.rsz.rs.of_agree hry hk01 fun q hl _ _ ↦ hout q fun hin ↦ hl (low_of_frame hF hin)
  -- `IN_TASK`'s `tls_index`: as at the entry, which the resize keeps.
  have hidx : ∀ i < 16, d1.dmem.get? (addrOf inTaskTlsld + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf inTaskTlsld + BitVec.ofNat 64 i) := fun i hi ↦
    (hout _ fun hin ↦ hry.keepLow _ (hx.keep i hi) (low_of_frame hF hin)).trans (r.rsz.rs.keep _ (hx.keep i hi)).1
  have hidxM : Mapped d1.dmem (addrOf inTaskTlsld) 16 := fun i hi ↦ by rw [hidx i hi]; exact hx.mapped i hi
  have hidxW : WordAt d1.dmem (addrOf inTaskTlsld + 8#64) 8 0 := hx.off.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    exact hidx (8 + i) (by omega)
  -- The job's words.
  have hpt : ∀ {x : Int} (o : Nat), x = ((o + 8 : Nat) : Int) → (Sym.ptr 0 x).eval env = slot C.F o :=
    fun o hx' ↦ ptr_slot C.F o hx'
  have hr13 : ((Sym.reg .r13).eval env).toNat = chunksOf (rszCtx C m σT dT).E := by
    show (reg st.data .r13).toNat = _
    rw [r.r13, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hC64]
  have w1 : XWords C.F (chunksOf (rszCtx C m σT dT).E) dp d1.dmem := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := frame_write hm1 hb0 (o := 96) (by omega)
        (wroteAt_get (show wroteAt 0 (96 + 8) 8 (.ptr 0 144) wXJob.S0.mem = true by decide))
      rwa [hpt (x := 144) 136 rfl] at this
    · have := frame_write hm1 hb0 (o := 104) (by omega)
        (wroteAt_get (show wroteAt 0 (104 + 8) 8 (.reg .r13) wXJob.S0.mem = true by decide))
      rwa [hr13] at this
    · have := frame_write hm1 hb0 (o := 112) (by omega)
        (wroteAt_get (show wroteAt 0 (112 + 8) 8 (.reg .rax) wXJob.S0.mem = true by decide))
      rwa [show (Sym.reg .rax).eval env = dp from r.rax] at this
    · have := frame_write hm1 hb0 (o := 120) (by omega)
        (wroteAt_get (show wroteAt 0 (120 + 8) 8 (.reg .r13) wXJob.S0.mem = true by decide))
      rwa [hr13] at this
    · have := frame_write hm1 hb0 (o := 136) (by omega)
        (wroteAt_get (show wroteAt 0 (136 + 8) 8 (.ptr 0 64) wXJob.S0.mem = true by decide))
      rwa [hpt (x := 64) 56 rfl] at this
    · have := frame_write hm1 hb0 (o := 144) (by omega)
        (wroteAt_get (show wroteAt 0 (144 + 8) 8 (.ptr 0 112) wXJob.S0.mem = true by decide))
      rwa [hpt (x := 112) 104 rfl] at this
  -- The call, its premises from the state.
  refine Eventually.bind (TlsGetAddrSpec.plt htls hplt σ d1 ⟨hrs1.rtPre hry hrsp1, by rw [hrdi1]; exact hidxM,
    by rw [hrdi1]; exact hx.noWrap, .of_push h.frameFit.al hrsp1 hdf1⟩) fun st2 ⟨hpc2, hrsp2, ⟨σ', hpost, hlive, hrax2, hhole⟩, hdf2⟩ ↦ ?_
  have hsv := hpost.1
  -- A call that hands out nothing is an allocation that failed: what the resize keeps survives it.
  have ha : Allocated rt S σ σ' d1 st2.data 0 0 (fun _ ↦ True) := ⟨hpost, .inl ⟨rfl, hlive, trivial⟩, hhole⟩
  obtain ⟨hrs2, hkeep2, hfr2, -, -, -⟩ := hrs1.malloc hry hrsp1 ha
  have keepJ : ∀ q, ¬ σ.own q → (st.data.dmem.get? q).isSome → ¬ low C.F S q →
      st2.data.dmem.get? q = st.data.dmem.get? q := fun q ho hm hl ↦
    have e := hout q fun hin ↦ hl (low_of_frame hF hin)
    (hkeep2 q ho (by rw [e]; exact hm) hl).trans e
  have liveJ : ∀ q, InLive σ q → st2.data.dmem.get? q = st.data.dmem.get? q := fun q hl ↦
    keepJ q (hl.not_own hla) (hl.mapped hla) fun hlo ↦ (r.rsz.rs.lowOk q hlo).2.2 hl
  have word2 : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt d1.dmem (slot C.F o) 8 v → WordAt st2.data.dmem (slot C.F o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ hfr2 _ (frame_of_inRange hF (slot_inRange (by omega) hF.hi))
  have keepW : ∀ {o v : Nat}, o + 8 ≤ 168 → untouched 0 (o + 8) 8 wXJob.S0.mem = true →
      WordAt st.data.dmem (slot C.F o) 8 v → WordAt st2.data.dmem (slot C.F o) 8 v := fun {o _} ho hu hw ↦ by
    have := wordAt_untouched hm1 hb0 (o := o + 8) (by omega) hu (by rw [slot_eq]; exact hw)
    rw [slot_eq] at this
    exact word2 ho this
  have hrsp2' : reg st2.data .rsp = C.F := by
    show rspOf st2.data = C.F
    rw [hrsp2, hrsp1, BitVec.sub_add_cancel]
  have hrf := r.frame
  -- What the job's head and the call changed since the job.
  have step : TlsStep C.F S σ σ' st.data.dmem st2.data.dmem := by
    refine ⟨hlive, fun q hq ↦ ?_, hpost.2.2.2.2.2.2, fun q hn hm ↦ hsv.2 q (fun hw ↦ hw.elim hn False.elim) (hk01 q hm),
      fun q hq ↦ ?_, fun q hq hn ↦ hhole q hq ?_⟩
    · rcases hpost.2.2.2.2.1 q hq with hq | hq | hq
      · exact .inl hq
      · exact .inr (kept_isNone hk01 hq)
      · exact hq.elim
    · simp only [not_or] at hq
      obtain ⟨hj, hcs, ho, hn⟩ := hq
      have hm : (st.data.dmem.get? q).isSome := by
        rw [← Option.not_isNone]
        simpa using hn
      by_cases hin : InRange (C.F - 8#64) 176 q
      · rw [hfr2 q hin]
        exact frame_same hm1 hwf.toWFRo hb0 (rs := []) hwi
          (P := fun i ↦ ∃ ab ∈ [((0 : Nat), (8 : Nat)), (104, 136), (144, 160)], ab.1 ≤ i ∧ i < ab.2)
          (fun i hi hP ↦ keepsOff_none hko hi fun ab hab h ↦ hP ⟨ab, hab, h⟩)
          (fun hin' hP ↦ (written_w hF hin' hP).elim hj hcs) (fun r' hr ↦ by cases hr)
      · exact keepJ q ho hm fun hl ↦ (low_split hF hl).elim hin hcs
    · by_cases hin : InRange (C.F - 8#64) 176 q
      · exact absurd hn (isSome_not_isNone (r.rsz.rs.lowOk q (low_of_frame hF hin)).1)
      · rw [hout q hin]
        exact hn
  -- The saved registers: neither the runtime's nor `low`.
  have saved : PSaved C.F m st2.data.dmem := r.saved.of_same fun q hq ↦ by
    have hscr := h.upper_scr hq
    have hm := BarFix.mapped h.pre.1.2.2 hscr
    have ho := h.pre.2.2.2.1 q hscr
    have off : ¬ (low C.F S q ∨ hdr (rszCtx C m σT dT).hb q ∨ (rszCtx C m σT dT).Fresh q) := fun hw ↦ by
      rcases hw with hw | hw | hw
      · have h1 := (upper_nums h.frameHi hq).1
        have h2 := (low_nums h.frameFit hw).2
        omega
      · have hh : C.Hdr .xor q := show InRange _ 32 q by
          have hw : InRange _ 24 q := hw
          unfold InRange at hw ⊢
          exact Nat.lt_trans hw (by decide)
        exact (h.fixed q (.inl (.inl ⟨.xor, .inl hh⟩))).2.2.2.1 hscr
      · rcases r.loop.fresh_entry hw with hw | hw | ⟨b, hb, hin⟩
        · exact ho hw
        · exact isSome_not_isNone hm hw
        · exact h.stackLive q hscr ⟨b, h.blk_live (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))), hin⟩
    obtain ⟨hown, hmap⟩ := r.rsz.off_same off
    exact keepJ q hown hmap fun hl ↦ off (.inl hl)
  -- `dst`, its pointers in its live block.
  have hd := r.dst
  have dst : DstOk (rszCtx C m σT dT) σ' hc cp dp st2.data.dmem := by
    refine ⟨fun h0 ↦ by rw [hlive]; exact hd.live h0, hd.off, hd.noChunk, hd.fresh, fun c hcC ↦ ?_⟩
    have hl := hd.live (by omega)
    have h63 : 8 * chunksOf (rszCtx C m σT dT).E < 2 ^ 63 := Nat.lt_trans (hla.2.2 _ hl).2.2.2.1 (by decide)
    refine (hd.copied c hcC).of_agree fun i hi ↦ liveJ _ ⟨(dp, 8 * chunksOf (rszCtx C m σT dT).E), hl, ?_⟩
    show InRange dp (8 * chunksOf (rszCtx C m σT dT).E) (dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i)
    rw [add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by omega)
  refine .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, st.data.dmem, σ',
    { start := r.start, loop := r.loop, rsz := r.rsz, call := step, rs := hrs2, dst := dst,
      frame := ⟨hrsp2', hdf2, keepW (by omega) (by decide) hrf.cap, keepW (by omega) (by decide) hrf.ptr,
        keepW (by omega) (by decide) hrf.wn, keepW (by omega) (by decide) hrf.wend,
        keepW (by omega) (by decide) hrf.last, keepW (by omega) (by decide) hrf.wtls,
        keepW (by omega) (by decide) hrf.wsf, hrf.le, fun hk ↦ keepW (by omega) (by decide) (hrf.wpp hk),
        keepW (by omega) (by decide) hrf.wP⟩,
      words := ⟨word2 (by omega) w1.data, word2 (by omega) w1.dcap, word2 (by omega) w1.dptr, word2 (by omega) w1.dlen,
        word2 (by omega) w1.tasks, word2 (by omega) w1.dst⟩,
      tasks := r.tasks.of_agree fun p' c' hcp hb j hj ↦
        liveJ _ (inLive_of_block r.tlive (entry_inBlock (Nat.lt_of_lt_of_le
          ((C.Q .xor).idx_lt_of_before hcp hb) hrf.le) hj r.loop.cap)),
      tlive := fun b hb ↦ ⟨by rw [hlive]; exact (r.tlive b hb).1,
        (hrs2.rt.2.1.2.2 _ (by rw [hlive]; exact (r.tlive b hb).1)).1, (r.tlive b hb).2.2⟩,
      saved := saved,
      pc := hpc2.trans hret1,
      rax := by rw [hrax2, hrdi1, hidxW.2]; exact BitVec.add_zero _,
      r13 := (hsv.1 .r13 rfl).trans ((hm1.regs .r13 (.reg .r13) rfl).trans r.r13),
      r15 := (hsv.1 .r15 rfl).trans ((hm1.regs .r15 (.load 0 80 8) rfl).trans (frame_load (o := 72) rfl rfl hrf.wn)) }⟩

/-- With two threads or more, what the pool's contract needs of the way from the entry holds back from the call. -/
theorem AtTls.way {st : MachineState} (h : AtTls K0 rt S C m st) (hc : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc', cp, dp, dJ, σ', r⟩ := h
  exact ⟨σ', ((EntrySince.of_resize hc.toAppendCallPre r.start r.loop r.rsz).tls hc.toAppendCallPre r.call r.rs.rt).way hc hT⟩

end

end

#guard_axioms append_tls
#guard_axioms AtTls.way
#guard_axioms EntrySince.tls

end ProverX64V3Clmul.Trace.Append.Body
