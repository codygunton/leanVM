module

public import ProverX64V3Clmul.Trace.Append.Body.Tls
public import ProverX64V3Clmul.Trace.Append.Publish
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.Tls
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The head of the `XOR` table's publication (x86-64)

`append_xhead`: from the return of `__tls_get_addr` (`AtTls`, directive 208 of `xorRsz`, the first directive of block 46: `tlsRet_eq`),
`RowSet::append` runs the head of the `XOR` table's publication, blocks 46 to 49 (`xorPubSeg`):

- `IN_TASK` (at `C.it = C.tbk + IN_TASK@DTPOFF`, RAX plus its `@DTPOFF`) is tested: it is `0`, as at the entry (`PubPre.inTask`;
  `IN_TASK` is among the bytes the resize keeps, so `RsRt.keep` still says so), so the branch to `.LBB507_81` is not taken;
- `IN_TASK` is set to `1`, its address kept in RBX;
- `TOPOLOGY`'s `Once` word is tested: it is `0` (`PubPre.topo`, kept as `IN_TASK`), so the branch to `.LBB507_82` is not taken;
- `IN_TASK`'s address is stored at `F + 8`; fewer than two tasks (R15) or threads (`TOPOLOGY`'s counts) go to the inline path
  (`XInline`, `.LBB507_66`); else the code is at `POOL`'s test (`XPool`, block 50, `movl POOL+8(%rip)`).

The state at both cuts is `XHead`: the TLS cut's (`Tlsd`) at the return's memory `d2` (`TlsStep`, `AState`, its runtime state), and
from `d2` memory changed only at `F + 8` and `IN_TASK`. What the resize keeps is `RsRt` but for `IN_TASK` (`RsRt.write`).

The way to a dispatch (`PoolWayNew`) still holds: `EntrySince` lets `IN_TASK` change (it is one of `CallG.regs`, which the pool's
contract lets the call write). `POOL`'s test, the lock, the window and the inline path are not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The return of the `XOR` table's call of `__tls_get_addr` is block 46's first directive. -/
theorem tlsRet_eq : b11Offset + 208 = b46Offset := rfl

/-- The head of the `XOR` table's publication, blocks 46 to 50: from the test of `IN_TASK` to `POOL`'s test (directive 15). -/
def xorPubSeg : List Directive := b46 ++ (b47 ++ (b48 ++ (b49 ++ b50)))

theorem xorPubSeg_in_code : xorPubSeg.IsInfixAt code b46Offset := by
  have h49 := isInfixAt_append_of' b49_in_code b49_next b50_in_code
  have h48 := isInfixAt_append_of' b48_in_code b48_next h49
  have h47 := isInfixAt_append_of' b47_in_code b47_next h48
  exact isInfixAt_append_of' b46_in_code b46_next h47

theorem xorPubSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xorPubSeg (K + b46Offset) :=
  Placed.infix hp xorPubSeg_in_code (append_ne_nil (ne_nil_of_length b46_length (by decide)))

/-- The head's start: region 0 the frame, region 1 `IN_TASK` (RAX plus its `@DTPOFF`), region 2 `TOPOLOGY`, read only. -/
def xpubS : SState := initRo [2] [176, 1, 20] [(.rsp, .ptr 0 8)] [(topologyLabel, 2)] []
  [(.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel), 1, 0)]

end

set_option Elab.async false

-- The head, from the test of `IN_TASK` to `POOL`'s test or the inline path.
sym_walk wXPub := run xorPubSeg (jumpTable xorPubSeg) [15] 0 xpubS

@[expose] public section

section
variable [Host]

/-- **The head of the `XOR` table's publication done**, for the caller's values `C` at `RowSet::append`'s entry `m`, memory and
registers `md`:
- `start` to `rt2`: the TLS cut (`Tlsd`) at the return's memory `d2`: the tasks' loop, the resize's and the copy's state at the
  job's memory `dJ` and runtime state `σ`, the job's words and the call (`TlsStep`) to `σ'` and `d2`, the runtime there;
- `kept`, `same`: from `d2`, data memory kept, and changed only at `F + 8` and `IN_TASK`;
- `rs`: what the resize keeps at `σ'`, but `IN_TASK`; `inTask`: `IN_TASK` set; `topo`: `TOPOLOGY` as at the entry;
- `dst`, `frame` (its word at `F + 8` now `IN_TASK`'s address), `words`, `tasks`, `tlive`, `saved` as at the TLS cut;
- RBX `IN_TASK`'s address, R13 the chunks' count, R15 the task count. -/
structure XHead (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (dS : DataMem) (σT : RtState) (hv : VecHdr)
    (dT : DataMem) (σ : RtState) (hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (dJ : DataMem) (σ' : RtState)
    (d2 : DataMem) (md : MachineData) : Prop where
  start : SameOutside m.dmem dS (InRange (C.F - 8#64) 232)
  loop : LoopRt rt S m C.σ dS C.F ((C.ghost m.dmem).Kd .xor) ((C.ghost m.dmem).Zd .xor) ((C.ghost m.dmem).Bd .xor) σT hv dT
  rsz : AState rt S m ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT) σ hc cp (chunksOf (rszCtx C m σT dT).E)
    (chunksOf (rszCtx C m σT dT).E) dJ
  call : TlsStep C.F S σ σ' dJ d2
  rt2 : RtAt rt σ' d2
  kept : Kept d2 md.dmem
  same : SameOutside d2 md.dmem (fun q ↦ InRange (slot C.F 8) 8 q ∨ InRange C.it 1 q)
  rs : RsRt rt S m C.F (fun q ↦ (C.ghost m.dmem).Krd .xor q ∧ ¬ InRange C.it 1 q) (rszCtx C m σT dT).hb σ' md.dmem
  inTask : WordAt md.dmem C.it 1 1
  topo : TopologyAt C.T md.dmem
  dst : DstOk (rszCtx C m σT dT) σ' hc cp dp md.dmem
  frame : TFrame .xor (C.Q .xor) C.F C.it C.sf hv ((C.Q .xor).idx (C.Q .xor).P 0) (rszCtx C m σT dT).E md
  words : XWords C.F (chunksOf (rszCtx C m σT dT).E) dp md.dmem
  tasks : DoneAt md.dmem hv.ptr (C.Q .xor) (C.start .xor) (C.Q .xor).P 0
  tlive : BlocksLive σ' md.dmem (hv.block 32)
  saved : PSaved C.F m md.dmem
  rbx : reg md .rbx = C.it
  r13 : reg md .r13 = BitVec.ofNat 64 (chunksOf (rszCtx C m σT dT).E)
  r15 : reg md .r15 = BitVec.ofNat 64 ((C.Q .xor).idx (C.Q .xor).P 0)

/-- **At `POOL`'s test** (block 50, directive 15 of `xorPubSeg`): two tasks and two threads at least. -/
def AtXPool (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, st.pc = Host.addrOf (K0 + b46Offset + 15) ∧ 2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧
    2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 st.data

/-- **At the inline path** (`.LBB507_66`): fewer than two tasks or threads. -/
def AtXInline (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, st.pc = Kraken.label! ".LRowSetAppend_66" ∧
    ((C.Q .xor).idx (C.Q .xor).P 0 < 2 ∨ C.T < 2) ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 st.data

end

end

public section

/-! ## The frame's arithmetic -/

theorem slot_range_low {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) {o n : Nat} (hon : o + n ≤ 168)
    (h : InRange (slot F o) n q) : low F S q := by
  have h2 := hF.lowBase
  have hh := hF.hi
  have hl := hF.lo
  have eo := hF.slot_toNat (o := o) (by omega)
  unfold low
  rw [Sym.inRange_iff (by omega)] at h ⊢
  omega

/-- A byte of the frame's region at the offsets of `n` bytes at `F + o`. -/
theorem frame_slot_of_off {S : Nat} {F q : BitVec 64} (hF : FrameFit S F) (hin : InRange (F - 8#64) 176 q) {o n : Nat}
    (hon : o + n ≤ 168) (h1 : o + 8 ≤ (q - (F - 8#64)).toNat) (h2 : (q - (F - 8#64)).toNat < o + 8 + n) :
    InRange (slot F o) n q := by
  have hf := hF.fb
  have hh := hF.hi
  have hl := hF.lo
  have eo := hF.slot_toNat (o := o) (by omega)
  have hq := (Sym.inRange_iff (by omega)).mp hin
  have hoff : (q - (F - 8#64)).toNat = q.toNat - (F.toNat - 8) := by
    have := q.isLt
    have := F.isLt
    rw [BitVec.toNat_sub]
    omega
  rw [hoff] at h1 h2
  rw [Sym.inRange_iff (by omega)]
  omega

/-! ## What the resize keeps, but bytes the code writes -/

section
variable [Kraken.Labels]

/-- **What the resize keeps survives a write of some of its kept bytes `W`**, off the runtime's GOT slots, the memory changed
only there, outside the frame and the stack, the header and the live blocks: the same, but for `W`. -/
theorem RsRt.write {rt : Runtime} {S : Nat} {m0 : MachineData} {F : BitVec 64} {K W : BitVec 64 → Prop} {hb : BitVec 64}
    {σ : RtState} {d d' : DataMem} (hr : RsRt rt S m0 F K hb σ d) (hy : RHyp S F K hb) (hk : Kept d d')
    (hW : ∀ q, W q → K q ∧ GotApart q 1)
    (hag : ∀ q, ¬ low F S q → ¬ hdr hb q → ¬ InLive σ q → ¬ W q → d'.get? q = d.get? q) :
    RsRt rt S m0 F (fun q ↦ K q ∧ ¬ W q) hb σ d' := by
  obtain ⟨⟨hinv, hla, hgs⟩, hlow, hhdr, hkeep⟩ := hr
  have hown : ∀ q, σ.own q → d'.get? q = d.get? q := fun q hq ↦
    hag q (fun h ↦ (hlow q h).2.1 hq) (fun h ↦ (hhdr q h).2.1 hq) (fun h ↦ h.not_own hla hq)
      fun hw ↦ (hkeep q (hW q hw).1).2.2.1 hq
  refine ⟨⟨rt.inv_frame σ d d' hinv hown, ⟨hla.1, hla.2.1, fun b hb ↦ ?_⟩, ⟨fun l hl ↦ ?_, hgs.2⟩⟩,
    fun q hq ↦ ?_, fun q hq ↦ ?_, fun q hq ↦ ?_⟩
  · obtain ⟨h1, h2, h3⟩ := hla.2.2 b hb
    exact ⟨fun i hi ↦ hk _ (h1 i hi), h2, h3⟩
  · obtain ⟨hw, hnw, hno⟩ := hgs.1 l hl
    refine ⟨hw.of_agree fun i hi ↦ hag _ (hy.got l hl i hi) (hy.gotHdr l hl i hi) ?_ ?_, hnw, hno⟩
    · rintro ⟨b, hb, hin⟩
      exact hgs.2.1 b hb l hl i hi hin
    · exact fun hw' ↦ (hW _ hw').2 l hl i hi (by simp [InRange])
  · obtain ⟨h1, h2, h3⟩ := hlow q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3⟩ := hhdr q hq
    exact ⟨hk q h1, h2, h3⟩
  · obtain ⟨h1, h2, h3, h4⟩ := hkeep q hq.1
    exact ⟨(hag q (hy.keepLow q hq.1) (hy.keepHdr q hq.1) h4 hq.2).trans h1, h2, h3, h4⟩

end

/-! ## What is left of the entry -/

section
variable [Kraken.Labels] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {σ : RtState} {d0 d : DataMem}

/-- **What is left of the entry after a write of `F + 8` and `IN_TASK`.** -/
theorem EntrySince.head (h : AppendCallPre rt S Sw Sd C m) (e : EntrySince rt S C tb m σ d0) (hk : Kept d0 d)
    (hs : SameOutside d0 d (fun q ↦ InRange (slot C.F 8) 8 q ∨ InRange C.it 1 q)) (hrt : RtAt rt σ d) :
    EntrySince rt S C tb m σ d :=
  ⟨hrt, fun q hm ho hr hh hb hi ↦ (hs q fun hw ↦ hw.elim
      (fun h8 ↦ hr (h.low_scr (slot_range_low h.frameFit (by omega) h8))) hi).trans (e.same q hm ho hr hh hb hi),
    fun q hn hm ↦ hk q (e.kept q hn hm), e.own, e.live, e.grow, e.threads⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {K0 : Nat} {m : MachineData}

/-- With two threads or more, what the pool's contract needs of the way from the entry holds after the head. -/
theorem XHead.way {dS dT dJ d2 : DataMem} {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {md : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md) (h : AppendCallSite rt S Sw Sd C m)
    (hT : 2 ≤ C.T) : ∃ σ, PoolWayNew rt C m σ C.lines md.dmem :=
  ⟨σ', (((EntrySince.of_resize h.toAppendCallPre r.start r.loop r.rsz).tls h.toAppendCallPre r.call r.rt2).head
    h.toAppendCallPre r.kept r.same r.rs.rt).way h hT⟩

theorem AtXPool.way {st : MachineState} (r : AtXPool K0 rt S C m st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := r
  exact XHead.way hx h hT

theorem AtXInline.way {st : MachineState} (r : AtXInline rt S C m st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := r
  exact XHead.way hx h hT

/-! ## The run -/

/-- **The head of `RowSet::append`'s `XOR` publication** (x86-64): from the return of `__tls_get_addr` (`AtTls`), for a call with
`AppendCallPre`, the pinned code, placed at `K0`, tests `IN_TASK` (it is `0`) and sets it, tests `TOPOLOGY` (initialized), stores
`IN_TASK`'s address at `F + 8`, and reaches `POOL`'s test with two tasks and two threads at least (`AtXPool`), or the inline path
(`AtXInline`). No contract is called: it takes no premise but the call's. -/
theorem append_xhead (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hs : AtTls K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun st' ↦ AtXPool K0 rt S C m st' ∨ AtXInline rt S C m st') st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', r⟩ := hs
  have hp : Placed xorPubSeg (K0 + b46Offset) := xorPubSeg_placed hcode
  have hF : FrameFit S C.F := h.frameFit
  have ht := (append_call_pre h).rtab .xor
  have hy := (append_call_pre h).thyp .xor
  have he := (append_call_pre h).pub .xor
  have hry : RHyp S (rszCtx C m σT dT).F ((C.ghost m.dmem).Krd .xor) (rszCtx C m σT dT).hb :=
    ⟨hy.frame, hy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hy.keepLow q (hy.zKeep q (ht.zHdr q hq)),
      fun q hq ↦ hy.keepLow q (hy.zKeep q (ht.zKr q hq)), ht.keepHdr⟩
  have hpub := h.pub
  have hrf := r.frame
  have hla := r.rs.rt.2.1
  -- The bytes the head reads, `IN_TASK` and `TOPOLOGY`: as at the entry, which the resize keeps, and off the frame.
  have kK : ∀ q, PubBytes C.it C.cell q → st.data.dmem.get? q = m.dmem.get? q ∧ ¬ low C.F S q := fun q hq ↦
    ⟨(r.rs.keep q (he.pubK q hq)).1, hry.keepLow q (he.pubK q hq)⟩
  have hit0 : WordAt st.data.dmem C.it 1 0 :=
    hpub.inTask.of_agree fun i hi ↦ (kK _ (.inr (.inl (inRange_off0 hi (by decide))))).1
  have htopo2 : TopologyAt C.T st.data.dmem :=
    TopologyAt.of_agree hpub.topo fun i hi ↦ (kK _ (.inl (.inl (inRange_off0 hi (by decide))))).1
  obtain ⟨perf, eff, hperf, heff, hT, -⟩ := TopologyAt.counts htopo2
  have hitLow : ∀ i < 1, ¬ low C.F S (C.it + BitVec.ofNat 64 i) := fun i hi ↦
    (kK _ (.inr (.inl (inRange_off0 hi (by decide))))).2
  have htopoLow : ∀ i < topoBytes, ¬ low C.F S (addrOf topologyLabel + BitVec.ofNat 64 i) := fun i hi ↦
    (kK _ (.inl (.inl (inRange_off0 hi (by decide))))).2
  have hitTopo : Apart C.it 1 (addrOf topologyLabel) topoBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ by
      have e := eq_of_inRange_one hin
      exact hpub.itStatics (e ▸ .inl (inRange_off0 hi (by decide)))
  have hn64 : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ^ 64 := by
    have := hrf.le
    have := hv.cap.isLt
    omega
  -- The walk: region 0 the frame, region 1 `IN_TASK`, region 2 `TOPOLOGY`.
  let env : Env := { Env.ofMachine st.data [(C.F - 8#64, 176), (C.it, 1), (addrOf topologyLabel, topoBytes)]
    with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ (r.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩,
      ⟨hit0.1, C.it.isLt⟩, ⟨TopologyAt.mapped htopo2, hpub.topoNw⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' hr hne h1 h2
    have hr3 : r' < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r'' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r' = 0 ∨ r' = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r'' = 1 ∨ r'' = 2 by omega) with rfl | rfl <;> cases h2
      · exact frame_apart hF (by decide) hitLow
      · exact frame_apart hF (by decide) htopoLow
    · rcases (show r'' = 0 ∨ r'' = 2 by omega) with rfl | rfl <;> cases h2
      · exact apart_symm (frame_apart hF (by decide) hitLow)
      · exact hitTopo
  have hb0 : env.regions[0]? = some (C.F - 8#64, 176) := rfl
  have hitE : (Sym.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)).eval env = C.it := by
    show BinOp.apply .add .W64 (reg st.data .rax) (Kraken.label! inTaskDtpoffLabel).toBitVec = C.it
    rw [r.rax, ProverX64V3Clmul.Trace.add_apply]
    rfl
  have hm0 : Match env xpubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [hrf.rsp, fb_add8]
    · show (Sym.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)).eval env = C.it + BitVec.ofInt 64 0
      rw [hitE, add_ofInt_zero]
  have hL1 : env.load 1 0 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (C.it + BitVec.ofNat 64 0) 1 0; rw [add_ofNat_zero]; exact hit0)
  have hL2 : env.load 2 16 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 16) 4 0
                  exact TopologyAt.once htopo2)
  have hLp : env.load 2 0 8 = BitVec.ofNat 64 perf :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 0) 8 perf
                  rw [add_ofNat_zero]; exact hperf)
  have hLe : env.load 2 8 8 = BitVec.ofNat 64 eff :=
    eval_load (by show WordAt st.data.dmem (addrOf topologyLabel + BitVec.ofNat 64 8) 8 eff; exact heff)
  have c_it : ((SBool.cmp .eq .W8 (.load 1 0 1) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (env.load 1 0 1) (BitVec.ofNat 64 0)) = false
    rw [hL1]; decide
  have c_topo : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 2 16 4) (.load 2 16 4)) (.lit 0)).not).eval env =
      false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 2 16 4) (env.load 2 16 4))
      (BitVec.ofNat 64 0)) = false
    rw [hL2]; decide
  have c_n : (SBool.cmp .ult .W64 (.reg .r15) (.lit 2)).eval env = decide ((C.Q .xor).idx (C.Q .xor).P 0 < 2) := by
    show CmpOp.apply .ult .W64 (reg st.data .r15) (BitVec.ofNat 64 2) = _
    rw [r.r15, ult_apply hn64 (by decide)]
  have c_T : ((SBool.cmp .ult .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1)).or
      (SBool.cmp .eq .W64 (.bin .add .W64 (.load 2 8 8) (.load 2 0 8)) (.lit 1))).eval env =
      decide (C.T ≤ 1) := by
    show (CmpOp.apply .ult .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1) ||
      CmpOp.apply .eq .W64 (BinOp.apply .add .W64 (env.load 2 8 8) (env.load 2 0 8)) (BitVec.ofNat 64 1)) = _
    have hT64 := h.tlt
    rw [hLe, hLp, add_ofNat_apply, ult_apply (by omega) (by decide), eq_apply (by omega) (by decide)]
    by_cases h1 : eff + perf < 1 <;> by_cases h2 : eff + perf = 1 <;> simp [h1, h2] <;> omega
  -- The state after the head, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0, 1] S' = true →
      keepsOff 0 176 [(16, 24)] S'.mem = true →
      wroteAt 0 (8 + 8) 8 (.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)) S'.mem = true →
      wroteAt 1 0 1 (.lit 1) S'.mem = true → S'.reg .rsp = some (.ptr 0 8) →
      S'.reg .rbx = some (.bin .add .W64 (.reg .rax) (.label inTaskDtpoffLabel)) →
      S'.reg .r13 = some (.reg .r13) → S'.reg .r15 = some (.reg .r15) →
      XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' st.data.dmem d := by
    intro S' d hm hwi hfw w8 wit hsp hbx h13 h15
    have kept : Kept st.data.dmem d.dmem := hm.kept_ro hwf
    have same : SameOutside st.data.dmem d.dmem (fun q ↦ InRange (slot C.F 8) 8 q ∨ InRange C.it 1 q) := fun q hq ↦ by
      simp only [not_or] at hq
      obtain ⟨h8, hit'⟩ := hq
      refine frame_same hm hwf hb0 (rs := [1]) hwi
        (P := fun i ↦ ∃ ab ∈ [((16 : Nat), (24 : Nat))], ab.1 ≤ i ∧ i < ab.2)
        (fun i hi hP ↦ keepsOff_none hfw hi fun ab hab h ↦ hP ⟨ab, hab, h⟩) (fun hin hP ↦ ?_) fun r' hr b sz hb hin ↦ ?_
      · obtain ⟨ab, hab, ha1, ha2⟩ := hP
        rw [List.mem_singleton] at hab
        subst hab
        exact h8 (frame_slot_of_off hF hin (o := 8) (n := 8) (by omega) ha1 ha2)
      · rw [List.mem_singleton] at hr
        subst hr
        cases hb
        exact hit' hin
    -- A live byte is neither `F + 8` (the frame's) nor `IN_TASK` (a kept byte).
    have liveH : ∀ q, InLive σ' q → d.dmem.get? q = st.data.dmem.get? q := fun q hl ↦ same q fun hw ↦ hw.elim
      (fun h8 ↦ (r.rs.lowOk q (slot_range_low hF (by omega) h8)).2.2 hl)
      (fun hit' ↦ (r.rs.keep q (he.pubK q (.inr (.inl hit')))).2.2.2 hl)
    have wordKeep : ∀ {o v : Nat}, o + 8 ≤ 168 → 16 ≤ o → WordAt st.data.dmem (slot C.F o) 8 v →
        WordAt d.dmem (slot C.F o) 8 v := fun {o _} ho hs hw ↦
      frame_keep hm hb0 (by omega) (fun i hi ↦ keepsOff_none hfw (by omega) fun ab hab ↦ by
        rw [List.mem_singleton] at hab
        subst hab
        show ¬ (16 ≤ o + 8 + i ∧ o + 8 + i < 24)
        omega) hw
    have hd := r.dst
    refine ⟨r.start, r.loop, r.rsz, r.call, r.rs.rt, kept, same, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_,
      (hm.regs .rbx _ hbx).trans hitE, (hm.regs .r13 _ h13).trans r.r13, (hm.regs .r15 _ h15).trans r.r15⟩
    · exact RsRt.write r.rs hry kept (W := InRange C.it 1)
        (fun q hq ↦ ⟨he.pubK q (.inr (.inl hq)), by obtain rfl := eq_of_inRange_one hq; exact hpub.itGot⟩)
        fun q hl _ _ hw ↦ same q fun h ↦ h.elim (fun h8 ↦ hl (slot_range_low hF (by omega) h8)) hw
    · have := wordAt1_of_bytesAt (hm.bytesAt_write (r := 1) rfl (o := 0) (n := 1) (by omega) (wroteAt_get wit))
        (by show (BitVec.ofNat 64 1).toNat < 256; decide)
      rw [add_ofNat_zero] at this
      exact this
    · refine TopologyAt.of_agree htopo2 fun i hi ↦ same _ fun hw ↦ hw.elim (fun h8 ↦ htopoLow i hi (slot_range_low hF (by omega) h8))
        fun hit' ↦ ?_
      have e := eq_of_inRange_one hit'
      exact hpub.itStatics (e ▸ .inl (inRange_off0 hi (by decide)))
    · refine ⟨hd.live, hd.off, hd.noChunk, hd.fresh, fun c hcC ↦ ?_⟩
      have hl := hd.live (by omega)
      have h63 : 8 * chunksOf (rszCtx C m σT dT).E < 2 ^ 63 := Nat.lt_trans (hla.2.2 _ hl).2.2.2.1 (by decide)
      refine (hd.copied c hcC).of_agree fun i hi ↦ liveH _ ⟨(dp, 8 * chunksOf (rszCtx C m σT dT).E), hl, ?_⟩
      show InRange dp (8 * chunksOf (rszCtx C m σT dT).E) (dp + BitVec.ofNat 64 (8 * c) + BitVec.ofNat 64 i)
      rw [add_ofNat_add_ofNat]
      exact inRange_off0 (by omega) (by omega)
    · have w8' := frame_write hm hb0 (o := 8) (by omega) (wroteAt_get w8)
      rw [hitE] at w8'
      exact ⟨(hm.regs .rsp _ hsp).trans (fb_add8 C.F), hm.df.trans hrf.df, wordKeep (by omega) (by omega) hrf.cap,
        wordKeep (by omega) (by omega) hrf.ptr, wordKeep (by omega) (by omega) hrf.wn,
        wordKeep (by omega) (by omega) hrf.wend, wordKeep (by omega) (by omega) hrf.last, w8',
        wordKeep (by omega) (by omega) hrf.wsf, hrf.le, fun hk ↦ wordKeep (by omega) (by omega) (hrf.wpp hk),
        wordKeep (by omega) (by omega) hrf.wP⟩
    · exact ⟨wordKeep (by omega) (by omega) r.words.data, wordKeep (by omega) (by omega) r.words.dcap,
        wordKeep (by omega) (by omega) r.words.dptr, wordKeep (by omega) (by omega) r.words.dlen,
        wordKeep (by omega) (by omega) r.words.tasks, wordKeep (by omega) (by omega) r.words.dst⟩
    · exact r.tasks.of_agree fun p' c' hcp hb j hj ↦
        liveH _ (inLive_of_block r.tlive (entry_inBlock (Nat.lt_of_lt_of_le
          ((C.Q .xor).idx_lt_of_before hcp hb) hrf.le) hj r.loop.cap))
    · exact fun b hb ↦ ⟨(r.tlive b hb).1, fun i hi ↦ kept _ ((r.tlive b hb).2.1 i hi), (r.tlive b hb).2.2⟩
    · refine r.saved.of_same fun q hq ↦ same q fun hw ↦ hw.elim (fun h8 ↦ ?_) fun hit' ↦ ?_
      · have h1 := (upper_nums h.frameHi hq).1
        have h2 := (low_nums hF (slot_range_low hF (by omega) h8)).2
        omega
      · exact (h.fixed q (.inl (.inr (.inr (.inl hit'))))).2.2.2.1 (h.upper_scr hq)
  have hpc0 : st.pc = Host.addrOf (K0 + b46Offset + 0) := r.pc.trans (by rw [Nat.add_assoc K0 b11Offset 208, tlsRet_eq, Nat.add_zero])
  refine walk_then hp wXPub hwf ⟨trivial, trivial, trivial, trivial, trivial, trivial⟩ hpc0 hm0
    ⟨?_, ?_, ?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_it] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_topo] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_n] at hc1
    exact .done _ (.inr ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', st.data.dmem, hpc', .inl (of_decide_eq_true hc1),
      post hm' (by decide) (by decide) rfl (by decide) rfl rfl rfl rfl⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, -⟩, hpc'⟩
    rw [c_T] at hc1
    exact .done _ (.inr ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', st.data.dmem, hpc',
      .inr (by have := of_decide_eq_true hc1; omega), post hm' (by decide) (by decide) rfl (by decide) rfl rfl rfl rfl⟩)
  · rintro ⟨d, pc⟩ ⟨hm', ⟨hc1, hc2, -⟩, hpc'⟩
    rw [c_T] at hc1
    rw [c_n] at hc2
    exact .done _ (.inl ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', st.data.dmem, hpc',
      by have := of_decide_eq_false hc2; omega, by have := of_decide_eq_false hc1; omega,
      post hm' (by decide) (by decide) rfl (by decide) rfl rfl rfl rfl⟩)

end

end

#guard_axioms append_xhead
#guard_axioms XHead.way
#guard_axioms AtXPool.way
#guard_axioms AtXInline.way

end ProverX64V3Clmul.Trace.Append.Body
