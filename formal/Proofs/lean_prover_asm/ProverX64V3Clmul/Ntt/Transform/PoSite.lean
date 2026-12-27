module

public import ProverX64V3Clmul.Ntt.Transform.PoLock
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.ThereOf
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: the pool and the memory around it, from the entry to `drain`'s call

`PoolSite` is what directive 619 gives the dispatch: the registers, the runtime, the pool ready, and what has changed
since `transform`'s entry (`CallSince`). `Call.PoolAt.site` proves it from the cut `c619`. `PubMem` is what the site
itself writes from 619 to `drain`'s call: the lock guard's flag, the return slot, and the `Pool` at the publication's
offsets.

**The premise** `Call.PubShared`: the workers' scratches, lines too, are off `transform`'s stack; `IN_TASK` is none of
the words that a worker's start only reads; the `call` slot of the job's vtable is off all that the call and the pool's
threads write. `TransformPre` states none of the three.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **What the publication needs of the caller's memory** and `TransformPre` does not say; `it` is `IN_TASK`'s byte. -/
structure Call.PubShared (c : Call) (it : BitVec 64) : Prop where
  scr : ∀ q, InRegions (c.sc.regions c.T) q → ¬ scratchRet c.m0 c.S q
  itRo : 2 ≤ c.T → ¬ ThreadRo it
  vt : 2 ≤ c.T → ∀ q, InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRange (reg c.m0 .r8) 32 q ∧
      q ≠ it ∧ ¬ PoolMem c.pool c.wp c.T c.m0.dmem q ∧ ¬ LateMem c.σ c.T c.sc.tbs q

/-- The frame's base: `drain`'s return slot, `8` below RSP in the body. -/
abbrev Call.fbase (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz

/-- **The first gathered pass's job**: its environment in the frame, its vtable, `step / 8` tasks. -/
def Call.passJob (c : Call) : Job :=
  ⟨c.fr 216, addrOf gatheredRunVtableLabel, c.passStep / 8, vtEntry gatheredRunVtableLabel⟩

/-- **At directive 619**, the runtime at `σ`: the registers, the pool ready with two threads or more, `IN_TASK`'s
address at `(%rsp)`, and memory since `transform`'s entry. -/
structure PoolSite (c : Call) (it : BitVec 64) (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  r12 : (reg m .r12).toNat = c.passG
  r13 : (reg m .r13).toNat = c.passStep / 8
  two : 2 ≤ c.T
  tasks : 2 ≤ c.passStep / 8
  itw : WordAt m.dmem (c.fbase + BitVec.ofNat 64 8) 8 it.toNat
  rt : RtAt c.rt σ m.dmem
  live : σ.live = c.σ.live
  ready : PoolReady σ c.T c.pool c.wp c.cell c.sc m.dmem
  since : CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines m.dmem
  ro : ∀ q, ThreadRo q → m.dmem.get? q = c.m0.dmem.get? q
  vt : ∀ q, InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8 q →
    m.dmem.get? q = c.m0.dmem.get? q
  stk : ∀ q, scratchRet c.m0 c.S q → (m.dmem.get? q).isSome

/-- The bytes that the site writes from 619 to `drain`'s call: the lock guard's flag, the return slot, the `Pool`. -/
def Call.PubW (c : Call) (q : BitVec 64) : Prop :=
  InRange (c.fbase + BitVec.ofNat 64 16) 4 q ∨ InRange c.fbase 8 q ∨ InRange c.pool poolBytes q

/-- **What the site keeps of memory** `d`, from `d0` at 619 to `drain`'s call: changed only in `Call.PubW`, the `Pool`
only at the publication's offsets; the job's words, the counter and `exited` `0`, the dispatch lock taken. -/
structure PubMem (c : Call) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d c.PubW
  pool : ∀ i < poolBytes, ¬ ProverX64V3Clmul.Runtime.PubOff i →
    d.get? (c.pool + BitVec.ofNat 64 i) = d0.get? (c.pool + BitVec.ofNat 64 i)
  data : WordAt d (c.pool + BitVec.ofNat 64 poolJob) 8 (c.fr 216).toNat
  vt : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf gatheredRunVtableLabel).toNat
  tasks : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 16)) 8 (c.passStep / 8)
  counter : WordAt d (c.pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (c.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (c.pool + BitVec.ofNat 64 poolDispatchLock) 4 1
  flag : WordAt d (c.fbase + BitVec.ofNat 64 16) 4 0

end

/-- The cut's registers at 619: RSP the frame, R12 the pass's layers, R13 the task count. -/
theorem c619_regs : c619.S.reg .rsp = some (.ptr 0 8) ∧ c619.S.reg .r12 = some (.var 83) ∧
    c619.S.reg .r13 = some (.var 87) := by
  decide +kernel

theorem c619_it : (⟨0, 8, 8, .var 81⟩ : Write) ∈ c619.words := by
  decide +kernel

/-- The vtable of the pass's job is one of `transform`'s. -/
theorem run_mem : (gatheredRunVtableLabel, (transformVtables.lookup gatheredRunVtableLabel).getD "") ∈
    transformVtables := by
  decide +kernel

/-- The `call` slot of the job's vtable, from `transform`'s vtables in the memory `d`. -/
theorem slot_entry [Kraken.Labels] {d : DataMem} (h : VtablesAt d transformVtables) :
    VtableSlotAt d (addrOf gatheredRunVtableLabel) vtableCall (vtEntry gatheredRunVtableLabel) := by
  have h1 := h (gatheredRunVtableLabel, (transformVtables.lookup gatheredRunVtableLabel).getD "") run_mem
  unfold vtEntry
  generalize (transformVtables.lookup gatheredRunVtableLabel).getD "" = f at h1 ⊢
  exact h1

/-- A `usize` in memory as a word. -/
theorem po_word {d : DataMem} {a x : BitVec 64} (h : UsizeAt d a x.toNat) : WordAt d a 8 x.toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi => ?_
  rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi, ProverX64V3Clmul.Trace.ofNat_toNat',
    NativeRustcX64.Sym.byteOf, Nat.pow_mul]

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64} {σ : RtState}

/-! ## The precondition's parts -/

/-- The call's stack and the frame, as numbers. -/
theorem Pre.geo (h : Pre c) : c.S ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧ 624 ≤ c.S ∧
    c.fbase.toNat = (rspOf c.m0).toNat - 624 := by
  have h1 := h.stackOk.1
  have h2 := h.stackOk.2.1
  have h3 : 624 ≤ c.S := h.stack
  have hf : fsz = 624 := rfl
  exact ⟨h1, h2, h3, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)⟩

/-- The call's stack with its return address, as numbers. -/
theorem Pre.stk_iff (h : Pre c) {q : BitVec 64} : scratchRet c.m0 c.S q ↔
    (rspOf c.m0).toNat - c.S ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 := by
  obtain ⟨h1, h2, -, -⟩ := h.geo
  have e : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat h1
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e]
  omega

/-- The frame does not wrap around. -/
theorem Pre.fr_nw (h : Pre c) : NoWrap c.fbase 632 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.geo
  unfold NoWrap
  rw [h4]
  omega

/-- The frame and the return address are on the call's stack. -/
theorem Pre.fr_stk (h : Pre c) {q : BitVec 64} (hq : InRange c.fbase 632 q) : scratchRet c.m0 c.S q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.geo
  rw [NativeRustcX64.Sym.inRange_iff h.fr_nw, h4] at hq
  exact h.stk_iff.mpr ⟨by omega, by omega⟩

/-- The call's stack is data memory at the entry. -/
theorem Pre.stk_some (h : Pre c) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2, -, -⟩ := h.geo
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    unfold NoWrap
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat h1]
    omega
  obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hnw hq
  rw [e]
  exact h.stackOk.2.2 i hi

/-- **A callee entered at the frame's base** with `N` bytes of stack: its stack and return address are on the call's
stack, below the frame's offset `8`. -/
theorem Pre.callee_stk (h : Pre c) {N : Nat} (hN : N + 624 ≤ c.S) {m : MachineData} (hsp : rspOf m = c.fbase)
    {q : BitVec 64} (hq : scratchRet m N q) : scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.geo
  have e : (rspOf m - BitVec.ofNat 64 N).toNat = (rspOf c.m0).toNat - 624 - N := by
    rw [hsp, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), g4]
  unfold scratchRet at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e] at hq
  exact ⟨h.stk_iff.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Such a callee has its stack, and RSP is `8` modulo `16`. -/
theorem Pre.callee_ok (h : Pre c) {N : Nat} (hN : N + 624 ≤ c.S) {m : MachineData} (hsp : rspOf m = c.fbase)
    (hm : ∀ q, scratchRet c.m0 c.S q → (m.dmem.get? q).isSome) : StackOk m N ∧ (rspOf m).toNat % 16 = 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.geo
  have hal := h.align
  refine ⟨⟨by rw [hsp, g4]; omega, by rw [hsp, g4]; omega, fun i hi => hm _ (h.callee_stk hN hsp ?_).1⟩,
    by rw [hsp, g4]; omega⟩
  exact ProverX64V3Clmul.Runtime.inRange_add (by omega) hi

/-- `SharedApart` of the precondition, the source's record among its regions; the panic count does not wrap. -/
theorem Pre.sharedApart (h : Pre c) : NoWrap (addrOf globalPanicCountLabel) 8 ∧
    ∃ rs, (reg c.m0 .r8, 32) ∈ rs ∧ SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc rs c.m0 := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, -, -, hPF, -, hSA, -⟩ := h.pre
  exact ⟨hPF.1.1, _, List.mem_append_left _ (by simp [TransformArgs.regions, hr8]), hSA⟩

/-- The `call` slot of the job's vtable holds its trampoline. -/
theorem Pre.vtSlot (h : Pre c) :
    VtableSlotAt c.m0.dmem (addrOf gatheredRunVtableLabel) vtableCall (vtEntry gatheredRunVtableLabel) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hV, -⟩ := h.pre
  have hv : VtablesAt c.m0.dmem transformVtables := hV
  exact slot_entry hv

/-- **The pool's bytes at `transform`'s entry**, as the pool's contract asks them of a function that dispatches. -/
theorem Pre.entryOk (h : Pre c) (hT : 2 ≤ c.T) (hs : c.PubShared it) :
    ProverAsm.Runtime.EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf gatheredRunVtableLabel) c.m0 := by
  obtain ⟨-, rs, -, hSA⟩ := h.sharedApart
  refine ⟨h.pre.2.2.1, h.pre.2.2.2.1, SharedApart.of_sub hSA (fun _ hr => absurd hr List.not_mem_nil)
    fun _ hr => absurd hr List.not_mem_nil, hs.scr, fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil,
    fun _ _ _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hs.vt hT q hq
  exact ⟨BarFix.mapped h.vtSlot.1.1 hq, h1, h2, by rwa [List.append_nil]⟩

/-! ## From the entry to 619 -/

/-- **A byte off all that the call writes** is the entry's. -/
theorem Call.DAt.far_same {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q) (h2 : ¬ c.σ.own q)
    (h3 : ¬ InRange (reg c.m0 .r8) 32 q) (h4 : q ≠ it) (hm : (c.m0.dmem.get? q).isSome) :
    d.dmem.get? q = c.m0.dmem.get? q := h.mem q fun hw => by
  rcases hw with (hw | hw | hw) | hw | hw | hw
  · exact h1 (hp.on_stack hSc (.inl hw))
  · exact h3 (Nat.lt_of_lt_of_le hw (by decide))
  · exact h4 (eq_one hw)
  · exact h2 hw
  · exact h1 (hp.on_stack hSc (.inr hw))
  · unfold Unm at hw
    rw [Option.isNone_iff_eq_none.mp hw] at hm
    cases hm

/-- The workers' array and its pointer are the entry's. -/
theorem Call.DAt.arr_same {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hT : 2 ≤ c.T) {q : BitVec 64}
    (hq : InRange (c.pool + BitVec.ofNat 64 poolWorkers) 8 q ∨ InRange c.wp (workerBytes * c.T) q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  have hP : PoolMem c.pool c.wp c.T c.m0.dmem q :=
    ⟨hT, hq.imp (fun hq => BarFix.sub hq (by decide) (by decide)) .inl⟩
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  have hm : (c.m0.dmem.get? q).isSome := (hPR.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hP
  have hr : PoolReads c.pool c.wp c.T c.cell c.sc.tbs c.sc.off c.m0.dmem q := .inl (.inl hP)
  obtain ⟨h1, h2, h3⟩ := hp.reads_off hsh hr
  exact h.far_same hp hSc h1 h2 h3 (hsh.1 q hr) hm

/-- **Since the entry** the call gave the runtime nothing and started no worker. -/
theorem Call.DAt.callSince {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hT : 2 ≤ c.T) (hk : KeptOff c.σ.own c.m0.dmem d.dmem)
    (hth : SameThreads c.σ σ) (hown : ∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines d.dmem := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  exact .of_agree (fun q hn hm => hk q (fun ho => hn (.inl (.inl ho))) hm)
    (fun q hq => .inl ((hown q hq).elim .inl fun hu => .inr (.inl hu)))
    (fun w hw _ hq => .inl (.inr (.inr ⟨w, hw, hq⟩))) hth
    (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2 fun q hq => h.arr_same hp hSc hsh hT hq

/-- The words that a worker's start only reads are the entry's. -/
theorem Call.DAt.ro_same {g : Nat → BitVec 64} {d : MachineData} (h : c.DAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hs : c.PubShared it) (hT : 2 ≤ c.T) {q : BitVec 64} (hq : ThreadRo q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨-, rs, hsrc, hSA⟩ := hp.sharedApart
  obtain ⟨h1, h2, -, -, h5⟩ := hSA.2.2.2.2.1 hT q hq
  exact h.far_same hp hSc h1 h2 (fun hin => absurd (h5 _ hsrc hin) List.not_mem_nil)
    (fun e => hs.itRo hT (by rw [← e]; exact hq)) ((hSA.2.2.2.2.2 hT).1 q (.inr hq))

/-- **Directive 619 is a site of the pool's dispatch.** -/
theorem Call.PoolAt.site (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it)
    {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    ∃ σ, PoolSite c it σ s.data := by
  obtain ⟨hN, htk, hT⟩ := hA.p
  have hD : c.DAt Sc it g s.data := hN.1
  have hk : KeptOff c.σ.own c.m0.dmem s.data.dmem := fun p h1 h2 => hA.kept.getRt h1 h2
  obtain ⟨σ', hat, hth, hlive, hown, hPR⟩ := hD.poolReady hp hSc hsh hk
  have h17 : g 17 = rspOf c.m0 - BitVec.ofNat 64 fsz := by rw [← hA.fixed.base, BitVec.add_sub_cancel]
  have b0 : (c619.envAt k g s.data).base 0 = rspOf c.m0 - BitVec.ofNat 64 fsz :=
    (Env.base_eq (regions_at (A := c619) (r := 0) (j := 17) (n := fsz + 8) rfl)).trans h17
  obtain ⟨r1, r2, r3⟩ := c619_regs
  have hsp : reg s.data .rsp = (c619.envAt k g s.data).base 0 + BitVec.ofInt 64 8 := hA.m.regs .rsp _ r1
  have h12 : reg s.data .r12 = g 83 := hA.m.regs .r12 _ r2
  have h13 : reg s.data .r13 = g 87 := hA.m.regs .r13 _ r3
  refine ⟨σ', ?_, hD.df, by rw [h12]; exact hN.2.1, by rw [h13]; exact hN.2.2.2.2.1, hT, htk,
    po_word (frame_word (B := c619) rfl hA c619_it (x := it) hD.addr), hat, hlive, hPR,
    hD.callSince hp hSc hsh hT hk hth hown, fun q hq => hD.ro_same hp hSc hs hT hq, fun q hq => ?_,
    fun q hq => hk q (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq)⟩
  · show reg s.data .rsp = _
    rw [hsp, b0]
    rfl
  · obtain ⟨h1, h2, -, h4, h5, -⟩ := hs.vt hT q hq
    exact hD.far_same hp hSc h2 h1 h4 h5 (BarFix.mapped hp.vtSlot.1.1 hq)

/-! ## The bytes around the dispatch -/

namespace PoolSite

variable {m : MachineData} {d : DataMem}

/-- The pool as between two dispatches, at 619. -/
theorem pool (h : PoolSite c it σ m) :
    PoolPre c.pool c.wp c.T (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.cell σ m.dmem := h.ready.1.2.1 h.two

theorem facts (h : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    SinceFacts c.S c.σ σ c.T c.pool c.wp c.cell c.sc [] c.m0 c.sc.lines m.dmem :=
  since_facts h.two (hp.entryOk h.two hs) h.since fun b hb _ _ => by rw [h.live]; exact hb

/-- **A byte of the call's stack** is none of the pool's memory, no static, in no GOT slot, none of the runtime's and in
no worker's scratch. -/
theorem stack_off (h : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : scratchRet c.m0 c.S q) : ¬ PoolMem c.pool c.wp c.T m.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q ∧
      GotApart q 1 ∧ ¬ σ.own q ∧ ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (c.sc.lines i) q := by
  have E := hp.entryOk h.two hs
  have F := h.facts hp hs
  have line : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := fun i hi hl =>
    hs.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩ hq
  refine ⟨fun hm => ?_, fun hst => ?_, fun l hl i hi hin => ?_, fun ho => ?_, fun i hi hc => ?_⟩
  · obtain ⟨h1, h2⟩ := F.poolB q hm
    exact (F.shared q h1 h2).2.1 hq
  · have hr : DispatchReads c.pool c.wp c.T c.cell c.m0.dmem q := by
      rcases hst with h1 | h1 | h1
      · exact .inr (.inl h1)
      · exact .inr (.inr (.inl h1))
      · exact .inr (.inr (.inr (.inr h1)))
    exact (E.shared.2.2.2.1 q (.inl hr)).1 hq
  · refine E.rt.2.2.2.2.2 l hl i hi ?_
    rw [BarFix.one hin]
    exact hq
  · rcases h.since.own q ho with (h1 | h1 | ⟨w, hw, h1⟩) | ⟨_, h1, -⟩
    · exact E.rt.2.2.2.1 q hq h1
    · exact not_none_of_some (hp.stk_some hq) h1
    · exact line w hw h1
    · cases h1
  · rcases hc with hc | hc
    · exact hs.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩ hq
    · exact line i hi hc

/-- What the site writes is none of the runtime's and in no GOT slot. -/
theorem pubW_off (h : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64} (hq : c.PubW q) :
    ¬ σ.own q ∧ GotApart q 1 := by
  have fr : InRange c.fbase 632 q → ¬ σ.own q ∧ GotApart q 1 := fun hin =>
    have ho := h.stack_off hp hs (hp.fr_stk hin)
    ⟨ho.2.2.2.1, ho.2.2.1⟩
  rcases hq with hq | hq | hq
  · exact fr (BarFix.sub hq (by decide) (by decide))
  · exact fr (Nat.lt_of_lt_of_le hq (by decide))
  · have hP : PoolMem c.pool c.wp c.T m.dmem q := ⟨h.two, .inl hq⟩
    refine ⟨h.pool.own q hP, fun l hl i hi hin => h.pool.got l hl i hi ?_⟩
    rw [BarFix.one hin]
    exact hP

end PoolSite

/-! ## The site's own writes -/

namespace PubMem

variable {m : MachineData} {d0 d d' : DataMem}

/-- **At the opening**, after the lock. -/
theorem of_out {v : Nat} {R : Reg64 → BitVec 64} (h : PubOut c.fbase c.pool v R d0 m)
    (hR : (R .r13).toNat = c.passStep / 8) : PubMem c d0 m.dmem := by
  refine ⟨h.kept, fun q hq => h.same q fun hw => hq (hw.elim (fun hw => .inl hw) fun hw => .inr (.inr hw)),
    fun i hi hn => h.poolKeep i hi fun ho => hn ?_,
    h.data, h.vt, by rw [← hR]; exact h.tasks, h.counter, h.exited, h.lock, h.flag⟩
  unfold PoOff at ho
  unfold ProverX64V3Clmul.Runtime.PubOff
  omega

/-- A byte off the call's stack and the `Pool` is as at 619. -/
theorem far (h : PubMem c d0 d) (hp : Pre c) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q)
    (h2 : ¬ InRange c.pool poolBytes q) : d.get? q = d0.get? q := h.same q fun hw => by
  rcases hw with hw | hw | hw
  · exact h1 (hp.fr_stk (BarFix.sub hw (by decide) (by decide)))
  · exact h1 (hp.fr_stk (Nat.lt_of_lt_of_le hw (by decide)))
  · exact h2 hw

/-- **In the sequential view of `drain`'s call**: from the opening the window writes the generation and `Pool::entry`,
and the view the call's return slot. -/
theorem view (h : PubMem c d0 d) (hp : Pre c) (hnw : NoWrap c.pool poolBytes)
    (hfr : ∀ q, scratchRet c.m0 c.S q → ¬ InRange c.pool poolBytes q) (hk : Kept d d')
    (hs : SameOutside d d' fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
      InRange (c.pool + BitVec.ofNat 64 256) 8 q) : PubMem c d0 d' := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hb : poolBytes = 640 := rfl
  have hP : c.pool.toNat + 640 ≤ 2 ^ 64 := hnw
  have inP : ∀ i < 640, InRange c.pool poolBytes (c.pool + BitVec.ofNat 64 i) := fun i hi =>
    ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  have slot : ∀ q, InRange c.fbase 8 q → scratchRet c.m0 c.S q := fun q hq =>
    hp.fr_stk (Nat.lt_of_lt_of_le hq (by decide))
  have sub : ∀ q, InRange c.pool 8 q ∨ InRange (c.pool + BitVec.ofNat 64 256) 8 q → InRange c.pool poolBytes q := by
    rintro q (hq | hq)
    · exact Nat.lt_of_lt_of_le hq (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have pk : ∀ i < 640, 8 ≤ i → (i < 256 ∨ 264 ≤ i) →
      d'.get? (c.pool + BitVec.ofNat 64 i) = d.get? (c.pool + BitVec.ofNat 64 i) := fun i hi h8 h2 => hs _ fun hq => by
    rcases hq with hq | hq | hq
    · exact hfr _ (slot _ hq) (inP i hi)
    · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hq
      omega
    · rw [po_in (by decide) (by omega), po_add (by omega)] at hq
      omega
  have pw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ 640 ∧ (o + n ≤ 256 ∨ 264 ≤ o) →
      WordAt d (c.pool + BitVec.ofNat 64 o) n v → WordAt d' (c.pool + BitVec.ofNat 64 o) n v := fun ho hw =>
    hw.of_agree fun i hi => by
      rw [po_off]
      exact pk _ (by omega) (by omega) (by omega)
  refine ⟨fun q hq => hk q (h.kept q hq), fun q hq => (hs q fun hw => hq ?_).trans (h.same q hq), fun i hi hn => ?_,
    pw (by decide) h.data, pw (by decide) h.vt, pw (by decide) h.tasks, pw (by decide) h.counter,
    pw (by decide) h.exited, pw (by decide) h.lock, h.flag.of_agree fun i hi => hs _ fun hw => ?_⟩
  · exact hw.elim (fun hw => .inr (.inl hw)) fun hw => .inr (.inr (sub q hw))
  · unfold ProverX64V3Clmul.Runtime.PubOff at hn
    exact (pk i (by omega) (by omega) (by omega)).trans
      (h.pool i hi (by unfold ProverX64V3Clmul.Runtime.PubOff; exact hn))
  · rw [po_off] at hw
    rcases hw with hw | hw
    · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hw
      omega
    · exact hfr _ (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))) (sub _ hw)

/-- The runtime's state after the site's writes. -/
theorem rtAt (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    RtAt c.rt σ d :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hS.rt h.kept h.same (fun _ hq => (hS.pubW_off hp hs hq).1)
    fun l hl i hi hq => (hS.pubW_off hp hs hq).2 l hl i hi (BarFix.self _)

/-- The workers' scratches after the site's writes. -/
theorem tls (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    TlsScratch σ c.T c.sc.tbs c.sc.off c.sc.lines d := by
  refine ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hS.ready.1.2.2.2.1 h.kept h.same fun i hi q hq hw => ?_
  have hc : InRegions (c.sc.regions c.T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  rcases hw with hw | hw | hw
  · exact hs.scr q hc (hp.fr_stk (BarFix.sub hw (by decide) (by decide)))
  · exact hs.scr q hc (hp.fr_stk (Nat.lt_of_lt_of_le hw (by decide)))
  · refine ((hp.entryOk hS.two hs).shared.2.2.2.1 q (.inl (.inl ⟨hS.two, .inl hw⟩))).2.2.2 ?_
    rw [List.append_nil]
    exact hc

/-- The workers' array is as at 619. -/
theorem arr (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : InRange c.wp (workerBytes * c.T) q) : d.get? q = m.dmem.get? q := by
  have PP := hS.pool
  refine h.far hp (fun hst => (hS.stack_off hp hs hst).1 ⟨hS.two, .inr (.inl hq)⟩) ?_
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
    (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq

/-- **From the entry to the published job** nothing was handed out and no worker started. -/
theorem since (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines d := by
  refine hS.since.trans (.write h.kept (ProverX64V3Clmul.Runtime.PoolAt.array hS.pool.pool).2 fun q hq =>
    hq.elim (fun hq => ?_) fun hq => h.arr hS hp hs hq)
  obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = c.pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 j :=
    ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
  rw [po_off]
  exact h.pool _ (by unfold poolWorkers poolBytes; omega)
    (by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega)

/-- The words that a worker's start only reads are the entry's. -/
theorem ro (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : ThreadRo q) : d.get? q = c.m0.dmem.get? q := by
  refine (h.far hp ((hS.facts hp hs).ro q hq).2.1 fun hin => ?_).trans (hS.ro q hq)
  exact ((hS.ready.2.2.2 hS.two).2.2 q hq).1 ⟨hS.two, .inl hin⟩

/-- The `call` slot of the job's vtable is the entry's. -/
theorem vtSame (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : InRange (addrOf gatheredRunVtableLabel + BitVec.ofNat 64 vtableCall) 8 q) :
    d.get? q = c.m0.dmem.get? q := by
  obtain ⟨-, h2, -, -, -, h6, -⟩ := hs.vt hS.two q hq
  exact (h.far hp h2 fun hin => h6 ⟨hS.two, .inl hin⟩).trans (hS.vt q hq)

/-- **The job is published**: its environment, vtable, task count, and the trampoline in the vtable's slot. -/
theorem jobAt (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    JobAt c.pool c.passJob d := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  refine ⟨fun h0 => ?_, h.data, h.vt, h.tasks, hp.vtSlot.1.of_agree fun i hi => h.vtSame hS hp hs ?_, hp.vtSlot.2⟩
  · have e : (c.fr 216).toNat = c.fbase.toNat + 216 := po_add (a := c.fbase) (o := 216) (by omega)
    have h1 : c.fr 216 = 0 := h0
    rw [h1] at e
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi

/-- The topology is as at the entry. -/
theorem topo (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    TopologyAt c.T d := by
  refine ProverX64V3Clmul.Runtime.TopologyAt.of_agree hS.ready.1.1 fun i hi => ?_
  have hst : ProverX64V3Clmul.Runtime.Statics (addrOf topologyLabel + BitVec.ofNat 64 i) :=
    .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  exact h.far hp (fun hq => (hS.stack_off hp hs hq).2.1 hst) fun hin => hS.pool.not_statics ⟨hS.two, .inl hin⟩ hst

/-- The dispatcher's `WORKER_ID` is `0`. -/
theorem cell (h : PubMem c m.dmem d) (hS : PoolSite c it σ m) (hp : Pre c) (hs : c.PubShared it) :
    WordAt d c.cell 8 0 := by
  refine hS.ready.1.2.2.1.of_agree fun i hi => ?_
  have hin : InRange c.cell 8 (c.cell + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  refine h.far hp (((hp.entryOk hS.two hs).shared.2.2.2.1 _ (.inl (.inr (.inr (.inr (.inl hin)))))).1) fun hq => ?_
  exact hS.pool.cellApart i hi ⟨hS.two, .inl hq⟩

end PubMem

end

end

#guard_axioms Call.PoolAt.site
#guard_axioms PubMem.jobAt

end ProverX64V3Clmul.Ntt.Transform
