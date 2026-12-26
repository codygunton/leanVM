module

public import ProverX64V3Clmul.Runtime.DispKit.InitCall
public import ProverX64V3Clmul.Runtime.DispKit.InitEntry
public import ProverAsm.Contract.Runtime.PoolSetup
import Elf.X64.Sym.Cfg.RtPost

/-!
# Inline pool dispatches: the context's facts across `POOL`'s setup (x86-64)

The kit's facts at a dispatch's head (`HeadInv`) name the pool. Where the caller has not set the pool
up (`ProveStateUninit`), the head has instead `HeadInvU`: the frame, the runtime, the dispatching
thread's statics and its own scratch `line`, the vtable, and `POOL` not initialized with what
`PoolInitSpec` asks of its `16` bytes. This module takes them across the setup:

- `poolInit_pre`: `PoolInitSpec`'s precondition at the setup's call, from `HeadInvU` at the head and
  memory changed since only on the call's stack and at `IN_TASK`;
- `headInv_of_init`: `HeadInv` after the setup, for the context with the pool and the workers' blocks
  the setup made (`initCtx`) and their fresh scratches (`initLines`), in the setup's memory with
  `IN_TASK` clear: every clause from `HeadInvU` and `PoolInitSpec`'s post (`PoolInitPost`);
- `PoolSetupHead`: what the setup asks at the head beyond `HeadInvU`, facts of the loaded image (a named hypothesis). The
  setup's precondition, postcondition and writes by name are in `ProverAsm.Contract.Runtime.PoolSetup`;
- `PoolInitSpecDf`: `PoolInitSpec` with the direction flag clear at the return too.
  `PoolInitSpec` is a trusted contract (a conjunct of `Contracts`) whose post, unlike the C library's
  and `drain`'s, does not state the flag, and no other clause of `Contracts` does for it; `drain`'s
  precondition, after it, asks the flag clear. `PoolInitSpecDf` is a local hypothesis of its users.
  Producer: `PoolInitSpecDf.of_dfKept`, from `PoolInitSpec` in a host whose every step keeps the flag
  (`DfKept`, already a hypothesis of `execute_once`'s steps and of the drops, itself open).
-/

namespace ProverX64V3Clmul.DispKit

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime
open ProverX64V3Clmul.Runtime (PubPre PubBytes)

@[expose] public section

/-! ## The setup's contract with the direction flag -/

/-- **`POOL`'s setup, the direction flag clear before and after**: `PoolInitSpec`, whose entry has the flag clear, with
`m'.df = false` at the return. A local hypothesis (`PoolInitSpec`, trusted, does not state the flag at the return);
producer: `PoolInitSpecDf.of_dfKept`. -/
def PoolInitSpecDf [Host] (rt : Runtime) (S : Nat) (tb : BitVec 64) (off : Nat) : Prop :=
  ∀ σ T, SpecOrStop (Kraken.label! poolInitLabel) (PoolInitPre rt S σ T tb off)
    (fun m m' ↦ (∃ σ' p wp, PoolInitPost rt S off σ T m m' σ' p wp) ∧ m'.df = false)

/-! ## The head's facts before the setup -/

section
variable [Kraken.Labels]

/-- **The dispatch's shared bytes before the setup**: the dispatcher's scratch lines `line`, the
statics, `IN_TASK`, `WORKER_ID`. -/
def SharedU (c : DispCtx) (line : BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  InRange (lineBlock line).1 (lineBlock line).2 q ∨ PubBytes c.X.it c.X.cell q

/-- **The context's facts at the head before `POOL`'s setup** (`HeadInv` with no pool, one worker's
scratch), the runtime at `σ`, the dispatcher's scratch at `c.X.tbs 0` holding `line`: `c.X.p`, `c.X.wp`
and the other blocks `c.X.tbs i` are not read. `POOL` is not initialized; its `16` bytes are data
memory, not wrapping, no GOT slot's, and none of the runtime's, the call's stack, `IN_TASK`, `WORKER_ID`,
`TOPOLOGY`, the dispatcher's scratch and the vtable's slot; no thread is panicking. -/
structure HeadInvU (K : DispSite) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat)
    (d : MachineData) : Prop where
  fr : FrameOk K c
  stkMapped : ∀ q, K.Stk c q → (d.dmem.get? q).isSome
  stackX : ∀ q, K.Stk c q → ¬ SharedU c line q
  stkOwn : ∀ q, K.Stk c q → ¬ σ.own q
  stkGot : ∀ l ∈ runtimeSyms, ∀ i < 8, ¬ K.Stk c (gotAddr l + BitVec.ofNat 64 i)
  rt : RtAt c.rt σ d.dmem
  pub : PubPre c.X.T c.X.it c.X.cell c.X.w0 σ d.dmem
  tls : TlsScratch σ 1 c.X.tbs c.X.off (fun _ ↦ line) d.dmem
  scr : ∀ q, InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q →
    ¬ K.Stk c q ∧ q ≠ c.X.it
  own : ∀ q, SharedU c line q → ¬ σ.own q ∧
    (¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q → GotApart q 1)
  mapped : ∀ q, SharedU c line q → (d.dmem.get? q).isSome
  lineApart : ∀ q, InRange (lineBlock line).1 (lineBlock line).2 q → ¬ PubBytes c.X.it c.X.cell q
  vt : VtableSlotAt d.dmem (addrOf K.vt) vtableCall (Kraken.label! K.tramp) ∧
    ∀ i < 8, ¬ K.Stk c (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ SharedU c line (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i) ∧
      ¬ σ.own (addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i)
  uninit : PoolUninit d.dmem
  noPanic : NoPanic d.dmem
  poolMap : Mapped d.dmem (addrOf poolLabel) 16
  poolNw : NoWrap (addrOf poolLabel) 16
  poolGot : GotApart (addrOf poolLabel) 16
  poolOwn : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ σ.own q
  poolOff : ∀ q, InRange (addrOf poolLabel) 16 q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧
    ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
    ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i

end

section
variable [Kraken.Labels]

/-- **What the path through `POOL`'s setup asks at a head `d` beyond `HeadInvU`** (a named hypothesis of its users):
- `entry`: what the setup asks (`PoolSetupIn`), stated at an earlier state `m0` with the runtime at `σ0` and `S0` bytes of
  stack, for instance the entry of the function: its stack holds the call's, and since then the threads are the same, the runtime
  took no byte that was mapped and not its own, and the bytes that the setup reads are the same;
- `readsOff`, `stdOff`: these bytes, and std's private statics, which the setup writes with two threads or more
  (`PoolWrites`), apart from what the head's facts read, as `POOL`'s 16 bytes are;
- `cell0`: `WORKER_ID` in the dispatcher's block of thread-local storage.
All are facts of the loaded image, of the thread-local storage's layout and of `TOPOLOGY`. -/
structure PoolSetupHead (K : DispSite) (c : DispCtx) (σ : RtState) (line : BitVec 64 × Nat) (d : MachineData) : Prop where
  entry : ∃ m0 S0 σ0, PoolSetupIn S0 σ0 c.X.T c.X.off m0 ∧ σ.tls = σ0.tls ∧
    (∀ q, (m0.dmem.get? q).isSome → ¬ σ0.own q → ¬ σ.own q) ∧
    (∀ q, K.Stk c q → scratchRet m0 S0 q) ∧ Kept m0.dmem d.dmem ∧
    (∀ q, InRange (addrOf topologyLabel) topoBytes q ∨ InRange (addrOf poolLabel) 16 q ∨
      InRange (addrOf globalPanicCountLabel) 8 q → (m0.dmem.get? q).isSome) ∧
    ∀ q, SetupReads (σ.tls 0) c.X.T q → d.dmem.get? q = m0.dmem.get? q
  readsOff : ∀ q, SetupReads (σ.tls 0) c.X.T q → ¬ K.Stk c q ∧ q ≠ c.X.it
  cell0 : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel
  stdOff : 2 ≤ c.X.T → ∀ q, InStatics (spawnStatics (σ.tls 0)) q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧
    ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
    ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i

end

/-- **The context after the setup**: the pool at `p`, its workers at `wp`, the workers' blocks of
thread-local storage `tbs`, the dispatcher's its own. -/
def initCtx (c : DispCtx) (p wp : BitVec 64) (tbs : Nat → BitVec 64) : DispCtx :=
  { c with X := { c.X with p := p, wp := wp, tbs := fun i ↦ if i = 0 then c.X.tbs 0 else tbs i } }

/-- **The scratches' lines after the setup**: the dispatcher's `line`, the workers' the empty ones a
thread starts with. -/
def initLines (line : BitVec 64 × Nat) (i : Nat) : BitVec 64 × Nat :=
  if i = 0 then line else scratchEmpty

end

/-! ## The setup's precondition and the head's facts after it -/

public section

/-- **The setup with the direction flag**, from `PoolInitSpec` in a host that keeps the flag. -/
theorem PoolInitSpecDf.of_dfKept [Host] (hdk : DfKept) {rt : Runtime} {S off : Nat} {tb : BitVec 64}
    (h : PoolInitSpec rt S tb off) : PoolInitSpecDf rt S tb off := fun σ T m hm ↦
  (Eventually.dfKept hdk (poolInitSpec_iff.mp h σ T m hm)).mono fun _ h' ↦
    h'.1.imp_left fun h1 ↦ ⟨h1.1, h1.2.1, h1.2.2, h'.2.trans hm.df⟩

variable [Kraken.Labels] {K : DispSite} {c : DispCtx} {σ : RtState} {line : BitVec 64 × Nat}
  {d0 m : MachineData}

/-- `IN_TASK` is a shared byte. -/
theorem sharedU_it : SharedU c line c.X.it := .inr (.inr (.inl (inRange_self _)))

/-- **The bytes the setup writes are apart from what the head's facts read.** -/
theorem PoolSetupHead.offWrites (hE : PoolSetupHead K c σ line d0) (hU : HeadInvU K c σ line d0) :
    ∀ q, PoolWrites (σ.tls 0) c.X.T q → ¬ K.Stk c q ∧ q ≠ c.X.it ∧
    ¬ InRange c.X.cell 8 q ∧ ¬ InRange (addrOf topologyLabel) topoBytes q ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q ∧
    ¬ InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q ∧
    ∀ i < 8, q ≠ addrOf K.vt + BitVec.ofNat 64 vtableCall + BitVec.ofNat 64 i :=
  fun q hq ↦ hq.elim (hU.poolOff q) fun h ↦ hE.stdOff h.1 q h.2

namespace HeadInvU

variable (hU : HeadInvU K c σ line d0)
include hU

/-- A shared byte is none of the call's stack. -/
theorem not_stk {q : BitVec 64} (h : SharedU c line q) : ¬ K.Stk c q := fun hs ↦ hU.stackX q hs h

/-- `IN_TASK` is none of the call's stack. -/
theorem it_stk : ¬ K.Stk c c.X.it := hU.not_stk sharedU_it

/-- **The runtime at the setup's call**: memory changed since the head only on the call's stack and at
`IN_TASK`. -/
theorem rtAt (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it)) : RtAt c.rt σ m.dmem :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hU.rt hkm hsm (fun q hq ↦ hq.elim (hU.stkOwn q) fun e ↦ e ▸ hU.pub.itOwn)
    fun l hl i hi hq ↦ hq.elim (hU.stkGot l hl i hi) fun e ↦ hU.pub.itGot l hl i hi (e ▸ inRange_self _)

/-- **A static off `IN_TASK` at the setup's call** is the head's. -/
theorem same_shared (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it))
    {q : BitVec 64} (h : SharedU c line q) (hq : q ≠ c.X.it) : m.dmem.get? q = d0.dmem.get? q :=
  hsm q fun hx ↦ hx.elim (hU.not_stk h) hq

/-- **`POOL` not initialized at the setup's call** (`PoolUninit`), as at the head. -/
theorem uninit_of (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it)) :
    PoolUninit m.dmem := by
  refine WordAt.of_agree hU.uninit fun i hi ↦ ?_
  have hin : InRange (addrOf poolLabel) 16 (addrOf poolLabel + 8#64 + BitVec.ofNat 64 i) := by
    rw [show (8#64 : BitVec 64) = BitVec.ofNat 64 8 from rfl, add_add_ofNat]
    exact inRange_of_lt _ (by omega)
  have ho := hU.poolOff _ hin
  exact hsm _ fun hx ↦ hx.elim ho.1 ho.2.1

/-- **`PoolInitSpec`'s precondition at the setup's call** (RSP region `0`'s `8`, `S + 8 ≤ c.S`), from the head's facts
and what the setup asks beyond them (`PoolSetupHead`). -/
theorem poolInit_pre (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it))
    (hr : rspOf m = c.base + 8#64) {S : Nat} (hS : S + 8 ≤ c.S)
    (hE : PoolSetupHead K c σ line d0) (hdf : m.df = false) :
    PoolInitPre c.rt S σ c.X.T (c.X.tbs 0) c.X.off m := by
  have ht : σ.tls 0 = c.X.tbs 0 := (hU.tls 0 (by decide)).2.2.2.2.1
  have hIn : PoolSetupIn S σ c.X.T c.X.off m := by
    obtain ⟨m0, S0, σ0, h0, htl, hown, hstk, hk0, hst, hag⟩ := hE.entry
    exact h0.at_call htl hown hst (fun q hq ↦ hstk q (scratchRet_stk hU.fr hr hS hq)) (fun q hq ↦ hkm q (hk0 q hq))
      fun q hq ↦ (hsm q fun hx ↦ hx.elim (hE.readsOff q (htl ▸ hq)).1 (hE.readsOff q (htl ▸ hq)).2).trans (hag q (htl ▸ hq))
  have hrt := hU.rtAt hkm hsm
  have hstat : ∀ q, ProverX64V3Clmul.Runtime.Statics q → m.dmem.get? q = d0.dmem.get? q :=
    fun q hq ↦ hU.same_shared hsm (.inr (.inl hq)) fun e ↦ hU.pub.itStatics (e ▸ hq)
  refine ⟨⟨stackOk_of hU.fr hr hS fun q hq ↦ hkm q (hU.stkMapped q hq), hrt.1, hrt.2.1,
      fun q hq ↦ hU.stkOwn q (scratchRet_stk hU.fr hr hS hq), hrt.2.2,
      fun l hl i hi hq ↦ hU.stkGot l hl i hi (scratchRet_stk hU.fr hr hS hq)⟩,
    ht, hIn.noWorker, fun q hq ↦ hIn.worker q (by rw [ht]; exact hq),
    ProverX64V3Clmul.Runtime.TopologyAt.of_agree hU.pub.topo fun i hi ↦ hstat _ (.inl (inRange_of_lt _ hi)), hIn.lt,
    hU.uninit_of hsm, WordAt.of_agree hU.noPanic fun i hi ↦ hstat _ (.inr (.inr (inRange_of_lt _ hi))),
    hIn.sep, hIn.vtable, fun i hi ↦ hkm _ (hU.poolMap i hi), hU.poolNw,
    fun q hq ↦ ⟨fun hs ↦ (hU.poolOff q hq).1 (scratchRet_stk hU.fr hr hS hs), hIn.own q hq⟩, hU.poolGot,
    hIn.spawn, hIn.errno, hIn.errnoPool, hdf, ?_⟩
  have := hU.fr.top; have := hU.fr.f16; have := hU.fr.al
  rw [hr, toNat_add_ofNat _ _ (by omega)]
  omega

/-- **The kit's facts at the head after the setup** (`HeadInv`), in the setup's memory with `IN_TASK`
clear (`d'`): the context the setup made (`initCtx`), the fresh scratches (`initLines`). -/
theorem headInv_of_init (hkm : Kept d0.dmem m.dmem)
    (hsm : SameOutside d0.dmem m.dmem (fun q ↦ K.Stk c q ∨ q = c.X.it))
    {S : Nat} (hscr : ∀ q, scratch m S q → K.Stk c q) {m' d' : MachineData} {σ' : RtState}
    {p wp : BitVec 64} (hE : PoolSetupHead K c σ line d0)
    (hpost : PoolInitPost c.rt S c.X.off σ c.X.T m m' σ' p wp)
    (hit : d'.dmem.get? c.X.it = some 0)
    (hd : ∀ q, q ≠ c.X.it → d'.dmem.get? q = m'.dmem.get? q) :
    HeadInv K (initCtx c p wp σ'.tls) σ' (initLines line) d' := by
  have hol := fun q ↦ hpost.off_live (q := q)
  obtain ⟨hrtp, ht0, hng, hkl, hpa, hal, hcl, -, hfr0, hlive, hwk, -⟩ := hpost
  have hfr := fun q hq ↦ hfr0 q (.inl hq)
  have ht : σ.tls 0 = c.X.tbs 0 := (hU.tls 0 (by decide)).2.2.2.2.1
  have hf := hU.fr
  have hoff := hE.offWrites hU
  have hrtm := hU.rtAt hkm hsm
  have hs2 : SameOutside m.dmem m'.dmem (fun q ↦ σ.own q ∨ scratch m S q ∨ PoolWrites (σ.tls 0) c.X.T q ∨
      (m.dmem.get? q).isNone) := hrtp.2.2.2.1
  -- A byte mapped at the head and none of the runtime's: not fresh, not the runtime's after.
  have off : ∀ q, σ.own q ∨ (m.dmem.get? q).isNone → (d0.dmem.get? q).isSome → σ.own q :=
    fun q h hs ↦ h.elim id fun hn ↦ absurd hn (not_isNone_of_isSome (hkm q hs))
  have ownN : ∀ q, (d0.dmem.get? q).isSome → ¬ σ.own q → ¬ σ'.own q :=
    fun q hs hn h ↦ hn (off q (hng q h) hs)
  have keep : ∀ q, (d0.dmem.get? q).isSome → ¬ σ.own q → ¬ K.Stk c q →
      ¬ PoolWrites (σ.tls 0) c.X.T q → q ≠ c.X.it → d'.dmem.get? q = d0.dmem.get? q :=
    fun q hs ho hk hp hi ↦ (hd q hi).trans ((hs2 q fun hx ↦ by
      rcases hx with hx | hx | hx | hx
      · exact ho hx
      · exact hk (hscr q hx)
      · exact hp hx
      · exact not_isNone_of_isSome (hkm q hs) hx).trans (hsm q fun hx ↦ hx.elim hk hi))
  have hkd : KeptOff σ.own d0.dmem d'.dmem := fun q ho hq ↦ by
    by_cases hi : q = c.X.it
    · rw [hi, hit]; rfl
    · rw [hd q hi]; exact hrtp.keptOff q ho (hkm q hq)
  have hgotM : ∀ l ∈ runtimeSyms, ∀ i < 8,
      (m.dmem.get? (gotAddr l + BitVec.ofNat 64 i)).isSome ∧ ¬ σ.own (gotAddr l + BitVec.ofNat 64 i) :=
    fun l hl i hi ↦ ⟨(hrtm.2.2.1 l hl).1.1 i hi, (hrtm.2.2.1 l hl).2.2 i hi⟩
  -- The pool's facts, in the setup's memory and with `IN_TASK` clear.
  have hpp' : PoolPre p wp c.X.T c.X.it c.X.cell σ' m'.dmem :=
    poolPre_of_init hal hcl hpa hlive hrtp.2.2.1 (fun q hq ↦ ⟨(hfr q hq).1, (hfr q hq).2.1⟩) fun q hq ↦ by
      have sh : ∀ {q}, SharedU c line q → (m.dmem.get? q).isSome ∧ ¬ σ.own q :=
        fun h ↦ ⟨hkm _ (hU.mapped _ h), (hU.own _ h).1⟩
      rcases hq with (hq | hq | hq) | hq | rfl | ⟨l, hl, i, hi, rfl⟩
      · exact sh (.inr (.inl (.inl hq)))
      · exact sh (.inr (.inl (.inr (.inl hq))))
      · exact sh (.inr (.inr (.inr hq)))
      · exact sh (.inr (.inl (.inr (.inr hq))))
      · exact sh sharedU_it
      · exact hgotM l hl i hi
  have hne : ∀ q, PoolMem p wp c.X.T m'.dmem q → q ≠ c.X.it := fun q hq e ↦ hpp'.itApart (e ▸ hq)
  have hpp : 2 ≤ c.X.T → PoolPre p wp c.X.T c.X.it c.X.cell σ' d'.dmem := fun hT ↦
    hpp'.of_agree hT (fun q hq ↦ hd q (hq.elim (hne q) fun hs e ↦ hU.pub.itStatics (e ▸ hs))) hpp'.own
  have hpm : ∀ q, PoolMem p wp c.X.T d'.dmem q ↔ PoolMem p wp c.X.T m'.dmem q :=
    ProverX64V3Clmul.Runtime.poolMem_congr_of fun hT q hq ↦ hd q (hne q ⟨hT, .inr (.inl hq)⟩)
  have hpf : ∀ q, PoolMem p wp c.X.T d'.dmem q → (d0.dmem.get? q).isSome → σ.own q :=
    fun q hq ↦ off q (hfr q ((hpm q).mp hq)).1
  -- The shared bytes after the setup: the pool's or shared before it.
  have shared : ∀ q, (initCtx c p wp σ'.tls).X.Shared (initLines line) d'.dmem q →
      PoolMem p wp c.X.T d'.dmem q ∨ SharedU c line q := fun q hq ↦ by
    rcases hq with (⟨-, h⟩ | h | ⟨i, -, h⟩) | h
    · exact .inl h
    · exact .inr (.inr (.inr (.inl h)))
    · by_cases h0 : i = 0
      · subst h0; exact .inr (.inl h)
      · simp only [initLines, h0, ↓reduceIte] at h
        exact absurd h not_inScratch_empty_lines
    · exact .inr (.inr h)
  have hscells := (hU.tls 0 (by decide)).1
  have hcm : ∀ q, InRange (scratchCell (c.X.tbs 0) c.X.off) scratchCellBytes q →
      (d0.dmem.get? q).isSome := fun q hq ↦ by
    obtain ⟨j, hj, rfl⟩ := eq_add_of_inRange hq
    exact hscells.2.2.2.2.2.2.2.2.1 j hj
  have htls' : TlsScratch σ' c.X.T (initCtx c p wp σ'.tls).X.tbs c.X.off (initLines line) m'.dmem := by
    have hl0 := (hU.tls 0 (by decide)).2.2.2
    have hword : ∀ q, InRange (c.X.tbs 0 + addrOf workerIdDtpoffLabel) 8 q → PubBytes c.X.it c.X.cell q :=
      fun q hq ↦ .inr (.inr (by rw [hE.cell0]; exact hq))
    refine tlsScratch_of_poolInit hrtp (fun i _ ↦ ?_) hkl hwk (hscells.of_sameOutside hkm hsm fun i hi _ hx ↦ ?_)
      (hU.tls 0 (by decide)).2.1 (fun q hq ↦ (hl0.1 q hq).2) (fun q hq ↦ ?_) (fun q hq ↦ ?_) fun q hq ↦ ?_
    · by_cases h0 : i = 0
      · subst h0; exact ht0.trans ht
      · simp only [h0, ↓reduceIte]
    · have := hU.scr _ (inRange_of_lt _ hi)
      exact hx.elim this.1 this.2
    · rcases hq with hq | hq
      · exact ⟨hkm q (hcm q hq), (hl0.1 q hq).1, fun h ↦ (hU.scr q hq).1 (hscr q h),
          fun h ↦ (hoff q h).2.2.2.2.2.1 hq⟩
      · exact ⟨hkm q (hU.mapped q (.inl hq)), (hU.own q (.inl hq)).1,
          fun h ↦ hU.not_stk (.inl hq) (hscr q h), fun h ↦ (hoff q h).2.2.2.2.1 hq⟩
    · have hw := hl0.2.2.1 q (.inl hq)
      refine ⟨hkm q hw.1, hw.2.1, fun h ↦ (hoff q h).2.2.1 (by rw [hE.cell0]; exact hq), hw.2.2 0 (by decide)⟩
    · refine hol q ?_ ?_ (hl0.2.2.2 q (hq.imp_right .inl))
      · exact hq.elim (fun h ↦ hkm q (hcm q h)) fun h ↦ hkm q (hl0.2.2.1 q (.inl h)).1
      · exact hq.elim (fun h ↦ (hl0.1 q h).1) fun h ↦ (hl0.2.2.1 q (.inl h)).2.1
  refine
    { fr := ⟨hf.S8, hf.lo, hf.top, hf.f16, hf.al⟩
      stkMapped := fun q hq ↦ hkd q (hU.stkOwn q hq) (hU.stkMapped q hq)
      stackX := fun q hq hs ↦ (shared q hs).elim
        (fun h ↦ hU.stkOwn q hq (hpf q h (hU.stkMapped q hq))) (hU.stackX q hq)
      stkOwn := fun q hq ↦ ownN q (hU.stkMapped q hq) (hU.stkOwn q hq)
      stkGot := hU.stkGot
      rt := ?_
      pub := ?_
      pool := hpp
      tls := ?_
      own := fun q hq ↦ ?_
      mapped := fun q hq ↦ (shared q hq).elim (fun h ↦ (hpp h.1).pool.2.2.2.2.2.2.2.2.2.2.2.1 q h)
        fun h ↦ hkd q (hU.own q h).1 (hU.mapped q h)
      linesApart := fun i hi q hq hfx ↦ ?_
      vt := ⟨⟨hU.vt.1.1.of_agree fun i hi ↦ ?_, hU.vt.1.2⟩, fun i hi ↦
        ⟨(hU.vt.2 i hi).1, fun hs ↦ (shared _ hs).elim
          (fun h ↦ (hU.vt.2 i hi).2.2 (hpf _ h (hU.vt.1.1.1 i hi))) (hU.vt.2 i hi).2.1⟩⟩ }
  · -- the runtime: `IN_TASK` is none of its bytes
    have hitO : ¬ σ'.own c.X.it := ownN _ (hU.mapped _ sharedU_it) hU.pub.itOwn
    refine ProverX64V3Clmul.Runtime.RtAt.of_same (W := (· = c.X.it))
      hrtp.rtAt
      (fun q hq ↦ ?_) (fun q hq ↦ hd q hq) (fun q hq ↦ hq ▸ hitO)
      fun l hl i hi e ↦ hU.pub.itGot l hl i hi (e ▸ inRange_self _)
    by_cases hi : q = c.X.it
    · rw [hi, hit]; rfl
    · rw [hd q hi]; exact hq
  · -- the thread's statics
    have hitW : WordAt d'.dmem c.X.it 1 0 := wordAt_of_digits (by decide) fun i hi ↦ by
      obtain rfl : i = 0 := by omega
      exact (congrArg (fun a ↦ d'.dmem.get? a) (BitVec.add_zero _)).trans (hit.trans (by decide))
    have hk : ∀ q, PubBytes c.X.it c.X.cell q → ¬ PoolWrites (σ.tls 0) c.X.T q → q ≠ c.X.it →
        d'.dmem.get? q = d0.dmem.get? q := fun q hq ↦
      keep q (hU.mapped q (.inr hq)) (hU.own q (.inr hq)).1 (hU.not_stk (.inr hq))
    exact
      { topo := ProverX64V3Clmul.Runtime.TopologyAt.of_agree hU.pub.topo fun i hi ↦ by
          have hin : InRange (addrOf topologyLabel) topoBytes
              (addrOf topologyLabel + BitVec.ofNat 64 i) := inRange_of_lt _ hi
          exact hk _ (.inl (.inl hin)) (fun h ↦ (hoff _ h).2.2.2.1 hin)
            fun e ↦ hU.pub.itStatics (e ▸ .inl hin)
        inTask := hitW
        cellW := hU.pub.cellW.of_agree fun i hi ↦ by
          have hin : InRange c.X.cell 8 (c.X.cell + BitVec.ofNat 64 i) := inRange_of_lt _ hi
          exact hk _ (.inr (.inr hin)) (fun h ↦ (hoff _ h).2.2.1 hin)
            fun e ↦ hU.pub.itCell (e ▸ hin)
        w0 := hU.pub.w0
        topoNw := hU.pub.topoNw
        poolNw := hU.pub.poolNw
        panicNw := hU.pub.panicNw
        itStatics := hU.pub.itStatics
        itCell := hU.pub.itCell
        itOwn := ownN _ (hU.mapped _ sharedU_it) hU.pub.itOwn
        itGot := hU.pub.itGot }
  · -- the scratches: no cell holds `IN_TASK`
    have hkit : ∀ q, (m'.dmem.get? q).isSome → (d'.dmem.get? q).isSome := fun q hq ↦ by
      by_cases he : q = c.X.it
      · rw [he, hit]; rfl
      · rw [hd q he]; exact hq
    intro i hi
    have hi' := htls' i hi
    refine ⟨hi'.1.of_sameOutside (fun q hq ↦ ?_) (R := (· = c.X.it)) (fun q hq ↦ hd q hq)
      fun j hj _ e ↦ ?_, hi'.2.1, hi'.2.2.1, hi'.2.2.2.1, hi'.2.2.2.2.1,
      fun q hq ↦ ⟨hkit q (hi'.2.2.2.2.2.1 q hq).1, (hi'.2.2.2.2.2.1 q hq).2⟩, hi'.2.2.2.2.2.2⟩
    · exact hkit q hq
    · have hin : InRange (scratchCell ((initCtx c p wp σ'.tls).X.tbs i) c.X.off) scratchCellBytes c.X.it :=
        e ▸ inRange_of_lt _ hj
      by_cases h0 : i = 0
      · subst h0; exact (hU.scr _ hin).2 rfl
      · simp only [initCtx, h0, ↓reduceIte] at hin
        exact hU.pub.itOwn (off _ ((hwk i (Nat.pos_of_ne_zero h0) hi).2.1 _ hin).1
          (hU.mapped _ sharedU_it))
  · -- the shared bytes off the runtime's and the GOT
    rcases shared q hq with h | h
    · exact ⟨(hpp h.1).own q h, fun _ ↦ gotApart_of_ownOrNone hrtm.2.2 (hfr q ((hpm q).mp h)).1⟩
    · refine ⟨ownN q (hU.mapped q h) (hU.own q h).1, fun hn ↦ (hU.own q h).2 (hn 0 ?_)⟩
      exact Nat.lt_of_lt_of_le (Nat.zero_lt_of_lt hU.pub.w0) (Nat.le_refl _)
  · -- the lines apart from the rest
    by_cases h0 : i = 0
    · subst h0
      have hq' : InRange (lineBlock line).1 (lineBlock line).2 q := hq
      rcases hfx with ⟨-, h⟩ | h | h
      · exact (hU.own q (.inl hq')).1 (hpf q h (hU.mapped q (.inl hq')))
      · exact hU.lineApart q hq' (.inr (.inl h))
      · exact hU.lineApart q hq' h
    · simp only [initLines, h0, ↓reduceIte] at hq
      exact not_inScratch_empty_lines hq
  · -- the vtable's slot
    obtain ⟨h1, h2, h3⟩ := hU.vt.2 i hi
    exact keep _ (hU.vt.1.1.1 i hi) h3 h1 (fun h ↦ (hoff _ h).2.2.2.2.2.2 i hi rfl)
      fun e ↦ h2 (e ▸ sharedU_it)

end HeadInvU

end

#guard_axioms PoolInitSpecDf.of_dfKept
#guard_axioms HeadInvU.poolInit_pre
#guard_axioms HeadInvU.headInv_of_init

end ProverX64V3Clmul.DispKit
