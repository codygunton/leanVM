module

public import ProverX64V3Clmul.Ntt.Transform.GaShare
public import ProverX64V3Clmul.Mle.FillTab.Claims
public import ProverX64V3Clmul.Runtime.Publish
public import ProverX64V3Clmul.Runtime.DispKit.Walk
public import ProverX64V3Clmul.Trace.Common
public import ProverAsm.Runtime.BarFix
public import ProverAsm.Runtime.ThereOf
public import ProverAsm.Runtime.OpenView
public import ProverAsm.Runtime.QuietKit
public import Elf.X64.Sym.Walk
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Transform
import ProverAsm.Heavy

/-!
# A dispatch of `transform`: the pool and the memory around it, from the entry to `drain`'s call

`transform` inlines the pool's dispatch once for each job. `PubSite` is one such site: its job, the words of the frame
that it writes, and its code from before `POOL` is read to the end of the wait. `PubSite.Ok` is what the proofs ask of
it: checks of the code, and facts on its numbers. The two sites with an instance are `passSite` (`PoPass.lean`, the
first gathered pass) and `tileSite` (`PoTile.lean`, the transpose).

`PoolSite` is what the site's first directive has: the registers, the runtime, the pool ready with the workers' lines
`ls`, and what has changed since `transform`'s entry (`CallSince`). An earlier dispatch of the call can have changed the
lines. `Call.MemAt.poolSite` proves it from the facts of a cut. `PubMem` is what the
site itself writes up to `drain`'s call: its words of the frame, the return slot among them, and the `Pool` at the
publication's offsets. The lock is in `PoLock.lean`, `drain`'s entry in `PoOpen.lean`, the wait in `PoQuiet.lean`.

**The premises** `Call.PubShared` and `Call.VtOff`: the workers' scratches, lines too, are off `transform`'s stack;
`IN_TASK` is none of the words that a worker's start only reads; the `call` slot of the job's vtable is off all that the
call and the pool's threads write. `TransformPre` states none of the three.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- **The `call` slot of the vtable `vtl`** is off all that the call and the pool's threads write; `it` is `IN_TASK`'s
byte. -/
def Call.VtOff (c : Call) (it : BitVec 64) (vtl : Label) : Prop :=
  2 ≤ c.T → ∀ q, InRange (addrOf vtl + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ c.σ.own q ∧ ¬ scratchRet c.m0 c.S q ∧ ¬ InRegions (c.sc.regions c.T) q ∧ ¬ InRange (reg c.m0 .r8) 32 q ∧
      q ≠ it ∧ ¬ PoolMem c.pool c.wp c.T c.m0.dmem q ∧ ¬ LateMem c.σ c.T c.sc.tbs q

/-- **What the publication needs of the caller's memory** and `TransformPre` does not say; `it` is `IN_TASK`'s byte. The
vtable is the first gathered pass's. -/
structure Call.PubShared (c : Call) (it : BitVec 64) : Prop where
  scr : ∀ q, InRegions (c.sc.regions c.T) q → ¬ scratchRet c.m0 c.S q
  itRo : 2 ≤ c.T → ¬ ThreadRo it
  vt : c.VtOff it gatheredRunVtableLabel

/-- The frame's base: `drain`'s return slot, `8` below RSP in the body. -/
abbrev Call.fbase (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 fsz

/-- `IN_TASK`'s address `it` at a site's start, the frame's base at `B`: in a register, or at `(%rsp)`. -/
def ItAt (iR : Option Reg64) (B it : BitVec 64) (m : MachineData) : Prop :=
  match iR with
  | some r => reg m r = it
  | none => WordAt m.dmem (B + BitVec.ofNat 64 8) 8 it.toNat

/-- **A site of `transform` that dispatches a job.** The directives are `transform`'s. -/
structure PubSite where
  /-- The job's vtable. -/
  vtl : Label
  /-- The offset of the job's environment in the frame. -/
  env : Nat
  /-- The number of the job's tasks. -/
  tasks : Call → Nat
  /-- The words of the frame that the site writes up to `drain`'s call: the offset and the size. -/
  wr : List (Nat × Nat)
  /-- The first directive, before `POOL` is read. -/
  start : Nat
  /-- The store that opens the dispatch. -/
  opens : Nat
  /-- The cuts of the walk between the two: the opening and the slow paths. -/
  cuts : List Nat
  /-- The register of the task count at `start`. -/
  nR : Reg64
  /-- The register that holds `IN_TASK`'s address at `start`, if any; else the word at `(%rsp)` holds it. -/
  iR : Option Reg64
  /-- What the site's later code needs of the registers at `start`. -/
  regs0 : Call → (Reg64 → BitVec 64) → Prop
  /-- The values of registers at the opening, over the state at `start`. -/
  rv : List (Reg64 × Sym)
  /-- What the code after the opening needs of the callee-saved registers. -/
  regs : Call → (Reg64 → BitVec 64) → Prop
  /-- The callee-saved registers that the window keeps, beside the pool's. -/
  saved : List Reg64
  /-- The register that holds the pool from the opening on. -/
  pR : Reg64
  /-- The certificate of the window from the opening to `drain`'s call. -/
  cert : Open.Cert
  /-- The check's state at the wake loop's cut. -/
  head : Open.St
  /-- The callee-saved registers at `drain`'s call. -/
  fin : Open.Vals
  /-- The length of the wait, from `drain`'s return to its `out`. -/
  out : Nat
  /-- The registers of known value in the wait. -/
  known : List (Reg64 × Nat)
  /-- The registers that are at `out` as at the call. -/
  after : List Reg64
  /-- The offset of the frame's word to which the site stores the dispatch lock's address, if any. -/
  lockO : Option Nat := none
  /-- The offset of the frame's word that holds the lock guard's flag. -/
  flagO : Nat := 16

namespace PubSite

/-- The directive to which `drain` returns. -/
abbrev ret (X : PubSite) : Nat := X.cert.call + 1

/-- The wait's directives. -/
def waitCode (X : PubSite) : List Directive := (AdditiveNttF64Transform.code.drop X.ret).take (X.out + 1)

/-- The checker's states of the wait. -/
def waitTable (X : PubSite) : List (Nat × Quiet.AS) := Quiet.table X.pR [] X.waitCode X.out (Quiet.start X.known)

/-- The site in the wait: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (X : PubSite) (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, X.pR, []⟩

/-- The check at the wait's `out`: the wait is over, and RSP and `after` are as at the call. -/
def afterOk (X : PubSite) : Bool :=
  X.waitTable.all fun x => decide (x.1 ≤ X.out) && (decide (x.1 ≠ X.out) || (decide (x.2.ph = .waited) &&
    decide (Quiet.getR x.2.regs .rsp = some (.ini .rsp 0)) &&
      X.after.all fun r => decide (r ≠ .rsp) && decide (Quiet.getR x.2.regs r = some (.ini r 0))))

/-- **The site's job.** -/
def job (X : PubSite) (c : Call) : Job := ⟨c.fr X.env, addrOf X.vtl, X.tasks c, vtEntry X.vtl⟩

end PubSite

/-- **At the site's first directive**, the runtime at `σ`, the workers' lines `ls`: the registers, the pool ready with
two threads or more, and memory since `transform`'s entry. -/
structure PoolSite (X : PubSite) (c : Call) (it : BitVec 64) (ls : Nat → BitVec 64 × Nat) (σ : RtState)
    (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  tasks : (reg m X.nR).toNat = X.tasks c
  itAt : ItAt X.iR c.fbase it m
  regs : X.regs0 c (reg m)
  two : 2 ≤ c.T
  rt : RtAt c.rt σ m.dmem
  live : ∀ b ∈ c.σ.live, (∀ i < c.T, b ≠ lineBlock (c.sc.lines i)) → b ∈ σ.live
  ready : PoolReady σ c.T c.pool c.wp c.cell { c.sc with lines := ls } m.dmem
  since : CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ ls m.dmem
  ro : ∀ q, ThreadRo q → m.dmem.get? q = c.m0.dmem.get? q
  vt : ∀ q, InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q → m.dmem.get? q = c.m0.dmem.get? q
  stk : ∀ q, scratchRet c.m0 c.S q → (m.dmem.get? q).isSome

/-- The words of the frame that the site writes. -/
def PubSite.InWr (X : PubSite) (B q : BitVec 64) : Prop := ∃ w ∈ X.wr, InRange (B + BitVec.ofNat 64 w.1) w.2 q

/-- The bytes that the site writes up to `drain`'s call: its words of the frame, and the `Pool`. -/
def Call.PubW (c : Call) (X : PubSite) (q : BitVec 64) : Prop := X.InWr c.fbase q ∨ InRange c.pool poolBytes q

/-- **What the site keeps of memory** `d`, from `d0` at its first directive to `drain`'s call: changed only in
`Call.PubW`, the `Pool` only at the publication's offsets; the job's words, the counter and `exited` `0`, the dispatch
lock taken; in the frame `IN_TASK`'s address and the lock guard's flag. -/
structure PubMem (X : PubSite) (c : Call) (it : BitVec 64) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d (c.PubW X)
  pool : ∀ i < poolBytes, ¬ ProverX64V3Clmul.Runtime.PubOff i →
    d.get? (c.pool + BitVec.ofNat 64 i) = d0.get? (c.pool + BitVec.ofNat 64 i)
  data : WordAt d (c.pool + BitVec.ofNat 64 poolJob) 8 (c.fr X.env).toNat
  vt : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf X.vtl).toNat
  tasks : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 16)) 8 (X.tasks c)
  counter : WordAt d (c.pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (c.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (c.pool + BitVec.ofNat 64 poolDispatchLock) 4 1
  itw : WordAt d (c.fbase + BitVec.ofNat 64 8) 8 it.toNat
  flag : WordAt d (c.fbase + BitVec.ofNat 64 X.flagO) 4 0
  lockw : ∀ o, X.lockO = some o →
    WordAt d (c.fbase + BitVec.ofNat 64 o) 8 (c.pool + BitVec.ofNat 64 poolDispatchLock).toNat

/-! ## The lock's walk and its check -/

/-- At the site's first directive: region `0` the frame (RSP its offset `8`), `1` `POOL`'s 12 bytes, `2`
`GLOBAL_PANIC_COUNT` (both read-only), `3` the `Pool` (`POOL`'s word). -/
def poS : SState :=
  initRo [1, 2] [632, 12, 8, 640] [(.rsp, .ptr 0 8)] [(poolLabel, 1), (globalPanicCountLabel, 2)] []
    [(.load 1 0 8, 3, 0)]

/-- `IN_TASK`'s address is at `(%rsp)` at the opening: stored from its register, or not written. -/
def itGood (iR : Option Reg64) (mem : List Write) : Bool :=
  match iR with
  | some r => ProverX64V3Clmul.Runtime.wroteAt 0 8 8 (.reg r) mem
  | none => (List.range 8).all fun i => (findWrite 0 (8 + i) mem).isNone

/-- The dispatch lock's address is at its word of the frame, if the site has one. -/
def lockGood (o : Option Nat) (mem : List Write) : Bool :=
  match o with
  | some o => ProverX64V3Clmul.Runtime.wroteAt 0 o 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) mem
  | none => true

/-- **The walk's good leaf**, at the opening: the registers, the site's writes in the frame and in the `Pool`, the
job's words, the counter, `exited`, the lock, the guard's flag and the lock's address. -/
def pubGood (X : PubSite) (lf : Leaf) : Bool :=
  decide (lf.stop = .at X.opens) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg X.pR = some (.load 1 0 8)) && X.rv.all (fun y => decide (lf.S.reg y.1 = some y.2)) &&
    ProverX64V3Clmul.Trace.writesIn [0, 3] lf.S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 632 (X.wr.map fun w => (w.1, w.1 + w.2)) lf.S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 3 640 [(128, 136), (384, 392), (512, 540)] lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 512 8 (.ptr 0 X.env) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 520 8 (.label X.vtl) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 528 8 (.reg X.nR) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 128 8 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 384 8 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 536 4 (.lit 1) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 X.flagO 4 (.lit 0) lf.S.mem && itGood X.iR lf.S.mem &&
    lockGood X.lockO lf.S.mem

/-- The conditions of the slow paths: `POOL` not set up, a panic in progress, the lock poisoned, the lock taken. -/
def pubBad : List (SBool × Bool) :=
  [(ProverX64V3Clmul.DispKit.cOnce, true), (ProverX64V3Clmul.DispKit.cGpc 2, true),
    (ProverX64V3Clmul.DispKit.cPoison 3 540, true), (ProverX64V3Clmul.DispKit.cLock, false)]

/-- **What the proofs ask of a site**: the checks of its code, and facts on its numbers. -/
structure PubSite.Ok (X : PubSite) : Prop where
  env : 0 < X.env ∧ X.env < 632
  vt : (X.vtl, (transformVtables.lookup X.vtl).getD "") ∈ transformVtables
  tasks : ∀ c : Call, Pre c → X.tasks c ≤ 2 ^ 62
  wr : ∀ w ∈ X.wr, 0 < w.2 ∧ w.1 + w.2 ≤ 632
  /-- `drain`'s return slot is one of the site's words. -/
  slot : ∃ w ∈ X.wr, w.1 = 0 ∧ 8 ≤ w.2
  lock : ∃ lv, run AdditiveNttF64Transform.code jt X.cuts X.start poS = some lv ∧
    ProverX64V3Clmul.DispKit.leavesOk (pubGood X) pubBad lv = true
  opened : ∀ (c : Call) (E : Env) (R : Reg64 → BitVec 64), X.regs0 c E.regs → (∀ y ∈ X.rv, R y.1 = y.2.eval E) →
    X.regs c R
  /-- The window reads and writes no slot of the frame. -/
  noRd : X.cert.rd = []
  noWr : X.cert.wr = []
  check : Open.check X.cert X.fin AdditiveNttF64Transform.code X.head 60 X.opens (Open.openSt X.pR [] X.cert) = true
  fixed : X.fin.fixed X.cert = true
  pool : X.pR ∈ Open.callee ∧ X.fin.regs.lookup X.pR = some (.var 1)
  saved : ∀ r ∈ X.saved, r ∈ Open.callee ∧
    ∃ i < 16, allRegs[i]? = some r ∧ X.fin.regs.lookup r = some (.var (20 + i))
  regs : ∀ (c : Call) (R R' : Reg64 → BitVec 64), (∀ r ∈ X.saved, R' r = R r) → X.regs c R → X.regs c R'
  known : ∀ (c : Call) (R : Reg64 → BitVec 64), X.regs c R → ∀ r n, X.known.lookup r = some n →
    R r = BitVec.ofNat 64 n
  wait : Quiet.check X.pR [] X.waitCode X.out (Quiet.start X.known) = true
  after : X.afterOk = true
  last : Quiet.isInstr X.waitCode[X.out - 1]? = true
  lockO : ∀ o, X.lockO = some o → 8 ≤ o ∧ o + 8 ≤ 632
  flag : 8 ≤ X.flagO ∧ X.flagO + 4 ≤ 632

end

/-! ## Addresses -/

theorem po_add {a : BitVec 64} {o : Nat} (h : a.toNat + o < 2 ^ 64) : (a + BitVec.ofNat 64 o).toNat = a.toNat + o := by
  rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.le_add_left o _) h),
    Nat.mod_eq_of_lt h]

theorem po_in {a q : BitVec 64} {o n : Nat} (hn : 0 < n) (h : a.toNat + o + n ≤ 2 ^ 64) :
    InRange (a + BitVec.ofNat 64 o) n q ↔ a.toNat + o ≤ q.toNat ∧ q.toNat < a.toNat + o + n := by
  have e := po_add (a := a) (o := o) (by omega)
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; exact h), e]

/-- A 64-bit sum, as the walks write it. -/
theorem po_sum (x y : BitVec 64) : BinOp.apply .add .W64 x y = x + y := by
  simp only [BinOp.apply, low_W64, ext_W64]

theorem po_off (a : BitVec 64) (o i : Nat) :
    a + BitVec.ofNat 64 o + BitVec.ofNat 64 i = a + BitVec.ofNat 64 (o + i) := by
  rw [BitVec.add_assoc, ← BitVec.ofNat_add]

/-- The vtable of the pass's job is one of `transform`'s. -/
theorem run_mem : (gatheredRunVtableLabel, (transformVtables.lookup gatheredRunVtableLabel).getD "") ∈
    transformVtables := by
  decide +kernel

/-- A `usize` in memory as a word. -/
theorem po_word {d : DataMem} {a x : BitVec 64} (h : UsizeAt d a x.toNat) : WordAt d a 8 x.toNat := by
  refine ProverAsm.Runtime.wordAt_of_digits x.isLt fun i hi => ?_
  rw [ProverAsm.Bus.X64.bytes_of_usizeAt h i hi, ProverX64V3Clmul.Trace.ofNat_toNat',
    NativeRustcX64.Sym.byteOf, Nat.pow_mul]

section
variable [Host] {k : Nat} {c : Call} {Sc : Nat} {it : BitVec 64} {ls : Nat → BitVec 64 × Nat} {σ : RtState}

/-! ## The site's words -/

namespace PubSite.Ok

variable {X : PubSite}

/-- The window reads no slot. -/
theorem rd_off (h : X.Ok) (o : Nat) : o ∉ X.cert.rd := by
  rw [h.noRd]
  exact List.not_mem_nil

/-- The window writes no slot. -/
theorem wr_off (h : X.Ok) (o : Nat) : o ∉ X.cert.wr := by
  rw [h.noWr]
  exact List.not_mem_nil

/-- The site has no slot of its own in the window. -/
theorem own_off (h : X.Ok) (o : Nat) : o ∉ X.cert.own := fun ho =>
  (List.mem_append.mp ho).elim (h.rd_off o) (h.wr_off o)

/-- The site's words are in the frame. -/
theorem inWr (h : X.Ok) {B q : BitVec 64} (hq : X.InWr B q) : InRange B 632 q := by
  obtain ⟨w, hw, hq⟩ := hq
  exact BarFix.sub hq (h.wr w hw).2 (by decide)

/-- `drain`'s return slot is one of them. -/
theorem slotWr (h : X.Ok) {B q : BitVec 64} (hq : InRange B 8 q) : X.InWr B q := by
  obtain ⟨w, hw, h0, h8⟩ := h.slot
  refine ⟨w, hw, ?_⟩
  rw [h0, BitVec.add_zero]
  exact Nat.lt_of_lt_of_le hq h8

end PubSite.Ok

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

/-- `SharedApart` of the precondition, the source's record among its regions, and none of the read-only ones where it has a byte; the panic count does not wrap. -/
theorem Pre.sharedApart (h : Pre c) : NoWrap (addrOf globalPanicCountLabel) 8 ∧
    ∃ rs ro, (reg c.m0 .r8, 32) ∈ rs ∧ (∀ q, InRange (reg c.m0 .r8) 32 q → (reg c.m0 .r8, 32) ∉ ro) ∧
      SharedApart c.σ c.S c.pool c.wp c.T c.cell c.sc rs c.m0 ro := by
  obtain ⟨-, -, -, -, -, -, -, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, hr8, -, -, -, -, -, -, -, -, -, -, -,
    -, -, -, hR, -, hPF, -, hSA, -⟩ := h.pre
  have hm : (reg c.m0 .r8, 32) ∈ c.a.regions (reg c.m0 .rdi) (reg c.m0 .rsi) ev tb := by simp [TransformArgs.regions, hr8]
  exact ⟨hPF.1.1, _, _, List.mem_append_left _ hm, fun _ hq => hR.not_ro hm hq, hSA⟩

/-- The `call` slot of a vtable of `transform` holds its trampoline. -/
theorem Pre.slotAt (h : Pre c) {vtl : Label} (hm : (vtl, (transformVtables.lookup vtl).getD "") ∈ transformVtables) :
    VtableSlotAt c.m0.dmem (addrOf vtl) vtableCall (vtEntry vtl) := by
  obtain ⟨-, -, -, -, -, -, -, -, -, hV, -⟩ := h.pre
  have hv : VtablesAt c.m0.dmem transformVtables := hV
  have h1 := hv _ hm
  unfold vtEntry
  generalize (transformVtables.lookup vtl).getD "" = f at h1 ⊢
  exact h1

/-- **The pool's bytes at `transform`'s entry**, for the vtable `vtl`, as the pool's contract asks them of a function
that dispatches. -/
theorem Pre.entryAt (h : Pre c) {vtl : Label} (hm : (vtl, (transformVtables.lookup vtl).getD "") ∈ transformVtables)
    (hT : 2 ≤ c.T) (hs : c.PubShared it) (hv : c.VtOff it vtl) :
    ProverAsm.Runtime.EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf vtl) c.m0 := by
  obtain ⟨-, rs, _, -, -, hSA⟩ := h.sharedApart
  refine ⟨h.pre.2.2.1, h.pre.2.2.2.1, SharedApart.of_sub hSA (fun _ hr => absurd hr List.not_mem_nil)
    fun _ hr => absurd hr List.not_mem_nil, hs.scr, fun _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil,
    fun _ _ _ ⟨_, hr, _⟩ => absurd hr List.not_mem_nil, fun q hq => ?_⟩
  obtain ⟨h1, h2, h3, -⟩ := hv hT q hq
  exact ⟨BarFix.mapped (h.slotAt hm).1.1 hq, h1, h2, by rwa [List.append_nil]⟩

/-- `Pre.entryAt` for the first gathered pass's vtable: for facts that do not depend on the vtable. -/
theorem Pre.entryOk (h : Pre c) (hT : 2 ≤ c.T) (hs : c.PubShared it) :
    ProverAsm.Runtime.EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf gatheredRunVtableLabel) c.m0 :=
  h.entryAt run_mem hT hs hs.vt

/-! ## From the entry to the site -/

/-- **A byte off all that the call writes** is the entry's. -/
theorem Call.MemAt.far_same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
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
theorem Call.MemAt.arr_same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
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
theorem Call.MemAt.callSince {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hT : 2 ≤ c.T) (hk : KeptOff c.σ.own c.m0.dmem d.dmem)
    (hth : SameThreads c.σ σ) (hown : ∀ p, σ.own p → c.σ.own p ∨ Unm c.m0 p) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ c.sc.lines d.dmem := by
  have hPR : PoolReady c.σ c.T c.pool c.wp c.cell c.sc c.m0.dmem := hp.pre.2.2.2.1
  exact .of_agree (fun q hn hm => hk q (fun ho => hn (.inl (.inl ho))) hm)
    (fun q hq => .inl ((hown q hq).elim .inl fun hu => .inr (.inl hu)))
    (fun w hw _ hq => .inl (.inr (.inr ⟨w, hw, hq⟩))) hth
    (ProverX64V3Clmul.Runtime.PoolAt.array (hPR.1.2.1 hT).pool).2 (fun q hq => h.arr_same hp hSc hsh hT hq)
    fun q ⟨i, h0, hi, hq⟩ => by
      -- a worker's `WORKER_ID`: off the stack, the runtime's, the source's record and `IN_TASK`
      rw [(hPR.1.2.2.2.1 i hi).2.2.2.2.1] at hq
      obtain ⟨h1, h2, hm, h3⟩ := hp.ids_off ⟨i, h0, hi, hq⟩
      exact h.far_same hp hSc h1 h2 h3 (hsh.2.2 q ⟨i, h0, hi, hq⟩) hm

/-- The words that a worker's start only reads are the entry's. -/
theorem Call.MemAt.ro_same {g : Nat → BitVec 64} {d : MachineData} (h : c.MemAt Sc it g d) (hp : Pre c)
    (hSc : Sc + 624 ≤ c.S) (hs : c.PubShared it) (hT : 2 ≤ c.T) {q : BitVec 64} (hq : ThreadRo q) :
    d.dmem.get? q = c.m0.dmem.get? q := by
  obtain ⟨-, rs, _, hsrc, hns, hSA⟩ := hp.sharedApart
  obtain ⟨h1, h2, -, -, h5⟩ := hSA.2.2.2.2.1 hT q hq
  exact h.far_same hp hSc h1 h2 (fun hin => absurd (h5 _ hsrc hin) (hns _ hin))
    (fun e => hs.itRo hT (by rw [← e]; exact hq)) ((hSA.2.2.2.2.2 hT).1 q (.inr hq))

/-- **A cut's facts give a site of the pool's dispatch**, its registers and `IN_TASK`'s address given. -/
theorem Call.MemAt.poolSite {X : PubSite} {g : Nat → BitVec 64} {d : MachineData} (hD : c.MemAt Sc it g d)
    (hX : X.Ok) (hp : Pre c) (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it)
    (hv : c.VtOff it X.vtl) (hT : 2 ≤ c.T) (hk : KeptOff c.σ.own c.m0.dmem d.dmem) (hsp : rspOf d = c.fbase + 8#64)
    (hn : (reg d X.nR).toNat = X.tasks c) (hi : ItAt X.iR c.fbase it d) (hr : X.regs0 c (reg d)) :
    ∃ σ, σ.live = c.σ.live ∧ PoolSite X c it c.sc.lines σ d := by
  obtain ⟨σ', hat, hth, hlive, hown, hPR⟩ := hD.poolReady hp hSc hsh hk
  refine ⟨σ', hlive, hsp, hD.df, hn, hi, hr, hT, hat,
    fun b hb _ => by rw [hlive]; exact hb, hPR, hD.callSince hp hSc hsh hT hk hth hown,
    fun q hq => hD.ro_same hp hSc hs hT hq, fun q hq => ?_,
    fun q hq => hk q (hp.pre.2.2.1.2.2.2.1 q hq) (hp.stk_some hq)⟩
  obtain ⟨h1, h2, -, h4, h5, -⟩ := hv hT q hq
  exact hD.far_same hp hSc h2 h1 h4 h5 (BarFix.mapped (hp.slotAt hX.vt).1.1 hq)

/-! ## The bytes around the dispatch -/

namespace PoolSite

variable {X : PubSite} {m : MachineData} {d : DataMem}

/-- The pool as between two dispatches, at the site. -/
theorem pool (h : PoolSite X c it ls σ m) :
    PoolPre c.pool c.wp c.T (c.sc.tbs 0 + addrOf inTaskDtpoffLabel) c.cell σ m.dmem := h.ready.1.2.1 h.two

theorem facts (h : PoolSite X c it ls σ m) (hp : Pre c) (hs : c.PubShared it) :
    SinceFacts c.S c.σ σ c.T c.pool c.wp c.cell c.sc [] c.m0 ls m.dmem :=
  since_facts h.two (hp.entryOk h.two hs) h.since fun b hb h1 _ => h.live b hb h1

/-- **A byte of the call's stack** is none of the pool's memory, no static, in no GOT slot, none of the runtime's and in
no worker's scratch. -/
theorem stack_off (h : PoolSite X c it ls σ m) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : scratchRet c.m0 c.S q) : ¬ PoolMem c.pool c.wp c.T m.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q ∧
      GotApart q 1 ∧ ¬ σ.own q ∧ ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (ls i) q := by
  have E := hp.entryOk h.two hs
  have F := h.facts hp hs
  have line : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := fun i hi hl =>
    hs.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, hl⟩ hq
  -- it was not loose at the entry
  have firm : ¬ Loose c.σ c.T c.sc.lines [] c.m0.dmem q := by
    rintro ((h1 | h1 | ⟨w, hw, h1⟩) | ⟨_, h1, -⟩)
    · exact E.rt.2.2.2.1 q hq h1
    · exact not_none_of_some (hp.stk_some hq) h1
    · exact line w hw h1
    · cases h1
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
  · exact firm (h.since.own q ho)
  · rcases hc with hc | hc
    · exact hs.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩ hq
    · exact firm (h.since.lines i hi q hc)

/-- What the site writes is none of the runtime's and in no GOT slot. -/
theorem pubW_off (h : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) {q : BitVec 64}
    (hq : c.PubW X q) : ¬ σ.own q ∧ GotApart q 1 := by
  rcases hq with hq | hq
  · have ho := h.stack_off hp hs (hp.fr_stk (hX.inWr hq))
    exact ⟨ho.2.2.2.1, ho.2.2.1⟩
  · have hP : PoolMem c.pool c.wp c.T m.dmem q := ⟨h.two, .inl hq⟩
    refine ⟨h.pool.own q hP, fun l hl i hi hin => h.pool.got l hl i hi ?_⟩
    rw [BarFix.one hin]
    exact hP

end PoolSite

/-! ## The site's own writes -/

namespace PubMem

variable {X : PubSite} {m : MachineData} {d0 d d' : DataMem}

/-- A byte off the call's stack and the `Pool` is as at the site's start. -/
theorem far (h : PubMem X c it d0 d) (hX : X.Ok) (hp : Pre c) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q)
    (h2 : ¬ InRange c.pool poolBytes q) : d.get? q = d0.get? q :=
  h.same q fun hw => hw.elim (fun hw => h1 (hp.fr_stk (hX.inWr hw))) h2

/-- **In the sequential view of `drain`'s call**: from the opening the window writes the generation and `Pool::entry`,
and the view the call's return slot. -/
theorem view (h : PubMem X c it d0 d) (hX : X.Ok) (hp : Pre c) (hnw : NoWrap c.pool poolBytes)
    (hfr : ∀ q, scratchRet c.m0 c.S q → ¬ InRange c.pool poolBytes q) (hk : Kept d d')
    (hs : SameOutside d d' fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
      InRange (c.pool + BitVec.ofNat 64 256) 8 q) : PubMem X c it d0 d' := by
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
  have fw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ 632 →
      WordAt d (c.fbase + BitVec.ofNat 64 o) n v → WordAt d' (c.fbase + BitVec.ofNat 64 o) n v := fun ho hw =>
    hw.of_agree fun i hi => hs _ fun hw => by
      rw [po_off] at hw
      rcases hw with hw | hw
      · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hw
        omega
      · exact hfr _ (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))) (sub _ hw)
  refine ⟨fun q hq => hk q (h.kept q hq), fun q hq => (hs q fun hw => hq ?_).trans (h.same q hq), fun i hi hn => ?_,
    pw (by decide) h.data, pw (by decide) h.vt, pw (by decide) h.tasks, pw (by decide) h.counter,
    pw (by decide) h.exited, pw (by decide) h.lock, fw (by decide) h.itw, fw hX.flag h.flag,
    fun o ho => fw (hX.lockO o ho) (h.lockw o ho)⟩
  · exact hw.elim (fun hw => .inl (hX.slotWr hw)) fun hw => .inr (sub q hw)
  · unfold ProverX64V3Clmul.Runtime.PubOff at hn
    exact (pk i (by omega) (by omega) (by omega)).trans
      (h.pool i hi (by unfold ProverX64V3Clmul.Runtime.PubOff; exact hn))

/-- The runtime's state after the site's writes. -/
theorem rtAt (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) :
    RtAt c.rt σ d :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hS.rt h.kept h.same (fun _ hq => (hS.pubW_off hX hp hs hq).1)
    fun l hl i hi hq => (hS.pubW_off hX hp hs hq).2 l hl i hi (BarFix.self _)

/-- The workers' scratches after the site's writes. -/
theorem tls (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) :
    TlsScratch σ c.T c.sc.tbs c.sc.off ls d := by
  refine ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hS.ready.1.2.2.2.1 h.kept h.same fun i hi q hq hw => ?_
  have hc : InRegions (c.sc.regions c.T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  rcases hw with hw | hw
  · exact hs.scr q hc (hp.fr_stk (hX.inWr hw))
  · refine ((hp.entryOk hS.two hs).shared.2.2.2.1 q (.inl (.inl ⟨hS.two, .inl hw⟩))).2.2.2 ?_
    rw [List.append_nil]
    exact hc

/-- The workers' array is as at the site's start. -/
theorem arr (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c)
    (hs : c.PubShared it) {q : BitVec 64} (hq : InRange c.wp (workerBytes * c.T) q) : d.get? q = m.dmem.get? q := by
  have PP := hS.pool
  refine h.far hX hp (fun hst => (hS.stack_off hp hs hst).1 ⟨hS.two, .inr (.inl hq)⟩) ?_
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
    (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq

/-- **From the entry to the published job** nothing was handed out and no worker started. -/
theorem since (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c)
    (hs : c.PubShared it) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ ls d := by
  refine hS.since.trans (.write h.kept (ProverX64V3Clmul.Runtime.PoolAt.array hS.pool.pool).2 (fun q hq =>
    hq.elim (fun hq => ?_) fun hq => h.arr hS hX hp hs hq) fun q ⟨i, h0, hi, hx⟩ => ?_)
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = c.pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 j :=
      ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
    rw [po_off]
    exact h.pool _ (by unfold poolWorkers poolBytes; omega)
      (by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega)
  · -- a worker's `WORKER_ID`: off the stack, and late memory, off the pool
    rw [(hS.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    exact h.far hX hp (hp.ids_off ⟨i, h0, hi, hx⟩).1
      ((hp.entryOk hS.two hs).ready.2.2.1 hS.two q (Or.inr ⟨i, h0, hi, hx⟩)).1

/-- The words that a worker's start only reads are the entry's. -/
theorem ro (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c)
    (hs : c.PubShared it) {q : BitVec 64} (hq : ThreadRo q) : d.get? q = c.m0.dmem.get? q := by
  refine (h.far hX hp ((hS.facts hp hs).ro q hq).2.1 fun hin => ?_).trans (hS.ro q hq)
  exact ((hS.ready.2.2.2.1 hS.two).2.2 q hq).1 ⟨hS.two, .inl hin⟩

/-- The `call` slot of the job's vtable is the entry's. -/
theorem vtSame (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c)
    (hv : c.VtOff it X.vtl) {q : BitVec 64} (hq : InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q) :
    d.get? q = c.m0.dmem.get? q := by
  obtain ⟨-, h2, -, -, -, h6, -⟩ := hv hS.two q hq
  exact (h.far hX hp h2 fun hin => h6 ⟨hS.two, .inl hin⟩).trans (hS.vt q hq)

/-- **The job is published**: its environment, vtable, task count, and the trampoline in the vtable's slot. -/
theorem jobAt (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c)
    (hv : c.VtOff it X.vtl) : JobAt c.pool (X.job c) d := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hs := hp.slotAt hX.vt
  refine ⟨fun h0 => ?_, h.data, h.vt, h.tasks, hs.1.of_agree fun i hi => h.vtSame hS hX hp hv ?_, hs.2⟩
  · obtain ⟨e0, e1⟩ := hX.env
    have e : (c.fr X.env).toNat = c.fbase.toNat + X.env := po_add (a := c.fbase) (o := X.env) (by omega)
    have h1 : c.fr X.env = 0 := h0
    rw [h1] at e
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi

/-- The topology is as at the entry. -/
theorem topo (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) :
    TopologyAt c.T d := by
  refine ProverX64V3Clmul.Runtime.TopologyAt.of_agree hS.ready.1.1 fun i hi => ?_
  have hst : ProverX64V3Clmul.Runtime.Statics (addrOf topologyLabel + BitVec.ofNat 64 i) :=
    .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  exact h.far hX hp (fun hq => (hS.stack_off hp hs hq).2.1 hst) fun hin => hS.pool.not_statics ⟨hS.two, .inl hin⟩ hst

/-- The dispatcher's `WORKER_ID` is `0`. -/
theorem cell (h : PubMem X c it m.dmem d) (hS : PoolSite X c it ls σ m) (hX : X.Ok) (hp : Pre c) (hs : c.PubShared it) :
    WordAt d c.cell 8 0 := by
  refine hS.ready.1.2.2.1.of_agree fun i hi => ?_
  have hin : InRange c.cell 8 (c.cell + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  refine h.far hX hp (((hp.entryOk hS.two hs).shared.2.2.2.1 _ (.inl (.inr (.inr (.inr (.inl hin)))))).1) fun hq => ?_
  exact hS.pool.cellApart i hi ⟨hS.two, .inl hq⟩

end PubMem

end

end

#guard_axioms Call.MemAt.poolSite
#guard_axioms PubMem.jobAt

end ProverX64V3Clmul.Ntt.Transform
