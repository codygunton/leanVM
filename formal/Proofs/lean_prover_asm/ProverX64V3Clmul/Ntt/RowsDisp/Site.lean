module

public import ProverX64V3Clmul.Ntt.Transform.PoJoin
public import ProverAsm.Runtime.PoolCarry
public import Bridge.ProverX64V3Clmul.Code.Ntt.AdditiveNttF64Rows
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: the pool and the memory around it, to `drain`'s call

`rows` inlines the pool's dispatch once for each of its three jobs. `PubSite` is one such site: its job, the words of
the
frame that it writes, and its code from before `POOL` is read to the end of the wait. `PubSite.Ok` is what the proofs
ask of it: checks of the code, and facts on its numbers.

A dispatch starts from a base: `Call.m0` has the registers of `rows`' entry and the memory at the dispatch, and `Call.σ`
is the runtime's state there. So a site does not depend on the code before it. `Pre` is what the base gives.

`PoolSite` is what the site's first directive has: the registers, the runtime, the pool ready with the workers' lines
`ls`, and what has changed since the base (`CallSince`). `PubMem` is what the site itself writes up to `drain`'s call:
its
words of the frame, the return slot among them, and the `Pool` at the publication's offsets. The lock is in `Lock.lean`,
`drain`'s entry in `Open.lean`, the wait in `Quiet.lean`.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_sum po_off po_word)

set_option Elab.async false

@[expose] public section

/-- The jumps of the three dispatches, each with its target. -/
def jtD : List (Nat × Nat) :=
  [(587, 914), (593, 920), (600, 717), (604, 717), (607, 923), (614, 926), (618, 933), (624, 941), (638, 952),
    (642, 807), (653, 649), (658, 665), (664, 660), (671, 959), (675, 966), (680, 972), (686, 691), (690, 1006),
    (695, 982), (697, 703), (702, 1014), (708, 994), (711, 724), (716, 2340), (719, 724), (812, 818), (817, 643),
    (821, 814), (824, 814), (829, 814), (836, 814), (1389, 1594), (1394, 1602), (1397, 1518), (1401, 1518),
    (1404, 1617), (1413, 1621), (1417, 1629), (1422, 1637), (1436, 1649), (1440, 1540), (1453, 1449), (1458, 1465),
    (1464, 1460), (1471, 1657), (1475, 1664), (1480, 1670), (1486, 1491), (1490, 1704), (1495, 1680), (1497, 1503),
    (1502, 1712), (1509, 1692), (1512, 1526), (1517, 2340), (1520, 1526), (1529, 1533), (1539, 2184), (1545, 1551),
    (1550, 1441), (1554, 1547), (1557, 1547), (1562, 1547), (1570, 1547), (2025, 2256), (2029, 2263), (2032, 2151),
    (2036, 2151), (2039, 2278), (2047, 2282), (2051, 2290), (2056, 2298), (2070, 2310), (2074, 2200), (2087, 2083),
    (2092, 2099), (2098, 2094), (2106, 2318), (2110, 2325), (2115, 2331), (2121, 2126), (2125, 2370), (2130, 2342),
    (2132, 2138), (2137, 2380), (2143, 2356), (2146, 2159), (2150, 2340), (2153, 2159), (2162, 2166), (2174, 2178),
    (2180, 2184), (2205, 2211), (2210, 2075), (2214, 2207), (2217, 2207), (2222, 2207), (2230, 2207)]

/-- **A dispatch's base**: the runtime, the pool, the workers' scratches, `n` tasks, the runtime's state `σ`, and the
registers of `rows`' entry with the memory at the dispatch, `m0`. -/
structure Call where
  rt : Runtime
  S : Nat
  σ : RtState
  T : Nat
  pool : BitVec 64
  wp : BitVec 64
  cell : BitVec 64
  sc : Scratches
  n : Nat
  m0 : MachineData

/-- The frame's base: `drain`'s return slot, `8` below RSP in the body. -/
abbrev Call.fbase (c : Call) : BitVec 64 := rspOf c.m0 - BitVec.ofNat 64 608

/-- A slot of the frame, `o` bytes above its base. -/
def Call.fr (c : Call) (o : Nat) : BitVec 64 := c.fbase + BitVec.ofNat 64 o

section
variable [Kraken.Labels]

/-- The byte of the dispatcher's `IN_TASK`. -/
def Call.it (c : Call) : BitVec 64 := c.sc.tbs 0 + addrOf inTaskDtpoffLabel

/-- **A site of `rows` that dispatches a job.** The directives are `rows`'. -/
structure PubSite where
  /-- The job's vtable, and the task's code. -/
  vtl : Label
  tramp : Label
  /-- The offset of the job's environment in the frame. -/
  env : Nat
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
  /-- The callee-saved registers that the site keeps from `start` to `out`, beside the pool's. -/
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
  /-- The offset of the frame's word that holds the dispatch lock's address. -/
  lockO : Nat
  /-- The offset of the frame's word that holds the lock guard's flag. -/
  flagO : Nat
  /-- The frame's words that the wait loads: the offsets from RSP, and the registers. -/
  slots : List (Nat × Reg64)
  /-- The frame's words where the site saves registers before the opening: the offsets, and the registers. -/
  saves : List (Nat × Reg64)
  /-- The words of the frame that the code writes between the base and `start`: the offset and the size. -/
  pre : List (Nat × Nat)

namespace PubSite

/-- The directive to which `drain` returns. -/
abbrev ret (X : PubSite) : Nat := X.cert.call + 1

/-- The wait's directives. -/
def waitCode (X : PubSite) : List Directive := (code.drop X.ret).take (X.out + 1)

/-- The checker's states of the wait. -/
def waitTable (X : PubSite) : List (Nat × Quiet.AS) :=
  Quiet.table X.pR (X.slots.map (·.1)) X.waitCode X.out (Quiet.start [])

/-- The site in the wait: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (X : PubSite) (p : BitVec 64) (m : MachineData) : Quiet.Ctx :=
  ⟨p, m, X.pR, X.slots.map (·.1)⟩

/-- The check at the wait's `out`: the wait is over, RSP and the kept registers are as at the call, and the slots'
registers hold their words. -/
def afterOk (X : PubSite) : Bool :=
  X.waitTable.all fun x => decide (x.1 ≤ X.out) && (decide (x.1 ≠ X.out) || (decide (x.2.ph = .waited) &&
    decide (Quiet.getR x.2.regs .rsp = some (.ini .rsp 0)) &&
      ((X.pR :: X.saved).all (fun r => decide (r ≠ .rsp) && decide (Quiet.getR x.2.regs r = some (.ini r 0))) &&
        X.slots.zipIdx.all fun y => decide (Quiet.getR x.2.regs y.1.2 = some (.slot y.2)))))

/-- **The site's job.** -/
def job (X : PubSite) (c : Call) : Job := ⟨c.fr X.env, addrOf X.vtl, c.n, Kraken.label! X.tramp⟩

end PubSite

/-- **What the base gives a site**: the pool's bytes as the pool's contract asks them of a function that dispatches; the
`call` slot of the job's vtable, off the pool, its threads and `IN_TASK`; `IN_TASK` is none of the words that a worker's
start only reads. -/
structure Pre (X : PubSite) (c : Call) : Prop where
  entry : ProverAsm.Runtime.EntryOk c.rt c.S c.σ c.T c.pool c.wp c.cell c.sc [] (addrOf X.vtl) c.m0
  align : (rspOf c.m0).toNat % 16 = 8
  stack : 608 ≤ c.S
  tasks : c.n ≤ 2 ^ 62
  slot : VtableSlotAt c.m0.dmem (addrOf X.vtl) vtableCall (Kraken.label! X.tramp)
  vtOff : 2 ≤ c.T → ∀ q, InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q →
    ¬ PoolMem c.pool c.wp c.T c.m0.dmem q ∧ ¬ LateMem c.σ c.T c.sc.tbs q ∧ q ≠ c.it
  itRo : 2 ≤ c.T → ¬ ThreadRo c.it
  panicNw : NoWrap (addrOf globalPanicCountLabel) 8

/-- **At the site's first directive**, the runtime at `σ`, the workers' lines `ls`: the registers, the pool ready with
two threads or more, and memory since the base. -/
structure PoolSite (X : PubSite) (c : Call) (ls : Nat → BitVec 64 × Nat) (σ : RtState) (m : MachineData) : Prop where
  rsp : rspOf m = c.fbase + 8#64
  df : m.df = false
  tasks : (reg m X.nR).toNat = c.n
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

/-- The words of the frame that the code writes before the site. -/
def PubSite.InPre (X : PubSite) (B q : BitVec 64) : Prop := ∃ w ∈ X.pre, InRange (B + BitVec.ofNat 64 w.1) w.2 q

/-- The bytes that the site writes up to `drain`'s call: its words of the frame, and the `Pool`. -/
def Call.PubW (c : Call) (X : PubSite) (q : BitVec 64) : Prop := X.InWr c.fbase q ∨ InRange c.pool poolBytes q

/-- **What the site keeps of memory** `d`, from `d0` at its first directive to `drain`'s call: changed only in
`Call.PubW`, the `Pool` only at the publication's offsets; the job's words, the counter and `exited` `0`, the dispatch
lock taken; in the frame the lock guard's
flag and the lock's address. -/
structure PubMem (X : PubSite) (c : Call) (d0 d : DataMem) : Prop where
  kept : Kept d0 d
  same : SameOutside d0 d (c.PubW X)
  pool : ∀ i < poolBytes, ¬ ProverX64V3Clmul.Runtime.PubOff i →
    d.get? (c.pool + BitVec.ofNat 64 i) = d0.get? (c.pool + BitVec.ofNat 64 i)
  data : WordAt d (c.pool + BitVec.ofNat 64 poolJob) 8 (c.fr X.env).toNat
  vt : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 8)) 8 (addrOf X.vtl).toNat
  tasks : WordAt d (c.pool + BitVec.ofNat 64 (poolJob + 16)) 8 c.n
  counter : WordAt d (c.pool + BitVec.ofNat 64 poolCounter) 8 0
  exited : WordAt d (c.pool + BitVec.ofNat 64 poolExited) 8 0
  lock : WordAt d (c.pool + BitVec.ofNat 64 poolDispatchLock) 4 1
  flag : WordAt d (c.fbase + BitVec.ofNat 64 X.flagO) 4 0
  lockw : WordAt d (c.fbase + BitVec.ofNat 64 X.lockO) 8 (c.pool + BitVec.ofNat 64 poolDispatchLock).toNat

/-! ## The lock's walk and its check -/

/-- At the site's first directive: region `0` the frame (RSP its offset `8`), `1` `POOL`'s 12 bytes, `2`
`GLOBAL_PANIC_COUNT` (both read-only), `3` the `Pool` (`POOL`'s word). -/
def poS : SState :=
  initRo [1, 2] [616, 12, 8, 640] [(.rsp, .ptr 0 8)] [(poolLabel, 1), (globalPanicCountLabel, 2)] []
    [(.load 1 0 8, 3, 0)]

/-- **The walk's good leaf**, at the opening: the registers, the site's writes in the frame and in the `Pool`, the
job's words, the counter, `exited`, the lock, the guard's flag and the lock's address. -/
def pubGood (X : PubSite) (lf : Leaf) : Bool :=
  decide (lf.stop = .at X.opens) && decide (lf.S.reg .rsp = some (.ptr 0 8)) &&
    decide (lf.S.reg X.pR = some (.load 1 0 8)) && X.saved.all (fun r => decide (lf.S.reg r = some (.reg r))) &&
    ProverX64V3Clmul.Trace.writesIn [0, 3] lf.S &&
    ProverX64V3Clmul.Runtime.keepsOff 0 616 (X.wr.map fun w => (w.1, w.1 + w.2)) lf.S.mem &&
    ProverX64V3Clmul.Runtime.keepsOff 3 640 [(128, 136), (384, 392), (512, 540)] lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 512 8 (.ptr 0 X.env) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 520 8 (.label X.vtl) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 528 8 (.reg X.nR) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 128 8 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 384 8 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 3 536 4 (.lit 1) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 X.flagO 4 (.lit 0) lf.S.mem &&
    ProverX64V3Clmul.Runtime.wroteAt 0 X.lockO 8 (.bin .add .W64 (.load 1 0 8) (.lit 536)) lf.S.mem &&
    X.saves.all fun y => ProverX64V3Clmul.Runtime.wroteAt 0 y.1 8 (.reg y.2) lf.S.mem

/-- The conditions of the slow paths: `POOL` not set up, a panic in progress, the lock poisoned, the lock taken. -/
def pubBad : List (SBool × Bool) :=
  [(ProverX64V3Clmul.DispKit.cOnce, true), (ProverX64V3Clmul.DispKit.cGpc 2, true),
    (ProverX64V3Clmul.DispKit.cPoison 3 540, true), (ProverX64V3Clmul.DispKit.cLock, false)]

/-- **What the proofs ask of a site**: the checks of its code, and facts on its numbers. -/
structure PubSite.Ok (X : PubSite) : Prop where
  env : 0 < X.env ∧ X.env < 616
  wr : ∀ w ∈ X.wr, 0 < w.2 ∧ w.1 + w.2 ≤ 616
  /-- `drain`'s return slot is one of the site's words. -/
  slot : ∃ w ∈ X.wr, w.1 = 0 ∧ 8 ≤ w.2
  lock : ∃ lv, run code jtD X.cuts X.start poS = some lv ∧
    ProverX64V3Clmul.DispKit.leavesOk (pubGood X) pubBad lv = true
  /-- The window reads and writes no slot of the frame. -/
  noRd : X.cert.rd = []
  noWr : X.cert.wr = []
  check : Open.check X.cert X.fin code X.head 60 X.opens (Open.openSt X.pR [] X.cert) = true
  fixed : X.fin.fixed X.cert = true
  pool : X.pR ∈ Open.callee ∧ X.fin.regs.lookup X.pR = some (.var 1)
  saved : ∀ r ∈ X.saved, r ∈ Open.callee ∧
    ∃ i < 16, allRegs[i]? = some r ∧ X.fin.regs.lookup r = some (.var (20 + i))
  slots : ∀ y ∈ X.slots, y.1 + 16 ≤ 616 ∧ ∀ w ∈ X.wr, y.1 + 16 ≤ w.1 ∨ w.1 + w.2 ≤ y.1 + 8
  wait : Quiet.check X.pR (X.slots.map (·.1)) X.waitCode X.out (Quiet.start []) = true
  after : X.afterOk = true
  last : Quiet.isInstr X.waitCode[X.out - 1]? = true
  lockO : 8 ≤ X.lockO ∧ X.lockO + 8 ≤ 616
  saves : ∀ y ∈ X.saves, 8 ≤ y.1 ∧ y.1 + 8 ≤ 616
  pre : ∀ w ∈ X.pre, 0 < w.2 ∧ w.1 + w.2 ≤ 616
  flag : 8 ≤ X.flagO ∧ X.flagO + 4 ≤ 616

end

end

public section

section
variable {X : PubSite}

/-! ## The site's words -/

namespace PubSite.Ok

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
theorem inWr (h : X.Ok) {B q : BitVec 64} (hq : X.InWr B q) : InRange B 616 q := by
  obtain ⟨w, hw, hq⟩ := hq
  exact BarFix.sub hq (h.wr w hw).2 (by decide)

/-- `drain`'s return slot is one of them. -/
theorem slotWr (h : X.Ok) {B q : BitVec 64} (hq : InRange B 8 q) : X.InWr B q := by
  obtain ⟨w, hw, h0, h8⟩ := h.slot
  refine ⟨w, hw, ?_⟩
  rw [h0, BitVec.add_zero]
  exact Nat.lt_of_lt_of_le hq h8

end PubSite.Ok

variable [Host] {c : Call} {ls : Nat → BitVec 64 × Nat} {σ : RtState}

/-! ## The precondition's parts -/

/-- The call's stack and the frame, as numbers. -/
theorem Pre.geo (h : Pre X c) : c.S ≤ (rspOf c.m0).toNat ∧ (rspOf c.m0).toNat + 8 ≤ 2 ^ 64 ∧ 608 ≤ c.S ∧
    c.fbase.toNat = (rspOf c.m0).toNat - 608 := by
  have h1 := h.entry.rt.1.1
  have h2 := h.entry.rt.1.2.1
  have h3 : 608 ≤ c.S := h.stack
  exact ⟨h1, h2, h3, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega)⟩

/-- The call's stack with its return address, as numbers. -/
theorem Pre.stk_iff (h : Pre X c) {q : BitVec 64} : scratchRet c.m0 c.S q ↔
    (rspOf c.m0).toNat - c.S ≤ q.toNat ∧ q.toNat < (rspOf c.m0).toNat + 8 := by
  obtain ⟨h1, h2, -, -⟩ := h.geo
  have e : (rspOf c.m0 - BitVec.ofNat 64 c.S).toNat = (rspOf c.m0).toNat - c.S :=
    ProverAsm.Commit.X64.toNat_sub_ofNat h1
  unfold scratchRet
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e]
  omega

/-- The frame does not wrap around. -/
theorem Pre.fr_nw (h : Pre X c) : NoWrap c.fbase 616 := by
  obtain ⟨h1, h2, h3, h4⟩ := h.geo
  unfold NoWrap
  rw [h4]
  omega

/-- The frame and the return address are on the call's stack. -/
theorem Pre.fr_stk (h : Pre X c) {q : BitVec 64} (hq : InRange c.fbase 616 q) : scratchRet c.m0 c.S q := by
  obtain ⟨h1, h2, h3, h4⟩ := h.geo
  rw [NativeRustcX64.Sym.inRange_iff h.fr_nw, h4] at hq
  exact h.stk_iff.mpr ⟨by omega, by omega⟩

/-- The call's stack is data memory at the entry. -/
theorem Pre.stk_some (h : Pre X c) {q : BitVec 64} (hq : scratchRet c.m0 c.S q) : (c.m0.dmem.get? q).isSome := by
  obtain ⟨h1, h2, -, -⟩ := h.geo
  have hnw : NoWrap (rspOf c.m0 - BitVec.ofNat 64 c.S) (c.S + 8) := by
    unfold NoWrap
    rw [ProverAsm.Commit.X64.toNat_sub_ofNat h1]
    omega
  obtain ⟨i, hi, e⟩ := Fragment.off_of_inRange hnw hq
  rw [e]
  exact h.entry.rt.1.2.2 i hi

/-- **A callee entered at the frame's base** with `N` bytes of stack: its stack and return address are on the call's
stack, below the frame's offset `8`. -/
theorem Pre.callee_stk (h : Pre X c) {N : Nat} (hN : N + 608 ≤ c.S) {m : MachineData} (hsp : rspOf m = c.fbase)
    {q : BitVec 64} (hq : scratchRet m N q) : scratchRet c.m0 c.S q ∧ q.toNat < c.fbase.toNat + 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.geo
  have e : (rspOf m - BitVec.ofNat 64 N).toNat = (rspOf c.m0).toNat - 608 - N := by
    rw [hsp, ProverAsm.Commit.X64.toNat_sub_ofNat (by omega), g4]
  unfold scratchRet at hq
  rw [NativeRustcX64.Sym.inRange_iff (by rw [e]; omega), e] at hq
  exact ⟨h.stk_iff.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Such a callee has its stack, and RSP is `8` modulo `16`. -/
theorem Pre.callee_ok (h : Pre X c) {N : Nat} (hN : N + 608 ≤ c.S) {m : MachineData} (hsp : rspOf m = c.fbase)
    (hm : ∀ q, scratchRet c.m0 c.S q → (m.dmem.get? q).isSome) : StackOk m N ∧ (rspOf m).toNat % 16 = 8 := by
  obtain ⟨g1, g2, g3, g4⟩ := h.geo
  have hal := h.align
  refine ⟨⟨by rw [hsp, g4]; omega, by rw [hsp, g4]; omega, fun i hi => hm _ (h.callee_stk hN hsp ?_).1⟩,
    by rw [hsp, g4]; omega⟩
  exact ProverX64V3Clmul.Runtime.inRange_add (by omega) hi

/-! ## The bytes around the dispatch -/

namespace PoolSite

variable {m : MachineData} {d : DataMem}

/-- The pool as between two dispatches, at the site. -/
theorem pool (h : PoolSite X c ls σ m) :
    PoolPre c.pool c.wp c.T c.it c.cell σ m.dmem := h.ready.1.2.1 h.two

theorem facts (h : PoolSite X c ls σ m) (hp : Pre X c) :
    SinceFacts c.S c.σ σ c.T c.pool c.wp c.cell c.sc [] c.m0 ls m.dmem :=
  since_facts h.two hp.entry h.since fun b hb h1 _ => h.live b hb h1

/-- **A byte of the call's stack** is none of the pool's memory, no static, in no GOT slot, none of the runtime's and in
no worker's scratch. -/
theorem stack_off (h : PoolSite X c ls σ m) (hp : Pre X c) {q : BitVec 64}
    (hq : scratchRet c.m0 c.S q) : ¬ PoolMem c.pool c.wp c.T m.dmem q ∧ ¬ ProverX64V3Clmul.Runtime.Statics q ∧
      GotApart q 1 ∧ ¬ σ.own q ∧ ∀ i < c.T, ¬ InScratch (scratchCell (c.sc.tbs i) c.sc.off) (ls i) q := by
  have E := hp.entry
  have F := h.facts hp
  have line : ∀ i < c.T, ¬ InRange (lineBlock (c.sc.lines i)).1 (lineBlock (c.sc.lines i)).2 q := fun i hi hl =>
    hp.entry.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_of_mem _ List.mem_cons_self⟩,
    hl⟩ hq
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
    · exact hp.entry.scr q ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hc⟩ hq
    · exact firm (h.since.lines i hi q hc)

/-- What the site writes is none of the runtime's and in no GOT slot. -/
theorem pubW_off (h : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) {q : BitVec 64}
    (hq : c.PubW X q) : ¬ σ.own q ∧ GotApart q 1 := by
  rcases hq with hq | hq
  · have ho := h.stack_off hp (hp.fr_stk (hX.inWr hq))
    exact ⟨ho.2.2.2.1, ho.2.2.1⟩
  · have hP : PoolMem c.pool c.wp c.T m.dmem q := ⟨h.two, .inl hq⟩
    refine ⟨h.pool.own q hP, fun l hl i hi hin => h.pool.got l hl i hi ?_⟩
    rw [BarFix.one hin]
    exact hP

end PoolSite

/-! ## The site's own writes -/

namespace PubMem

variable {m : MachineData} {d0 d d' : DataMem}

/-- A byte off the call's stack and the `Pool` is as at the site's start. -/
theorem far (h : PubMem X c d0 d) (hX : X.Ok) (hp : Pre X c) {q : BitVec 64} (h1 : ¬ scratchRet c.m0 c.S q)
    (h2 : ¬ InRange c.pool poolBytes q) : d.get? q = d0.get? q :=
  h.same q fun hw => hw.elim (fun hw => h1 (hp.fr_stk (hX.inWr hw))) h2

/-- **In the sequential view of `drain`'s call**: from the opening the window writes the generation and `Pool::entry`,
and the view the call's return slot. -/
theorem view (h : PubMem X c d0 d) (hX : X.Ok) (hp : Pre X c) (hnw : NoWrap c.pool poolBytes)
    (hfr : ∀ q, scratchRet c.m0 c.S q → ¬ InRange c.pool poolBytes q) (hk : Kept d d')
    (hs : SameOutside d d' fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
      InRange (c.pool + BitVec.ofNat 64 256) 8 q) : PubMem X c d0 d' := by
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
  have fw : ∀ {o n v : Nat}, 8 ≤ o ∧ o + n ≤ 616 →
      WordAt d (c.fbase + BitVec.ofNat 64 o) n v → WordAt d' (c.fbase + BitVec.ofNat 64 o) n v := fun ho hw =>
    hw.of_agree fun i hi => hs _ fun hw => by
      rw [po_off] at hw
      rcases hw with hw | hw
      · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hw
        omega
      · exact hfr _ (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (by decide) (by omega))) (sub _ hw)
  refine ⟨fun q hq => hk q (h.kept q hq), fun q hq => (hs q fun hw => hq ?_).trans (h.same q hq), fun i hi hn => ?_,
    pw (by decide) h.data, pw (by decide) h.vt, pw (by decide) h.tasks, pw (by decide) h.counter,
    pw (by decide) h.exited, pw (by decide) h.lock, fw hX.flag h.flag,
    fw hX.lockO h.lockw⟩
  · exact hw.elim (fun hw => .inl (hX.slotWr hw)) fun hw => .inr (sub q hw)
  · unfold ProverX64V3Clmul.Runtime.PubOff at hn
    exact (pk i (by omega) (by omega) (by omega)).trans
      (h.pool i hi (by unfold ProverX64V3Clmul.Runtime.PubOff; exact hn))

/-- The runtime's state after the site's writes. -/
theorem rtAt (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) :
    RtAt c.rt σ d :=
  ProverX64V3Clmul.Runtime.RtAt.of_same hS.rt h.kept h.same (fun _ hq => (hS.pubW_off hX hp hq).1)
    fun l hl i hi hq => (hS.pubW_off hX hp hq).2 l hl i hi (BarFix.self _)

/-- The workers' scratches after the site's writes. -/
theorem tls (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) :
    TlsScratch σ c.T c.sc.tbs c.sc.off ls d := by
  refine ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside hS.ready.1.2.2.2.1 h.kept h.same fun i hi q hq hw => ?_
  have hc : InRegions (c.sc.regions c.T) q :=
    ⟨_, List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, List.mem_cons_self⟩, hq⟩
  rcases hw with hw | hw
  · exact hp.entry.scr q hc (hp.fr_stk (hX.inWr hw))
  · refine (hp.entry.shared.2.2.2.1 q (.inl (.inl ⟨hS.two, .inl hw⟩))).2.2.2 ?_
    rw [List.append_nil]
    exact hc

/-- The workers' array is as at the site's start. -/
theorem arr (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c)
    {q : BitVec 64} (hq : InRange c.wp (workerBytes * c.T) q) : d.get? q = m.dmem.get? q := by
  have PP := hS.pool
  refine h.far hX hp (fun hst => (hS.stack_off hp hst).1 ⟨hS.two, .inr (.inl hq)⟩) ?_
  exact ProverX64V3Clmul.Runtime.not_inRange_of_apart PP.workers (ProverX64V3Clmul.Runtime.PoolAt.bytes PP.pool).2
    (ProverX64V3Clmul.Runtime.PoolAt.array PP.pool).2 hq

/-- **From the entry to the published job** nothing was handed out and no worker started. -/
theorem since (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) :
    CallSince c.T c.pool c.wp [] c.σ c.sc.lines c.m0.dmem σ ls d := by
  refine hS.since.trans (.write h.kept (ProverX64V3Clmul.Runtime.PoolAt.array hS.pool.pool).2 (fun q hq =>
    hq.elim (fun hq => ?_) fun hq => h.arr hS hX hp hq) fun q ⟨i, h0, hi, hx⟩ => ?_)
  · obtain ⟨j, hj, rfl⟩ : ∃ j < 8, q = c.pool + BitVec.ofNat 64 poolWorkers + BitVec.ofNat 64 j :=
      ⟨_, hq, (ProverX64V3Clmul.Runtime.addr_of_sub' _ _).symm⟩
    rw [po_off]
    exact h.pool _ (by unfold poolWorkers poolBytes; omega)
      (by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega)
  · -- a worker's `WORKER_ID`: a byte of the pool's threads, off the stack, and late memory, off the pool
    rw [(hS.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
    exact h.far hX hp (hp.entry.shared.2.2.2.1 q (.inr (.inl ⟨i, hi, .inr hx⟩))).1
      (hp.entry.ready.2.2.1 hS.two q (Or.inr ⟨i, h0, hi, hx⟩)).1

/-- The words that a worker's start only reads are the entry's. -/
theorem ro (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c)
    {q : BitVec 64} (hq : ThreadRo q) : d.get? q = c.m0.dmem.get? q := by
  refine (h.far hX hp ((hS.facts hp).ro q hq).2.1 fun hin => ?_).trans (hS.ro q hq)
  exact ((hS.ready.2.2.2.1 hS.two).2.2 q hq).1 ⟨hS.two, .inl hin⟩

/-- The `call` slot of the job's vtable is the entry's. -/
theorem vtSame (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c)
    {q : BitVec 64} (hq : InRange (addrOf X.vtl + BitVec.ofNat 64 vtableCall) 8 q) :
    d.get? q = c.m0.dmem.get? q :=
  (h.far hX hp (hp.entry.vt q hq).2.2.1 fun hin => (hp.vtOff hS.two q hq).1 ⟨hS.two, .inl hin⟩).trans (hS.vt q hq)

/-- **The job is published**: its environment, vtable, task count, and the trampoline in the vtable's slot. -/
theorem jobAt (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) :
    JobAt c.pool (X.job c) d := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hs := hp.slot
  refine ⟨fun h0 => ?_, h.data, h.vt, h.tasks, hs.1.of_agree fun i hi => h.vtSame hS hX hp ?_, hs.2⟩
  · obtain ⟨e0, e1⟩ := hX.env
    have e : (c.fr X.env).toNat = c.fbase.toNat + X.env := po_add (a := c.fbase) (o := X.env) (by omega)
    have h1 : c.fr X.env = 0 := h0
    rw [h1] at e
    have : (0 : BitVec 64).toNat = 0 := rfl
    omega
  · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi

/-- The topology is as at the entry. -/
theorem topo (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) :
    TopologyAt c.T d := by
  refine ProverX64V3Clmul.Runtime.TopologyAt.of_agree hS.ready.1.1 fun i hi => ?_
  have hst : ProverX64V3Clmul.Runtime.Statics (addrOf topologyLabel + BitVec.ofNat 64 i) :=
    .inl (ProverX64V3Clmul.Runtime.inRange_add (by decide) hi)
  exact h.far hX hp (fun hq => (hS.stack_off hp hq).2.1 hst) fun hin => hS.pool.not_statics ⟨hS.two, .inl hin⟩ hst

/-- The dispatcher's `WORKER_ID` is `0`. -/
theorem cell (h : PubMem X c m.dmem d) (hS : PoolSite X c ls σ m) (hX : X.Ok) (hp : Pre X c) :
    WordAt d c.cell 8 0 := by
  refine hS.ready.1.2.2.1.of_agree fun i hi => ?_
  have hin : InRange c.cell 8 (c.cell + BitVec.ofNat 64 i) := ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  refine h.far hX hp ((hp.entry.shared.2.2.2.1 _ (.inl (.inr (.inr (.inr (.inl hin)))))).1) fun hq => ?_
  exact hS.pool.cellApart i hi ⟨hS.two, .inl hq⟩

end PubMem

end

end

#guard_axioms PubMem.jobAt

end ProverX64V3Clmul.Ntt.RowsDisp
