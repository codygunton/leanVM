module

public import ProverAsm.Runtime.OpenSite
public import ProverAsm.Runtime.QuietKit
public import ProverX64V3Clmul.Mle.FillTab.PoolLock
public import ProverX64V3Clmul.Trace.Append.Body.XRelease
public import ProverX64V3Clmul.Runtime.Publish
public import ProverAsm.Heavy

/-!
# A pool's dispatch inlined in a function, whatever its job: the site's code (x86-64)

Each dispatch that the compiler inlines has the same parts. `SiteC` names what differs: the function's code, the directives' indices, the register
that holds the pool, the frame's size and slots, the job's vtable, environment and count, and where the registers at the end come from.
`SiteC.Ok` are the checks on the code, each decided by the kernel:

- the publication, from the test of `POOL`'s `Once` word (`start`) to the store that opens the dispatch (`openI`): `pubOk`;
- the window from there to `drain`'s call (`Open.check`), with the kept registers (`finOk`);
- the wait, from `drain`'s return (`ret`) to the locks' release (`ret + out`): `Quiet.check`, `waitOk`;
- the release, to `fin`: `relOk`.

`pub_run`, `rel_run`: the publication and the release, from the values that the pool has.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Mle.FillTab (isAt retOk_of_isAt wordAt_of_bytesAt_n region_byte)
open ProverX64V3Clmul.Trace (eval_load writesIn get?_of_unwritten)
open ProverX64V3Clmul.Trace.Append.Body (XVals)

@[expose] public section

/-- Where a register at the site's end comes from: kept, the frame's word that the wait reads into it (`j`-th of `slots`), the one that the release
reads, or kept in the frame's word at `o`, which the release reads back: the publication writes it there (`sav`), or the window after it (`win`).
`wsav`: the publication writes it into the `j`-th of `slots`, at `o`, and the wait reads it back. `via`: the register `r` keeps it at `drain`'s call, and the release moves it back. -/
inductive RV where
  | kept
  | wait (j : Nat)
  | rel (o : Nat)
  | sav (o : Nat)
  | win (o : Nat)
  | wsav (o j : Nat)
  | via (r : Reg64)
deriving DecidableEq

/-- The frame's word that the release reads. -/
def RV.rels : RV → List Nat
  | .rel o => [o]
  | _ => []

/-- The frame's word that keeps the register. -/
def RV.savs : RV → List Nat
  | .sav o | .wsav o _ => [o]
  | _ => []

/-- The frame's word that keeps the register, written in the window. -/
def RV.wins : RV → List Nat
  | .win o => [o]
  | _ => []

/-- The index of the frame's word that the wait reads. -/
def RV.waits : RV → List Nat
  | .wait j | .wsav _ j => [j]
  | _ => []

/-- The frame's word that the wait reads is as the register's kind says: none of those that the publication writes, `ws`, or the one that keeps the register. -/
def RV.slotOk (slots ws : List Nat) : RV → Bool
  | .wait j => !ws.contains (slots.getD j 0)
  | .wsav o j => decide (slots.getD j 0 = o)
  | _ => true

/-- The slot that the publication writes and the wait reads. -/
def RV.wsavs : RV → List Nat
  | .wsav o _ => [o]
  | _ => []

/-- **A site's code.** `pR` holds the pool; `lk` holds the dispatch lock's address in the release, or `lslot` is the frame's slot of it, or neither;
`frW` are the frame's slots (offset, size) that the publication writes; the job's environment is at `env(%rsp)`.
`lits` are the registers that the window sets to a literal, `wrs` the frame's words that it writes, each with the register that it stores there: `pO`, which has the pool, or one that the publication leaves. These words are among `frW`.
`pO` holds the pool at the opening, where that is not yet `pR`; then `pslot` is the frame's word that the publication writes the pool to, and from which the window and the release read it.
`tkO`: the frame's word that holds the count of the tasks, where no register `tk` does. `lkW` are the registers into which the window puts the lock's address. -/
structure SiteC where
  code : List Directive
  jt : List (Nat × Nat)
  /-- The frame's bytes from RSP. -/
  N : Nat
  /-- The register of the tasks' count, and the registers of a known value at the publication. -/
  tk : Reg64
  kn : List (Reg64 × Nat)
  start : Nat
  openI : Nat
  ret : Nat
  out : Nat
  fin : Nat
  pR : Reg64
  slots : List Nat
  regs : List (Reg64 × RV)
  lk : Option Reg64
  lslot : Option Nat
  frW : List (Nat × Nat)
  vt : Label
  env : Nat
  cert : Open.Cert
  pubX : List Nat
  relX : List Nat
  lits : List (Reg64 × Nat) := []
  wrs : List (Nat × Reg64) := []
  pO : Reg64 := pR
  pslot : Option Nat := none
  tkO : Option Nat := none
  lkW : List Reg64 := []

namespace SiteC

variable (C : SiteC)

/-- The registers that the site keeps to its end. -/
def keptE : List Reg64 := C.regs.filterMap fun p ↦ if p.2 = .kept then some p.1 else none

/-- The registers that hold their value from the publication's start to `drain`'s call: those kept to the site's end, those of a known value. -/
def keptR : List Reg64 := C.keptE ++ C.kn.map (·.1)

/-- The registers that another one keeps at `drain`'s call, with that one. -/
def vias : List (Reg64 × Reg64) := C.regs.filterMap fun p ↦ match p.2 with | .via r => some (p.1, r) | _ => none

/-- The slots that the publication writes and the code after it reads. -/
def wslots : List Nat := C.pslot.toList ++ C.regs.flatMap (·.2.wsavs)

/-- The count of the tasks, in the walk of the publication. -/
def tkSym : Sym := match C.tkO with
  | none => .reg C.tk
  | some o => .load 0 o 8

/-- The count of the tasks in the state `s`, the frame at `F`. -/
def tkVal (s : MachineData) (F : BitVec 64) : BitVec 64 := match C.tkO with
  | none => reg s C.tk
  | some o => BitVec.ofNat 64 (wordOf s.dmem (F + BitVec.ofNat 64 o) 8)

/-- The registers of a known value at `drain`'s call. -/
def known : List (Reg64 × Nat) := C.kn ++ C.lits

/-- The registers, besides the pool's, that the site keeps from the publication's end to `drain`'s call. -/
def keep : List Reg64 := C.lk.toList ++ C.keptR

/-- The register `r`'s variable at the opening. -/
def regVar (r : Reg64) : Nat := 20 + allRegs.idxOf r

/-- The value that the window stores from the register `r`, over the opening's variables: the pool from `pO`. -/
def winSym (r : Reg64) : Sym := if r = C.pO then .var 1 else .var (regVar r)

/-- This value, from the state `s` before the publication. -/
def winV (pool : BitVec 64) (s : MachineData) (r : Reg64) : BitVec 64 := if r = C.pO then pool else reg s r

/-- The frame's words that hold the pool at the end of the wait. -/
def poolWs : List Nat := C.pslot.toList ++ C.wrs.filterMap fun p ↦ if p.2 = C.pO then some p.1 else none

def hd : Open.St := Open.cutOf C.cert C.code 60 C.openI (Open.openSt C.pO C.pslot.toList C.cert)
def fins : Open.Vals := Open.finalsOf C.cert C.code 60 (C.wrs.map fun p ↦ (p.1, C.winSym p.2)) C.hd
def wcode : List Directive := (C.code.drop C.ret).take (C.out + 1)
def table : List (Nat × Quiet.AS) := Quiet.table C.pR C.slots C.wcode C.out (Quiet.start C.known)

/-! ## The publication -/

/-- At the publication's start: region 0 the frame's `N` bytes, region 1 the `Pool` (`POOL`'s word), region 2 `POOL`, region 3
`GLOBAL_PANIC_COUNT`. -/
def pubS : SState := initRo [2, 3] [C.N, 640, 12, 8] [(.rsp, .ptr 0 0)] [(poolLabel, 2), (globalPanicCountLabel, 3)] [] [(.load 2 0 8, 1, 0)]

/-- The panic count, doubled. -/
abbrev dblU : Sym := .bin .shl .W64 (.load 3 0 8) (.lit 1)

/-- The dispatch lock's address. -/
abbrev lockU : Sym := .bin .add .W64 (.load 2 0 8) (.lit 536)

/-- The other exits' tests: `POOL` not set up, a panicking thread, the lock poisoned, the lock contended. -/
abbrev pubBad : List (SBool × Bool) :=
  [(.not (.cmp .eq .W32 (.bin .and .W32 (.load 2 8 4) (.load 2 8 4)) (.lit 0)), true),
    (.not (.cmp .eq .W64 (.bin .and .W64 dblU dblU) (.lit 0)), true),
    (.not (.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 540 1)) (.un (.zext .W8) .W32 (.load 1 540 1))) (.lit 0)), true),
    (.cmp .eq .W32 (.lit 0) (.load 1 536 4), false)]

/-- The pool's bytes that the publication writes. -/
def pubW : List (Nat × Nat) := [(128, 8), (384, 8), (512, 24), (536, 4)]

/-- A write is in the ranges `l`. -/
def inW (l : List (Nat × Nat)) (w : Write) : Bool := l.any fun s ↦ decide (s.1 ≤ w.off ∧ w.off + w.n ≤ s.1 + s.2)

/-- **A leaf of the publication's walk**: the opening with its writes, or an exit whose test is one of `pubBad`. -/
def pubLeaf (lf : Leaf) : Bool :=
  isAt lf.stop && ((decide (lf.stop = .at C.openI) && lf.S.reg .rsp == some (.ptr 0 0) && lf.S.reg C.pO == some (.load 2 0 8) &&
    (C.pslot.toList.all (fun o ↦ wroteAt 0 o 8 (.load 2 0 8) lf.S.mem && decide (o + 8 ≤ C.N)) && C.vias.all (fun p ↦ lf.S.reg p.1 == some (.reg p.1)) &&
      C.tkO.toList.all fun o ↦ decide (o + 8 ≤ C.N)) &&
    C.keptR.all (fun r ↦ lf.S.reg r == some (.reg r)) && C.wrs.all (fun p ↦ decide (p.2 = C.pO) || lf.S.reg p.2 == some (.reg p.2)) &&
    C.lk.toList.all (fun r ↦ lf.S.reg r == some lockU) &&
    lf.S.mem.all (fun w ↦ (w.r == 1 && inW pubW w) || (w.r == 0 && inW C.frW w)) && writesIn [0, 1] lf.S &&
    wroteAt 1 128 8 (.lit 0) lf.S.mem && wroteAt 1 384 8 (.lit 0) lf.S.mem && wroteAt 1 512 8 (.ptr 0 C.env) lf.S.mem &&
    wroteAt 1 520 8 (.label C.vt) lf.S.mem && wroteAt 1 528 8 C.tkSym lf.S.mem && wroteAt 1 536 4 (.lit 1) lf.S.mem &&
    C.lslot.toList.all (fun o ↦ wroteAt 0 o 8 lockU lf.S.mem && decide (o + 8 ≤ C.N)) &&
    C.regs.all fun p ↦ p.2.savs.all fun o ↦ wroteAt 0 o 8 (.reg p.1) lf.S.mem && decide (o + 8 ≤ C.N)) ||
    pubBad.any fun c ↦ lf.conds.contains c)

def pubOk : Bool :=
  match run C.code C.jt (C.openI :: C.pubX) C.start C.pubS with
  | some lv => lv.all C.pubLeaf
  | none => false

/-! ## The window and the wait -/

/-- The certificate knows the register at `drain`'s call. -/
def isCallee (r : Reg64) : Bool := Open.callee.any fun x ↦ decide (x = r)

def finOk : Bool :=
  isCallee C.pR && C.fins.regs.lookup C.pR == some (.var 1) &&
    (C.keep.all (fun r ↦ isCallee r && C.fins.regs.lookup r == some (.var (regVar r))) &&
      C.vias.all fun p ↦ isCallee p.2 && C.fins.regs.lookup p.2 == some (.var (regVar p.1))) &&
    C.lits.all (fun x ↦ isCallee x.1 && C.fins.regs.lookup x.1 == some (.lit x.2)) && ((C.regs.all fun p ↦ match p.2 with | .win _ => decide (p.1 ≠ C.pO) | _ => true) && C.wrs.all fun p ↦ C.fins.slots.lookup p.1 == some (C.winSym p.2))

/-- What the code after the wait uses, as at the call. -/
def waitRegs : List (Reg64 × Quiet.AV) :=
  (.rsp, .ini .rsp 0) :: (C.pR, .ini C.pR 0) :: ((C.lk.toList ++ C.keptE ++ C.vias.map (·.2)).map (fun r ↦ (r, .ini r 0)) ++
    (C.regs.filterMap (fun p ↦ match p.2 with | .wait j | .wsav _ j => some (p.1, .slot j) | _ => none) ++ C.lkW.map fun r ↦ (r, .ini C.pR 536)))

def waitOk : Bool :=
  C.table.all fun x ↦ decide (x.1 ≤ C.out) && (decide (x.1 ≠ C.out) || (decide (x.2.ph = .waited) &&
    C.waitRegs.all fun y ↦ decide (Quiet.getR x.2.regs y.1 = some y.2)))

/-! ## The release -/

/-- At the wait's end: region 0 the frame's `N` bytes, region 1 the `Pool`, region 2 `GLOBAL_PANIC_COUNT`. -/
def relS : SState := initRo [2] [C.N, 640, 8] ((.rsp, .ptr 0 0) :: (C.pR, .ptr 1 0) :: (C.lk.toList ++ C.lkW).map (·, .ptr 1 536))
  [(globalPanicCountLabel, 2)] [] (C.lslot.toList.map (fun o ↦ (.load 0 o 8, 1, 536)) ++ C.poolWs.map fun o ↦ (.load 0 o 8, 1, 0))

abbrev gpcU : SBool := .not (.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 2 0 8) (.lit 1)) (.bin .shl .W64 (.load 2 0 8) (.lit 1))) (.lit 0))
abbrev ppU : SBool := .not (.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 1 548 1)) (.un (.zext .W8) .W32 (.load 1 548 1))) (.lit 0))
abbrev plU : SBool := .cmp .eq .W32 (.lit 0) (.load 1 544 4)
abbrev l2U : SBool := .cmp .eq .W32 (.load 1 536 4) (.lit 2)
abbrev npU : SBool := .cmp .eq .W64 (.bin .and .W64 (.load 1 552 8) (.load 1 552 8)) (.lit 0)

/-- The other exits' tests: a panicking thread, the mutex poisoned, the mutex contended, a waiter on the dispatch lock, a payload. -/
abbrev relBad : List (SBool × Bool) := [(gpcU, true), (ppU, true), (plU, false), (l2U, true), (npU.not, true), (npU, false)]

/-- **A leaf of the release's walk**: the end with the release's writes, or an exit whose test is one of `relBad`. -/
def relLeaf (lf : Leaf) : Bool :=
  isAt lf.stop && ((decide (lf.stop = .at C.fin) && lf.S.reg .rsp == some (.ptr 0 0) &&
    C.regs.all (fun p ↦ match p.2 with
      | .rel o | .sav o | .win o => lf.S.reg p.1 == some (.load 0 o 8) && decide (o + 8 ≤ C.N)
      | .via r => lf.S.reg p.1 == some (.reg r)
      | _ => lf.S.reg p.1 == some (.reg p.1)) &&
    lf.S.mem.all (fun w ↦ w.r == 1 && inW [(536, 4), (544, 4), (552, 8)] w) && writesIn [1] lf.S &&
    wroteAt 1 536 4 (.lit 0) lf.S.mem && wroteAt 1 544 4 (.lit 0) lf.S.mem && wroteAt 1 552 8 (.lit 0) lf.S.mem) ||
    relBad.any fun c ↦ lf.conds.contains c)

def relOk : Bool :=
  match run C.code C.jt (C.fin :: C.relX) (C.ret + C.out) C.relS with
  | some lv => lv.all C.relLeaf
  | none => false

/-- **The checks on the site's code.** -/
structure Ok : Prop where
  pub : C.pubOk = true
  opn : Open.check C.cert C.fins C.code C.hd 60 C.openI (Open.openSt C.pO C.pslot.toList C.cert) = true
  fixed : C.fins.fixed C.cert = true
  fin : C.finOk = true
  chk : Quiet.check C.pR C.slots C.wcode C.out (Quiet.start C.known) = true
  wait : C.waitOk = true
  last : Quiet.isInstr C.wcode[C.out - 1]? = true
  rel : C.relOk = true
  cert : C.cert.wr = C.wrs.map (·.1) ∧ C.cert.call + 1 = C.ret ∧ C.pR ≠ .rsp ∧ (∀ x ∈ C.wrs, (x.1, 8) ∈ C.frW) ∧
    (∀ x ∈ C.wrs, ∀ y ∈ C.wrs, x.1 ≠ y.1 → x.1 + 8 ≤ y.1 ∨ y.1 + 8 ≤ x.1) ∧ (∀ p ∈ C.regs, ∀ o ∈ p.2.wins, (C.wrs.any fun x ↦ decide (x.1 = o) && decide (x.2 = p.1)) = true) ∧
    ∀ o ∈ C.lslot.toList ++ C.regs.flatMap (·.2.savs) ++ C.slots, ∀ x ∈ C.wrs, x.1 + 8 ≤ o ∨ o + 8 ≤ x.1
  rd : ((∀ o ∈ C.cert.rd, o ∈ C.slots) ∧ ∀ o ∈ C.pslot.toList, o ∈ C.slots) ∧ ∀ o ∈ C.cert.rd, ∀ o' ∈ C.cert.rd, o ≠ o' → o + 8 ≤ o' ∨ o' + 8 ≤ o
  slots : ∀ o ∈ C.slots, o + 8 ≤ C.N
  frW : ∀ s ∈ C.frW, s.1 + s.2 ≤ C.N ∧ ∀ o ∈ C.slots, o ∈ C.wslots ∨ s.1 + s.2 ≤ o ∨ o + 8 ≤ s.1
  relW : ∀ p ∈ C.regs, ∀ o ∈ p.2.rels, o + 8 ≤ C.N ∧ ∀ s ∈ C.frW, s.1 + s.2 ≤ o ∨ o + 8 ≤ s.1
  env : C.env < C.N
  pos : 8 ≤ C.N
  size : C.N ≤ 2 ^ 32
  waits : ∀ p ∈ C.regs, (∀ j ∈ p.2.waits, j < C.slots.length) ∧ p.2.slotOk C.slots C.wslots = true
  lslot : ∀ o ∈ C.lslot.toList, o + 8 ≤ C.N

end SiteC

end

public section

theorem findWrite_none {r i : Nat} : ∀ {ws : List Write}, (∀ w ∈ ws, w.r = r → ¬ (w.off ≤ i ∧ i < w.off + w.n)) → findWrite r i ws = none
  | [], _ => rfl
  | w :: ws, h => by
    unfold findWrite
    rw [ite_eq_right_of_eq_false _ _ (eq_false fun hx ↦ h w List.mem_cons_self hx.1 hx.2)]
    exact findWrite_none fun w hw ↦ h w (List.mem_cons_of_mem _ hw)

theorem inRange_eq {a p : BitVec 64} {n : Nat} (h : InRange a n p) : ∃ i, i < n ∧ p = a + BitVec.ofNat 64 i :=
  ⟨(p - a).toNat, h, (BarFix.at_off a p).symm⟩

theorem inW_spec {l : List (Nat × Nat)} {w : Write} (h : SiteC.inW l w = true) : ∃ s ∈ l, s.1 ≤ w.off ∧ w.off + w.n ≤ s.1 + s.2 := by
  obtain ⟨s, hs, hx⟩ := List.any_eq_true.1 h
  exact ⟨s, hs, of_decide_eq_true hx⟩

variable {C : SiteC}

theorem keep_or {r : Reg64} : r ∈ C.keep ↔ r ∈ C.lk.toList ∨ r ∈ C.keptR := List.mem_append

theorem keptE_of {r : Reg64} (h : (r, RV.kept) ∈ C.regs) : r ∈ C.keptE := List.mem_filterMap.2 ⟨(r, .kept), h, rfl⟩

theorem keptR_of {r : Reg64} (h : r ∈ C.keptE) : r ∈ C.keptR := List.mem_append_left _ h

theorem keptR_kn {x : Reg64 × Nat} (h : x ∈ C.kn) : x.1 ∈ C.keptR := List.mem_append_right _ (List.mem_map_of_mem h)

/-- **What the publication leaves** at the opening, from the state `s0` at its start: the pool at `pool`, the frame at `F`. -/
structure PubEnd [Host] (C : SiteC) (k : Nat) (pool F : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.openI)
  rsp : rspOf st.data = F
  pR : reg st.data C.pO = pool
  /-- The frame's word of the pool. -/
  pslot : ∀ o ∈ C.pslot.toList, o + 8 ≤ C.N ∧ WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 pool.toNat
  vias : ∀ p ∈ C.vias, reg st.data p.1 = reg s0 p.1
  lk : ∀ r ∈ C.lk.toList, reg st.data r = pool + BitVec.ofNat 64 536
  kept' : ∀ r ∈ C.keptR, reg st.data r = reg s0 r
  wrs : ∀ p ∈ C.wrs, reg st.data p.2 = C.winV pool s0 p.2
  df : st.data.df = false
  kept : Kept s0.dmem st.data.dmem
  off : ∀ q, ¬ InRange pool 640 q → (∀ s ∈ C.frW, ¬ InRange (F + BitVec.ofNat 64 s.1) s.2 q) → st.data.dmem.get? q = s0.dmem.get? q
  words : ∀ i < 640, ¬ (128 ≤ i ∧ i < 136 ∨ 384 ≤ i ∧ i < 392 ∨ 512 ≤ i ∧ i < 540) →
    st.data.dmem.get? (pool + BitVec.ofNat 64 i) = s0.dmem.get? (pool + BitVec.ofNat 64 i)
  counter : WordAt st.data.dmem (pool + BitVec.ofNat 64 128) 8 0
  exited : WordAt st.data.dmem (pool + BitVec.ofNat 64 384) 8 0
  data : WordAt st.data.dmem (pool + BitVec.ofNat 64 512) 8 (F + BitVec.ofNat 64 C.env).toNat
  vtable : WordAt st.data.dmem (pool + BitVec.ofNat 64 520) 8 (addrOf C.vt).toNat
  tasks : WordAt st.data.dmem (pool + BitVec.ofNat 64 528) 8 (C.tkVal s0 F).toNat
  lock : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 1
  guard : ∀ o ∈ C.lslot.toList, WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 (pool + BitVec.ofNat 64 536).toNat
  savs : ∀ p ∈ C.regs, ∀ o ∈ p.2.savs, o + 8 ≤ C.N ∧ WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 (reg s0 p.1).toNat

section
variable [Host] {k : Nat} {pool F : BitVec 64}

/-- **The publication**, with the pool between two dispatches. -/
theorem pub_run (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + C.start)) (hrsp : rspOf st.data = F)
    (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem F C.N) (hfn : NoWrap F C.N) (hpm : Mapped st.data.dmem pool 640) (hpn : NoWrap pool 640)
    (hsm : Mapped st.data.dmem (addrOf poolLabel) 12) (hsn : NoWrap (addrOf poolLabel) 12) (hgn : NoWrap (addrOf globalPanicCountLabel) 8)
    (h01 : Apart F C.N pool 640) (h02 : Apart F C.N (addrOf poolLabel) 12) (h03 : Apart F C.N (addrOf globalPanicCountLabel) 8)
    (h12 : Apart pool 640 (addrOf poolLabel) 12) (h13 : Apart pool 640 (addrOf globalPanicCountLabel) 8)
    (hw : WordAt st.data.dmem (addrOf poolLabel) 8 pool.toNat) (ho : WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0)
    (hg : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0) (hl : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 5 0) :
    Eventually (step1 Host.exe) (PubEnd C k pool F st.data) st := by
  let env : Env := { Env.ofMachine st.data [(F, C.N), (pool, 640), (addrOf poolLabel, 12), (addrOf globalPanicCountLabel, 8)] with
    roRegions := [2, 3] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨hpm, hpn⟩, ⟨hsm, hsn⟩, ⟨hg.1, hgn⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 4 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 4 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact h01
      · exact h02
      · exact h03
    · rcases (show r' = 0 ∨ r' = 2 ∨ r' = 3 by omega) with rfl | rfl | rfl <;> cases h2
      · exact ProverX64V3Clmul.Trace.apart_symm h01
      · exact h12
      · exact h13
  have hz : ∀ i < 5, st.data.dmem.get? (pool + BitVec.ofNat 64 536 + BitVec.ofNat 64 i) = some 0 := wordAt_zero_iff.mp hl
  have hL20 : env.load 2 0 8 = pool := by
    rw [eval_load (show WordAt env.mem0 (env.base 2 + BitVec.ofNat 64 0) 8 _ by rw [BitVec.add_zero]; exact hw), BitVec.ofNat_toNat,
      BitVec.setWidth_eq]
  have hL28 : env.load 2 8 4 = BitVec.ofNat 64 0 := eval_load ho
  have hL30 : env.load 3 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0; rw [BitVec.add_zero]; exact hg)
  have hL536 : env.load 1 536 4 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 0 from wordAt_zero_iff.mpr fun i hi ↦ hz i (by omega))
  have hL540 : env.load 1 540 1 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 540) 1 0 from wordAt_zero_iff.mpr fun i hi ↦ by
      have := hz (4 + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
      rwa [show 540 + i = 536 + (4 + i) by omega])
  have hm : Match env C.pubS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, rfl, trivial⟩ ⟨?_, trivial⟩ ⟨rfl, rfl, trivial⟩ trivial ⟨?_, trivial⟩
    · show reg st.data .rsp = F + BitVec.ofInt 64 0
      rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
      exact hrsp
    · show env.load 2 0 8 = pool + BitVec.ofInt 64 0
      rw [hL20, ProverX64V3Clmul.Trace.add_ofInt_zero]
  have bad : ∀ c ∈ SiteC.pubBad, c.1.eval env ≠ c.2 := by
    intro c hc
    simp only [SiteC.pubBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl
    · simp only [SBool.eval, Sym.eval, hL28]; decide
    · simp only [SBool.eval, Sym.eval, hL30]; decide
    · simp only [SBool.eval, Sym.eval, hL540]; decide
    · simp only [SBool.eval, Sym.eval, hL536]; decide
  have hlock : SiteC.lockU.eval env = pool + BitVec.ofNat 64 536 := by
    show BinOp.apply .add .W64 (env.load 2 0 8) (BitVec.ofNat 64 536) = _
    rw [hL20]
    simp only [BinOp.apply, low_W64, ext_W64]
  have hok := hC.pub
  unfold SiteC.pubOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall := List.all_eq_true.mp hok
  have hisAt : ∀ lf ∈ lv, isAt lf.stop = true := fun lf hlf ↦ (Bool.and_eq_true_iff.mp (hall lf hlf)).1
  refine walk_cases hp hrun hwf (fun lf hlf ↦ retOk_of_isAt (hisAt lf hlf)) hpc hm fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  have hlf' := (Bool.and_eq_true_iff.mp (hall lf hlf)).2
  rcases Bool.or_eq_true_iff.mp hlf' with hx | hx
  swap
  · obtain ⟨c, hc, hcin⟩ := List.any_eq_true.1 hx
    exact absurd (mem_of_allOf hcs6 (List.contains_iff_mem.1 hcin)) (bad c hc)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hst6, hsp6⟩, hpR6⟩, ⟨⟨hps6, hvi6⟩, -⟩⟩, hkp6⟩, hwr6⟩, hlk6⟩, hmem6⟩, hwi6⟩, w128⟩, w384⟩, w512⟩, w520⟩, w528⟩, w536⟩, wl⟩, ws⟩ := hx
  rw [hst6] at hpc6
  have hb0 : env.regions[0]? = some (F, C.N) := rfl
  have hb1 : env.regions[1]? = some (pool, 640) := rfl
  have hmem6 := List.all_eq_true.mp hmem6
  have hw6 : ∀ {r c n sz : Nat} {b x : BitVec 64} {v : Sym}, env.regions[r]? = some (b, sz) → c + n ≤ sz → wroteAt r c n v lf.S.mem = true →
      v.eval env = x → x.toNat < 256 ^ n → WordAt st6.data.dmem (b + BitVec.ofNat 64 c) n x.toNat := fun hb ho hw hv hx ↦ by
    subst hv
    exact wordAt_of_bytesAt_n (hm6.bytesAt_write hb ho (wroteAt_get hw)) hx
  have e8 : ∀ x : BitVec 64, x.toNat < 256 ^ 8 := fun x ↦ x.isLt
  have htk : C.tkSym.eval env = C.tkVal st.data F := by
    unfold SiteC.tkSym SiteC.tkVal
    cases C.tkO with
    | none => rfl
    | some o => exact ProverX64V3Clmul.Trace.load_eq_wordOf' env 0 o 8
  refine .done _ ⟨hpc6, ?_, (hm6.regs _ _ hpR6).trans hL20, fun o ho ↦ ?_, fun p hp ↦ hm6.regs _ _ (beq_iff_eq.1 (List.all_eq_true.mp hvi6 p hp)), fun r hr ↦ ?_, fun r hr ↦ ?_,
    fun p hp ↦ ?_, hm6.df.trans hdf, hm6.kept_ro hwf, fun q hq hfr ↦ ?_,
    fun i hi hn ↦ ?_, hw6 (x := 0#64) (v := .lit 0) hb1 (by decide) w128 rfl (by decide),
    hw6 (x := 0#64) (v := .lit 0) hb1 (by decide) w384 rfl (by decide),
    hw6 (v := .ptr 0 C.env) hb1 (by decide) w512 ?_ (e8 _),
    hw6 (v := .label C.vt) hb1 (by decide) w520 rfl (e8 _),
    hw6 hb1 (by decide) w528 htk (e8 _),
    hw6 (x := 1#64) (v := .lit 1) hb1 (by decide) w536 rfl (by decide), fun o ho ↦ ?_, fun p hp o ho ↦ ?_⟩
  · refine (hm6.regs _ _ hsp6).trans ?_
    show F + BitVec.ofInt 64 0 = F
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  · have := List.all_eq_true.mp hps6 o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2, hw6 hb0 this.2 this.1 hL20 (e8 _)⟩
  · exact (hm6.regs _ _ (beq_iff_eq.1 (List.all_eq_true.mp hlk6 r hr))).trans hlock
  · exact hm6.regs _ _ (beq_iff_eq.1 (List.all_eq_true.mp hkp6 r hr))
  · unfold SiteC.winV
    split
    · rename_i e
      rw [e]
      exact (hm6.regs _ _ hpR6).trans hL20
    · rename_i e
      exact hm6.regs _ _ (beq_iff_eq.1 ((Bool.or_eq_true_iff.1 (List.all_eq_true.mp hwr6 p hp)).resolve_left fun h ↦ e (of_decide_eq_true h)))
  · by_cases hf : InRange F C.N q
    · obtain ⟨i, hi, rfl⟩ := inRange_eq hf
      refine region_byte hm6 hb0 hi (findWrite_none fun w hw hr hin ↦ ?_)
      have := hmem6 w hw
      simp only [hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
      rcases this with ⟨h0, -⟩ | ⟨-, h0⟩
      · cases h0
      · obtain ⟨s, hs, h1, h2⟩ := inW_spec h0
        refine hfr s hs ?_
        rw [show i = s.1 + (i - s.1) by omega, ← add_ofNat_add]
        exact inRange_ofLt (by omega)
    · exact get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ by
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl
        · rw [hb0] at hb; cases hb; exact hf hin
        · rw [hb1] at hb; cases hb; exact hq hin
  · refine region_byte hm6 hb1 hi (findWrite_none fun w hw hr hin ↦ ?_)
    have := hmem6 w hw
    simp only [hr, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at this
    rcases this with ⟨-, h0⟩ | ⟨h0, -⟩
    · obtain ⟨s, hs, h1, h2⟩ := inW_spec h0
      simp only [SiteC.pubW, List.mem_cons, List.not_mem_nil, or_false] at hs
      rcases hs with rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> omega
    · cases h0
  · show F + BitVec.ofInt 64 (C.env : Int) = _
    rw [BitVec.ofInt_natCast]
  · have := List.all_eq_true.mp wl o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact hw6 hb0 this.2 this.1 hlock (e8 _)
  · have := List.all_eq_true.mp (List.all_eq_true.mp ws p hp) o ho
    simp only [Bool.and_eq_true, decide_eq_true_eq] at this
    exact ⟨this.2, hw6 (v := .reg p.1) hb0 this.2 this.1 rfl (e8 _)⟩

/-- **What the release leaves** at the site's end, from the state `s0` at the wait's end. -/
structure RelEnd (C : SiteC) (k : Nat) (pool F : BitVec 64) (s0 : MachineData) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = F
  regs : ∀ p ∈ C.regs, reg st.data p.1 = match p.2 with
    | .rel o | .sav o | .win o => BitVec.ofNat 64 (wordOf s0.dmem (F + BitVec.ofNat 64 o) 8)
    | .via r => reg s0 r
    | _ => reg s0 p.1
  df : st.data.df = false
  kept : Kept s0.dmem st.data.dmem
  off : ∀ q, ¬ InRange pool 640 q → st.data.dmem.get? q = s0.dmem.get? q
  words : ∀ i < 640, ¬ (536 ≤ i ∧ i < 540 ∨ 544 ≤ i ∧ i < 548 ∨ 552 ≤ i ∧ i < 560) →
    st.data.dmem.get? (pool + BitVec.ofNat 64 i) = s0.dmem.get? (pool + BitVec.ofNat 64 i)
  lock : WordAt st.data.dmem (pool + BitVec.ofNat 64 536) 4 0
  mutex : WordAt st.data.dmem (pool + BitVec.ofNat 64 544) 4 0
  payload : WordAt st.data.dmem (pool + BitVec.ofNat 64 552) 8 0

/-- **The release**, with the values that the wait leaves. -/
theorem rel_run (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {st : MachineState} (hpc : st.pc = Host.addrOf (k + (C.ret + C.out))) (hrsp : rspOf st.data = F)
    (hpR : reg st.data C.pR = pool) (hlkR : ∀ r ∈ C.lk.toList ++ C.lkW, reg st.data r = pool + BitVec.ofNat 64 536) (hdf : st.data.df = false)
    (hfm : Mapped st.data.dmem F C.N) (hfn : NoWrap F C.N) (hpm : Mapped st.data.dmem pool 640) (hpn : NoWrap pool 640)
    (hgn : NoWrap (addrOf globalPanicCountLabel) 8) (h01 : Apart F C.N pool 640) (h02 : Apart F C.N (addrOf globalPanicCountLabel) 8)
    (h12 : Apart pool 640 (addrOf globalPanicCountLabel) 8)
    (hlk : ∀ o ∈ C.lslot.toList, WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 (pool + BitVec.ofNat 64 536).toNat)
    (hps : ∀ o ∈ C.poolWs, WordAt st.data.dmem (F + BitVec.ofNat 64 o) 8 pool.toNat) (hv : XVals pool st.data.dmem) :
    Eventually (step1 Host.exe) (RelEnd C k pool F st.data) st := by
  let env : Env := { Env.ofMachine st.data [(F, C.N), (pool, 640), (addrOf globalPanicCountLabel, 8)] with roRegions := [2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hfm, hfn⟩, ⟨hpm, hpn⟩, ⟨hv.gpc.1, hgn⟩, trivial⟩ ?_
    intro r r' b b' n n' hr hne h1 h2
    have hr3 : r < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr01 : r = 0 ∨ r = 1 := by
      simp only [env, List.mem_cons, List.not_mem_nil, or_false] at hr
      omega
    rcases hr01 with rfl | rfl <;> cases h1
    · rcases (show r' = 1 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact h01
      · exact h02
    · rcases (show r' = 0 ∨ r' = 2 by omega) with rfl | rfl <;> cases h2
      · exact ProverX64V3Clmul.Trace.apart_symm h01
      · exact h12
  have hLg : env.load 2 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [BitVec.add_zero]; exact hv.gpc)
  have hz : ∀ i < 5, st.data.dmem.get? (pool + BitVec.ofNat 64 544 + BitVec.ofNat 64 i) = some 0 := wordAt_zero_iff.mp hv.mutex
  have hL544 : env.load 1 544 4 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 544) 4 0 from wordAt_zero_iff.mpr fun i hi ↦ hz i (by omega))
  have hL548 : env.load 1 548 1 = BitVec.ofNat 64 0 :=
    eval_load (show WordAt st.data.dmem (pool + BitVec.ofNat 64 548) 1 0 from wordAt_zero_iff.mpr fun i hi ↦ by
      have := hz (4 + i) (by omega)
      rw [BitVec.add_assoc, ← BitVec.ofNat_add] at this ⊢
      rwa [show 548 + i = 544 + (4 + i) by omega])
  have hL536 : env.load 1 536 4 = BitVec.ofNat 64 1 := eval_load hv.lock
  have hL552 : env.load 1 552 8 = BitVec.ofNat 64 0 := eval_load hv.payload
  have hm : Match env C.relS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ (Cfg.allOf_of_forall fun p hp ↦ ?_) ⟨rfl, trivial⟩ trivial (Cfg.allOf_of_forall fun p hp ↦ ?_)
    · rcases List.mem_cons.1 hp with rfl | hp
      · show reg st.data .rsp = F + BitVec.ofInt 64 0
        rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
        exact hrsp
      rcases List.mem_cons.1 hp with rfl | hp
      · show reg st.data C.pR = pool + BitVec.ofInt 64 0
        rw [hpR, ProverX64V3Clmul.Trace.add_ofInt_zero]
      · obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hp
        exact hlkR r hr
    · rcases List.mem_append.1 hp with hp | hp
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
        show env.load 0 o 8 = pool + BitVec.ofInt 64 536
        rw [eval_load (show WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 o) 8 _ from hlk o ho), BitVec.ofNat_toNat, BitVec.setWidth_eq]
        rfl
      · obtain ⟨o, ho, rfl⟩ := List.mem_map.1 hp
        show env.load 0 o 8 = pool + BitVec.ofInt 64 0
        rw [eval_load (show WordAt env.mem0 (env.base 0 + BitVec.ofNat 64 o) 8 _ from hps o ho), BitVec.ofNat_toNat, BitVec.setWidth_eq,
          ProverX64V3Clmul.Trace.add_ofInt_zero]
  have bad : ∀ c ∈ SiteC.relBad, c.1.eval env ≠ c.2 := by
    intro c hc
    simp only [SiteC.relBad, List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl | rfl | rfl | rfl | rfl
    · simp only [SBool.eval, Sym.eval, hLg]; decide
    · simp only [SBool.eval, Sym.eval, hL548]; decide
    · simp only [SBool.eval, Sym.eval, hL544]; decide
    · simp only [SBool.eval, Sym.eval, hL536]; decide
    · simp only [SBool.eval, Sym.eval, hL552]; decide
    · simp only [SBool.eval, Sym.eval, hL552]; decide
  have hok := hC.rel
  unfold SiteC.relOk at hok
  split at hok
  swap
  · cases hok
  rename_i lv hrun
  have hall := List.all_eq_true.mp hok
  have hisAt : ∀ lf ∈ lv, isAt lf.stop = true := fun lf hlf ↦ (Bool.and_eq_true_iff.mp (hall lf hlf)).1
  refine walk_cases hp hrun hwf (fun lf hlf ↦ retOk_of_isAt (hisAt lf hlf)) hpc hm fun lf hlf st6 h6 ↦ ?_
  obtain ⟨hm6, hcs6, hpc6⟩ := h6
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall lf hlf)).2 with hx | hx
  swap
  · obtain ⟨c, hc, hcin⟩ := List.any_eq_true.1 hx
    exact absurd (mem_of_allOf hcs6 (List.contains_iff_mem.1 hcin)) (bad c hc)
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hx
  obtain ⟨⟨⟨⟨⟨⟨⟨hst6, hsp6⟩, hrg6⟩, hmem6⟩, hwi6⟩, w536⟩, w544⟩, w552⟩ := hx
  rw [hst6] at hpc6
  have hmem6 := List.all_eq_true.mp hmem6
  have hb1 : env.regions[1]? = some (pool, 640) := rfl
  have hw6 : ∀ {c n : Nat}, c + n ≤ 640 → n ≤ 8 → wroteAt 1 c n (.lit 0) lf.S.mem = true →
      WordAt st6.data.dmem (pool + BitVec.ofNat 64 c) n 0 := fun ho hn hw ↦
    wordAt_of_bytesAt_n (x := BitVec.ofNat 64 0) (n := _) (hm6.bytesAt_write hb1 ho (v := .lit 0) (wroteAt_get hw)) (Nat.pow_pos (by decide))
  refine .done _ ⟨hpc6, ?_, fun p hp ↦ ?_, hm6.df.trans hdf, hm6.kept_ro hwf, fun q hq ↦ ?_,
    fun i hi hn ↦ ?_, hw6 (by decide) (by decide) w536, hw6 (by decide) (by decide) w544, hw6 (by decide) (by decide) w552⟩
  · refine (hm6.regs _ _ hsp6).trans ?_
    show F + BitVec.ofInt 64 0 = F
    rw [ProverX64V3Clmul.Trace.add_ofInt_zero]
  · have hx := List.all_eq_true.mp hrg6 p hp
    cases hv : p.2 with
    | rel o =>
      simp only [hv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      exact (hm6.regs _ _ hx.1).trans (ProverX64V3Clmul.Trace.load_eq_wordOf' env 0 o 8)
    | sav o =>
      simp only [hv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      exact (hm6.regs _ _ hx.1).trans (ProverX64V3Clmul.Trace.load_eq_wordOf' env 0 o 8)
    | win o =>
      simp only [hv, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hx
      exact (hm6.regs _ _ hx.1).trans (ProverX64V3Clmul.Trace.load_eq_wordOf' env 0 o 8)
    | kept =>
      simp only [hv, beq_iff_eq] at hx
      exact hm6.regs _ _ hx
    | wait j =>
      simp only [hv, beq_iff_eq] at hx
      exact hm6.regs _ _ hx
    | wsav o j =>
      simp only [hv, beq_iff_eq] at hx
      exact hm6.regs _ _ hx
    | via r =>
      simp only [hv, beq_iff_eq] at hx
      exact hm6.regs _ _ hx
  · exact get?_of_unwritten hm6 hwf hwi6 fun r hr b sz hb hin ↦ by
      rw [List.mem_singleton] at hr; subst hr; rw [hb1] at hb; cases hb; exact hq hin
  · refine region_byte hm6 hb1 hi (findWrite_none fun w hw hr hin ↦ ?_)
    have := hmem6 w hw
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    obtain ⟨s, hs, h1, h2⟩ := inW_spec this.2
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl <;> simp only at h1 h2 <;> omega

end

end

#guard_axioms ProverAsm.Runtime.X64.DispSite.pub_run
#guard_axioms ProverAsm.Runtime.X64.DispSite.rel_run

end ProverAsm.Runtime.X64.DispSite
