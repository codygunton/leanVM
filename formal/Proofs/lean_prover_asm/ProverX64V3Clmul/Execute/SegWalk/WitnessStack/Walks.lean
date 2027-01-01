module

public import ProverX64V3Clmul.Execute.SegWalk.HintCert
public import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Cuts
public meta import ProverX64V3Clmul.Execute.SegWalk.WitnessStack.Cuts
public meta import Bridge.ProverX64V3Clmul.Code.Execute.SegmentsSegment
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public import Elf.X64.Sym.Cfg.Call2
public meta import Elf.X64.Sym.Cfg.Call2
public import ProverX64V3Clmul.Execute.SegWalk.PutKit.Run
public import ProverX64V3Clmul.Execute.SegWalk.ErrStep
public import ProverX64V3Clmul.Execute.SegWalk.Streams

/-!
# `walk::<Segment>`'s `WitnessStack` handler (x86-64): the walks from the cuts

One walk per cut (`WitnessStack.Cuts`); the edges' checks are here (`decide +kernel`, in the walks'
own module). The values' loop's `put` from `ensure(t)` to `put` done is a `PutKit` copy (`cuts`,
`cuts_ok`: the not-own flag and the events' length in RBP, `grow_one<Event>` back at `gret`, the
word at `192(%rsp)`, its second and third lanes as the frame words `48(%rsp)` and `32(%rsp)`
(ghosts 31, 32), a written cell holding the same word left as it is), its walks' leaves each of
`PutKit.Run`'s kinds (`walks`).
-/

namespace ProverX64V3Clmul.Execute.SegWalk.WitnessStack

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverX64V3Clmul.Execute.SegmentsSegment
open ProverX64V3Clmul.Execute.SegWalk.PutKit (Cuts Walks WalkOf flagT offT idxT σPg)
open ProverX64V3Clmul.Execute.SegWalk.Arith.Put (limCall climSeg limAb)

set_option Elab.async false

sym_walk wEntry := run code jt (cutsH ++ [chk.i]) entry.i entry.S
sym_walk wChk := run code jt (cutsH ++ [panicI]) chk.i chk.S
sym_walk wChkC := run code jt (cutsH ++ [panicI, 914]) chk.i chk.S
sym_walk wCall := run code jt cutsH 914 wChkC.S1
sym_walk wAfterErr := run code jt (cutsH ++ [904]) afterErr.i afterErr.S
sym_walk wPopRet := run code jt cutsH popRet.i popRet.S
sym_walk wAfterErrP := run code jt cutsH afterErrP.i afterErrP.S
sym_walk wH := run code jt [ens.i] head.i head.S
sym_walk wN := run code jt [pgSlot.i, 9665] ens.i ens.S
sym_walk wP := run code jt [cell.i] pgSlot.i pgSlot.S
sym_walk wC := run code jt [stored.i, exit.i] cell.i cell.S
sym_walk wT := run code jt [grow.i, linked.i] stored.i stored.S
sym_walk wR := run code jt [grow.i] gret.i gret.S
sym_walk wG := run code jt [evSlot.i] grow.i grow.S
sym_walk wV := run code jt [linked.i] evSlot.i evSlot.S
sym_walk wL := run code jt [exit.i] linked.i linked.S
sym_walk wS := run code jt [exit.i] afterSpread.i afterSpread.S
sym_walk wX := run code jt [head.i, 250] exit.i exit.S

@[expose] public section

/-- The frame words the loop's cuts state 16-aligned: `192(%rsp)`. -/
def alOs : List Nat := [200]

/-- The loop's `put` as a `PutKit` copy, its head at `i`. -/
def cutsAt (i : Nat) : Cuts where
  ens := ensAt i
  pgSlot := pgSlotAt i
  cell := cellAt i
  stored := storedAt i
  ret := gretAt i
  grow := growAt i
  evSlot := evSlotAt i
  linked := linkedAt i
  afterSpread := afterSpreadAt i
  exit := exitAt i
  D := dirtyRs
  vo := 192
  w1 := .var 31
  w2 := .var 32
  sameRw := false

/-- `WitnessStack`'s loop's `put`. -/
abbrev cuts : Cuts := cutsAt 950

/-- The stream: `sp + 40 sid` as the code forms it. -/
def streamSym : Sym :=
  .bin .add .W64 (.var 39)
    (.bin .mul .W64 (.bin .add .W64 (.var 43) (.bin .mul .W64 (.var 43) (.lit 4))) (.lit 8))

/-- `t + 1` from `t`'s `u32`. -/
def cell1T : Sym := .bin .add .W64 (.un .trunc .W32 (.var 33)) (.lit 1)

/-- `ensure`'s new `used`: `cmova` of `t + 1` over `used` (ghost 44). -/
def usedT : Sym :=
  .ite ((SBool.cmp .ult .W64 cell1T (.var 44)).not.and (SBool.cmp .eq .W64 cell1T (.var 44)).not)
    cell1T (.var 44)

/-- To `ens`: `ensure`'s `used`. -/
def σHE (S : SState) : List (Nat × Sym) := [(47, (findWrite 1 248 S.mem).elim (.lit 0) (·.1))]

/-- The head's frame writes: `32(%rsp)`, `48(%rsp)`, the value's copy at `192(%rsp)`. -/
def limHF : List (Nat × Nat × Nat) := [(0, 40, 48), (0, 56, 64), (0, 200, 224)]

/-- A leaf's register, `0` if unknown. -/
def rg (S : SState) (r : Reg64) : Sym := (S.reg r).getD (.lit 0)

/-! ## Before the loop: the calls' ranges -/

/-- `ExecError::new`'s calls: the return slot and the fault's tag (the error's 104 bytes and its
first 16 bytes, the results, are `errClim`, `errRes`). -/
def limErr : List (Nat × Nat × Nat) := [(0, 0, 8), (0, 536, 540)]

/-- `Stream::pop`'s call: the return slot; its result's 72 bytes at `ro(%rsp)` (the stream's
cursor is in the stream's 40 bytes, a region new at the return); its result's tag, pointer and
count the results. -/
def limRet : List (Nat × Nat × Nat) := [(0, 0, 8)]
def climPopAt (ro : Nat) : List (Nat × Nat × Nat) := [(0, ro + 8, ro + 80)]
def resPopAt (ro : Nat) : List (Nat × Nat × Nat) :=
  [(0, ro + 8, 44), (0, ro + 16, 45), (0, ro + 24, 46)]

/-! ## The pop's leaves -/

/-- The stream's bounds test: its id (ghost 43) at least the streams' count (ghost 41). -/
def bndC : SBool :=
  (SBool.cmp .ult .W64 (.var 41) (.var 43)).or (SBool.cmp .eq .W64 (.var 41) (.var 43))

/-- The result's tag test: not `-1` (an `Err`). -/
def tagC : SBool :=
  .not (.cmp .eq .W32 (.un (.bytes 0 4) .W64 (.var 44)) (.lit 18446744073709551615))

/-- No values. -/
def eqzC : SBool := .cmp .eq .W64 (.bin .and .W64 (.var 46) (.var 46)) (.lit 0)

/-- `24 len`, as the code forms it. -/
def len24T : Sym :=
  .bin .add .W64 (.bin .shl .W64 (.var 46) (.lit 3))
    (.bin .mul .W64 (.bin .shl .W64 (.var 46) (.lit 3)) (.lit 2))

/-- **The call of `Stream::pop` from `chk`** at a leaf's state `S`: RDI the result at `ro(%rsp)`,
RSI the stream, EDX `len`; returning at `popRet` (the stream's 40 bytes its new region 3),
writing the return slot. -/
def ChkPop (P : PopAt) (S : SState) : Prop :=
  callOk2 [] [] (resPopAt P.ro) P.chk P.popRet 3 S limRet (climPopAt P.ro) [] = true ∧
    writesWithin S limRet = true ∧
    (P.chk.dirty ++ limRet ++ climPopAt P.ro).all
      (covered [] (exOf [] (resPopAt P.ro)) P.chk P.popRet) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 ((P.ro + 8 : Nat) : Int)) ∧
    S.reg .rsi = some streamSym ∧ S.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 36))

/-- **`chk`'s leaves**: the bounds panic, the id past the count; or, the id within the count, the call of
`Stream::pop` (`ChkPop`). -/
def ChkLeaf (P : PopAt) (lf : Leaf) : Prop :=
  (lf.stop = .at P.pan ∧ (bndC, true) ∈ lf.conds) ∨
    (lf.stop = .call popLabel P.pr ∧ (bndC, false) ∈ lf.conds ∧ ChkPop P lf.S)

/-- **The call of `ExecError::new` of the pop's fault** at `ro(%rsp)`, returning at `errP`. -/
def PopErr (P : PopAt) (S : SState) : Prop :=
  callOk2 [] [] errRes P.popRet P.errP 4 S limRet errClim [] = true ∧
    writesWithin S limRet = true ∧
    (P.popRet.dirty ++ limRet ++ errClim).all (covered [] (exOf [] errRes) P.popRet P.errP) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 0 200) ∧
    S.reg .rcx = some (.ptr 0 ((P.ro + 8 : Nat) : Int)) ∧ S.reg .rsi = some (.var 37)

/-- **No values**: to the next hint, writing nothing. -/
def PopEmpty (S : SState) : Prop :=
  writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.var 15)

/-- **To the values' loop's head**: R13 zero, RBX the run's base, the values' pointer and
`24 len` at `24(%rsp)` and `144(%rsp)`. -/
def PopHead (S : SState) : Prop :=
  S.reg .rsp = some (.ptr 0 8) ∧ S.reg .r15 = some (.var 15) ∧ S.reg .rbx = some (.var 47) ∧
    S.reg .r13 = some (.lit 0) ∧ writesWithin S [(0, 32, 40), (0, 152, 160)] = true ∧
    (∀ i < 8, findWrite 0 (32 + i) S.mem = some (.var 45, i)) ∧
    ∀ i < 8, findWrite 0 (152 + i) S.mem = some (len24T, i)

/-- **`popRet`'s leaves**: an `Err` (`PopErr`); no values (`PopEmpty`); else the loop's head
(`PopHead`). -/
def PopLeaf (P : PopAt) (lf : Leaf) : Prop :=
  (lf.stop = .call execErrorNewLabel P.er ∧ (tagC, true) ∈ lf.conds ∧ PopErr P lf.S) ∨
    (lf.stop = .at 250 ∧ (tagC, false) ∈ lf.conds ∧ (eqzC, true) ∈ lf.conds ∧ PopEmpty lf.S) ∨
    (lf.stop = .at P.hd ∧ (tagC, false) ∈ lf.conds ∧ (eqzC, false) ∈ lf.conds ∧ PopHead lf.S)

/-- **A witness hint's call of `Stream::pop`** (`PopAt`), `jt` its walks' jumps: `chk`'s and
`popRet`'s walks, each leaf of its kind; the result past the error at
`192(%rsp)` and within the frame. -/
structure PopCode extends PopAt where
  jt : List (Nat × Nat)
  chkW : WalkOf jt toPopAt.chk (ChkLeaf toPopAt)
  popW : WalkOf jt toPopAt.popRet (PopLeaf toPopAt)
  roOk : 296 ≤ ro ∧ ro + 112 ≤ 2808

/-- **The state before the pop's call**: nothing written, the call's arguments set. -/
def CallS (P : PopAt) (S : SState) : Prop :=
  writesWithin S [] = true ∧ S.reg .rsp = some (.ptr 0 8) ∧ S.reg .rdi = some (.ptr 0 ((P.ro + 8 : Nat) : Int)) ∧
    S.reg .rsi = some streamSym ∧ S.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 36))

/-- **`chk`'s walk cut at the call `iC`**: the bounds panic, or the call's directive in a state `S`; from there the call (`ChkPop`). -/
def CallCut (Q : PopCode) (iC : Nat) : Prop :=
  ∃ S : SState, WalkOf Q.jt Q.chk (fun lf ↦ (lf.stop = .at Q.pan ∧ (bndC, true) ∈ lf.conds) ∨ (lf.stop = .at iC ∧ lf.S = S)) ∧ CallS Q.toPopAt S ∧
    ∃ cs S', run code Q.jt cs iC S = some [⟨[], S', .call popLabel Q.pr⟩] ∧ ChkPop Q.toPopAt S'

/-- `exit`'s test: the last value (`24 len = 24 (j + 1)`). -/
def xCond : SBool := .cmp .eq .W64 (.var 51) (.bin .add .W64 (.lit 24) (.var 50))

/-- **The head's leaf**: to `ens`, `ensure`'s `used` (`usedT`). -/
def HdLeaf (i : Nat) (lf : Leaf) : Prop :=
  lf.stop = .at (ensAt i).i ∧
    edgeOk2 (σHE lf.S) (headAt i) (ensAt i) 2 lf.S (limHF ++ [(1, 248, 256)]) = true ∧
    ((headAt i).dirty ++ (limHF ++ [(1, 248, 256)])).all
      (covered (σHE lf.S) [] (headAt i) (ensAt i)) = true ∧
    σHE lf.S = [(47, usedT)]

/-- **`exit`'s leaves**: writing nothing; RSP, R13 `24 (j + 1)`, RBX the next cell, R15; after the
last value the next hint (250), else the head. -/
def XLeaf (i : Nat) (lf : Leaf) : Prop :=
  writesWithin lf.S [] = true ∧ lf.S.reg .rsp = some (.ptr 0 8) ∧
    lf.S.reg .r13 = some (.bin .add .W64 (.lit 24) (.var 50)) ∧
    lf.S.reg .rbx = some (.bin .add .W32 (.var 33) (.lit 1)) ∧
    lf.S.reg .r15 = some (.var 15) ∧
    ((lf.stop = .at 250 ∧ (xCond, true) ∈ lf.conds) ∨ (lf.stop = .at i ∧ (xCond, false) ∈ lf.conds))

/-- **A copy of the values' loop** in `walk::<Segment>`, its head at `i`, `jt` its jumps: the
`put`'s cuts and walks (`PutKit`), the head's and `exit`'s walks. `WitnessStack`'s is at 950,
`WitnessHeap`'s at 671. -/
structure LoopCode where
  i : Nat
  jt : List (Nat × Nat)
  walks : Walks (cutsAt i) jt
  hd : WalkOf jt (headAt i) (HdLeaf i)
  ex : WalkOf jt (exitAt i) (XLeaf i)

end

public section

theorem cutsAt_ok (i : Nat) : (cutsAt i).Ok alOs where
  ens := ⟨rfl, rfl, rfl⟩
  ensB := rfl
  ensR := rfl
  pg := ⟨rfl, rfl, rfl⟩
  pgRo := show 2 ∈ [2] by decide
  pgA := rfl
  pgB := rfl
  cell := ⟨rfl, rfl, rfl⟩
  cellA := rfl
  cellB := rfl
  cellD := rfl
  -- The cuts' coverage and words do not depend on where the loop is: closed checks.
  covConf := by rfl
  covSame := by rfl
  stored := ⟨rfl, rfl, rfl⟩
  storedA := rfl
  storedB := rfl
  storedR := rfl
  ret := ⟨rfl, rfl, rfl⟩
  retA := rfl
  grow := ⟨rfl, rfl, rfl⟩
  growA := rfl
  ev := ⟨rfl, rfl, rfl⟩
  evA := rfl
  evB := rfl
  linked := ⟨rfl, rfl, rfl⟩
  linkedA := rfl
  linkedB := rfl
  linkedR := rfl
  vo := by show 192 + 24 ≤ 2800; decide
  val := fun _ hw ↦ by
    simp only [cutsAt, PutKit.valAt, List.mem_cons, List.not_mem_nil, or_false] at hw
    show _ ∈ frameWords ++ valWords
    rcases hw with rfl | rfl | rfl <;> decide
  after := ⟨rfl, rfl, rfl⟩
  afterA := rfl
  exit := ⟨rfl, rfl, rfl⟩
  exitA := rfl

theorem cuts_ok : cuts.Ok alOs := cutsAt_ok 950

/-- The entry's leaves: the run within `MAX_CELLS` (to `chk`, the run's base `b` ghost 47),
`ExecError::new`. -/
theorem ok_entryChk : edgeOk2 [(47, bSym)] entry chk 3 wEntry.S0 [] = true ∧
    entry.dirty.all (covered [(47, bSym)] [] entry chk) = true := by decide +kernel

theorem ok_entryErr : callOk2 [] [] errRes entry afterErr 3 wEntry.S1 limErr errClim [] = true ∧
    writesWithin wEntry.S1 limErr = true ∧
    (entry.dirty ++ limErr ++ errClim).all (covered [] (exOf [] errRes) entry afterErr) = true ∧
    wEntry.S1.reg .rsp = some (.ptr 0 0) ∧
    wEntry.S1.reg .rdi = some (.ptr 0 200) ∧ wEntry.S1.reg .rcx = some (.ptr 0 536) ∧
    wEntry.S1.reg .rsi = some (.var 37) ∧ wEntry.S1.reg .rdx = some (.un (.bytes 0 4) .W64 (.var 38)) ∧
    (∀ i < 4, findWrite 0 (536 + i) wEntry.S1.mem = some (.lit 6, i)) := by decide +kernel

theorem ok_errExit : edgeOk2 [] afterErr exitErr 3 wAfterErr.S0 [] = true ∧
    afterErr.dirty.all (covered [] [] afterErr exitErr) = true := by decide +kernel

/-- `chk`'s call of `Stream::pop`. -/
theorem ok_pop : ChkPop popAt wChk.S1 := by unfold ChkPop; decide +kernel

theorem ok_popErr : PopErr popAt wPopRet.S0 := by unfold PopErr; decide +kernel

theorem ok_popExit : edgeOk2 [] afterErrP exitPop 4 wAfterErrP.S0 [] = true ∧
    afterErrP.dirty.all (covered [] [] afterErrP exitPop) = true := by decide +kernel

/-- No values: the walk to the next hint writes nothing. -/
theorem ok_popEmpty : PopEmpty wPopRet.S1 := by unfold PopEmpty; decide +kernel

/-- To the loop's head: the values' pointer and `24 len` at `24(%rsp)`, `144(%rsp)`; R13 zero. -/
theorem ok_popHead : PopHead wPopRet.S2 := by unfold PopHead; decide +kernel

/-- **`WitnessStack`'s pop.** -/
@[expose] def popCode : PopCode where
  toPopAt := popAt
  jt := jt
  chkW := .of wChk ⟨.inl ⟨rfl, by decide +kernel⟩, .inr ⟨rfl, by decide +kernel, ok_pop⟩, trivial⟩
  popW := .of wPopRet ⟨.inl ⟨rfl, by decide +kernel, ok_popErr⟩,
    .inr (.inl ⟨rfl, by decide +kernel, by decide +kernel, ok_popEmpty⟩),
    .inr (.inr ⟨rfl, by decide +kernel, by decide +kernel, ok_popHead⟩), trivial⟩
  roOk := by decide

/-- **`WitnessStack`'s pop, cut at its call** (914). -/
theorem popCode_cut : CallCut popCode 914 :=
  ⟨wChkC.S1, .of wChkC ⟨.inl ⟨rfl, by decide +kernel⟩, .inr ⟨rfl, rfl⟩, trivial⟩, by unfold CallS; decide +kernel, _, _, wCall,
    by unfold ChkPop; decide +kernel⟩

/-! ## The leaves' checks -/

/-- To the page's slot: its address, the not-own flag, the cell's offset, the page's index. -/
def σN (S : SState) : List (Nat × Sym) := σPg (rg S .rbp) (rg S .rax) (rg S .rcx)

theorem ok_N_regs : rg wN.S0 .rbp = flagT (.reg .rbp) ∧ rg wN.S2 .rbp = flagT (.reg .rbp) ∧
    rg wN.S2 .rax = offT ∧ rg wN.S2 .rcx = idxT ∧
    rg wN.S4 .rbp = .lit 0 ∧ rg wN.S4 .rax = offT ∧ rg wN.S4 .rcx = idxT := by decide +kernel

theorem ok_NO (S : SState) (hS : S = wN.S0) :
    callOk2 [(34, flagT (.reg .rbp))] [(.rax, 22)] [] ens cell 2 S limCall climSeg [] = true ∧
    writesWithin S limCall = true ∧
    (ens.dirty ++ limCall ++ climSeg).all
      (covered [(34, flagT (.reg .rbp))] (exOf [(.rax, 22)] []) ens cell) = true ∧
    S.reg .rsp = some (.ptr 0 0) ∧ S.reg .rdi = some (.ptr 1 0) ∧
    S.reg .rsi = some (.un .trunc .W32 (.var 33)) := by
  subst hS; decide +kernel

theorem ok_NP (S : SState) (hS : S = wN.S2 ∨ S = wN.S4) :
    edgeOk2 (σN S) ens pgSlot 2 S [] = true ∧ ens.dirty.all (covered (σN S) [] ens pgSlot) = true := by
  rcases hS with rfl | rfl <;> decide +kernel

theorem ok_Npanic : wN.S1.reg .rsp = some (.ptr 0 8) ∧ wN.S3.reg .rsp = some (.ptr 0 8) := by
  decide +kernel

theorem ok_PC : edgeOk2 [(22, rg wP.S0 .rax)] pgSlot cell 2 wP.S0 [] = true ∧
    pgSlot.dirty.all (covered [(22, rg wP.S0 .rax)] [] pgSlot cell) = true ∧
    rg wP.S0 .rax = .bin .add .W64 (.load 2 0 8) (.var 36) := by decide +kernel

/-- The store: its edge, the old state, the word's lanes, the state `written`, the count kept. -/
theorem ok_CT : edgeOk2 [(48, .un (.zext .W8) .W32 (.load 2 28 1))] cell stored 2 wC.S0
      [(2, 0, 32)] = true ∧
    dirtyRs.all (covered [(48, .un (.zext .W8) .W32 (.load 2 28 1))] [] cell stored) = true ∧
    (∀ i < 8, findWrite 2 (0 + i) wC.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wC.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wC.S0.mem = some (.var 32, i)) ∧
    (∀ i < 1, findWrite 2 (28 + i) wC.S0.mem = some (.lit 2, i)) ∧
    (∀ i < 4, findWrite 2 (24 + i) wC.S0.mem = none) := by decide +kernel

theorem ok_CX (S : SState) (hS : S = wC.S1 ∨ S = wC.S2 ∨ S = wC.S4) :
    edgeOk2 [] cell exit 2 S limAb = true ∧ (∀ i < 1, findWrite 1 (264 + i) S.mem = some (.lit 1, i)) := by
  rcases hS with rfl | rfl | rfl <;> decide +kernel

theorem ok_CS : edgeOk2 [] cell exit 2 wC.S3 [] = true := by decide +kernel

theorem ok_TL : edgeOk2 [] stored linked 2 wT.S0 [] = true ∧
    stored.dirty.all (covered [] [] stored linked) = true := by decide +kernel

theorem ok_TG : edgeOk2 [(38, .load 1 16 8)] stored grow 2 wT.S1 [] = true ∧
    stored.dirty.all (covered [(38, .load 1 16 8)] [] stored grow) = true := by decide +kernel

theorem ok_TGc : callOk2 [(38, .load 1 16 8)] [] [] stored gret 2 wT.S2 limCall climSeg [] = true ∧
    writesWithin wT.S2 limCall = true ∧
    (stored.dirty ++ limCall ++ climSeg).all (covered [(38, .load 1 16 8)] [] stored gret) = true ∧
    wT.S2.reg .rsp = some (.ptr 0 0) ∧ wT.S2.reg .rdi = some (.ptr 1 0) := by decide +kernel

theorem ok_RG : edgeOk2 [] gret grow 2 wR.S0 [] = true ∧
    gret.dirty.all (covered [] [] gret grow) = true := by decide +kernel

theorem ok_GV :
    edgeOk2 [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))), (39, .load 1 8 8)]
      grow evSlot 2 wG.S0 [] = true ∧
    grow.dirty.all (covered [(23, mkAdd64 (.load 1 8 8) (.bin .shl .W64 (.var 38) (.lit 5))),
      (39, .load 1 8 8)] [] grow evSlot) = true := by decide +kernel

theorem ok_VL : edgeOk2 [] evSlot linked 2 wV.S0 [(1, 16, 24), (2, 0, 32)] = true ∧
    (evSlot.dirty ++ [(1, 16, 24)]).all (covered [] [] evSlot linked) = true ∧
    (∀ i < 8, findWrite 1 (16 + i) wV.S0.mem = some (.bin .add .W64 (.var 38) (.lit 1), i)) ∧
    (∀ i < 4, findWrite 2 (0 + i) wV.S0.mem = some (.lit 0, i)) ∧
    (∀ i < 4, findWrite 2 (4 + i) wV.S0.mem = some (.un .trunc .W32 (.var 33), i)) ∧
    (∀ i < 8, findWrite 2 (8 + i) wV.S0.mem = some (.var 30, i)) ∧
    (∀ i < 8, findWrite 2 (16 + i) wV.S0.mem = some (.var 31, i)) ∧
    (∀ i < 8, findWrite 2 (24 + i) wV.S0.mem = some (.var 32, i)) := by decide +kernel

theorem ok_LS : callOk2 [] [] [] linked afterSpread 2 wL.S0 limCall climSeg [] = true ∧
    writesWithin wL.S0 limCall = true ∧
    (linked.dirty ++ limCall ++ climSeg).all (covered [] [] linked afterSpread) = true ∧
    wL.S0.reg .rsp = some (.ptr 0 0) ∧ wL.S0.reg .rdi = some (.ptr 1 0) ∧
    wL.S0.reg .rsi = some (.un .trunc .W32 (.var 33)) ∧ wL.S0.reg .rdx = some (.ptr 0 200) := by
  decide +kernel

theorem ok_LX : edgeOk2 [] linked exit 2 wL.S1 [] = true ∧
    linked.dirty.all (covered [] [] linked exit) = true := by decide +kernel

theorem ok_SX : edgeOk2 [] afterSpread exit 2 wS.S0 [] = true ∧
    afterSpread.dirty.all (covered [] [] afterSpread exit) = true := by decide +kernel

/-! ## The walks -/

/-- **The loop's walks**, each leaf of its kind. -/
theorem walks : Walks cuts jt where
  n := .of wN
    ⟨.inl ⟨rfl, by decide +kernel, _, _, rfl, (ok_NO _ rfl).1, (ok_NO _ rfl).2.1,
        (ok_NO _ rfl).2.2.1, (ok_NO _ rfl).2.2.2.1, (ok_NO _ rfl).2.2.2.2.1, (ok_NO _ rfl).2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, (ok_NP _ (.inl rfl)).1, (ok_NP _ (.inl rfl)).2⟩),
      .inl ⟨rfl, by decide +kernel, _, _, rfl, (ok_NO _ rfl).1, (ok_NO _ rfl).2.1,
        (ok_NO _ rfl).2.2.1, (ok_NO _ rfl).2.2.2.1, (ok_NO _ rfl).2.2.2.2.1, (ok_NO _ rfl).2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inl ⟨by decide +kernel, _, ok_N_regs.2.1⟩, ok_N_regs.2.2.1,
        ok_N_regs.2.2.2.1, (ok_NP _ (.inl rfl)).1, (ok_NP _ (.inl rfl)).2⟩),
      .inr (.inl ⟨rfl, by decide +kernel⟩),
      .inr (.inr ⟨rfl, _, _, _, .inr ⟨by decide +kernel, ok_N_regs.2.2.2.2.1⟩,
        ok_N_regs.2.2.2.2.2.1, ok_N_regs.2.2.2.2.2.2, (ok_NP _ (.inr rfl)).1,
        (ok_NP _ (.inr rfl)).2⟩), trivial⟩
  p := .of wP ⟨⟨rfl, _, ok_PC.2.2, ok_PC.1, ok_PC.2.1⟩, trivial⟩
  c := .of wC
    ⟨.inl ⟨rfl, by decide +kernel, _, rfl, ok_CT.1, ok_CT.2.1, ok_CT.2.2.1, ok_CT.2.2.2.1,
        ok_CT.2.2.2.2.1, ok_CT.2.2.2.2.2.1, ok_CT.2.2.2.2.2.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inl rfl)).1, (ok_CX _ (.inl rfl)).2⟩),
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inr (.inl rfl))).1,
        (ok_CX _ (.inr (.inl rfl))).2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, ok_CS⟩),
      .inr (.inl ⟨rfl, by decide +kernel, (ok_CX _ (.inr (.inr rfl))).1,
        (ok_CX _ (.inr (.inr rfl))).2⟩), trivial⟩
  t := .of wT
    ⟨.inl ⟨rfl, by decide +kernel, ok_TL.1, ok_TL.2⟩,
      .inr (.inl ⟨rfl, by decide +kernel, _, rfl, ok_TG.1, ok_TG.2⟩),
      .inr (.inr ⟨rfl, by decide +kernel, _, rfl, ok_TGc.1, ok_TGc.2.1, ok_TGc.2.2.1,
        ok_TGc.2.2.2.1, ok_TGc.2.2.2.2⟩), trivial⟩
  r := .inr (.of wR ⟨⟨rfl, ok_RG.1, ok_RG.2⟩, trivial⟩)
  g := .of wG ⟨⟨rfl, _, _, rfl, rfl, ok_GV.1, ok_GV.2⟩, trivial⟩
  v := .of wV ⟨⟨rfl, ok_VL.1, ok_VL.2.1, ok_VL.2.2⟩, trivial⟩
  l := .of wL
    ⟨.inl ⟨rfl, by decide +kernel, ok_LS.1, ok_LS.2.1, ok_LS.2.2.1, ok_LS.2.2.2.1,
        ok_LS.2.2.2.2.1, ok_LS.2.2.2.2.2.1, ok_LS.2.2.2.2.2.2⟩,
      .inr ⟨rfl, by decide +kernel, ok_LX.1, ok_LX.2⟩, trivial⟩
  a := .of wS ⟨⟨rfl, ok_SX.1, ok_SX.2⟩, trivial⟩

/-! ## The loop's head and its end -/

theorem ok_HE : edgeOk2 (σHE wH.S0) head ens 2 wH.S0 (limHF ++ [(1, 248, 256)]) = true ∧
    (head.dirty ++ (limHF ++ [(1, 248, 256)])).all (covered (σHE wH.S0) [] head ens) = true := by
  decide +kernel

theorem ok_HE_used : σHE wH.S0 = [(47, usedT)] := by decide +kernel

/-- `exit`'s walk writes nothing; RSP, R13 `24 (j + 1)`, RBX the next cell, R15. -/
theorem ok_X : writesWithin wX.S0 [] = true ∧ wX.S0.reg .rsp = some (.ptr 0 8) ∧
    wX.S0.reg .r13 = some (.bin .add .W64 (.lit 24) (.var 50)) ∧
    wX.S0.reg .rbx = some (.bin .add .W32 (.var 33) (.lit 1)) ∧
    wX.S0.reg .r15 = some (.var 15) := by decide +kernel

/-- **`WitnessStack`'s loop.** -/
@[expose] def loopCode : LoopCode where
  i := 950
  jt := jt
  walks := walks
  hd := .of wH ⟨⟨rfl, ok_HE.1, ok_HE.2, ok_HE_used⟩, trivial⟩
  ex := .of wX ⟨⟨ok_X.1, ok_X.2.1, ok_X.2.2.1, ok_X.2.2.2.1, ok_X.2.2.2.2, .inl ⟨rfl,
      List.mem_cons_self⟩⟩, ⟨ok_X.1, ok_X.2.1, ok_X.2.2.1, ok_X.2.2.2.1, ok_X.2.2.2.2,
      .inr ⟨rfl, List.mem_cons_self⟩⟩, trivial⟩
end

end ProverX64V3Clmul.Execute.SegWalk.WitnessStack
