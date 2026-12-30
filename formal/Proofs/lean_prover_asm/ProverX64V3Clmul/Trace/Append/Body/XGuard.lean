module

public import ProverX64V3Clmul.Trace.Append.Body.XLock
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XLock
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The dispatch lock's guard in the `XOR` table's publication (x86-64)

`append_xguard`: with the dispatch lock taken (`AtXLocked`, `.LBB507_46`, block 52), `RowSet::append` stores the lock's address
(R14) at `F + 24` (the guard), reads `GLOBAL_PANIC_COUNT` (its high bit shifted out) and tests it, clears EBP (the guard's
"was panicking" flag), reads the mutex's poison byte (`C.p + 540`) and tests it. Both tests find `0`, so neither the
panicking-thread path (`.LBB507_87`) nor the poisoned-mutex path (`.LBB507_88`) is taken, and the code is at `.LBB507_48`
(block 54, `AtXGuarded`), where the job's words are written into the `Pool` (the window), which is not here.

- `GLOBAL_PANIC_COUNT` is `0`: `NoPanic`, the last conjunct of `PoolAt` at the entry (`AppendCallPre.pool`, `PoolPre.pool`). It
  is among the statics, so the bytes the resize keeps (`PubEntry.pubK`, `XHead.rs`; not `IN_TASK`, `PubPre.itStatics`), and
  apart from the pool's memory (`PoolPre.statics`), so the lock's write left it (`LockedG.same`).
- The poison byte is `0`: byte 4 of `PoolAt`'s 5-byte dispatch lock word at the entry, the entry's at the lock
  (`XHead.lockFree`), and not among the 4 bytes the lock wrote (`LockedG.same`).

ONE PROOF FOR THE `XOR` AND THE `MUL` TABLE. The `MUL` table's guard (blocks 181 to 183, `mguardSeg`) is the `XOR` table's but
for the lock's register `lr` (`LockLay`), which the guard reads once, to store it at the layout's slot `F + gs` (`F + 24`
for both). After that store no fact of a
register holds the lock: the guard's word does (`GuardedG`, no lock register; the window overwrites the `MUL` table's). A layout
without `held` keeps the lock's register instead (`GuardedL`). IN_TASK's
register is read by none of these blocks (the code reloads it from `F + 8`) and no fact of it is kept. `guardG_post` and
`guard_run` (the guard at any segment whose walk has its three leaves; the panicking and poisoned outcomes NAMED:
`GuardPanicking`, `GuardPoisoned`) are shared; `xorGuardCode` and `mulGuardCode` are the two tables' walks and leaves.
`append_xguard` is `guard_run` for the `XOR` table, the named outcomes excluded by the entry's `NoPanic` and unpoisoned
mutex.

The state at the end is the lock's (`XHead` at the lock's machine `mL`) with what changed since (`XGuard`): the lock's word, now
`1`, and the guard's word at `F + 24`.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The window is directive 10 of blocks 52 to 54: block 54's first. -/
theorem xguard_eq : b52Offset + 10 = b54Offset := rfl

/-- The guard's blocks (52, 53) and the window's (54), which the walk does not enter. -/
def xguardSeg : List Directive := b52 ++ (b53 ++ b54)

theorem xguardSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xguardSeg (K + b52Offset) :=
  Placed.infix hp (isInfixAt_append_of' b52_in_code b52_next (isInfixAt_append_of' b53_in_code b53_next b54_in_code))
    (append_ne_nil (ne_nil_of_length b52_length (by decide)))

/-- The guard's start: region 0 the frame (RSP its `8`), region 1 `GLOBAL_PANIC_COUNT`, region 2 the `Pool` (`pr`), both read
only. -/
def guardS (pr : Reg64) : SState := initRo [1, 2] [176, 8, 640] [(.rsp, .ptr 0 8), (pr, .ptr 2 0)] [(globalPanicCountLabel, 1)]

/-- `guardS` for the tables with the pool in R13. -/
def xguardS : SState := initRo [1, 2] [176, 8, 640] [(.rsp, .ptr 0 8), (.r13, .ptr 2 0)] [(globalPanicCountLabel, 1)]

/-- The `MUL` table's guard (blocks 181, 182, 183). -/
def mguardSeg : List Directive := b181 ++ (b182 ++ b183)

theorem mguard_eq : b181Offset + 10 = b183Offset := rfl

theorem mguardSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mguardSeg (K + b181Offset) :=
  Placed.infix hp (isInfixAt_append_of' b181_in_code b181_next (isInfixAt_append_of' b182_in_code b182_next b183_in_code))
    (append_ne_nil (ne_nil_of_length b181_length (by decide)))

/-- The guard's branches: `GLOBAL_PANIC_COUNT` (high bit shifted out) not `0`; the poison byte not `0`. -/
def cPan : SBool := (SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 0 8) (.lit 1))
  (.bin .shl .W64 (.load 1 0 8) (.lit 1))) (.lit 0)).not
def cPoi : SBool := (SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 2 540 1))
  (.un (.zext .W8) .W32 (.load 2 540 1))) (.lit 0)).not

/-- The word the guard stores, as its walk names it: the lock's register, or the flag `0`. -/
def LockLay.stored (L : LockLay) : Sym := bif L.held then .reg L.lr else .lit 0

/-- The register `L.guard.fr` at the guard's end, as its walk names it: RBP `0`, or the lock's register kept. -/
def LockLay.fixed (L : LockLay) : Sym := bif L.held then .lit 0 else .reg L.lr

/-- **What the guard's leaf does**: it writes only the guard's word at `F + gs`, keeps R15, RSP the frame, `L.pr` the pool, and
the register that the guard's form fixes (RBP `0`, or the lock's register). -/
def GuardLeaf (L : LockLay) (S' : SState) : Prop :=
  writesIn [0] S' = true ∧ keepsOff 0 176 [(L.gs + 8, L.gs + 8 + L.guard.n)] S'.mem = true ∧
    wroteAt 0 (L.gs + 8) L.guard.n L.stored S'.mem = true ∧
    S'.reg .rsp = some (.ptr 0 8) ∧ S'.reg .r15 = some (.reg .r15) ∧ S'.reg L.pr = some (.ptr 2 0) ∧
    S'.reg L.guard.fr = some L.fixed

/-- The guard's environment: region 0 the frame, region 1 `GLOBAL_PANIC_COUNT`, region 2 the `Pool`; 1 and 2 read only. -/
def guardEnv [Kraken.Labels] (C : CallG) (ms : MachineData) : Env :=
  { Env.ofMachine ms [(C.F - 8#64, 176), (addrOf globalPanicCountLabel, 8), (C.p, ProverAsm.Runtime.poolBytes)] with
    roRegions := [1, 2] }

end

set_option Elab.async false

-- The guard, to the window or the panicking or poisoned paths.
sym_walk wXGuard := run xguardSeg (jumpTable xguardSeg) [10] 0 xguardS
sym_walk wMGuard := run mguardSeg (jumpTable mguardSeg) [10] 0 xguardS

@[expose] public section

section
variable [Host]

/-- **The guard set up**, from the lock's machine `mL` to `md`: the lock's word `1`, the guard's word at `F + gs` (memory changed
only there); RSP, R15, DF as at the lock; `G.pr` the pool. The guard's form: the 8 bytes are the lock's address and RBP is `0`, or
the 4 bytes are the flag `0` and the lock's register holds its address. -/
structure GuardedL (C : CallG) (G : GuardLay) (mL md : MachineData) : Prop where
  kept : Kept mL.dmem md.dmem
  same : SameOutside mL.dmem md.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F G.gs) G.n q)
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  guard : WordAt md.dmem (slot C.F G.gs) G.n (G.word (C.p + BitVec.ofNat 64 poolDispatchLock))
  df : md.df = mL.df
  rsp : reg md .rsp = reg mL .rsp
  r15 : reg md .r15 = reg mL .r15
  pr : reg md G.pr = C.p
  fr : reg md G.fr = G.val (C.p + BitVec.ofNat 64 poolDispatchLock)

/-- **The guard set up with the lock's address at `F + gs`**, the pool in R13, RBP `0`. No lock register. -/
def GuardedG (C : CallG) (gs : Nat) (mL md : MachineData) : Prop := GuardedL C (heldG gs) mL md

section
omit [Host]
variable {C : CallG} {gs : Nat} {mL md : MachineData}

theorem GuardedG.same (x : GuardedG C gs mL md) : SameOutside mL.dmem md.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F gs) 8 q) := GuardedL.same (G := heldG gs) x
theorem GuardedG.guard (x : GuardedG C gs mL md) :
    WordAt md.dmem (slot C.F gs) 8 (C.p + BitVec.ofNat 64 poolDispatchLock).toNat := GuardedL.guard (G := heldG gs) x
theorem GuardedG.r13 (x : GuardedG C gs mL md) : reg md .r13 = C.p := GuardedL.pr (G := heldG gs) x
theorem GuardedG.rbp (x : GuardedG C gs mL md) : reg md .rbp = 0 := GuardedL.fr (G := heldG gs) x

end

/-- **A thread panicking** at `ms` (the outcome to `panic_count::is_zero_slow_path`): `GLOBAL_PANIC_COUNT` not `0`. -/
def GuardPanicking (ms : MachineData) : Prop := ¬ WordAt ms.dmem (addrOf globalPanicCountLabel) 8 0

/-- **The mutex poisoned** at `ms`: its poison byte at `p + 540` not `0`. -/
def GuardPoisoned (C : CallG) (ms : MachineData) : Prop := ¬ WordAt ms.dmem (C.p + BitVec.ofNat 64 540) 1 0

/-- **The `XOR` table's guard set up** (`GuardedG`): the lock's register is no longer a fact. -/
abbrev XGuard (C : CallG) (mL md : MachineData) : Prop := GuardedG C 24 mL md

/-- **At the window** (`.LBB507_48`, block 54's first directive): the state at the lock (`XHead`) at its machine `mL`, and what
changed since (`XGuard`). -/
def AtXGuarded (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData, st.pc = Host.addrOf (K0 + b54Offset) ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XGuard C mL st.data

end

end

public section

section
variable [Host] {C : CallG} {L : LockLay}

/-! ## The guard, for any table -/

theorem noPanic_cond {ms : MachineData} (h : WordAt ms.dmem (addrOf globalPanicCountLabel) 8 0) :
    cPan.eval (guardEnv C ms) = false := by
  have hG : (guardEnv C ms).load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt ms.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [add_ofNat_zero]; exact h)
  show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 ((guardEnv C ms).load 1 0 8)
    (BitVec.ofNat 64 1)) (BinOp.apply .shl .W64 ((guardEnv C ms).load 1 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
  rw [hG]; decide

theorem panicking_of {ms : MachineData} (h : cPan.eval (guardEnv C ms) = true) : GuardPanicking ms :=
  fun h0 ↦ by rw [noPanic_cond (C := C) h0] at h; cases h

theorem noPoison_cond {ms : MachineData} (h : WordAt ms.dmem (C.p + BitVec.ofNat 64 540) 1 0) :
    cPoi.eval (guardEnv C ms) = false := by
  have hPo : (guardEnv C ms).load 2 540 1 = BitVec.ofNat 64 0 := eval_load h
  show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 ((guardEnv C ms).load 2 540 1))
    (UnOp.apply (.zext .W8) .W32 ((guardEnv C ms).load 2 540 1))) (BitVec.ofNat 64 0)) = false
  rw [hPo]; decide

theorem poisoned_of {ms : MachineData} (h : cPoi.eval (guardEnv C ms) = true) : GuardPoisoned C ms :=
  fun h0 ↦ by rw [noPoison_cond h0] at h; cases h

/-- **The guard's leaf gives `GuardedL`** (`append_xguard`'s `post`, for layout `L`), from the lock's machine `mL`. -/
theorem guardG_post {S : Nat} (hF : FrameFit S C.F) {mL ms : MachineData} (x : LockedG C L mL ms)
    (hwf : (guardEnv C ms).WFRo) (hspL : reg mL .rsp = C.F)
    (hgs : L.gs + 8 ≤ 168)
    (lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F L.gs) 8 q)
    {S' : SState} {d : MachineData} (hm : Match (guardEnv C ms) S' d) (hl : GuardLeaf L S') : GuardedL C L.guard mL d := by
  obtain ⟨hwi, hko, hwg, hsp', h15, h13, hfr⟩ := hl
  have hn := L.guard_n
  have hb0 : (guardEnv C ms).regions[0]? = some (C.F - 8#64, 176) := rfl
  have kept : Kept ms.dmem d.dmem := hm.kept_ro hwf
  have sameS : ∀ q, ¬ InRange (slot C.F L.gs) L.guard.n q → d.dmem.get? q = ms.dmem.get? q := fun q hq ↦
    frame_same hm hwf hb0 (rs := []) hwi (P := fun i ↦ L.gs + 8 ≤ i ∧ i < L.gs + 8 + L.guard.n)
      (fun i hi hP ↦ keepsOff_none hko hi fun ab hab hab' ↦ hP (by
        rw [List.mem_singleton] at hab
        subst hab
        exact hab'))
      (fun hin hP ↦ hq (frame_slot_of_off hF hin (o := L.gs) (n := L.guard.n) (by omega) hP.1 hP.2))
      fun _ hr ↦ absurd hr List.not_mem_nil
  -- The stored word and the fixed register, by the guard's form.
  have hval : (L.stored.eval (guardEnv C ms)).toNat = L.guard.word (C.p + BitVec.ofNat 64 poolDispatchLock) ∧
      (L.stored.eval (guardEnv C ms)).toNat < 256 ^ L.guard.n ∧
      L.fixed.eval (guardEnv C ms) = L.guard.val (C.p + BitVec.ofNat 64 poolDispatchLock) := by
    have hlr : (Sym.reg L.lr).eval (guardEnv C ms) = C.p + BitVec.ofNat 64 poolDispatchLock := x.lr
    unfold LockLay.stored LockLay.fixed LockLay.guard
    cases L.held
    · exact ⟨rfl, show (0 : Nat) < 256 ^ 4 by decide, hlr⟩
    · exact ⟨congrArg BitVec.toNat hlr, (BitVec.isLt _).trans_eq (show 2 ^ 64 = 256 ^ 8 by decide), rfl⟩
  have hg := hm.bytesAt_write hb0 (o := L.gs + 8) (by omega) (wroteAt_get hwg)
  rw [slot_eq] at hg
  have hg := wordAt_of_bytesAt_n' hg hval.2.1
  rw [hval.1] at hg
  refine ⟨fun q hq ↦ kept q (x.kept q hq), fun q hq ↦ ?_,
    x.lock.of_agree fun i hi ↦ sameS _ fun h ↦ lockOff _ (inRange_ofLt hi) (Nat.lt_of_lt_of_le h hn),
    hg, hm.df.trans x.df, ((hm.regs .rsp _ hsp').trans (fb_add8 C.F)).trans hspL.symm, (hm.regs .r15 _ h15).trans x.r15,
    (hm.regs L.pr _ h13).trans (add_ofInt_zero C.p), (hm.regs L.guard.fr _ hfr).trans hval.2.2⟩
  simp only [not_or] at hq
  exact (sameS q hq.2).trans (x.same q hq.1)

/-- **The guard**, at a segment `seg` placed at `K` whose walk has the guard's three leaves (panicking out to `lp`, poisoned out
to `lq`, the window at the cut `iG`, `GuardLeaf L`): the guard set up (`GuardedL`) at `K + iG`, or a named outcome. -/
theorem guard_run {S K iG : Nat} {seg : List Directive} (hp : Placed seg K) {s G0 G1 : SState} {lp lq : Label}
    (hw : run seg (jumpTable seg) [iG] 0 s =
      some [{ conds := [(cPan, true)], S := G0, stop := .out lp },
        { conds := [(cPoi, true), (cPan, false)], S := G1, stop := .out lq },
        { conds := [(cPoi, false), (cPan, false)], S := G1, stop := .at iG }])
    (hl : GuardLeaf L G1) (hF : FrameFit S C.F) {mL : MachineData} {st : MachineState} (x : LockedG C L mL st.data)
    (hpc : st.pc = Host.addrOf (K + 0)) (hwf : (guardEnv C st.data).WFRo) (hspL : reg mL .rsp = C.F)
    (hgs : L.gs + 8 ≤ 168)
    (lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F L.gs) 8 q)
    (hs : s = guardS L.pr := by rfl) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (K + iG) ∧ GuardedL C L.guard mL st'.data) ∨
      (st'.pc = Kraken.label! lp ∧ GuardPanicking st.data) ∨ (st'.pc = Kraken.label! lq ∧ GuardPoisoned C st.data)) st := by
  subst hs
  have hsp : reg st.data .rsp = C.F := (x.rsp.trans hspL)
  have hm0 : Match (guardEnv C st.data) (guardS L.pr) st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [hsp, fb_add8]
    · show reg st.data L.pr = C.p + BitVec.ofInt 64 0
      rw [x.pr, add_ofInt_zero]
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, hpc'⟩
    exact .done _ (.inr (.inl ⟨hpc', panicking_of hc1⟩))
  · rintro st' ⟨-, ⟨hc1, -⟩, hpc'⟩
    exact .done _ (.inr (.inr ⟨hpc', poisoned_of hc1⟩))
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inl ⟨hpc', guardG_post hF x hwf hspL hgs lockOff hm' hl⟩)

end

/-- **The `XOR` table's guard** (blocks 52 to 54): panicking out to `_87`, poisoned to `_88`, R14 stored at `F + 24`. -/
theorem xorGuardCode : ∃ G0 G1, run xguardSeg (jumpTable xguardSeg) [10] 0 xguardS =
    some [{ conds := [(cPan, true)], S := G0, stop := .out ".LRowSetAppend_87" },
      { conds := [(cPoi, true), (cPan, false)], S := G1, stop := .out ".LRowSetAppend_88" },
      { conds := [(cPoi, false), (cPan, false)], S := G1, stop := .at 10 }] ∧ GuardLeaf xorLay G1 :=
  ⟨_, _, wXGuard, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩

/-- **The `MUL` table's guard** (blocks 181 to 183): panicking out to `_195`, poisoned to `_196`, RBX stored at `F + 24`. -/
theorem mulGuardCode : ∃ G0 G1, run mguardSeg (jumpTable mguardSeg) [10] 0 xguardS =
    some [{ conds := [(cPan, true)], S := G0, stop := .out ".LRowSetAppend_195" },
      { conds := [(cPoi, true), (cPan, false)], S := G1, stop := .out ".LRowSetAppend_196" },
      { conds := [(cPoi, false), (cPan, false)], S := G1, stop := .at 10 }] ∧ GuardLeaf mulLay G1 :=
  ⟨_, _, wMGuard, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-! ## The run -/

/-- **The dispatch lock's guard in `RowSet::append`'s `XOR` publication** (x86-64): from the lock taken (`AtXLocked`), for a call
with `AppendCallSite`, the pinned code, placed at `K0`, stores the guard, finds `GLOBAL_PANIC_COUNT` `0` (`NoPanic` at the entry)
and the mutex not poisoned (its byte at `C.p + 540` `0` at the entry), and reaches the window (`AtXGuarded`). The panicking
(`.LBB507_87`) and poisoned (`.LBB507_88`) paths are not reached. No contract is called. -/
theorem append_xguard {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXLocked K0 rt S C m st) : Eventually (step1 Host.exe) (AtXGuarded K0 rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, hpc, hn, hT, r, x⟩ := hs
  have hP := h.toAppendCallPre
  have hp : Placed xguardSeg (K0 + b52Offset) := xguardSeg_placed hcode
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hy := (append_call_pre hP).thyp .xor
  have ht := (append_call_pre hP).rtab .xor
  have he := (append_call_pre hP).pub .xor
  have hpre := h.pool hT
  obtain ⟨hmapP, hnwP, -, hfree⟩ := r.lockFree h hT
  have hspL : reg mL .rsp = C.F := r.frame.rsp
  -- The pool's memory is off the frame; the lock's bytes are the pool's.
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have lockPool : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → PoolMem C.p C.wp C.T m.dmem q := fun q hq ↦
    ⟨hT, .inl (BarFix.sub hq (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩
  -- `GLOBAL_PANIC_COUNT`'s bytes: the entry's, off the frame.
  have gpc : ∀ i < 8, st.data.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) =
      m.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) ∧
      (m.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i)).isSome ∧
      ¬ low C.F S (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) := fun i hi ↦ by
    have hq : InRange (addrOf globalPanicCountLabel) 8 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
      inRange_off0 hi (by decide)
    have hK := he.pubK _ (.inl (.inr (.inr hq)))
    have hk := r.rs.keep _ ⟨hK, fun hit ↦ by
      have e := eq_of_inRange_one hit
      exact h.pub.itStatics (e ▸ .inr (.inr hq))⟩
    refine ⟨(x.same _ fun hl ↦ (hpre.statics _ (lockPool _ hl)).2 hq).trans hk.1, hk.2.1,
      hy.keepLow _ (hy.zKeep _ (ht.zKr _ hK))⟩
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, hnp⟩ := hpre.pool
  have hG0 : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 :=
    WordAt.of_agree (hnp : WordAt m.dmem (addrOf globalPanicCountLabel) 8 0) fun i hi ↦ (gpc i hi).1
  -- The poison byte: `0` at the lock, and the lock wrote only its 4-byte word.
  have hP4 := WordAt.zero_sub hfree (o := 4) (m := 1) (by decide)
  rw [add_ofNat_add_ofNat] at hP4
  have hP0 : WordAt st.data.dmem (C.p + BitVec.ofNat 64 540) 1 0 := hP4.of_agree fun i hi ↦ x.same _ fun hin ↦ by
    obtain rfl : i = 0 := by omega
    unfold InRange poolDispatchLock at hin
    bv_omega
  -- The walk: region 0 the frame, region 1 `GLOBAL_PANIC_COUNT`, region 2 the `Pool`.
  have hwf : (guardEnv C st.data).WFRo := by
    refine Env.wf_of_ro (env := guardEnv C st.data) ⟨⟨fun i hi ↦ x.kept _ (r.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩,
      ⟨fun i hi ↦ by
        show (st.data.dmem.get? (addrOf globalPanicCountLabel + BitVec.ofNat 64 i)).isSome
        rw [(gpc i hi).1]
        exact (gpc i hi).2.1, h.pub.panicNw⟩,
      ⟨fun i hi ↦ x.kept _ (hmapP i hi), hnwP⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' hr hne h1 h2
    have hr3 : r' < 3 := (List.getElem?_eq_some_iff.mp h1).1
    have hr3' : r'' < 3 := (List.getElem?_eq_some_iff.mp h2).1
    have hr0 : r' = 0 := by
      rcases (show r' = 0 ∨ r' = 1 ∨ r' = 2 by omega) with h0 | h0 | h0
      · exact h0
      · subst h0; exact absurd (List.mem_cons_self) hr
      · subst h0; exact absurd (List.mem_cons_of_mem _ List.mem_cons_self) hr
    subst hr0
    cases h1
    rcases (show r'' = 1 ∨ r'' = 2 by omega) with rfl | rfl <;> cases h2
    · exact frame_apart hF (by decide) fun i hi ↦ (gpc i hi).2.2
    · exact frame_apart hF (by decide) fun i hi ↦ poolLow _ ⟨hT, .inl (inRange_ofLt hi)⟩
  have lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F 24) 8 q :=
    fun q hq hs ↦ poolLow q (lockPool q hq) (slot_range_low hF (by omega) hs)
  obtain ⟨G0, G1, hw, hl⟩ := xorGuardCode
  have hpc0 : st.pc = Host.addrOf (K0 + b52Offset + 0) := hpc.trans (by rw [Nat.add_zero])
  refine (guard_run hp hw hl hF x hpc0 hwf hspL (by decide) lockOff).mono fun st' h' ↦ ?_
  rcases h' with ⟨hpc', g⟩ | ⟨-, hpn⟩ | ⟨-, hpo⟩
  · exact ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL,
      Eq.trans hpc' (by rw [Nat.add_assoc K0 b52Offset 10, xguard_eq]), hn, hT, r, g⟩
  · exact absurd hG0 hpn
  · exact absurd hP0 hpo
end

end

#guard_axioms guardG_post
#guard_axioms guard_run
#guard_axioms xorGuardCode
#guard_axioms mulGuardCode
#guard_axioms append_xguard

end ProverX64V3Clmul.Trace.Append.Body
