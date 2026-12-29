module

public import ProverX64V3Clmul.Trace.Append.Body.XPool
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XPool
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The dispatch lock's attempt in the `XOR` table's publication (x86-64)

`append_xlock`: from the lock (`AtXLock`, `.LBB507_45`, block 51), `RowSet::append` loads `POOL`'s word (the pool `C.p`,
`XHead.pool`) into R13, the dispatch lock's address `C.p + 536` (`poolDispatchLock`) into R14, and tries
`lock cmpxchgl %ecx, 536(%r13)` with EAX `0` and ECX `1`.

- The lock's place: `PoolAt`'s word at `p + poolDispatchLock` (5 bytes: the futex word and the poison byte), in the `Pool`'s
  `poolBytes` at `p` (`PoolAt`: data memory, not wrapping around). `p` is `C.p` (`AppendCallPre.pool`, `PoolPre.pool`), and
  `POOL`'s word holds it at the lock (`XHead.pool`).
- Its value: `0` (free) at the entry (`PoolAt`), and the pool's memory (`PoolMem`) is the entry's at the lock (`XHead.poolMem`:
  `EntrySince`, the bytes of the entry not the runtime's, off the call's stack, the header, the old buffer and `IN_TASK`, are as
  at the entry; `EntryOk.shared` places the pool's memory so).
- So the exchange succeeds: the word is `1`, ZF set, the branch to the slow path (`.LBB507_86`, `Mutex::lock_contended`) is not
  taken, and the code is at `.LBB507_46` (block 52, `AtXLocked`). The failure leaf is infeasible.

The machine is sequential: no other thread writes between the entry and the attempt. That the lock is free at the entry is the
call's premise (`PoolPre`, "both locks are free"); no other fact is used.

ONE PROOF FOR THE `XOR` AND THE `MUL` TABLE. The `MUL` table's attempt (blocks 180, 181, `mlockSeg`) is the `XOR` table's but
for the lock's register `lr` (`LockLay`: `XOR` R14, `MUL` RBX). `lockG_post` (an attempt's taken leaf, `LockLeaf L`, gives
`LockedG C L`) and `lock_run` (the attempt at any segment whose walk has its two leaves, the busy one NAMED: `LockContended`,
to `Mutex::lock_contended`) are shared; `xorLockCode` and `mulLockCode` are the two tables' walks (`wXLock`, `wMLock`) and leaves.
`append_xlock` is `lock_run` for the `XOR` table, the busy leaf excluded by the entry's free lock.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- After the attempt is block 52's first directive. -/
theorem xlocked_eq : b51Offset + 7 = b52Offset := rfl

/-- The lock's block (51) and the next (52), which the walk does not enter. -/
def xlockSeg : List Directive := b51 ++ b52

theorem xlockSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xlockSeg (K + b51Offset) :=
  Placed.infix hp (isInfixAt_append_of' b51_in_code b51_next b52_in_code)
    (append_ne_nil (ne_nil_of_length b51_length (by decide)))

/-- The attempt's start: region 0 `POOL`'s 12 bytes, read only; region 1 the `Pool` (at `POOL`'s word). -/
def xlockS : SState := initRo [0] [12, 640] [] [(poolLabel, 0)] [] [(.load 0 0 8, 1, 0)]

/-- **A table's layout for the lock, the guard and the window**, where its pinned instructions differ: the lock's register `lr`
(the dispatch lock's address while the code reads it), the pool's register `pr`, the register `wb` of the workers' bytes `24 T`,
the guard's frame slot `gs`, and as the window's walk names them: the source `cnt` of the task count it stores at `p + 528`, RSP
`sp` and the job's environment `dat` (`F + 96`) it stores at `p + 512`. `held`: the guard stores `lr` in the 8 bytes at `F + gs`,
and RBP is its "was panicking" flag, `0`. Else the 4 bytes at `F + gs` are that flag, `0`, and `lr` keeps the lock's address up to
the release. -/
structure LockLay where
  lr : Reg64
  pr : Reg64
  wb : Reg64
  gs : Nat
  held : Bool
  cnt : Sym
  sp : Sym
  dat : Sym

/-- **What the states from the guard on depend on**, of a table's layout: `LockLay`'s `pr`, `wb` and `gs`, and the guard's form for
the lock's address `a`: the `n` bytes it writes at `F + gs`, their value `word a`, the register `fr` that it fixes to the release
(RBP, or the lock's) and its value `val a`. -/
structure GuardLay where
  pr : Reg64
  wb : Reg64
  gs : Nat
  n : Nat
  word : BitVec 64 → Nat
  fr : Reg64
  val : BitVec 64 → BitVec 64

/-- The guard's part of a layout. -/
def LockLay.guard (L : LockLay) : GuardLay :=
  ⟨L.pr, L.wb, L.gs, bif L.held then 8 else 4, fun a ↦ bif L.held then a.toNat else 0, bif L.held then .rbp else L.lr,
    fun a ↦ bif L.held then 0 else a⟩

/-- The guard's part of the layouts with the lock's address in the frame, the pool in R13 and the workers' bytes in RBX. -/
abbrev heldG (gs : Nat) : GuardLay := ⟨.r13, .rbx, gs, 8, BitVec.toNat, .rbp, fun _ ↦ 0⟩

theorem LockLay.guard_n (L : LockLay) : L.guard.n ≤ 8 := by
  unfold LockLay.guard
  cases L.held
  · exact show (4 : Nat) ≤ 8 by decide
  · exact Nat.le_refl 8

/-- The `XOR` table's layout: the lock in R14, the guard at `F + 24`, the task count from R15, the frame from RSP. -/
def xorLay : LockLay := ⟨.r14, .r13, .rbx, 24, true, .reg .r15, .reg .rsp, .bin .add .W64 (.reg .rsp) (.lit 96)⟩
/-- The `MUL` table's layout: the lock in RBX, the guard at `F + 24`, the task count from R15, the frame from RSP. -/
def mulLay : LockLay := ⟨.rbx, .r13, .rbx, 24, true, .reg .r15, .reg .rsp, .bin .add .W64 (.reg .rsp) (.lit 96)⟩

/-- The `MUL` table's lock (blocks 180, 181). -/
def mlockSeg : List Directive := b180 ++ b181

theorem mlocked_eq : b180Offset + 7 = b181Offset := rfl

theorem mlockSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mlockSeg (K + b180Offset) :=
  Placed.infix hp (isInfixAt_append_of' b180_in_code b180_next b181_in_code)
    (append_ne_nil (ne_nil_of_length b180_length (by decide)))

/-- The attempt's branch: the lock's word `0` (the exchange succeeds). -/
def cLock : SBool := .cmp .eq .W32 (.lit 0) (.load 1 536 4)

/-- **What the attempt's taken leaf does**: it writes only the `Pool`'s lock word (`1`), keeps RSP and R15, loads the pool into
`L.pr` and the lock's address into `L.lr`. -/
def LockLeaf (L : LockLay) (S' : SState) : Prop :=
  writesIn [1] S' = true ∧ keepsOff 1 640 [(536, 540)] S'.mem = true ∧ wroteAt 1 536 4 (.lit 1) S'.mem = true ∧
    S'.reg .rsp = some (.reg .rsp) ∧ S'.reg .r15 = some (.reg .r15) ∧ S'.reg L.pr = some (.load 0 0 8) ∧
    S'.reg L.lr = some (.bin .add .W64 (.load 0 0 8) (.lit 536))

/-- The attempt's environment: region 0 `POOL`'s 12 bytes (read only), region 1 the `Pool`. -/
def lockEnv [Kraken.Labels] (C : CallG) (ms : MachineData) : Env :=
  { Env.ofMachine ms [(addrOf poolLabel, poolStaticBytes), (C.p, poolBytes)] with roRegions := [0] }

end

set_option Elab.async false

-- The attempt, to block 52 or the slow path; the `MUL` table's, to block 181 or its slow path.
sym_walk wXLock := run xlockSeg (jumpTable xlockSeg) [7] 0 xlockS
sym_walk wMLock := run mlockSeg (jumpTable mlockSeg) [7] 0 xlockS

@[expose] public section

section
variable [Host]

/-- **The lock taken, for layout `L`**, from `ms` to `md`: memory changed only at the lock's word (now `1`); RSP, R15, DF kept;
`L.pr` the pool, `L.lr` the lock's address. -/
structure LockedG (C : CallG) (L : LockLay) (ms md : MachineData) : Prop where
  kept : Kept ms.dmem md.dmem
  same : SameOutside ms.dmem md.dmem (InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4)
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  df : md.df = ms.df
  rsp : reg md .rsp = reg ms .rsp
  r15 : reg md .r15 = reg ms .r15
  pr : reg md L.pr = C.p
  lr : reg md L.lr = C.p + BitVec.ofNat 64 poolDispatchLock

/-- **The lock busy** at `ms` (the outcome to `Mutex::lock_contended`): its word not `0`. -/
def LockContended (C : CallG) (ms : MachineData) : Prop :=
  ¬ WordAt ms.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0

/-- **The dispatch lock taken** (`.LBB507_46`, block 52's first directive): the state at the lock (`XHead`) at its machine `mL`,
and the attempt's effect from there (`LockedG` for the `XOR` table's lock register R14). -/
def AtXLocked (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData, st.pc = Host.addrOf (K0 + b52Offset) ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧
    LockedG C xorLay mL st.data

end

end

public section

/-- **The `XOR` table's attempt** (blocks 51, 52): busy out to `_86`, taken with the lock in R14. -/
theorem xorLockCode : ∃ S0 S1, run xlockSeg (jumpTable xlockSeg) [7] 0 xlockS =
    some [{ conds := [(cLock, true)], S := S0, stop := .at 7 },
      { conds := [(cLock, false)], S := S1, stop := .out ".LRowSetAppend_86" }] ∧ LockLeaf xorLay S0 :=
  ⟨_, _, wXLock, by decide, by decide +kernel, by decide, rfl, rfl, rfl, rfl⟩

/-- **The `MUL` table's attempt** (blocks 180, 181): busy out to `_194`, taken with the lock in RBX. -/
theorem mulLockCode : ∃ S0 S1, run mlockSeg (jumpTable mlockSeg) [7] 0 xlockS =
    some [{ conds := [(cLock, true)], S := S0, stop := .at 7 },
      { conds := [(cLock, false)], S := S1, stop := .out ".LRowSetAppend_194" }] ∧ LockLeaf mulLay S0 :=
  ⟨_, _, wMLock, by decide, by decide +kernel, by decide, rfl, rfl, rfl, rfl⟩

/-- A write of `n` bytes of a value below `256 ^ n` leaves the word. -/
theorem wordAt_of_bytesAt_n' {d : DataMem} {a x : BitVec 64} {n : Nat}
    (h : BytesAt d a ((List.range n).map (Sym.byteOf x))) (hx : x.toNat < 256 ^ n) :
    WordAt d a n x.toNat := by
  refine wordAt_of_digits hx fun i hi ↦ ?_
  have := h i (by simp; exact hi)
  rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]

section
variable [Host] {C : CallG} {L : LockLay}

/-! ## The attempt, for any table -/

theorem lockFree_cond {ms : MachineData} (h : WordAt ms.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0) :
    cLock.eval (lockEnv C ms) = true := by
  have hL1 : (lockEnv C ms).load 1 536 4 = BitVec.ofNat 64 0 := eval_load h
  show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) ((lockEnv C ms).load 1 536 4) = true
  rw [hL1]; decide

theorem contended_of {ms : MachineData} (h : cLock.eval (lockEnv C ms) = false) : LockContended C ms :=
  fun h0 ↦ by rw [lockFree_cond h0] at h; cases h

/-- **The attempt's taken leaf gives `LockedG`** (`append_xlock`'s `post`, for layout `L`). -/
theorem lockG_post {ms : MachineData} (hwf : (lockEnv C ms).WFRo) (hL0 : (lockEnv C ms).load 0 0 8 = C.p)
    {S' : SState} {d : MachineData} (hm' : Match (lockEnv C ms) S' d) (hl : LockLeaf L S') : LockedG C L ms d := by
  obtain ⟨hwi, hko, hwl, hsp, h15, h13, h14⟩ := hl
  have hb1 : (lockEnv C ms).regions[1]? = some (C.p, poolBytes) := rfl
  have kept : Kept ms.dmem d.dmem := hm'.kept_ro hwf
  have same : SameOutside ms.dmem d.dmem (InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4) := fun q hq ↦ by
    by_cases hin : InRange C.p poolBytes q
    · have hi : (q - C.p).toNat < 640 := hin
      have hoff : ¬ (536 ≤ (q - C.p).toNat ∧ (q - C.p).toNat < 540) := fun ⟨h1, h2⟩ ↦ hq (by
        unfold InRange poolDispatchLock
        bv_omega)
      have := hm'.mem 1 C.p poolBytes hb1 (q - C.p).toNat hi
      unfold memByte at this
      rw [keepsOff_none hko hi fun ab hab ↦ by
        rw [List.mem_singleton] at hab
        subst hab
        exact hoff, addr_of_sub'] at this
      exact this
    · refine get?_of_unwritten hm' hwf hwi fun r' hr b sz hb hin' ↦ ?_
      rw [List.mem_singleton] at hr
      subst hr
      rw [hb1] at hb
      cases hb
      exact hin hin'
  have lock : WordAt d.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1 := by
    have hb := hm'.bytesAt_write hb1 (o := 536) (n := 4) (by decide) (wroteAt_get hwl)
    refine wordAt_of_digits (v := 1) (by decide) fun i hi ↦ ?_
    have := hb i (by simpa using hi)
    rw [show (536#64 : BitVec 64) = BitVec.ofNat 64 poolDispatchLock from rfl] at this
    rw [this, List.getElem_map, List.getElem_range, Sym.byteOf, Nat.pow_mul]
    rfl
  exact ⟨kept, same, lock, hm'.df, hm'.regs .rsp _ hsp, hm'.regs .r15 _ h15, (hm'.regs L.pr _ h13).trans hL0,
    (hm'.regs L.lr _ h14).trans (by
      show BinOp.apply .add .W64 ((lockEnv C ms).load 0 0 8) (BitVec.ofNat 64 536) = C.p + BitVec.ofNat 64 poolDispatchLock
      rw [hL0, add_apply]
      rfl)⟩

/-- **The attempt**, at a segment `seg` placed at `K` whose walk has the attempt's two leaves (the taken one at `7`, `LockLeaf L`;
the busy one out to `lc`): the lock taken (`LockedG`) at `K + 7`, or `Mutex::lock_contended`'s path with the lock busy. -/
theorem lock_run {K : Nat} {seg : List Directive} (hp : Placed seg K) {S0 S1 : SState} {lc : Label}
    (hw : run seg (jumpTable seg) [7] 0 xlockS =
      some [{ conds := [(cLock, true)], S := S0, stop := .at 7 }, { conds := [(cLock, false)], S := S1, stop := .out lc }])
    (hl : LockLeaf L S0) {st : MachineState} (hpc : st.pc = Host.addrOf (K + 0))
    (hwf : (lockEnv C st.data).WFRo) (hL0 : (lockEnv C st.data).load 0 0 8 = C.p) :
    Eventually (step1 Host.exe) (fun st' ↦ (st'.pc = Host.addrOf (K + 7) ∧ LockedG C L st.data st'.data) ∨
      (st'.pc = Kraken.label! lc ∧ LockContended C st.data)) st := by
  have hm0 : Match (lockEnv C st.data) xlockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    show (lockEnv C st.data).load 0 0 8 = C.p + BitVec.ofInt 64 0
    rw [hL0, add_ofInt_zero]
  refine walk_then hp hw hwf ⟨trivial, trivial, trivial⟩ hpc hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ (.inl ⟨hpc', lockG_post hwf hL0 hm' hl⟩)
  · rintro st' ⟨-, ⟨hc1, -⟩, hpc'⟩
    exact .done _ (.inr ⟨hpc', contended_of hc1⟩)

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {dS dT dJ d2 : DataMem}
  {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **The pool's memory at the head's end is the entry's** (two threads or more): `EntrySince` at the head's end, and the pool's
memory is mapped at the entry, not the runtime's, off the call's stack and off the regions the call writes (`EntryOk.shared`). -/
theorem XHead.poolMem {md : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∀ q, PoolMem C.p C.wp C.T m.dmem q → md.dmem.get? q = m.dmem.get? q := by
  have hp := h.toAppendCallPre
  have e : EntrySince rt S C .xor m σ' md.dmem :=
    ((EntrySince.of_resize hp r.start r.loop r.rsz).tls hp r.call r.rt2).head hp r.kept r.same r.rs.rt
  have E := h.entry hT .xor
  have regB : ∀ {b}, b ∈ (C.hc0 .xor).block 24 → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))
  have bufR : ∀ {q}, InRegions ((C.hc0 .xor).block 24) q → InRegions C.regs q := fun ⟨b, hb, hin⟩ ↦ ⟨b, regB hb, hin⟩
  have hdrR : ∀ {q}, C.Hdr .xor q → InRegions C.regs q := fun hq ↦
    ⟨(C.sf, 192), List.mem_cons_self, Tbl.hdr_rows h.sfNw .xor hq⟩
  have itR : ∀ {q}, InRange C.it 1 q → InRegions C.regs q := fun hq ↦
    ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩
  intro q hq
  have h' := E.shared.2.2.2.1 q (.inl (.inl hq))
  have hn : ¬ InRegions C.regs q := fun ⟨r, hr, hin⟩ ↦ h'.2.2.2 ⟨r, List.mem_append_right _ hr, hin⟩
  exact e.same q ((h.pool hT).pool.2.2.2.2.2.2.2.2.2.2.2.1 q hq) h'.2.1 h'.1 (fun hq ↦ hn (hdrR hq)) (fun hq ↦ hn (bufR hq))
    fun hq ↦ hn (itR hq)

/-- **The pool at the head's end** (two threads or more): its `poolBytes` data memory, not wrapping around, apart from `POOL`'s
12 bytes, and the dispatch lock's word (with the poison byte) `0`, free. -/
theorem XHead.lockFree {md : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    Mapped md.dmem C.p ProverAsm.Runtime.poolBytes ∧ NoWrap C.p ProverAsm.Runtime.poolBytes ∧
      Apart C.p ProverAsm.Runtime.poolBytes (addrOf poolLabel) poolStaticBytes ∧
      WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 5 0 := by
  have hpm := r.poolMem h hT
  obtain ⟨-, -, hmap, hnw, hlock, -⟩ := (h.pool hT).pool
  refine ⟨fun i hi ↦ ?_, hnw, apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      ((h.pool hT).statics _ ⟨hT, .inl hin⟩).1 (.inr (.inl (inRange_ofLt hi))),
    hlock.of_agree fun i hi ↦ hpm _ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi)
      (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide)
      (by decide))⟩⟩
  rw [hpm _ ⟨hT, .inl (inRange_ofLt hi)⟩]
  exact hmap i hi

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-! ## The run -/

/-- **The dispatch lock's attempt in `RowSet::append`'s `XOR` publication** (x86-64): from the lock (`AtXLock`), for a call with
`AppendCallSite`, the pinned code, placed at `K0`, loads the pool `C.p` from `POOL`, and its `lock cmpxchg` on the dispatch lock's
word `C.p + 536` (`0`: `XHead.lockFree`) succeeds: the word is `1` and the code is at `.LBB507_46` (`AtXLocked`). The slow path
(`.LBB507_86`) is not reached. No contract is called. -/
theorem append_xlock {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXLock K0 rt S C m st) : Eventually (step1 Host.exe) (AtXLocked K0 rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc, hn, hT, r⟩ := hs
  have hp : Placed xlockSeg (K0 + b51Offset) := xlockSeg_placed hcode
  obtain ⟨hpw, -⟩ := r.pool h.toAppendCallPre hT
  obtain ⟨hmapP, hnwP, hap, hfree⟩ := r.lockFree h hT
  have hwf : (lockEnv C st.data).WFRo := by
    refine Env.wf_of_ro (env := lockEnv C st.data) ⟨⟨fun i hi ↦ ?_, h.pub.poolNw⟩, ⟨hmapP, hnwP⟩, trivial⟩ ?_
    · obtain ⟨e, hs⟩ := r.poolBytes h.toAppendCallPre hi
      show (st.data.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i)).isSome
      rw [e]
      exact hs
    · intro r' r'' b b' m' m'' hr hne h1 h2
      have hr2 : r' < 2 := (List.getElem?_eq_some_iff.mp h1).1
      have hr2' : r'' < 2 := (List.getElem?_eq_some_iff.mp h2).1
      have hr1 : r' = 1 := by
        rcases (show r' = 0 ∨ r' = 1 by omega) with rfl | rfl
        · exact absurd (List.mem_singleton_self 0) hr
        · rfl
      subst hr1
      obtain rfl : r'' = 0 := by omega
      cases h1
      cases h2
      exact hap
  have hL0' : (lockEnv C st.data).load 0 0 8 = BitVec.ofNat 64 C.p.toNat :=
    eval_load (by show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 C.p.toNat
                  rw [add_ofNat_zero]; exact hpw)
  have hL0 : (lockEnv C st.data).load 0 0 8 = C.p := by rw [hL0', ofNat_toNat']
  have hfree4 : WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0 := by
    have := WordAt.zero_sub hfree (o := 0) (m := 4) (by decide)
    rwa [add_ofNat_zero] at this
  obtain ⟨S0, S1, hw, hl⟩ := xorLockCode
  have hpc0 : st.pc = Host.addrOf (K0 + b51Offset + 0) := hpc.trans (by rw [Nat.add_zero])
  refine (lock_run hp hw hl hpc0 hwf hL0).mono fun st' h' ↦ ?_
  rcases h' with ⟨hpc', hx⟩ | ⟨-, hc⟩
  · exact ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, st.data,
      Eq.trans hpc' (by rw [Nat.add_assoc K0 b51Offset 7, xlocked_eq]), hn, hT, r, hx⟩
  · exact absurd hfree4 hc
end

end

#guard_axioms lockG_post
#guard_axioms lock_run
#guard_axioms xorLockCode
#guard_axioms mulLockCode
#guard_axioms append_xlock
#guard_axioms XHead.poolMem
#guard_axioms XHead.lockFree

end ProverX64V3Clmul.Trace.Append.Body
