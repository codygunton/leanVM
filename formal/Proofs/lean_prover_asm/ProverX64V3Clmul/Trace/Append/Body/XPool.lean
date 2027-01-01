module

public import ProverX64V3Clmul.Trace.Append.Body.XHead
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XHead
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# `POOL`'s test in the `XOR` table's publication (x86-64)

`append_xpool`: from `POOL`'s test (`AtXPool`, block 50, `movl POOL+8(%rip), %eax`), with two tasks and two threads at least,
`RowSet::append` reads `POOL`'s `Once` state (`POOL + 8`, 4 bytes) and tests it. It is `0` (initialized), so the branch to `POOL`'s
setup (`.LBB507_85`) is not taken, and the code is at the lock (`AtXLock`, `.LBB507_45`, the first directive of block 51).

The `Once` state's value is the entry's (`PoolPre.pool`, `AppendCallPre.pool` for `2 ≤ C.T`): `POOL`'s 12 bytes are among the
statics (`Statics`), so among the bytes the resize keeps (`PubEntry.pubK`); none of them is `IN_TASK` (`PubPre.itStatics`), so
`XHead.rs` still says they are the entry's (`XHead.pool`). The test writes no memory and only RAX and the flags, so the state at
the lock is `XHead` as at the test (`XHead.of_same`). The lock is not here.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `POOL`'s test is block 50's first directive. -/
theorem xpool_eq : b46Offset + 15 = b50Offset := rfl

/-- The lock is directive 3 of block 50 and block 51. -/
theorem xlock_eq : b50Offset + 3 = b51Offset := rfl

/-- `POOL`'s test (block 50) and the lock's block (51), which the walk does not enter. -/
def xpoolSeg : List Directive := b50 ++ b51

theorem xpoolSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xpoolSeg (K + b50Offset) :=
  Placed.infix hp (isInfixAt_append_of' b50_in_code b50_next b51_in_code)
    (append_ne_nil (ne_nil_of_length b50_length (by decide)))

/-- The test's start: region 0 `POOL`'s 12 bytes, read only. -/
def xpoolS : SState := initRo [0] [12] [] [(poolLabel, 0)]

end

set_option Elab.async false

-- `POOL`'s test, to the lock or `POOL`'s setup.
sym_walk wXPool := run xpoolSeg (jumpTable xpoolSeg) [3] 0 xpoolS

@[expose] public section

section
variable [Host]

/-- **At the lock** (`.LBB507_45`, block 51's first directive): `POOL` initialized, two tasks and two threads at least, the
state at `POOL`'s test (`XHead`). -/
def AtXLock (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, st.pc = Host.addrOf (K0 + b51Offset) ∧ 2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧
    2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 st.data

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {dS dT dJ d2 : DataMem}
  {σT σ σ' : RtState} {hv hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}

/-- **`XHead` depends on the machine only through its memory, RSP, RBX, R13, R15 and the direction flag.** -/
theorem XHead.of_same {md md' : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    (hd : md'.dmem = md.dmem) (hdf : md'.df = md.df) (hsp : reg md' .rsp = reg md .rsp) (hbx : reg md' .rbx = reg md .rbx)
    (h13 : reg md' .r13 = reg md .r13) (h15 : reg md' .r15 = reg md .r15) :
    XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md' := by
  have hf := r.frame
  have hw := r.words
  refine ⟨r.start, r.loop, r.rsz, r.call, r.rt2, hd ▸ r.kept, hd ▸ r.same, hd ▸ r.rs, hd ▸ r.inTask, hd ▸ r.topo,
    hd ▸ r.dst, ⟨hsp.trans hf.rsp, hdf.trans hf.df, hd ▸ hf.cap, hd ▸ hf.ptr, hd ▸ hf.wn, hd ▸ hf.wend, hd ▸ hf.last,
      hd ▸ hf.wtls, hd ▸ hf.wsf, hf.le, fun hk ↦ hd ▸ hf.wpp hk, hd ▸ hf.wP⟩,
    ⟨hd ▸ hw.data, hd ▸ hw.dcap, hd ▸ hw.dptr, hd ▸ hw.dlen, hd ▸ hw.tasks, hd ▸ hw.dst⟩, hd ▸ r.tasks, hd ▸ r.tlive,
    hd ▸ r.saved, hbx.trans r.rbx, h13.trans r.r13, h15.trans r.r15⟩

/-- **`POOL`'s bytes at the head's end are the entry's**: they are statics, so bytes the resize keeps (`PubEntry.pubK`), and none
of them is `IN_TASK` (`PubPre.itStatics`), which is all the head wrote of them (`XHead.rs`). -/
theorem XHead.poolBytes {md : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    (h : AppendCallPre rt S Sw Sd C m) {i : Nat} (hi : i < poolStaticBytes) :
    md.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i) = m.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i) ∧
      (m.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i)).isSome := by
  have hq : InRange (addrOf poolLabel) poolStaticBytes (addrOf poolLabel + BitVec.ofNat 64 i) := inRange_off0 hi (by decide)
  have hk := r.rs.keep _ ⟨((append_call_pre h).pub .xor).pubK _ (.inl (.inr (.inl hq))), fun hit ↦ by
    have e := eq_of_inRange_one hit
    exact h.pub.itStatics (e ▸ .inr (.inl hq))⟩
  exact ⟨hk.1, hk.2.1⟩

/-- **`POOL` at the head's end, with two threads or more**: its word is the pool `C.p` and its `Once` state `0` (initialized), as at
the entry (`PoolPre.pool`). -/
theorem XHead.pool {md : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 md)
    (h : AppendCallPre rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    WordAt md.dmem (addrOf poolLabel) 8 C.p.toNat ∧ WordAt md.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := by
  obtain ⟨hw, hon, -⟩ := (h.pool hT).pool
  have hon' : WordAt m.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 := hon
  refine ⟨hw.of_agree fun i hi ↦ (r.poolBytes h (i := i) (by unfold poolStaticBytes; omega)).1,
    hon'.of_agree fun i hi ↦ ?_⟩
  rw [add_ofNat_add_ofNat]
  exact (r.poolBytes h (i := 8 + i) (by unfold poolStaticBytes; omega)).1

theorem AtXLock.way {K0 : Nat} {st : MachineState} (r : AtXLock K0 rt S C m st) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) :
    ∃ σ, PoolWayNew rt C m σ C.lines st.data.dmem := by
  obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hx⟩ := r
  exact XHead.way hx h hT

/-! ## The run -/

/-- **`POOL`'s test in `RowSet::append`'s `XOR` publication** (x86-64): from `POOL`'s test (`AtXPool`), for a call with
`AppendCallPre`, the pinned code, placed at `K0`, reads `POOL`'s `Once` state, finds it `0` (`XHead.pool`: the entry's, by
`AppendCallPre.pool` with two threads or more), and reaches the lock (`AtXLock`). `POOL`'s setup (`.LBB507_85`) is not reached.
No contract is called: it takes no premise but the call's. -/
theorem append_xpool {K0 : Nat} (hcode : Placed code K0) (h : AppendCallPre rt S Sw Sd C m) {st : MachineState}
    (hs : AtXPool K0 rt S C m st) : Eventually (step1 Host.exe) (AtXLock K0 rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, hpc, hn, hT, r⟩ := hs
  have hp : Placed xpoolSeg (K0 + b50Offset) := xpoolSeg_placed hcode
  obtain ⟨-, hon⟩ := r.pool h hT
  -- The walk: region 0 `POOL`'s 12 bytes, read only.
  let env : Env := { Env.ofMachine st.data [(addrOf poolLabel, poolStaticBytes)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ ?_, h.pub.poolNw⟩, trivial⟩ ?_
    · obtain ⟨e, hs⟩ := r.poolBytes h hi
      show (st.data.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i)).isSome
      rw [e]
      exact hs
    · intro r' r'' b b' m' m'' hr _ h1 _
      have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r' ∈ [0] by rw [show r' = 0 by omega]; exact List.mem_singleton_self 0) hr
  have hm0 : Match env xpoolS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
  have hL : env.load 0 8 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0; exact hon)
  have c_pool : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 0 8 4) (.load 0 8 4)) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env.load 0 8 4) (env.load 0 8 4)) (BitVec.ofNat 64 0)) = false
    rw [hL]; decide
  have hpc0 : st.pc = Host.addrOf (K0 + b50Offset + 0) := hpc.trans (by rw [Nat.add_assoc K0 b46Offset 15, xpool_eq, Nat.add_zero])
  refine walk_then hp wXPool hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pool] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf rfl
    exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2,
      Eq.trans hpc' (by rw [Nat.add_assoc K0 b50Offset 3, xlock_eq]), hn, hT,
      r.of_same hd hm'.df (hm'.regs .rsp _ rfl) (hm'.regs .rbx _ rfl) (hm'.regs .r13 _ rfl) (hm'.regs .r15 _ rfl)⟩

end

end

#guard_axioms append_xpool
#guard_axioms XHead.of_same
#guard_axioms XHead.poolBytes
#guard_axioms XHead.pool
#guard_axioms AtXLock.way

end ProverX64V3Clmul.Trace.Append.Body
