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

end

set_option Elab.async false

-- The attempt, to block 52 or the slow path.
sym_walk wXLock := run xlockSeg (jumpTable xlockSeg) [7] 0 xlockS

@[expose] public section

section
variable [Host]

/-- **The dispatch lock taken**, from the machine `mL` at the lock to `md`: memory changed only at the lock's 4-byte word, now `1`;
RSP, RBX, R15 and the direction flag as at the lock; R13 the pool, R14 the lock's address. -/
structure XLocked (C : CallG) (mL md : MachineData) : Prop where
  kept : Kept mL.dmem md.dmem
  same : SameOutside mL.dmem md.dmem (InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4)
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  df : md.df = mL.df
  rsp : reg md .rsp = reg mL .rsp
  rbx : reg md .rbx = reg mL .rbx
  r15 : reg md .r15 = reg mL .r15
  r13 : reg md .r13 = C.p
  r14 : reg md .r14 = C.p + BitVec.ofNat 64 poolDispatchLock

/-- **The dispatch lock taken** (`.LBB507_46`, block 52's first directive): the state at the lock (`XHead`) at its machine `mL`,
and the attempt's effect from there (`XLocked`). -/
def AtXLocked (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData, st.pc = Host.addrOf (K0 + b52Offset) ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XLocked C mL st.data

end

end

public section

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
    hlock.of_agree fun i hi ↦ hpm _ ⟨hT, .inl (BarFix.sub (inRange_ofLt hi) (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide)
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
  -- The walk: region 0 `POOL`'s 12 bytes, read only; region 1 the `Pool`.
  let env : Env := { Env.ofMachine st.data [(addrOf poolLabel, poolStaticBytes), (C.p, poolBytes)] with roRegions := [0] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ ?_, h.pub.poolNw⟩, ⟨hmapP, hnwP⟩, trivial⟩ ?_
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
  have hb1 : env.regions[1]? = some (C.p, poolBytes) := rfl
  have hL0' : env.load 0 0 8 = BitVec.ofNat 64 C.p.toNat :=
    eval_load (by show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 C.p.toNat
                  rw [add_ofNat_zero]; exact hpw)
  have hL0 : env.load 0 0 8 = C.p := by rw [hL0', ofNat_toNat']
  have hm0 : Match env xlockS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial ⟨?_, trivial⟩
    show env.load 0 0 8 = C.p + BitVec.ofInt 64 0
    rw [hL0, add_ofInt_zero]
  have hL1 : env.load 1 536 4 = BitVec.ofNat 64 0 :=
    eval_load (by
      show WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0
      have := WordAt.zero_sub hfree (o := 0) (m := 4) (by decide)
      rwa [add_ofNat_zero] at this)
  have c_lock : (SBool.cmp .eq .W32 (.lit 0) (.load 1 536 4)).eval env = true := by
    show CmpOp.apply .eq .W32 (BitVec.ofNat 64 0) (env.load 1 536 4) = true
    rw [hL1]; decide
  -- The state after the attempt, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [1] S' = true →
      keepsOff 1 640 [(536, 540)] S'.mem = true → wroteAt 1 536 4 (.lit 1) S'.mem = true →
      S'.reg .rsp = some (.reg .rsp) → S'.reg .rbx = some (.reg .rbx) → S'.reg .r15 = some (.reg .r15) →
      S'.reg .r13 = some (.load 0 0 8) → S'.reg .r14 = some (.bin .add .W64 (.load 0 0 8) (.lit 536)) →
      XLocked C st.data d := by
    intro S' d hm' hwi hko hwl hsp hbx h15 h13 h14
    have kept : Kept st.data.dmem d.dmem := hm'.kept_ro hwf
    have same : SameOutside st.data.dmem d.dmem (InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4) := fun q hq ↦ by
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
    exact ⟨kept, same, lock, hm'.df, hm'.regs .rsp _ hsp, hm'.regs .rbx _ hbx, hm'.regs .r15 _ h15,
      (hm'.regs .r13 _ h13).trans hL0,
      (hm'.regs .r14 _ h14).trans (by
        show BinOp.apply .add .W64 (env.load 0 0 8) (BitVec.ofNat 64 536) = C.p + BitVec.ofNat 64 poolDispatchLock
        rw [hL0, add_apply]
        rfl)⟩
  have hpc0 : st.pc = Host.addrOf (K0 + b51Offset + 0) := hpc.trans (by rw [Nat.add_zero])
  refine walk_then hp wXLock hwf ⟨trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, trivial⟩
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, st.data,
      Eq.trans hpc' (by rw [Nat.add_assoc K0 b51Offset 7, xlocked_eq]), hn, hT, r,
      post hm' (by decide) (by decide +kernel) (by decide) rfl rfl rfl rfl rfl⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_lock] at hc1
    cases hc1

end

end

#guard_axioms append_xlock
#guard_axioms XHead.poolMem
#guard_axioms XHead.lockFree

end ProverX64V3Clmul.Trace.Append.Body
