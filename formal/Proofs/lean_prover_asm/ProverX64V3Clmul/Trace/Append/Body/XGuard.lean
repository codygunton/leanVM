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
  apart from the pool's memory (`PoolPre.statics`), so the lock's write left it (`XLocked.same`).
- The poison byte is `0`: byte 4 of `PoolAt`'s 5-byte dispatch lock word at the entry, the entry's at the lock
  (`XHead.lockFree`), and not among the 4 bytes the lock wrote (`XLocked.same`).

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

/-- The guard's start: region 0 the frame (RSP its `8`), region 1 `GLOBAL_PANIC_COUNT`, region 2 the `Pool` (R13), both read
only. -/
def xguardS : SState := initRo [1, 2] [176, 8, 640] [(.rsp, .ptr 0 8), (.r13, .ptr 2 0)] [(globalPanicCountLabel, 1)]

end

set_option Elab.async false

-- The guard, to the window or the panicking or poisoned paths.
sym_walk wXGuard := run xguardSeg (jumpTable xguardSeg) [10] 0 xguardS

@[expose] public section

section
variable [Host]

/-- **The lock taken and its guard set up**, from the machine `mL` at the lock to `md`: memory changed only at the lock's 4-byte
word, now `1`, and the guard's word at `F + 24`, now the lock's address; RSP, RBX, R15 and the direction flag as at the lock;
R13 the pool, R14 the lock's address, RBP `0` (no thread was panicking). -/
structure XGuard (C : CallG) (mL md : MachineData) : Prop where
  kept : Kept mL.dmem md.dmem
  same : SameOutside mL.dmem md.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F 24) 8 q)
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  guard : WordAt md.dmem (slot C.F 24) 8 (C.p + BitVec.ofNat 64 poolDispatchLock).toNat
  df : md.df = mL.df
  rsp : reg md .rsp = reg mL .rsp
  rbx : reg md .rbx = reg mL .rbx
  r15 : reg md .r15 = reg mL .r15
  r13 : reg md .r13 = C.p
  r14 : reg md .r14 = C.p + BitVec.ofNat 64 poolDispatchLock
  rbp : reg md .rbp = 0

/-- **At the window** (`.LBB507_48`, block 54's first directive): the state at the lock (`XHead`) at its machine `mL`, and what
changed since (`XGuard`). -/
def AtXGuarded (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData, st.pc = Host.addrOf (K0 + b54Offset) ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧ XGuard C mL st.data

end

end

public section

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
  have hsp : reg st.data .rsp = C.F := x.rsp.trans hspL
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
  let env : Env := { Env.ofMachine st.data [(C.F - 8#64, 176), (addrOf globalPanicCountLabel, 8),
    (C.p, ProverAsm.Runtime.poolBytes)] with roRegions := [1, 2] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ x.kept _ (r.rs.lowOk _ (frame_low hF hi)).1, hF.noWrap⟩,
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
  have hb0 : env.regions[0]? = some (C.F - 8#64, 176) := rfl
  have hm0 : Match env xguardS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ ⟨rfl, trivial⟩ trivial trivial
    · show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [hsp, fb_add8]
    · show reg st.data .r13 = C.p + BitVec.ofInt 64 0
      rw [x.r13, add_ofInt_zero]
  have hG : env.load 1 0 8 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf globalPanicCountLabel + BitVec.ofNat 64 0) 8 0
                  rw [add_ofNat_zero]; exact hG0)
  have hPo : env.load 2 540 1 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (C.p + BitVec.ofNat 64 540) 1 0; exact hP0)
  have c_pan : ((SBool.cmp .eq .W64 (.bin .and .W64 (.bin .shl .W64 (.load 1 0 8) (.lit 1))
      (.bin .shl .W64 (.load 1 0 8) (.lit 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (BinOp.apply .shl .W64 (env.load 1 0 8) (BitVec.ofNat 64 1))
      (BinOp.apply .shl .W64 (env.load 1 0 8) (BitVec.ofNat 64 1))) (BitVec.ofNat 64 0)) = false
    rw [hG]; decide
  have c_poi : ((SBool.cmp .eq .W8 (.bin .and .W8 (.un (.zext .W8) .W32 (.load 2 540 1))
      (.un (.zext .W8) .W32 (.load 2 540 1))) (.lit 0)).not).eval env = false := by
    show (!CmpOp.apply .eq .W8 (BinOp.apply .and .W8 (UnOp.apply (.zext .W8) .W32 (env.load 2 540 1))
      (UnOp.apply (.zext .W8) .W32 (env.load 2 540 1))) (BitVec.ofNat 64 0)) = false
    rw [hPo]; decide
  -- The state after the guard, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      keepsOff 0 176 [(32, 40)] S'.mem = true → wroteAt 0 (24 + 8) 8 (.reg .r14) S'.mem = true →
      S'.reg .rsp = some (.ptr 0 8) → S'.reg .rbx = some (.reg .rbx) → S'.reg .r15 = some (.reg .r15) →
      S'.reg .r13 = some (.ptr 2 0) → S'.reg .r14 = some (.reg .r14) → S'.reg .rbp = some (.lit 0) →
      XGuard C mL d := by
    intro S' d hm hwi hko hwg hsp' hbx h15 h13 h14 hbp
    have kept : Kept st.data.dmem d.dmem := hm.kept_ro hwf
    -- Off the guard's word, memory is as before the guard.
    have sameS : ∀ q, ¬ InRange (slot C.F 24) 8 q → d.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
      frame_same hm hwf hb0 (rs := []) hwi (P := fun i ↦ 32 ≤ i ∧ i < 40)
        (fun i hi hP ↦ keepsOff_none hko hi fun ab hab hab' ↦ hP (by
          rw [List.mem_singleton] at hab
          subst hab
          exact hab'))
        (fun hin hP ↦ hq (frame_slot_of_off hF hin (o := 24) (n := 8) (by omega) hP.1 hP.2))
        fun _ hr ↦ absurd hr List.not_mem_nil
    have lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F 24) 8 q :=
      fun q hq hs ↦ poolLow q (lockPool q hq) (slot_range_low hF (by omega) hs)
    have hg := frame_write hm hb0 (o := 24) (by omega) (wroteAt_get hwg)
    refine ⟨fun q hq ↦ kept q (x.kept q hq), fun q hq ↦ ?_, x.lock.of_agree fun i hi ↦ sameS _ (lockOff _ (inRange_ofLt hi)),
      ?_, hm.df.trans x.df, ((hm.regs .rsp _ hsp').trans (fb_add8 C.F)).trans hspL.symm,
      (hm.regs .rbx _ hbx).trans x.rbx, (hm.regs .r15 _ h15).trans x.r15,
      (hm.regs .r13 _ h13).trans (add_ofInt_zero C.p), (hm.regs .r14 _ h14).trans x.r14, hm.regs .rbp _ hbp⟩
    · simp only [not_or] at hq
      exact (sameS q hq.2).trans (x.same q hq.1)
    · have e : ((Sym.reg .r14).eval env) = C.p + BitVec.ofNat 64 poolDispatchLock := x.r14
      rw [e] at hg
      exact hg
  have hpc0 : st.pc = Host.addrOf (K0 + b52Offset + 0) := hpc.trans (by rw [Nat.add_zero])
  refine walk_then hp wXGuard hwf ⟨trivial, trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pan] at hc1
    cases hc1
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_poi] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL,
      Eq.trans hpc' (by rw [Nat.add_assoc K0 b52Offset 10, xguard_eq]), hn, hT, r,
      post hm' (by decide) (by decide) (by decide) rfl rfl rfl rfl rfl rfl⟩

end

end

#guard_axioms append_xguard

end ProverX64V3Clmul.Trace.Append.Body
