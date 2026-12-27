module

public import ProverX64V3Clmul.Trace.Append.Body.XGuard
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XGuard
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The job's window in the `XOR` table's publication (x86-64)

`append_xwin`: with the dispatch lock taken and its guard set up (`AtXGuarded`, `.LBB507_48`, block 54), `RowSet::append`
writes the job into the `Pool` at `C.p` (`POOL`'s word, `XHead.pool`), at `PoolAt`'s offsets:

- `Pool::job` (`poolJob`, 512): the environment `F + 96` (the job's words, `XWords`), the vtable `Tbl.vt .xor`, the task count
  (R15, `XHead.r15`);
- `Pool::counter` (128), `Pool::exited` (384) and `Pool::entry` (256) `0`;
- the generation at `0`, plus one (`lock incq`: the machine is sequential, so its old value is the lock's);

then reads the workers' count (`poolWorkersLen`, 584: `T`, `PoolAt.workers` at the entry, the entry's at the lock by
`XHead.poolMem`, not written since) and computes the workers' bytes `24 T` in RBX. `T` is not `0` and `24 T` is not `24`
(`2 ≤ T`, `24 T ≤ 2^64` by `PoolAt.array`), so neither the empty-pool panic (`.LBB507_89`) nor `drain`'s call without a wake
(`.LBB507_50`) is reached: the code is at the wake loop's setup (`.LBB507_75`, `AtXWake`), before any wake and before the lock's
release.

The writes are exactly the window's bytes (`WinW`), all in the `Pool`'s `poolBytes` and off the lock's word (`WinW.pool`), and off
the frame (the pool's memory is not `low`, `EntryOk.shared`). The state is the lock's (`XHead` at its machine `mL`) with what
changed since (`XWin`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- The window's blocks (54, 55) and `drain`'s call (56), which the walk does not enter. -/
def xwinSeg : List Directive := b54 ++ (b55 ++ b56)

theorem xwinSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed xwinSeg (K + b54Offset) :=
  Placed.infix hp (isInfixAt_append_of' b54_in_code b54_next (isInfixAt_append_of' b55_in_code b55_next b56_in_code))
    (append_ne_nil (ne_nil_of_length b54_length (by decide)))

/-- The window's start: region 0 the `Pool` (R13). -/
def xwinS : SState := initRo [] [640] [(.r13, .ptr 0 0)]

/-- **The window's bytes** in the `Pool` at `p`: the generation (`0`), `counter`, `entry`, `exited` (8 bytes each) and `job`
(24 bytes). -/
def WinW (p q : BitVec 64) : Prop :=
  InRange p 8 q ∨ InRange (p + BitVec.ofNat 64 poolCounter) 8 q ∨ InRange (p + BitVec.ofNat 64 poolEntry) 8 q ∨
    InRange (p + BitVec.ofNat 64 poolExited) 8 q ∨ InRange (p + BitVec.ofNat 64 poolJob) 24 q

/-- **The window is in the `Pool`, off the dispatch lock's word.** -/
theorem WinW.pool {p q : BitVec 64} (h : WinW p q) :
    InRange p poolBytes q ∧ ¬ InRange (p + BitVec.ofNat 64 poolDispatchLock) 4 q := by
  unfold WinW InRange poolCounter poolEntry poolExited poolJob poolBytes poolDispatchLock at *
  constructor <;> bv_omega

end

set_option Elab.async false

-- The window, to the wake loop's setup, the empty-pool panic or `drain`'s call.
sym_walk wXWin := run xwinSeg (jumpTable xwinSeg) [17] 0 xwinS

@[expose] public section

section
variable [Host]

/-- **The job's window written**, for `n` tasks, from the machine `mL` at the lock to `md`: memory changed only at the lock's word
(now `1`), the guard's word (the lock's address) and the window (`WinW`): the generation plus one, the counter, `entry` and
`exited` `0`, the job's environment `F + 96`, vtable `Tbl.vt .xor` and task count `n`; RSP, R15 and the direction flag as at the
lock; R13 the pool, R14 the lock's address, RBX the workers' bytes `24 T`, RBP `0`. -/
structure XWin (C : CallG) (n : Nat) (mL md : MachineData) : Prop where
  kept : Kept mL.dmem md.dmem
  same : SameOutside mL.dmem md.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F 24) 8 q ∨ WinW C.p q)
  lock : WordAt md.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 1
  guard : WordAt md.dmem (slot C.F 24) 8 (C.p + BitVec.ofNat 64 poolDispatchLock).toNat
  gen : WordAt md.dmem C.p 8 (BitVec.ofNat 64 (wordOf mL.dmem C.p 8) + BitVec.ofNat 64 1).toNat
  counter : WordAt md.dmem (C.p + BitVec.ofNat 64 poolCounter) 8 0
  entry : WordAt md.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt md.dmem (C.p + BitVec.ofNat 64 poolExited) 8 0
  data : WordAt md.dmem (C.p + BitVec.ofNat 64 poolJob) 8 (slot C.F 96).toNat
  vtable : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 8)) 8 (Tbl.vt .xor).toNat
  tasks : WordAt md.dmem (C.p + BitVec.ofNat 64 (poolJob + 16)) 8 n
  df : md.df = mL.df
  rsp : reg md .rsp = reg mL .rsp
  r15 : reg md .r15 = reg mL .r15
  r13 : reg md .r13 = C.p
  r14 : reg md .r14 = C.p + BitVec.ofNat 64 poolDispatchLock
  rbx : reg md .rbx = BitVec.ofNat 64 (24 * C.T)
  rbp : reg md .rbp = 0

/-- **At the wake loop's setup** (`.LBB507_75`): the state at the lock (`XHead`) at its machine `mL`, and what changed since
(`XWin`). -/
def AtXWake (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (st : MachineState) : Prop :=
  ∃ dS σT hv dT σ hc cp dp dJ σ' d2, ∃ mL : MachineData, st.pc = Kraken.label! ".LRowSetAppend_75" ∧
    2 ≤ (C.Q .xor).idx (C.Q .xor).P 0 ∧ 2 ≤ C.T ∧ XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL ∧
    XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL st.data

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- The live blocks that the lock's state names stay live and mapped after the window. -/
theorem XWin.blocksLive {n : Nat} {mL md : MachineData} (x : XWin C n mL md) {σ : RtState} {bs : List (BitVec 64 × Nat)}
    (h : BlocksLive σ mL.dmem bs) : BlocksLive σ md.dmem bs :=
  fun b hb ↦ ⟨(h b hb).1, fun i hi ↦ x.kept _ ((h b hb).2.1 i hi), (h b hb).2.2⟩

/-! ## The run -/

/-- **The job's window in `RowSet::append`'s `XOR` publication** (x86-64): from the guard (`AtXGuarded`), for a call with
`AppendCallSite`, the pinned code, placed at `K0`, writes the job into the `Pool` (`XWin`) and reaches the wake loop's setup
(`AtXWake`). The empty-pool panic (`.LBB507_89`) and `drain`'s call without a wake (`.LBB507_50`) are not reached (`2 ≤ T`). No
contract is called. -/
theorem append_xwin {K0 : Nat} (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {st : MachineState}
    (hs : AtXGuarded K0 rt S C m st) : Eventually (step1 Host.exe) (AtXWake rt S C m) st := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, hpc, hn, hT, r, x⟩ := hs
  have hP := h.toAppendCallPre
  have hp : Placed xwinSeg (K0 + b54Offset) := xwinSeg_placed hcode
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  have hpa := (h.pool hT).pool
  obtain ⟨hmapP, hnwP, -, -⟩ := r.lockFree h hT
  have hsp : reg st.data .rsp = C.F := x.rsp.trans r.frame.rsp
  have hn64 : (C.Q .xor).idx (C.Q .xor).P 0 < 2 ^ 64 := by
    have := r.frame.le
    have := hv.cap.isLt
    omega
  have h24 : 24 * C.T < 2 ^ 64 := mul24_lt (by
    have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : C.T < 2 ^ 64 := by omega
  -- The pool's memory is off the frame; at the guard it is the lock's but for the lock's word.
  have poolLow : ∀ q, PoolMem C.p C.wp C.T m.dmem q → ¬ low C.F S q := fun q hq hl ↦
    (E.shared.2.2.2.1 q (.inl (.inl hq))).1 (hP.low_scr hl)
  have stL : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q →
      st.data.dmem.get? q = mL.dmem.get? q := fun q hq hl ↦
    x.same q fun hw ↦ hw.elim hl fun hs ↦ poolLow q ⟨hT, .inl hq⟩ (slot_range_low hF (by omega) hs)
  have inPool : ∀ {o k i : Nat}, o + k ≤ 640 → i < k →
      InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hi ↦ by
    unfold InRange ProverAsm.Runtime.poolBytes; bv_omega
  have offLock : ∀ {o k i : Nat}, o + k ≤ 640 → o + k ≤ 536 ∨ 540 ≤ o → i < k →
      ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 (C.p + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun ho hl hi ↦ by
    unfold InRange poolDispatchLock; bv_omega
  have poolSt : ∀ {o k v : Nat}, o + k ≤ 640 → o + k ≤ 536 ∨ 540 ≤ o → WordAt m.dmem (C.p + BitVec.ofNat 64 o) k v →
      WordAt st.data.dmem (C.p + BitVec.ofNat 64 o) k v := fun ho hl hw ↦ hw.of_agree fun i hi ↦
    (stL _ (inPool ho hi) (offLock ho hl hi)).trans (r.poolMem h hT _ ⟨hT, .inl (inPool ho hi)⟩)
  have hLen : WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolWorkersLen) 8 C.T :=
    poolSt (by decide) (by decide) (PoolAt.workers hpa).2
  have hgenL : WordAt mL.dmem C.p 8 (wordOf mL.dmem C.p 8) :=
    ⟨fun i hi ↦ hmapP i (by unfold ProverAsm.Runtime.poolBytes; omega), rfl⟩
  have hgenS : WordAt st.data.dmem (C.p + BitVec.ofNat 64 0) 8 (wordOf mL.dmem C.p 8) := by
    rw [add_ofNat_zero]
    exact hgenL.of_agree fun i hi ↦ by
      have := stL (C.p + BitVec.ofNat 64 0 + BitVec.ofNat 64 i) (inPool (o := 0) (k := 8) (by decide) hi)
        (offLock (o := 0) (k := 8) (by decide) (by decide) hi)
      rwa [add_ofNat_zero] at this
  -- The walk: region 0 the `Pool`.
  let env : Env := { Env.ofMachine st.data [(C.p, ProverAsm.Runtime.poolBytes)] with roRegions := [] }
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨fun i hi ↦ x.kept _ (hmapP i hi), hnwP⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' _ hne h1 h2
    have h1' : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r'' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hb0 : env.regions[0]? = some (C.p, ProverAsm.Runtime.poolBytes) := rfl
  have hm0 : Match env xwinS st.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg st.data .r13 = C.p + BitVec.ofInt 64 0
    rw [x.r13, add_ofInt_zero]
  have hLlen : env.load 0 584 8 = BitVec.ofNat 64 C.T := eval_load hLen
  have hL0 : env.load 0 0 8 = BitVec.ofNat 64 (wordOf mL.dmem C.p 8) := eval_load hgenS
  have e24 : (Sym.bin .add .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3)) (.lit 2))).eval env = BitVec.ofNat 64 (24 * C.T) := by
    show BinOp.apply .add .W64 (BinOp.apply .shl .W64 (env.load 0 584 8) (BitVec.ofNat 64 3))
      (BinOp.apply .mul .W64 (BinOp.apply .shl .W64 (env.load 0 584 8) (BitVec.ofNat 64 3))
        (BitVec.ofNat 64 2)) = _
    rw [hLlen, shl_apply _ _ (by decide), mul_apply, add_ofNat_apply]
    congr 1
    omega
  have and64 : ∀ a : BitVec 64, BinOp.apply .and .W64 a a = a := fun a ↦ by
    apply BitVec.eq_of_toNat_eq
    simp [BinOp.apply, NativeRustcX64.Sym.ext, NativeRustcX64.Sym.low, Width.bits]
  have c_len : (SBool.cmp .eq .W64 (.bin .and .W64 (.load 0 584 8) (.load 0 584 8)) (.lit 0)).eval env = false := by
    show CmpOp.apply .eq .W64 (BinOp.apply .and .W64 (env.load 0 584 8) (env.load 0 584 8)) (BitVec.ofNat 64 0) = false
    rw [hLlen, and64, eq_apply hTlt (by decide)]
    simp only [decide_eq_false_iff_not]; omega
  have c_24 : ((SBool.cmp .eq .W64 (.bin .add .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3)) (.lit 2))) (.lit 24)).not).eval env = true := by
    show (!CmpOp.apply .eq .W64 ((Sym.bin .add .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3))
      (.bin .mul .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3)) (.lit 2))).eval env) (BitVec.ofNat 64 24)) = true
    rw [e24, eq_apply h24 (by decide)]
    simp only [Bool.not_eq_true', decide_eq_false_iff_not]; omega
  -- The state after the window, from a leaf's facts.
  have post : ∀ {S' : SState} {d : MachineData}, Match env S' d → writesIn [0] S' = true →
      keepsOff 0 640 [(0, 8), (128, 136), (256, 264), (384, 392), (512, 536)] S'.mem = true →
      wroteAt 0 0 8 (.bin .add .W64 (.load 0 0 8) (.lit 1)) S'.mem = true → wroteAt 0 128 8 (.lit 0) S'.mem = true →
      wroteAt 0 256 8 (.lit 0) S'.mem = true → wroteAt 0 384 8 (.lit 0) S'.mem = true →
      wroteAt 0 512 8 (.bin .add .W64 (.reg .rsp) (.lit 96)) S'.mem = true →
      wroteAt 0 520 8 (.label (Tbl.vtLabel .xor)) S'.mem = true → wroteAt 0 528 8 (.reg .r15) S'.mem = true →
      S'.reg .rsp = some (.reg .rsp) → S'.reg .r15 = some (.reg .r15) → S'.reg .r13 = some (.ptr 0 0) →
      S'.reg .r14 = some (.reg .r14) → S'.reg .rbp = some (.reg .rbp) →
      S'.reg .rbx = some (.bin .add .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3))
        (.bin .mul .W64 (.bin .shl .W64 (.load 0 584 8) (.lit 3)) (.lit 2))) →
      XWin C ((C.Q .xor).idx (C.Q .xor).P 0) mL d := by
    intro S' d hm hwi hko w0 w128 w256 w384 w512 w520 w528 hsp' h15 h13 h14 hbp hbx
    have kept : Kept st.data.dmem d.dmem := hm.kept_ro hwf
    have wr : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 640 → wroteAt 0 o 8 v S'.mem = true →
        WordAt d.dmem (C.p + BitVec.ofNat 64 o) 8 (v.eval env).toNat := fun ho hw ↦
      wordAt_of_bytesAt (hm.bytesAt_write hb0 ho (wroteAt_get hw))
    -- Off the window, memory is as at the guard.
    have sameW : ∀ q, ¬ WinW C.p q → d.dmem.get? q = st.data.dmem.get? q := fun q hq ↦ by
      by_cases hin : InRange C.p ProverAsm.Runtime.poolBytes q
      · have hi : (q - C.p).toNat < 640 := hin
        have hoff : ∀ ab ∈ [((0 : Nat), (8 : Nat)), (128, 136), (256, 264), (384, 392), (512, 536)],
            ¬ (ab.1 ≤ (q - C.p).toNat ∧ (q - C.p).toNat < ab.2) := by
          intro ab hab ⟨h1, h2⟩
          simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
          refine hq ?_
          unfold WinW InRange poolCounter poolEntry poolExited poolJob
          rcases hab with rfl | rfl | rfl | rfl | rfl <;> simp only at h1 h2 <;> bv_omega
        have := hm.mem 0 C.p ProverAsm.Runtime.poolBytes hb0 (q - C.p).toNat hi
        unfold memByte at this
        rw [keepsOff_none hko hi hoff, addr_of_sub'] at this
        exact this
      · refine get?_of_unwritten hm hwf hwi fun r' hr b sz hb hin' ↦ ?_
        rw [List.mem_singleton] at hr
        subst hr
        rw [hb0] at hb
        cases hb
        exact hin hin'
    have winOff : ∀ q, WinW C.p q → ¬ InRange (slot C.F 24) 8 q := fun q hw hs ↦
      poolLow q ⟨hT, .inl hw.pool.1⟩ (slot_range_low hF (by omega) hs)
    have eData : (Sym.bin .add .W64 (.reg .rsp) (.lit 96)).eval env = slot C.F 96 := by
      show BinOp.apply .add .W64 (reg st.data .rsp) (BitVec.ofNat 64 96) = _
      rw [hsp, add_apply]
      rfl
    have eTasks : ((Sym.reg .r15).eval env).toNat = (C.Q .xor).idx (C.Q .xor).P 0 := by
      show (reg st.data .r15).toNat = _
      rw [x.r15, r.r15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
    have eGen : ((Sym.bin .add .W64 (.load 0 0 8) (.lit 1)).eval env) =
        BitVec.ofNat 64 (wordOf mL.dmem C.p 8) + BitVec.ofNat 64 1 := by
      show BinOp.apply .add .W64 (env.load 0 0 8) (BitVec.ofNat 64 1) = _
      rw [hL0, add_apply]
    have hgen := wr (o := 0) (by decide) w0
    rw [add_ofNat_zero, eGen] at hgen
    have hdata := wr (by decide) w512
    rw [eData] at hdata
    have htasks := wr (by decide) w528
    rw [eTasks] at htasks
    exact ⟨fun q hq ↦ kept q (x.kept q hq), fun q hq ↦ by
        simp only [not_or] at hq
        exact (sameW q hq.2.2).trans (x.same q (not_or.2 ⟨hq.1, hq.2.1⟩)),
      x.lock.of_agree fun i hi ↦ sameW _ fun hw ↦ hw.pool.2 (inRange_ofLt hi),
      x.guard.of_agree fun i hi ↦ sameW _ fun hw ↦ winOff _ hw (inRange_ofLt hi),
      hgen, wr (by decide) w128, wr (by decide) w256, wr (by decide) w384, hdata, wr (by decide) w520, htasks,
      hm.df.trans x.df, (hm.regs .rsp _ hsp').trans x.rsp, (hm.regs .r15 _ h15).trans x.r15,
      (hm.regs .r13 _ h13).trans (add_ofInt_zero C.p), (hm.regs .r14 _ h14).trans x.r14,
      (hm.regs .rbx _ hbx).trans e24, (hm.regs .rbp _ hbp).trans x.rbp⟩
  have hpc0 : st.pc = Host.addrOf (K0 + b54Offset + 0) := hpc.trans (by rw [Nat.add_zero])
  refine walk_then hp wXWin hwf ⟨trivial, trivial, trivial, trivial⟩ hpc0 hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_len] at hc1
    cases hc1
  · rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, mL, hpc', hn, hT, r,
      post hm' (by decide) (by decide +kernel) (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)
        (by decide) rfl rfl rfl rfl rfl rfl⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_24] at hc1
    cases hc1

end

end

#guard_axioms WinW.pool
#guard_axioms XWin.blocksLive
#guard_axioms append_xwin

end ProverX64V3Clmul.Trace.Append.Body
