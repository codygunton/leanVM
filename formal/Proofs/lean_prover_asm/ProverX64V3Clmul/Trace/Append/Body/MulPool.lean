module

public import ProverX64V3Clmul.Trace.Append.Body.MulPub
public import ProverX64V3Clmul.Trace.Append.Body.XPoolMul
public import ProverX64V3Clmul.Trace.Append.Body.XWin
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.XWin
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `MUL` table's pooled publication, from `POOL`'s test to the wake (x86-64)

`mul_pool_win`: from `POOL`'s test (`MPool`, block 179) after the `MUL` table's tasks' loop from `m0` (`MLoopEndAt`, with
`PoolWay` there) and the dispatch lock free at `m0` (`LockFree`, `PoolWayFree` with `MLoopEndAt`'s `PoolWay`):

- `POOL`'s test (`wMPool`, blocks 179 and 180): `POOL`'s `Once` word `0`, the entry's, so not `.LBB507_193`;
- the attempt (`lock_run` for `mulLay`, `mulLockCode`): the lock's word `0`, so taken, not `LockContended` (`.LBB507_194`);
- the guard (`guard_run` for `mulLay`, `mulGuardCode`): `GLOBAL_PANIC_COUNT` the entry's `0` and the poison byte `0`, so neither
  `GuardPanicking` (`.LBB507_195`) nor `GuardPoisoned` (`.LBB507_196`);
- the window (`wMWin`, `winG_post` for `mulLay` and `.mul`): `Pool::workers`' length `T ≥ 2`, so neither the empty-pool panic
  (`.LBB507_197`) nor `drain`'s call without a wake; the code is at the wake (`.LBB507_181`, cut 17) with `WinG`.

What the code reads there is `m0`'s for the `Pool` (`MPubAt.keep`) and the entry's for the statics (`MJobW.keepK`); R15 is the
`MUL` table's task count (`MPubAt.r15`). `mul_pool_open` stops at the opening store instead (`OpenG`, `Pool::entry` closed from
`EntryClosed` at `m0`). No contract is called; `drain`'s call and what follows are not here.

The callers: `xor_mulPoolWin` and `xor_mulPoolOpen` after the pooled `XOR` publication (`xor_mulStart`'s `MulStartAt`,
`LockFree`, `EntryClosed`), `xdropped_mulPoolOpen` after its inline path (`AtXDropped.free`, from the entry's `PoolAt` and
`PoolPre.closed`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- `POOL`'s test is block 179's first directive, the lock block 180's. -/
theorem mpool_eq : b175Offset + 24 = b179Offset := rfl
theorem mpoolLock_eq : b179Offset + 3 = b180Offset := rfl

/-- `POOL`'s test (block 179) and the lock's block (180), which the walk does not enter. -/
def mpoolSeg : List Directive := b179 ++ b180

theorem mpoolSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mpoolSeg (K + b179Offset) :=
  Placed.infix hp (isInfixAt_append_of' b179_in_code b179_next b180_in_code)
    (append_ne_nil (ne_nil_of_length b179_length (by decide)))

theorem mulWinSeg_placed [Host] {K : Nat} (hp : Placed code K) : Placed mulWinSeg (K + b183Offset) :=
  Placed.infix hp (isInfixAt_append_of' b183_in_code b183_next (isInfixAt_append_of' b184_in_code b184_next b185_in_code))
    (append_ne_nil (ne_nil_of_length b183_length (by decide)))

end

set_option Elab.async false

-- `POOL`'s test of the `MUL` table, to the lock or `POOL`'s setup.
sym_walk wMPool := run mpoolSeg (jumpTable mpoolSeg) [3] 0 xpoolS
-- The `MUL` table's window's head, to the opening store.
sym_walk wMOpen := run mulWinSeg (jumpTable mulWinSeg) [8] 0 xwinS

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **The `Pool`'s bytes at the `MUL` table's `POOL` test** are `m0`'s, mapped there and off `low` (`MPubAt.keep`): mapped
at the entry and not loose there, so mapped at `m0` and not `σL`'s (`PoolWay.since`); none of the `MUL` table's header, its old
buffer or `IN_TASK` (`offPool`, `SharedApart`). -/
theorem MPool.pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) :
    ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q →
      st.data.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ low C.F S q := by
  have hpub := hs.2.2.2
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWay rt C m σL l m0.dmem := (hw0 hT).1
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 Tbl.mul.H) q → C.Hdr .mul q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have regB : ∀ {b}, b ∈ (C.hc0 .mul).block 24 → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb))))
  intro q hq
  have hpm : PoolMem C.p C.wp C.T m.dmem q := ⟨hT, .inl hq⟩
  have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hpm)
  have hsh := E.shared.2.2.2.1 q hpb
  have hloose : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := by
    rintro ((h1 | h1 | ⟨i, hi, h1⟩) | ⟨rg, hrg, hin⟩)
    · exact hsh.2.1 h1
    · exact isSome_not_isNone (E.poolBytes_mapped hT hpb) h1
    · exact hsh.2.2.2 ⟨_, List.mem_append_left _ (List.mem_flatMap.mpr ⟨i, List.mem_range.mpr hi, by simp⟩), h1⟩
    · exact hsh.2.2.2 ⟨rg, List.mem_append_right _ hrg, hin⟩
  have hm0 : (m0.dmem.get? q).isSome := w0.since.kept q hloose (E.poolBytes_mapped hT hpb)
  have hlo : ¬ low C.F S q := fun hl ↦ hsh.1 (hP.low_scr hl)
  exact ⟨MPubAt.keep hE hF hpub hm0 (fun h' ↦ hloose (w0.since.own q h')) hlo
    (fun hh ↦ (offPool h hT (.inl (.inl ⟨.mul, .inl (hdr32 hh)⟩))).1 hpm)
    (fun ⟨b, hb', hin⟩ ↦ hsh.2.2.2 ⟨b, List.mem_append_right _ (regB hb'), hin⟩)
    (fun hi ↦ (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl hi)))))).1 hpm), hm0, hlo⟩

/-- **R15 at `MPubAt` is the `MUL` table's task count**: the job's words load it from `F + 72` (`MJobW`), which the resize
keeps (`AState.frame`) from the tasks' end, where it is the count (`MLoopEndAt`). -/
theorem MPubAt.r15 {k : Nat} {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) {st : MachineState}
    (hp : MPubAt k rt S m (mulKr C m) (mulCtx C σT d0) st) (hF : FrameFit S C.F) :
    reg st.data .r15 = BitVec.ofNat 64 ((C.Q .mul).idx (C.Q .mul).P 0) := by
  obtain ⟨s, hj, -, -, -, -, -, h15, -, -, -⟩ := hp
  obtain ⟨-, σ, hc, cp, dp, dJ, ha, -, -, -, -, -, -, -, -, hr⟩ := hj
  rw [h15]
  exact hr _ (hE.2.2.2.1.of_agree fun i hi ↦ ha.frame _ (slot_inRange (by omega) hF.hi))

/-- **The `MUL` table's pooled publication to its window** (x86-64): from `POOL`'s test (`MPool`) for the resize's context
`mulCtx` at the tasks' end, the loop's end facts from `m0` (`MLoopEndAt`) and the dispatch lock free at `m0`, for a call with
`AppendCallSite` and two threads or more, the pinned code, placed at `K0`, reaches the window (`.LBB507_154`, block 183) with the
lock taken and the guard set up (`GuardedG`, from the machine `mL` at the lock, whose memory is `MPool`'s). The busy lock, the
panicking thread, the poisoned mutex and `POOL`'s setup are not reached. No contract is called. -/
theorem mul_pool_guard (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState}
    {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) (hfree : LockFree C m0.dmem) {st : MachineState}
    (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + b183Offset) ∧ ∃ mL : MachineData,
      mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧ mL.df = false ∧ reg mL .r15 = reg st.data .r15 ∧
      GuardedG C 24 mL st'.data) st := by
  have hpub := hs.2.2.2
  have poolEq := MPool.pool h hT hE hs
  obtain ⟨hpc, -, -, -⟩ := hs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have PP := h.pool hT
  have hpe := (append_call_pre hP).pub .mul
  obtain ⟨hwP, hon, -, -, -, -, -, -, -, -, -, -, hnp⟩ := PP.pool
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  -- The statics at `POOL`'s test: the entry's, mapped there, off `low`.
  have statEq : ∀ q, Statics q → st.data.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ low C.F S q := by
    intro q hq
    have hfx := hP.fixed q (.inl (CallG.fixed_of (.inr (.inl hq))))
    obtain ⟨s, hj, -, -, -, -, -, -, -, hso, -⟩ := hpub
    have hlo : ¬ low C.F S q := fun hl ↦ hfx.2.2.2.1 (hP.low_scr hl)
    have hK : mulKr C m q := ⟨hpe.pubK _ (.inl hq), fun hin ↦ by
      have e := eq_of_inRange_one hin
      exact hP.pub.itStatics (e ▸ hq)⟩
    exact ⟨(hso q hK.2).trans (MJobW.keepK hj hF hlo hK), hfx.1, hlo⟩
  have hrsp : reg st.data .rsp = C.F := by
    obtain ⟨_, _, _, h', -⟩ := hpub
    exact h'
  have hmapP : Mapped st.data.dmem C.p ProverAsm.Runtime.poolBytes := fun i hi ↦ by
    have e := poolEq _ (inRange_ofLt hi)
    rw [e.1]
    exact e.2.1
  have hfree0 : LockFree C st.data.dmem := hfree.of_agree fun q hq ↦
    (poolEq q (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))).1
  have statW : ∀ {a : BitVec 64} {n v : Nat}, (∀ i < n, Statics (a + BitVec.ofNat 64 i)) → WordAt m.dmem a n v →
      WordAt st.data.dmem a n v := fun ha hw ↦ hw.of_agree fun i hi ↦ (statEq _ (ha i hi)).1
  have hPool : WordAt st.data.dmem (addrOf poolLabel) 8 C.p.toNat :=
    statW (fun i hi ↦ .inr (.inl (inRange_off0 (by unfold poolStaticBytes; omega) (by decide)))) hwP
  have hOnce : WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0 :=
    statW (fun i hi ↦ .inr (.inl (by
      rw [add_ofNat_add_ofNat]
      exact inRange_off0 (by unfold poolStaticBytes; omega) (by decide)))) hon
  have hG0 : WordAt st.data.dmem (addrOf globalPanicCountLabel) 8 0 :=
    statW (fun i hi ↦ .inr (.inr (inRange_off0 hi (by decide)))) hnp
  have hap : Apart C.p ProverAsm.Runtime.poolBytes (addrOf poolLabel) poolStaticBytes :=
    apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦
      (PP.statics _ ⟨hT, .inl hin⟩).1 (.inr (.inl (inRange_ofLt hi)))
  -- `POOL`'s test.
  have hp1 : Placed mpoolSeg (K0 + b179Offset) := mpoolSeg_placed hcode
  let env1 : Env := { Env.ofMachine st.data [(addrOf poolLabel, poolStaticBytes)] with roRegions := [0] }
  have hwf1 : env1.WFRo := by
    refine Env.wf_of_ro (env := env1) ⟨⟨fun i hi ↦ ?_, hP.pub.poolNw⟩, trivial⟩ ?_
    · have e := statEq _ (.inr (.inl (inRange_ofLt hi)))
      show (st.data.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i)).isSome
      rw [e.1]
      exact e.2.1
    · intro r' r'' b b' m' m'' hr _ h1 _
      have hr1 : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
      exact absurd (show r' ∈ [0] by rw [show r' = 0 by omega]; exact List.mem_singleton_self 0) hr
  have hm01 : Match env1 xpoolS st.data := match_ofMachine_ro ⟨rfl, trivial⟩ trivial ⟨rfl, trivial⟩ trivial trivial
  have hL : env1.load 0 8 4 = BitVec.ofNat 64 0 :=
    eval_load (by show WordAt st.data.dmem (addrOf poolLabel + BitVec.ofNat 64 8) 4 0; exact hOnce)
  have c_pool : ((SBool.cmp .eq .W32 (.bin .and .W32 (.load 0 8 4) (.load 0 8 4)) (.lit 0)).not).eval env1 = false := by
    show (!CmpOp.apply .eq .W32 (BinOp.apply .and .W32 (env1.load 0 8 4) (env1.load 0 8 4)) (BitVec.ofNat 64 0)) = false
    rw [hL]; decide
  have hpc1 : st.pc = Host.addrOf (K0 + b179Offset + 0) := hpc.trans (by rw [Nat.add_assoc, mpool_eq, Nat.add_zero])
  refine walk_then hp1 wMPool hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm01 ⟨?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pool] at hc1
    cases hc1
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf1 rfl
  have hdsp : reg d .rsp = C.F := (hm'.regs .rsp _ rfl).trans hrsp
  have hddf : d.df = false := hm'.df.trans (by obtain ⟨_, _, _, _, h', -⟩ := hpub; exact h')
  have hd15 : reg d .r15 = reg st.data .r15 := hm'.regs .r15 _ rfl
  -- The attempt.
  have hwf2 : (lockEnv C d).WFRo := by
    refine Env.wf_of_ro (env := lockEnv C d) ⟨⟨fun i hi ↦ ?_, hP.pub.poolNw⟩, ⟨fun i hi ↦ ?_, pnw⟩, trivial⟩ ?_
    · show (d.dmem.get? (addrOf poolLabel + BitVec.ofNat 64 i)).isSome
      rw [hd, (statEq _ (.inr (.inl (inRange_ofLt hi)))).1]
      exact (statEq _ (.inr (.inl (inRange_ofLt hi)))).2.1
    · show (d.dmem.get? (C.p + BitVec.ofNat 64 i)).isSome
      rw [hd]
      exact hmapP i hi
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
  have hL0' : (lockEnv C d).load 0 0 8 = BitVec.ofNat 64 C.p.toNat :=
    eval_load (by show WordAt d.dmem (addrOf poolLabel + BitVec.ofNat 64 0) 8 C.p.toNat
                  rw [add_ofNat_zero, hd]; exact hPool)
  have hL0 : (lockEnv C d).load 0 0 8 = C.p := by rw [hL0', ofNat_toNat']
  obtain ⟨S0, S1, hw2, hl2⟩ := mulLockCode
  have hpc2 : (⟨d, pc⟩ : MachineState).pc = Host.addrOf (K0 + b180Offset + 0) := by
    rw [Nat.add_zero, ← mpoolLock_eq, ← Nat.add_assoc]
    exact hpc'
  refine .bind (lock_run (L := mulLay) (C := C) (mlockSeg_placed hcode) hw2 hl2 hpc2 hwf2 hL0) fun s2 h2 ↦ ?_
  rcases h2 with ⟨hpcL, x⟩ | ⟨-, hc⟩
  swap
  · exact absurd (show WordAt d.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0 by rw [hd]; exact hfree0.word) hc
  -- The guard.
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ (poolEq q hq).2.2
  have lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F mulLay.gs) 8 q :=
    fun q hq hs ↦ poolLow q (BarFix.sub hq (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
      (slot_range_low hF (by decide) hs)
  have gpcOff : ∀ i < 8,
      ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 (addrOf globalPanicCountLabel + BitVec.ofNat 64 i) :=
    fun i hi hl ↦ (PP.statics _ ⟨hT, .inl (BarFix.sub hl (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide)
      (by decide))⟩).2 (inRange_off0 hi (by decide))
  have hframeM : ∀ q, low C.F S q → (st.data.dmem.get? q).isSome := by
    intro q hl
    obtain ⟨s, hj, -, -, -, -, -, -, hk, -, -⟩ := hpub
    obtain ⟨-, σ, hc, cp, dp, dJ, ha, -, hkJ, -⟩ := hj
    exact hk q (hkJ q (ha.rs.lowOk q hl).1)
  have hwf3 : (guardEnv C s2.data).WFRo := by
    refine Env.wf_of_ro (env := guardEnv C s2.data) ⟨⟨fun i hi ↦ x.kept _ (by rw [hd]; exact hframeM _ (frame_low hF hi)),
      hF.noWrap⟩, ⟨fun i hi ↦ x.kept _ (by
        rw [hd, (statEq _ (.inr (.inr (inRange_off0 hi (by decide))))).1]
        exact (statEq _ (.inr (.inr (inRange_off0 hi (by decide))))).2.1), hP.pub.panicNw⟩,
      ⟨fun i hi ↦ x.kept _ (by rw [hd]; exact hmapP i hi), pnw⟩, trivial⟩ ?_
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
    · exact frame_apart hF (by decide) fun i hi ↦ (statEq _ (.inr (.inr (inRange_off0 hi (by decide))))).2.2
    · exact frame_apart hF (by decide) fun i hi ↦ poolLow _ (inRange_ofLt hi)
  have hG2 : WordAt s2.data.dmem (addrOf globalPanicCountLabel) 8 0 := hG0.of_agree fun i hi ↦ by
    rw [x.same _ (gpcOff i hi), hd]
  have hP2 : WordAt s2.data.dmem (C.p + BitVec.ofNat 64 540) 1 0 := hfree0.poison.of_agree fun i hi ↦ by
    rw [x.same _ fun hin ↦ by
      obtain rfl : i = 0 := by omega
      unfold InRange poolDispatchLock at hin
      bv_omega, hd]
  obtain ⟨G0, G1, hw3, hl3⟩ := mulGuardCode
  have hpc3 : s2.pc = Host.addrOf (K0 + b181Offset + 0) := hpcL.trans (by rw [Nat.add_assoc, mlocked_eq]; rfl)
  refine .bind (guard_run (mguardSeg_placed hcode) hw3 hl3 hF x hpc3 hwf3 hdsp (by decide) lockOff) fun s3 h3 ↦ ?_
  rcases h3 with ⟨hpcG, g⟩ | ⟨-, hpn⟩ | ⟨-, hpo⟩
  rotate_left
  · exact absurd hG2 hpn
  · exact absurd hP2 hpo
  exact .done _ ⟨hpcG.trans (by rw [Nat.add_assoc, mguard_eq]), d, hd, hdsp, hddf, hd15, g⟩

/-- **The `MUL` table's pooled publication to the wake** (x86-64): `mul_pool_guard`, then the window (`wMWin`, `winG_post` for
`mulLay` and `.mul`): `Pool::workers`' length `T ≥ 2`, so neither the empty-pool panic (`.LBB507_197`) nor `drain`'s call
without a wake; the code is at the wake (`.LBB507_181`, cut 17) with the window written (`WinG`) for the `MUL` table's task count
`(C.Q .mul).idx (C.Q .mul).P 0` (R15, `MPubAt.r15`), two or more. No contract is called. -/
theorem mul_pool_win (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState}
    {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) (hfree : LockFree C m0.dmem) {st : MachineState}
    (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Kraken.label! ".LRowSetAppend_181" ∧
      2 ≤ (C.Q .mul).idx (C.Q .mul).P 0 ∧ ∃ mL : MachineData, mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧
      mL.df = false ∧ reg mL .r15 = BitVec.ofNat 64 ((C.Q .mul).idx (C.Q .mul).P 0) ∧
      WinG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mL st'.data) st := by
  have poolEq := MPool.pool h hT hE hs
  have hr15 := MPubAt.r15 hE hs.2.2.2 h.toAppendCallPre.frameFit
  have h15 := hs.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have PP := h.pool hT
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  obtain ⟨-, hle, -, -, -, -, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWay rt C m σL l m0.dmem := (hw0 hT).1
  have hn64 : (C.Q .mul).idx (C.Q .mul).P 0 < 2 ^ 64 := by
    have := hv.cap.isLt
    omega
  have hn : (reg st.data .r15).toNat = (C.Q .mul).idx (C.Q .mul).P 0 := by
    rw [hr15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hmapP : Mapped st.data.dmem C.p ProverAsm.Runtime.poolBytes := fun i hi ↦ by
    have e := poolEq _ (inRange_ofLt hi)
    rw [e.1]
    exact e.2.1
  have hLen0 : WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolWorkersLen) 8 C.T := w0.len.of_agree fun i hi ↦
    (poolEq _ (by unfold InRange ProverAsm.Runtime.poolBytes poolWorkersLen; bv_omega)).1
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ (poolEq q hq).2.2
  refine (mul_pool_guard hcode h hT hE hfree hs).bind fun s3 ⟨hpcG, d, hd, hdsp, hddf, hd15, g⟩ ↦ ?_
  have hp4 : Placed mulWinSeg (K0 + b183Offset) := mulWinSeg_placed hcode
  have h24 : 24 * C.T < 2 ^ 64 := mul24_lt (by
    have := (PoolAt.array PP.pool).2; unfold NoWrap workerBytes at this; omega)
  have hTlt : C.T < 2 ^ 64 := by omega
  have stL : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q →
      s3.data.dmem.get? q = d.dmem.get? q := fun q hq hl ↦
    g.same q fun hw ↦ hw.elim hl fun hs ↦ poolLow q hq (slot_range_low hF (by decide) hs)
  have hLen : WordAt s3.data.dmem (C.p + BitVec.ofNat 64 poolWorkersLen) 8 C.T := hLen0.of_agree fun i hi ↦ by
    rw [stL _ (by unfold InRange ProverAsm.Runtime.poolBytes poolWorkersLen; bv_omega)
      (by unfold InRange poolDispatchLock poolWorkersLen; bv_omega), hd]
  have hmap3 : Mapped s3.data.dmem C.p ProverAsm.Runtime.poolBytes := fun i hi ↦
    g.kept _ (by rw [hd]; exact hmapP i hi)
  have hgen : WordAt s3.data.dmem C.p 8 (wordOf d.dmem C.p 8) := by
    have hgenL : WordAt d.dmem C.p 8 (wordOf d.dmem C.p 8) :=
      ⟨fun i hi ↦ by rw [hd]; exact hmapP i (by unfold ProverAsm.Runtime.poolBytes; omega), rfl⟩
    refine hgenL.of_agree fun i hi ↦ stL _ ?_ ?_
    · unfold InRange ProverAsm.Runtime.poolBytes; bv_omega
    · unfold InRange poolDispatchLock; bv_omega
  let env : Env := winEnv C s3.data [] []
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hmap3, pnw⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' _ hne h1 h2
    have h1' : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r'' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env xwinS s3.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg s3.data .r13 = C.p + BitVec.ofInt 64 0
    rw [g.r13, add_ofInt_zero]
  have hLlen : env.load 0 584 8 = BitVec.ofNat 64 C.T := eval_load hLen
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
  have winOff : ∀ q, WinW C.p q → ¬ InRange (slot C.F 24) 8 q := fun q hw hs ↦
    poolLow q hw.pool.1 (slot_range_low hF (by omega) hs)
  have wp : WinPre C 24 d s3.data := winPre_of g hdsp hmap3 pnw hgen hLen h24 winOff
  have hs3 : reg s3.data .rsp = C.F := g.rsp.trans hdsp
  have hdat : mulLay.dat.eval env = slot C.F 96 := by
    show BinOp.apply .add .W64 (reg s3.data .rsp) (BitVec.ofNat 64 96) = _
    rw [hs3, add_apply]
    rfl
  have hcnt : (mulLay.cnt.eval env).toNat = (C.Q .mul).idx (C.Q .mul).P 0 := by
    show (reg s3.data .r15).toNat = _
    rw [g.r15, hd15, hn]
  have hpc4 : s3.pc = Host.addrOf (K0 + b183Offset + 0) := hpcG
  refine walk_then hp4 wMWin hwf ⟨trivial, trivial, trivial, trivial⟩ hpc4 hm0 ⟨?_, ?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_len] at hc1
    cases hc1
  · rintro ⟨d', pc'⟩ ⟨hm', -, hpc'⟩
    exact .done _ ⟨hpc', hn ▸ h15, d, hd, hdsp, hddf, hd15.trans hr15,
      winG_post (L := mulLay) (tb := .mul) wp hwf rfl hdat hcnt hm' (mwin_leaves _ (List.mem_singleton_self _))⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_24] at hc1
    cases hc1

/-- **The `MUL` table's pooled publication to its opening** (x86-64): `mul_pool_guard`, then the window's head (`wMOpen`,
`openG_post` for `mulLay` and `.mul`) to the opening store (`movq $0, 256(%r13)`, block 183's directive 8): the job's words
written for the `MUL` table's task count, `counter` and `exited` `0`, and `Pool::entry` still closed (`EntryClosed` at `m0`, the
`Pool`'s bytes at `MPool` `m0`'s, and the attempt and the guard do not write it). No contract is called. -/
theorem mul_pool_open (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState}
    {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : MLoopEndAt rt S C m σT d0 m0 σL hv l) (hfree : LockFree C m0.dmem) (hcl : EntryClosed C m0.dmem)
    {st : MachineState} (hs : MPool K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + b183Offset + 8) ∧
      2 ≤ (C.Q .mul).idx (C.Q .mul).P 0 ∧ ∃ mL : MachineData, mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧
      mL.df = false ∧ reg mL .r15 = BitVec.ofNat 64 ((C.Q .mul).idx (C.Q .mul).P 0) ∧
      OpenG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mL st'.data) st := by
  have poolEq := MPool.pool h hT hE hs
  have hr15 := MPubAt.r15 hE hs.2.2.2 h.toAppendCallPre.frameFit
  have h15 := hs.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  have hle := hE.2.1
  have hn64 : (C.Q .mul).idx (C.Q .mul).P 0 < 2 ^ 64 := by
    have := hv.cap.isLt
    omega
  have hn : (reg st.data .r15).toNat = (C.Q .mul).idx (C.Q .mul).P 0 := by
    rw [hr15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hmapP : Mapped st.data.dmem C.p ProverAsm.Runtime.poolBytes := fun i hi ↦ by
    have e := poolEq _ (inRange_ofLt hi)
    rw [e.1]
    exact e.2.1
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ (poolEq q hq).2.2
  have hcl0 : EntryClosed C st.data.dmem := hcl.of_agree fun q hq ↦
    (poolEq q (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))).1
  refine (mul_pool_guard hcode h hT hE hfree hs).bind fun s3 ⟨hpcG, d, hd, hdsp, hddf, hd15, g⟩ ↦ ?_
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v := by
    obtain ⟨v, hv1, hw⟩ := hcl0
    refine ⟨v, hv1, hw.of_agree fun i hi ↦ ?_⟩
    have hin : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := by
      unfold InRange ProverAsm.Runtime.poolBytes poolEntry; bv_omega
    rw [g.same _ fun hw' ↦ hw'.elim (fun hl ↦ by unfold InRange poolDispatchLock poolEntry at hl; bv_omega)
      fun hs ↦ poolLow _ hin (slot_range_low hF (by decide) hs), hd]
  have hmap3 : Mapped s3.data.dmem C.p ProverAsm.Runtime.poolBytes := fun i hi ↦
    g.kept _ (by rw [hd]; exact hmapP i hi)
  let env : Env := winEnv C s3.data [] []
  have hwf : env.WFRo := by
    refine Env.wf_of_ro (env := env) ⟨⟨hmap3, pnw⟩, trivial⟩ ?_
    intro r' r'' b b' m' m'' _ hne h1 h2
    have h1' : r' < 1 := (List.getElem?_eq_some_iff.mp h1).1
    have h2' : r'' < 1 := (List.getElem?_eq_some_iff.mp h2).1
    omega
  have hm0 : Match env xwinS s3.data := by
    refine match_ofMachine_ro ⟨rfl, trivial⟩ ⟨?_, trivial⟩ trivial trivial trivial
    show reg s3.data .r13 = C.p + BitVec.ofInt 64 0
    rw [g.r13, add_ofInt_zero]
  have winOff : ∀ q, WinP C.p q → ¬ InRange (slot C.F 24) 8 q := fun q hw hs ↦
    poolLow q hw.win.pool.1 (slot_range_low hF (by omega) hs)
  have hs3 : reg s3.data .rsp = C.F := g.rsp.trans hdsp
  have hdat : mulLay.dat.eval env = slot C.F 96 := by
    show BinOp.apply .add .W64 (reg s3.data .rsp) (BitVec.ofNat 64 96) = _
    rw [hs3, add_apply]
    rfl
  have hcnt : (mulLay.cnt.eval env).toNat = (C.Q .mul).idx (C.Q .mul).P 0 := by
    show (reg s3.data .r15).toNat = _
    rw [g.r15, hd15, hn]
  have hpc4 : s3.pc = Host.addrOf (K0 + b183Offset + 0) := hpcG
  refine walk_then (mulWinSeg_placed hcode) wMOpen hwf ⟨trivial, trivial⟩ hpc4 hm0 ⟨?_, trivial⟩
  rintro ⟨d', pc'⟩ ⟨hm', -, hpc'⟩
  exact .done _ ⟨hpc', hn ▸ h15, d, hd, hdsp, hddf, hd15.trans hr15,
    openG_post (L := mulLay) (tb := .mul) g hshut hwf winOff rfl hdat hcnt hm' ⟨by decide, by decide +kernel, by decide,
      by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **Between the `XOR` table's inline path and the `MUL` table's start** (`.LBB507_105`, `AtXDropped`), with two threads or
more: the dispatch lock free and `Pool::entry` closed, as at the entry (`PoolAt`'s lock word, `PoolPre.closed`). The `Pool`'s
bytes are the entry's: the head's (`XHead.poolMem`), none of what the inline path writes (`XHead.endW`: they are not `XLoose`),
and kept by the frees (mapped, not the runtime's, off the stack, in no freed block). -/
theorem AtXDropped.free (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {st : MachineState}
    (hs : AtXDropped K0 rt S C m st) : LockFree C st.data.dmem ∧ EntryClosed C st.data.dmem := by
  obtain ⟨dS, σT, hv, dT, σ, hc, cp, dp, dJ, σ', d2, m0, d95, stE, σ1, d1, σF, -, r, hk, hm, hx, hdst, htask, -⟩ := hs
  obtain ⟨⟨-, -, -, -, hk2, hs2, -⟩, -⟩ := hx
  have hP := h.toAppendCallPre
  have E := h.entry hT .xor
  have PP := h.pool hT
  obtain ⟨hkE, hsE, hW⟩ := r.endW hP hk hm hk2 hs2
  have hE0 : EntrySince rt S C .xor m σ' m0.dmem :=
    ((EntrySince.of_resize hP r.start r.loop r.rsz).tls hP r.call r.rt2).head hP r.kept r.same r.rs.rt
  have regB : ∀ {b}, b ∈ C.sfBlks → b ∈ C.regs := fun hb ↦
    List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ hb))
  have keep : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st.data.dmem.get? q = m.dmem.get? q := by
    intro q hq
    have hpm : PoolMem C.p C.wp C.T m.dmem q := ⟨hT, .inl hq⟩
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl hpm)
    have hsh := E.shared.2.2.2.1 q hpb
    have hmq : (m.dmem.get? q).isSome := E.poolBytes_mapped hT hpb
    have hsf : ¬ InRegions C.sfBlks q := fun ⟨b, hb', hin⟩ ↦ hsh.2.2.2 ⟨b, List.mem_append_right _ (regB hb'), hin⟩
    have hb : ¬ InRegions ((C.hc0 .xor).block 24) q := fun ⟨b, hb', hin⟩ ↦
      hsf ⟨b, CallG.mem_sfBlks (CallG.buf_sfBlk hb'), hin⟩
    have notX : ¬ XLoose S C m q := by
      rintro (h1 | h1 | h1 | h1 | h1 | h1)
      · exact hsh.1 h1
      · exact hsh.2.1 h1
      · exact isSome_not_isNone hmq h1
      · exact hsf h1
      · exact (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl h1)))))).1 hpm
      · exact (offPool h hT (.inl (.inl ⟨.xor, .inl h1⟩))).1 hpm
    have eE : stE.data.dmem.get? q = m0.dmem.get? q := hsE q fun hw ↦ notX (hW q hw).1
    have hm0 : (m0.dmem.get? q).isSome := hE0.kept q (fun h' ↦ h'.elim hsh.2.1 hb) hmq
    have hmE : (stE.data.dmem.get? q).isSome := hkE q hm0
    have ho' : ¬ σ'.own q := fun h' ↦ (hE0.own q h').elim hsh.2.1 fun h' ↦ h'.elim (isSome_not_isNone hmq) hb
    have stk : ¬ InRange (C.F - BitVec.ofNat 64 (S + 8)) (S + 8) q := fun hs ↦
      hsh.1 (hP.low_scr (inRange_le hs (by omega)))
    have nd : ¬ InRange dp (8 * chunksOf (C.start .xor + (C.Q .xor).rowsBefore (C.Q .xor).P 0)) q := fun hin ↦
      (r.loop.fresh_entry (r.dst.fresh _ hin)).elim hsh.2.1 fun h' ↦ h'.elim (isSome_not_isNone hmq) hb
    have nt : ¬ InRange hv.ptr (32 * hv.cap.toNat) q := fun hin ↦ by
      have hcap : hv.cap ≠ 0 := fun e ↦ by rw [e] at hin; unfold InRange at hin; simp at hin
      have hmem : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
        simp only [VecHdr.block, hcap, ↓reduceIte, List.mem_singleton]
      exact (r.loop.freshT q ⟨_, hmem, hin⟩).elim hsh.2.1 (isSome_not_isNone hmq)
    obtain ⟨e1, m1, o1⟩ : d1.get? q = stE.data.dmem.get? q ∧ (d1.get? q).isSome ∧ ¬ σ1.own q := by
      rcases hdst with ⟨-, rfl, rfl⟩ | ⟨-, x1⟩
      · exact ⟨rfl, hmE, ho'⟩
      · exact x1.keepAt hmE ho' stk nd
    have e2 : st.data.dmem.get? q = d1.get? q := by
      rcases htask with ⟨-, rfl, hd⟩ | ⟨-, x2⟩
      · rw [hd]
      · exact (x2.keepAt m1 o1 stk nt).1
    rw [e2, e1, eE]
    exact r.poolMem h hT q hpm
  obtain ⟨-, -, -, -, hlock, -⟩ := PP.pool
  exact ⟨(LockFree.of_five hlock).of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolDispatchLock + 5 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)),
    (show EntryClosed C m.dmem from PP.closed).of_agree fun q hq ↦ keep q
      (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))⟩

/-- **The `XOR` table's inline path to the `MUL` table's opening** (x86-64): from `.LBB507_105` after the inline path
(`AtXDropped`), `append_mulStart_at` and `mul_start_pub` (with `IN_TASK` the `0` the inline path wrote), then from `POOL`'s test
`mul_pool_open` with the dispatch lock free and `Pool::entry` closed there (`AtXDropped.free`): the `MUL` table's opening store
with `OpenG`; or the `MUL` inline path, or a stop. -/
theorem xdropped_mulPoolOpen (hcode : Placed code K0) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S)
    (hmal : MallocSpec rt S) (hres : ReserveSpecFor coreReserveSym 24 8 true rt S) (h : AppendCallSite rt S Sw Sd C m)
    {st : MachineState} (hs : AtXDropped K0 rt S C m st) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ (σL σT : RtState) (d0 : DataMem) (hv : VecHdr),
      MLoopEndAt rt S C m σT d0 st.data σL hv C.lines ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        (s.pc = Host.addrOf (K0 + b183Offset + 8) ∧ 2 ≤ (C.Q .mul).idx (C.Q .mul).P 0 ∧ ∃ mM : MachineData,
          reg mM .rsp = C.F ∧ OpenG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mM s.data))) st := by
  refine (append_mulStart_at hcode h hs).bind fun s1 ⟨σL, h1, hown⟩ ↦ ?_
  refine (mul_start_pub hcode hgrow hmal hres h h1 hown hs.inTask).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨σL, σT', d0, hv', hE, .inl h2⟩)
  · have hT : 2 ≤ C.T := h2.2.2.1
    obtain ⟨hlf, hcl⟩ := AtXDropped.free h hT hs
    exact (mul_pool_open hcode h hT hE hlf hcl h2).mono fun s3 ⟨hpc3, h2', mM, _, hsp, _, _, w⟩ ↦
      .inr ⟨σL, σT', d0, hv', hE, .inr ⟨hpc3, h2', mM, hsp, w⟩⟩
  · exact .done _ (.inl h2)

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **The pooled `XOR` publication from its opening `o` to the `MUL` table's wake** (x86-64): `xor_mulStart` (the `MUL` table's
start `MulStartAt` at the frees' end `stD`, with `IN_TASK` `0` and the dispatch lock free there), `mul_start_pub` (the `MUL`
table's tasks' loop, resize, copy, job's words and `IN_TASK`'s test, to its inline path `MInline` or `POOL`'s test), and from
`POOL`'s test `mul_pool_win`: the wake (`.LBB507_181`) with the `MUL` window written (`WinG`) for `n ≥ 2` tasks, from the
machine `mL` at the lock; or a stop. -/
theorem xor_mulPoolWin {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ (stD : MachineState) (l2 : Nat → BitVec 64 × Nat) (σL σT : RtState)
      (d0 : DataMem) (hv : VecHdr), MLoopEndAt rt S C m σT d0 stD.data σL hv l2 ∧ LockFree C stD.data.dmem ∧
      EntryClosed C stD.data.dmem ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        (s.pc = Kraken.label! ".LRowSetAppend_181" ∧ 2 ≤ (C.Q .mul).idx (C.Q .mul).P 0 ∧ ∃ mM : MachineData,
          reg mM .rsp = C.F ∧ WinG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mM s.data))) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  refine (xor_mulStart hd h hfree hcode hpT h56 hbud ho r x).bind fun s1 ⟨stD, l2, σL, h1, hown, hit, hlf, hcl⟩ ↦ ?_
  refine (mul_start_pub hcode hgrow hmal hres h h1 hown hit).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, .inl h2⟩)
  · exact (mul_pool_win hcode h hT hE hlf h2).mono fun s3 ⟨hpc3, h2', mM, _, hsp, _, _, w⟩ ↦
      .inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, .inr ⟨hpc3, h2', mM, hsp, w⟩⟩
  · exact .done _ (.inl h2)

/-- **The pooled `XOR` publication from its opening `o` to the `MUL` table's opening** (x86-64): as `xor_mulPoolWin`, with
`mul_pool_open` from `POOL`'s test: the `MUL` table's opening store with `OpenG` (`Pool::entry` closed) for its task count; or
the `MUL` inline path, or a stop. -/
theorem xor_mulPoolOpen {K0 KT : Nat} (hd : DrainSpecMachine rt Sd C.cell C.off) (h : AppendCallSite rt S Sw Sd C m)
    (hfree : FreeSpec rt S) (hgrow : GrowOneSpecFor eventGrowOneSym 32 8 rt S) (hmal : MallocSpec rt S)
    (hres : ReserveSpecFor coreReserveSym 24 8 true rt S)
    (hcode : Placed code K0) (hpT : Placed ProverX64V3Clmul.Execute.TraceRowsClosure0.code KT) (h56 : 56 ≤ Sd)
    (hbud : rt.budget ≤ Sd + drainFrame) {o : MachineState} (ho : AtXOpen K0 rt S C m o)
    {dS σT hv dT σ hc cp dp dJ σ' d2} {mL : MachineData} (r : XHead rt S C m dS σT hv dT σ hc cp dp dJ σ' d2 mL)
    (x : XOpenSt C ((C.Q .xor).idx (C.Q .xor).P 0) mL o.data) :
    Eventually (step1 Host.exe) (fun s ↦ AtStop s ∨ ∃ (stD : MachineState) (l2 : Nat → BitVec 64 × Nat) (σL σT : RtState)
      (d0 : DataMem) (hv : VecHdr), MLoopEndAt rt S C m σT d0 stD.data σL hv l2 ∧ LockFree C stD.data.dmem ∧
      EntryClosed C stD.data.dmem ∧ (MInline K0 rt S m (mulKr C m) (mulCtx C σT d0) C.T s ∨
        (s.pc = Host.addrOf (K0 + b183Offset + 8) ∧ 2 ≤ (C.Q .mul).idx (C.Q .mul).P 0 ∧ ∃ mM : MachineData,
          reg mM .rsp = C.F ∧ OpenG C 24 .mul ((C.Q .mul).idx (C.Q .mul).P 0) mM s.data))) o := by
  have hT : 2 ≤ C.T := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, -, -, hT, -⟩ := ho
    exact hT
  refine (xor_mulStart hd h hfree hcode hpT h56 hbud ho r x).bind fun s1 ⟨stD, l2, σL, h1, hown, hit, hlf, hcl⟩ ↦ ?_
  refine (mul_start_pub hcode hgrow hmal hres h h1 hown hit).bind fun s2 h2 ↦ ?_
  rcases h2 with ⟨σT', d0, hv', hE, h2 | h2⟩ | h2
  · exact .done _ (.inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, .inl h2⟩)
  · exact (mul_pool_open hcode h hT hE hlf hcl h2).mono fun s3 ⟨hpc3, h2', mM, _, hsp, _, _, w⟩ ↦
      .inr ⟨stD, l2, σL, σT', d0, hv', hE, hlf, hcl, .inr ⟨hpc3, h2', mM, hsp, w⟩⟩
  · exact .done _ (.inl h2)

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mpoolSeg_placed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mulWinSeg_placed
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MPool.pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.MPubAt.r15
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_pool_guard
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_pool_win
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_mulPoolWin
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.mul_pool_open
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xor_mulPoolOpen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtXDropped.free
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.xdropped_mulPoolOpen
