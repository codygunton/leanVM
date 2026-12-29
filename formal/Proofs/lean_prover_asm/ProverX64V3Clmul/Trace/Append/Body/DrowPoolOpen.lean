module

public import ProverX64V3Clmul.Trace.Append.Body.DrowPool

/-!
# A `.drow` table's pooled path, from `POOL`'s test to its opening (x86-64)

`drow_pool_open`: from `POOL`'s test (`DPool`) after the table's tasks' loop from `m0` (`TLoopEndAt`, with `PoolWayNew` there), the
dispatch lock free and `Pool::entry` closed at `m0`:

- `POOL`'s test: `POOL`'s `Once` word `0`, the entry's, so not `POOL`'s setup;
- the attempt (`lock_run` for `mulLay`): the lock's word `0`, so taken;
- the guard (`guard_run` for `mulLay`): `GLOBAL_PANIC_COUNT` the entry's `0` and the poison byte `0`, so set up;
- the window's head (`openG_post`): to the opening store (`OpenG`), `Pool::entry` still closed.

What the code reads there is `m0`'s for the `Pool` (`TLoopEndAt.pubKeep`) and the entry's for the statics (`MJobW.keepK`); R15 is
the table's task count (`TLoopEndAt.pubR15`). No contract is called. The code's facts are `DrowPool.Ok`'s.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

public section

section
variable [Host] {D : DrowTab} {P : DrowPool D} {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat}

/-- **A byte at the table's publication** (`MPubAt`, its `POOL` test or inline path): mapped at the loop's start `m0`, not
the runtime's there (`σL`), off `low`, the table's header, its old chunks' buffer and `IN_TASK`, it is `m0`'s: the loop
(`LoopRt.same`), the resize and the job's words (`MJobW.byte`) and `IN_TASK`'s set (`MPubAt`) keep it. -/
theorem TLoopEndAt.pubKeep {k : Nat} {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) (hF : FrameFit S C.F)
    {st : MachineState}
    (hp : MPubAt k rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) st) {q : BitVec 64} (hm : (m0.dmem.get? q).isSome)
    (ho : ¬ σL.own q) (hlo : ¬ low C.F S q) (hh : ¬ hdr (C.sf + BitVec.ofNat 64 D.t.H) q)
    (hb : ¬ InRegions ((C.hc0 D.t).block 24) q) (hit : ¬ InRange C.it 1 q) : st.data.dmem.get? q = m0.dmem.get? q := by
  obtain ⟨s, hj, -, -, -, -, -, -, -, hso, -⟩ := hp
  have hl := hE.1
  have hd0 : d0.get? q = m0.dmem.get? q := hl.same _ fun h' ↦ h'.elim hlo fun h' ↦ h'.elim ho (isSome_not_isNone hm)
  have hfr : ¬ (tblCtx C D.t σT d0).Fresh q := by
    rintro (ho' | hn | hb')
    · rcases hl.ownL _ ho' with h' | h'
      · exact ho h'
      · exact isSome_not_isNone hm h'
    · have hn' : (d0.get? q).isNone := hn
      rw [hd0] at hn'
      exact isSome_not_isNone hm hn'
    · exact hb hb'
  rw [hso q hit, MJobW.byte hj hF hlo hh hfr]
  exact hd0

/-- **The `Pool`'s bytes at the table's `POOL` test** are `m0`'s, mapped there and off `low` (`TLoopEndAt.pubKeep`): mapped
at the entry and not loose there, so mapped at `m0` and not `σL`'s (`PoolWayNew.since`); none of the table's header, its old
buffer or `IN_TASK` (`offPool`, `SharedApart`). -/
theorem DPool.pool (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState} {d0 : DataMem} {m0 : MachineData}
    {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) :
    ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q →
      st.data.dmem.get? q = m0.dmem.get? q ∧ (m0.dmem.get? q).isSome ∧ ¬ low C.F S q := by
  have hpub := hs.2.2.2
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have E := h.entry hT .xor
  obtain ⟨-, -, -, -, -, -, -, -, -, -, -, -, -, -, hw0, -, -⟩ := id hE
  have w0 : PoolWayNew rt C m σL l m0.dmem := (hw0 hT).1
  have hdr32 : ∀ {q}, hdr (C.sf + BitVec.ofNat 64 D.t.H) q → C.Hdr D.t q := fun {q} hq ↦ show InRange _ 32 q by
    have hw : InRange _ 24 q := hq
    unfold InRange at hw ⊢
    exact Nat.lt_trans hw (by decide)
  have regB : ∀ {b}, b ∈ (C.hc0 D.t).block 24 → b ∈ C.regs := fun hb ↦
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
  exact ⟨TLoopEndAt.pubKeep hE hF hpub hm0 (fun h' ↦ hloose (w0.since.own q h')) hlo
    (fun hh ↦ (offPool h hT (.inl (.inl ⟨D.t, .inl (hdr32 hh)⟩))).1 hpm)
    (fun ⟨b, hb', hin⟩ ↦ hsh.2.2.2 ⟨b, List.mem_append_right _ (regB hb'), hin⟩)
    (fun hi ↦ (offPool h hT (.inl (CallG.fixed_of (.inr (.inr (.inl hi)))))).1 hpm), hm0, hlo⟩

/-- **R15 at `MPubAt` is the table's task count**: the job's words load it from `F + 72` (`MJobW`), which the resize
keeps (`AState.frame`) from the tasks' end, where it is the count (`TLoopEndAt`). -/
theorem TLoopEndAt.pubR15 {k : Nat} {σT : RtState} {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr}
    {l : Nat → BitVec 64 × Nat} (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) {st : MachineState}
    (hp : MPubAt k rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) st) (hF : FrameFit S C.F) :
    reg st.data .r15 = BitVec.ofNat 64 ((C.Q D.t).idx (C.Q D.t).P 0) := by
  obtain ⟨s, hj, -, -, -, -, -, h15, -, -, -⟩ := hp
  obtain ⟨-, σ, hc, cp, dp, dJ, ha, -, -, -, -, -, -, -, -, hr⟩ := hj
  rw [h15]
  exact hr _ (hE.2.2.2.1.of_agree fun i hi ↦ ha.frame _ (slot_inRange (by omega) hF.hi))

/-- **A table's pooled publication to its window** (x86-64): from `POOL`'s test (`MPool`) for the resize's context `tblCtx C
D.t` at the tasks' end, the loop's end facts from `m0` (`TLoopEndAt`) and the dispatch lock free at `m0`, for a call with
`AppendCallSite` and two threads or more, the pinned code, placed at `K0`, reaches the window (directive `P.oWin`) with the
lock taken and the guard set up (`GuardedG`, from the machine `mL` at the lock, whose memory is `MPool`'s). The busy lock,
the panicking thread, the poisoned mutex and `POOL`'s setup are not reached. No contract is called. -/
theorem drow_pool_guard (hX : P.Ok) (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState}
    {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) (hfree : LockFree C m0.dmem) {st : MachineState}
    (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + P.oWin) ∧ ∃ mL : MachineData,
      mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧ mL.df = false ∧ reg mL .r15 = reg st.data .r15 ∧
      GuardedG C 24 mL st'.data) st := by
  have hpub := hs.2.2.2
  have poolEq := DPool.pool h hT hE hs
  obtain ⟨hpc, -, -, -⟩ := hs
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have PP := h.pool hT
  have hpe := (append_call_pre hP).pub D.t
  obtain ⟨hwP, hon, -, -, -, -, -, -, -, -, -, -, hnp⟩ := PP.pool
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := PP.pool.2.2.2.1
  -- The statics at `POOL`'s test: the entry's, mapped there, off `low`.
  have statEq : ∀ q, Statics q → st.data.dmem.get? q = m.dmem.get? q ∧ (m.dmem.get? q).isSome ∧ ¬ low C.F S q := by
    intro q hq
    have hfx := hP.fixed q (.inl (CallG.fixed_of (.inr (.inl hq))))
    obtain ⟨s, hj, -, -, -, -, -, -, -, hso, -⟩ := hpub
    have hlo : ¬ low C.F S q := fun hl ↦ hfx.2.2.2.1 (hP.low_scr hl)
    have hK : tabKr D.t C m q := ⟨hpe.pubK _ (.inl hq), fun hin ↦ by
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
  have hp1 : Placed P.segPool (K0 + P.oPool) := hX.inPool.placed hcode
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
  have hpc1 : st.pc = Host.addrOf (K0 + P.oPool + 0) := hpc.trans (by rw [Nat.add_assoc, hX.ePool, Nat.add_zero])
  have w1 := hX.wPool
  rw [wMPool] at w1
  simp only [Option.map_some, List.map_cons, List.map_nil, Leaf.relabel, stopRelabel] at w1
  refine walk_then hp1 w1 hwf1 ⟨trivial, trivial, trivial⟩ hpc1 hm01 ⟨?_, ?_, trivial⟩
  · rintro st' ⟨-, ⟨hc1, -⟩, -⟩
    rw [c_pool] at hc1
    cases hc1
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  have hd : d.dmem = st.data.dmem := hm'.dmem_eq_ro hwf1 mpool_leaf.1
  have hdsp : reg d .rsp = C.F := (hm'.regs .rsp _ mpool_leaf.2.1).trans hrsp
  have hddf : d.df = false := hm'.df.trans (by obtain ⟨_, _, _, _, h', -⟩ := hpub; exact h')
  have hd15 : reg d .r15 = reg st.data .r15 := hm'.regs .r15 _ mpool_leaf.2.2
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
  obtain ⟨S0, S1, _, hw2, hl2⟩ := hX.wLock
  have hpc2 : (⟨d, pc⟩ : MachineState).pc = Host.addrOf (K0 + P.oLock + 0) := by
    rw [Nat.add_zero, ← hX.eLock, ← Nat.add_assoc]
    exact hpc'
  refine .bind (lock_run (L := mulLay) (C := C) (hX.inLock.placed hcode) hw2 hl2 hpc2 hwf2 hL0) fun s2 h2 ↦ ?_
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
  obtain ⟨G0, G1, _, _, hw3, hl3⟩ := hX.wGuard
  have hpc3 : s2.pc = Host.addrOf (K0 + P.oGuard + 0) := hpcL.trans (by rw [Nat.add_assoc, hX.eGuard]; rfl)
  refine .bind (guard_run (hX.inGuard.placed hcode) hw3 hl3 hF x hpc3 hwf3 hdsp (by decide) lockOff) fun s3 h3 ↦ ?_
  rcases h3 with ⟨hpcG, g⟩ | ⟨-, hpn⟩ | ⟨-, hpo⟩
  rotate_left
  · exact absurd hG2 hpn
  · exact absurd hP2 hpo
  exact .done _ ⟨hpcG.trans (by rw [Nat.add_assoc, hX.eWin]), d, hd, hdsp, hddf, hd15, g⟩

/-- **A table's pooled publication to its opening** (x86-64): `drow_pool_guard`, then the window's head (`wMOpen`,
`openG_post` for `mulLay` and `D.t`) to the opening store (`movq $0, 256(%r13)`, the window's directive 8): the job's words
written for the table's task count, `counter` and `exited` `0`, and `Pool::entry` still closed (`EntryClosed` at `m0`, the
`Pool`'s bytes at `MPool` `m0`'s, and the attempt and the guard do not write it). No contract is called. -/
theorem drow_pool_open (hX : P.Ok) (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {σT : RtState}
    {d0 : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {l : Nat → BitVec 64 × Nat}
    (hE : TLoopEndAt D.t (tabKr D.t C m) rt S C m σT d0 m0 σL hv l) (hfree : LockFree C m0.dmem) (hcl : EntryClosed C m0.dmem)
    {st : MachineState} (hs : DPool D K0 rt S m (tabKr D.t C m) (tblCtx C D.t σT d0) C.T st) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + P.oWin + 8) ∧
      2 ≤ (C.Q D.t).idx (C.Q D.t).P 0 ∧ ∃ mL : MachineData, mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧
      mL.df = false ∧ reg mL .r15 = BitVec.ofNat 64 ((C.Q D.t).idx (C.Q D.t).P 0) ∧
      OpenG C 24 D.t ((C.Q D.t).idx (C.Q D.t).P 0) mL st'.data) st := by
  have poolEq := DPool.pool h hT hE hs
  have hr15 := TLoopEndAt.pubR15 hE hs.2.2.2 h.toAppendCallPre.frameFit
  have h15 := hs.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have pnw : NoWrap C.p ProverAsm.Runtime.poolBytes := (h.pool hT).pool.2.2.2.1
  have hle := hE.2.1
  have hn64 : (C.Q D.t).idx (C.Q D.t).P 0 < 2 ^ 64 := by
    have := hv.cap.isLt
    omega
  have hn : (reg st.data .r15).toNat = (C.Q D.t).idx (C.Q D.t).P 0 := by
    rw [hr15, BitVec.toNat_ofNat, Nat.mod_eq_of_lt hn64]
  have hmapP : Mapped st.data.dmem C.p ProverAsm.Runtime.poolBytes := fun i hi ↦ by
    have e := poolEq _ (inRange_ofLt hi)
    rw [e.1]
    exact e.2.1
  have poolLow : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → ¬ low C.F S q := fun q hq ↦ (poolEq q hq).2.2
  have hcl0 : EntryClosed C st.data.dmem := hcl.of_agree fun q hq ↦
    (poolEq q (BarFix.sub hq (show poolEntry + 8 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))).1
  refine (drow_pool_guard hX hcode h hT hE hfree hs).bind fun s3 ⟨hpcG, d, hd, hdsp, hddf, hd15, g⟩ ↦ ?_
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
  have hcnt : (mulLay.cnt.eval env).toNat = (C.Q D.t).idx (C.Q D.t).P 0 := by
    show (reg s3.data .r15).toNat = _
    rw [g.r15, hd15, hn]
  have hpc4 : s3.pc = Host.addrOf (K0 + P.oWin + 0) := hpcG
  obtain ⟨_, hw4, hl4⟩ := hX.wWin
  refine walk_then (hX.inWin.placed hcode) hw4 hwf ⟨trivial, trivial⟩ hpc4 hm0 ⟨?_, trivial⟩
  rintro ⟨d', pc'⟩ ⟨hm', -, hpc'⟩
  exact .done _ ⟨hpc', hn ▸ h15, d, hd, hdsp, hddf, hd15.trans hr15,
    openG_post (L := mulLay) (tb := D.t) g hshut hwf winOff rfl hdat hcnt hm' hl4⟩

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TLoopEndAt.pubKeep
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.DPool.pool
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TLoopEndAt.pubR15
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_pool_guard
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.drow_pool_open
