module

public import ProverX64V3Clmul.Trace.Append.Body.TabDrop

/-!
# The fix-up's writes and the two frees after a table's dispatch, by either path (x86-64)

ONE PROOF FOR EVERY TABLE AND BOTH PATHS of what the end of a table's dispatch leaves:

- `JobDone`: at the start of the dispatch's end, in memory `d` with the runtime at `σ2` and the workers' lines `lF`, every task's rows
  are written over the job's memory (`doneTo`); a byte off the pool, the frame and the loop's lines `ln` that the runtime did not own is
  kept; the frame is there; the live blocks but the lines are live. `jobDone_inline`: the inline path gives it.
- `tab_frees`: from there, after the end's writes (`FixMem`), the frees of `dst` and of the tasks (`XDropCode`, each unless its capacity is
  `0`) reach directive 13 of the frees' code with `TabFreed`: the runtime's state, the table's bytes as after the end's writes, the frame's
  words, `PoolWayNew`, the `Pool`'s bytes, and the table finished (`OutAtOff`). No table need follow, so it holds for `KECCAK`.
- `tab_drop_at`: with it, the inline path's frees of a table that another table follows (`AtTDroppedAt`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

section
variable [Host]

/-- With two threads or more, a byte off the pool, off what its threads may write at any time, and in none of the lines `ln`. -/
def OffRun (C : CallG) (m : MachineData) (ln : Nat → BitVec 64 × Nat) (q : BitVec 64) : Prop :=
  2 ≤ C.T → (¬ PoolMem C.p C.wp C.T m.dmem q ∧ ¬ LateMem C.σ C.T C.tbs q) ∧
    ∀ i < C.T, ¬ InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q

/-- **A table's rows done**, at the start of its dispatch's end, by either path: from the job's memory `md` and runtime `σ` with the lines
`ln`, to memory `d`, the runtime `σ2` and the lines `lF`. `dM` is the memory under the rows (the job's, or the view of `drain`'s call);
`fr` says which words of the frame are kept. -/
structure JobDone (tb : Tbl) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (ln : Nat → BitVec 64 × Nat) (σ : RtState)
    (md : MachineData) (hv : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (fr : Nat → Prop) (dM d : DataMem) (σ2 : RtState)
    (lF : Nat → BitVec 64 × Nat) : Prop where
  rtAt : RtAt rt σ2 d
  threads : SameThreads σ σ2
  base : ∀ q, OffRun C m ln q → ¬ low C.F S q → (md.dmem.get? q).isSome → ¬ σ.own q → dM.get? q = md.dmem.get? q
  keep : ∀ q, OffRun C m ln q → ¬ low C.F S q → (md.dmem.get? q).isSome → ¬ σ.own q →
    d.get? q = (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 dM).get? q ∧ (d.get? q).isSome ∧ ¬ σ2.own q
  lowOk : ∀ q, low C.F S q → (d.get? q).isSome ∧ ¬ σ2.own q ∧ ¬ InLive σ2 q
  word : ∀ o v, fr o → WordAt md.dmem (slot C.F o) 8 v → WordAt d (slot C.F o) 8 v
  notLive : ∀ q, (md.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σ2 q
  live : ∀ b ∈ σ.live, (2 ≤ C.T → ∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ b) → b ∈ σ2.live
  lines : 2 ≤ C.T → ∀ b ∈ σ.live, (∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ b) → ∀ i < C.T, 0 < (lF i).2 → lineBlock (lF i) ≠ b
  way : 2 ≤ C.T → PoolWayNew rt C m σ2 lF d

/-- **After the two frees** (directive 13 of the frees' code at `kD`), from the state `st` after the end's writes, the rows done in memory
`d` with the runtime at `σ2`: `dst` freed to the runtime `σ1` and memory `d1`, or its capacity `0`; the tasks freed from there to `σF`, or
their capacity `0`; RSP the frame, RBX and R14 kept; what the runtime's state keeps; the table's bytes as at `st`, not the runtime's; the
frame's words `fr` as at the job; with two threads or more `PoolWayNew` for the lines `lF` and the `Pool`'s bytes as in `d`; and the tables up
to this one finished (`OutAtOff`). -/
structure TabFreed (tb : Tbl) (kD : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σ : RtState) (md : MachineData)
    (hv hc : VecHdr) (cp : Nat → BitVec 64) (dp : BitVec 64) (fr : Nat → Prop) (d : DataMem) (σ2 : RtState)
    (lF : Nat → BitVec 64 × Nat) (st : MachineState) (σF : RtState) (st' : MachineState) : Prop where
  frees : ∃ σ1 d1, ((chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) = 0 ∧ σ1 = σ2 ∧ d1 = st.data.dmem ∨
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) ≠ 0 ∧ XFree rt S C.F σ2 st.data.dmem σ1 d1 (dp, 8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)))) ∧
    (hv.cap.toNat = 0 ∧ σF = σ1 ∧ st'.data.dmem = d1 ∨
      hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 d1 σF st'.data.dmem (hv.ptr, 32 * hv.cap.toNat))
  pc : st'.pc = Host.addrOf (kD + 13)
  rsp : reg st'.data .rsp = C.F
  df : st'.data.df = false
  rbx : reg st'.data .rbx = reg st.data .rbx
  r14 : reg st'.data .r14 = reg st.data .r14
  rs : RsRt rt S m C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 tb.H) σF st'.data.dmem
  tab : ∀ q, TTab tb C hc cp q → st'.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σF.own q
  word : ∀ o v, fr o → WordAt md.dmem (slot C.F o) 8 v → WordAt st'.data.dmem (slot C.F o) 8 v
  notLive : ∀ q, (md.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σF q
  way : 2 ≤ C.T → PoolWayNew rt C m σF lF st'.data.dmem
  pool : 2 ≤ C.T → ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → st'.data.dmem.get? q = d.get? q
  out : OutAtOff (tb.idx + 1) S C m σF st'.data.dmem

end

end

public section

/-! ## The table's bytes at the job -/

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {tb : Tbl} {K : BitVec 64 → Prop}
  {σT : RtState} {dT : DataMem} {m0 : MachineData} {σL : RtState} {hv : VecHdr} {σ : RtState} {hc : VecHdr}
  {cp : Nat → BitVec 64} {dp : BitVec 64} {dJ : DataMem} {md : MachineData} {ln : Nat → BitVec 64 × Nat}

/-- A byte that is none of the table's is in none of its rows. -/
theorem TRaw.offRows (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64} (hq : ¬ TTab tb C hc cp q) :
    OffRows tb.kind (tLayout tb C hv dp cp) q := fun i _ hi0 hr0 ↦ hq (.inr (.inr (.inl (by
  have hi : i < (C.Q tb).tpos (C.start tb) ((C.Q tb).idx (C.Q tb).P 0) := hi0
  have hr : rowReg tb.kind cp i q := hr0
  have hposn := (C.Q tb).tpos_idx0 (C.start tb) _ (Nat.le_refl _)
  have hcN : i / 16384 < (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) := by
    rw [hposn] at hi
    unfold chunksOf
    omega
  have ecb : tb.cb = tb.kind.size * 16384 := Nat.mul_comm _ _
  have hlv : (cp (i / 16384), tb.kind.size * 16384) ∈ σ.live := ecb ▸ r.a.chunks _ hcN
  have hw := (r.job.la.2.2 _ hlv).2.1
  exact ⟨_, hcN, ecb ▸ inBlock_inRange (row_inBlock tb.kind cp i hw) hw hr⟩))))

/-- **What the end of the dispatch writes** (`FixMem`) are bytes of the table. -/
theorem TRaw.fixTab (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) (q : BitVec 64)
    (hq : InRange C.it 1 q ∨ InRange (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 24) 8 q ∨
      ∃ c, C.start tb / 16384 ≤ c ∧ c < (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) ∧
        InRange (centry hc.ptr c + 16#64) 8 q) : TTab tb C hc cp q := by
  have hcap : (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) ≤ hc.cap.toNat := r.a.capC
  have h63 : 24 * hc.cap.toNat < 2 ^ 63 := r.a.cap63
  rcases hq with hq | hq | ⟨c, -, hcN, hq⟩
  · exact .inl hq
  · exact .inr (.inl (show InRange (C.sf + BitVec.ofNat 64 tb.H) 32 q from inRange_of_add hq (by omega) (by omega)))
  · refine .inr (.inr (.inr ?_))
    obtain ⟨j, hj, rfl⟩ : ∃ j, j < 8 ∧ q = centry hc.ptr c + 16#64 + BitVec.ofNat 64 j := ⟨_, hq, (addr_of_sub' _ q).symm⟩
    unfold centry
    rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
    exact inRange_off0 (by omega) (by omega)

/-- With two threads or more, a byte in no live block at the job is in no line. -/
theorem TRaw.offLine (h : AppendCallSite rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64}
    (hnl : ¬ InLive σ q) (hT : 2 ≤ C.T) : ∀ i < C.T, ¬ InRange (lineBlock (ln i)).1 (lineBlock (ln i)).2 q := fun i hi hin ↦ by
  have hp : 0 < (ln i).2 := Nat.pos_of_ne_zero fun h0 ↦ by
    simp only [lineBlock, lineBytes, InRange, h0] at hin
    omega
  exact hnl ⟨_, ((r.way h hT hE).tls i hi).2.1 hp, hin⟩

/-- **The table's bytes at the job** (`TTab`): mapped, not the runtime's, off the frame, the pool and the lines, apart from the GOT slots,
none of `dst`'s or the tasks'. -/
theorem TRaw.tabAt (h : AppendCallSite rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {q : BitVec 64}
    (hq : TTab tb C hc cp q) : (md.dmem.get? q).isSome ∧ ¬ σ.own q ∧ ¬ low C.F S q ∧ OffRun C m ln q ∧ GotApart q 1 ∧
      ¬ InRange dp (8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) q ∧
      ¬ InRange hv.ptr (32 * hv.cap.toNat) q := by
  have hP := h.toAppendCallPre
  have dstL : InRange dp (8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) q → InLive σ q := fun hd ↦
    ⟨_, r.dst.live (Nat.pos_of_ne_zero fun h0 ↦ by
      change (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) = 0 at h0
      rw [h0] at hd; unfold InRange at hd; omega), hd⟩
  have taskL : InRange hv.ptr (32 * hv.cap.toNat) q → InLive σ q := fun ht ↦ by
    have hc0 : hv.cap ≠ 0 := fun e ↦ by rw [e] at ht; unfold InRange at ht; simp at ht
    exact ⟨_, (r.job.tlive (hv.ptr, 32 * hv.cap.toNat)
      (by simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton])).1, ht⟩
  rcases hq with hq | hq
  · obtain ⟨f1, f2, f3, f4⟩ := r.fixedOff hP hE (.inr hq)
    have hm : (md.dmem.get? q).isSome := by
      have := r.it1.1 0 (by decide)
      rwa [add_ofNat_zero, ← eq_of_inRange_one hq] at this
    exact ⟨hm, f1, f4, fun hT ↦
      ⟨loose_pool h hT (.inr ⟨(C.it, 1), List.mem_cons_of_mem _ List.mem_cons_self, hq⟩), r.offLine h hE f2 hT⟩, f3, fun hd ↦ f2 (dstL hd), fun ht ↦ f2 (taskL ht)⟩
  · have hq : OutB tb C hc cp q := hq
    have o := r.outOff hP hE hq
    refine ⟨o.1, o.2.1, o.2.2.1, fun hT ↦ ⟨loose_pool h hT (r.outPool h hT hE hq).1, (r.outPool h hT hE hq).2⟩, ?_⟩
    rcases hq.blk with hH | ⟨b, hb, hin⟩
    · obtain ⟨-, f2, f3, -⟩ := r.fixedOff hP hE (.inl hH)
      exact ⟨f3, fun hd ↦ f2 (dstL hd), fun ht ↦ f2 (taskL ht)⟩
    · have ob := r.outBlks hE hb
      exact ⟨GotApart.mono ((r.rtAt hP hE).2.2.2.1 _ ob.1) fun p hp ↦ by rw [eq_of_inRange_one hp]; exact hin, ob.2 q hin⟩

/-- **`dst`'s block**, with two threads or more: none of the lines, and none of the blocks live at the entry that `PoolWayNew` keeps. It is
made of bytes `Fresh` at the tasks' end, where those blocks are live and none is the old buffer. -/
theorem TRaw.dstNe (h : AppendCallSite rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) (hT : 2 ≤ C.T) :
    (∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ (dp, 8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)))) ∧
      ∀ b0 ∈ C.σ.live, (∀ i < C.T, b0 ≠ lineBlock (C.lines i)) → b0 ∉ C.regs →
        b0 ≠ (dp, 8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) := by
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have wT := PoolWayNew.of_loop h hT (hw hT).1 hl
  have laT : LiveApart σT dT := hl.rt.2.1
  have key : ∀ {b0 : BitVec 64 × Nat}, b0 ∈ σT.live → (∀ b' ∈ (C.hc0 tb).block 24, b0 ≠ b') →
      b0 ≠ (dp, 8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) := fun {b0} hb0 hnb e ↦ by
    have hq0 : InRange b0.1 b0.2 b0.1 := by
      have := (laT.2.2 _ hb0).2.2.2.2.1
      unfold InRange; simp; exact this
    rw [e] at hq0 hb0 hnb
    have hlT : InLive σT dp := ⟨_, hb0, hq0⟩
    rcases r.dst.fresh dp hq0 with h1 | h1 | ⟨b', hb', hin'⟩
    · exact InLive.not_own laT hlT h1
    · exact isSome_not_isNone (InLive.mapped laT hlT) h1
    · exact inRange_live_apart laT hb0 (hl.liveL b' (g.bufLive b' hb')) (hnb b' hb') hq0 hin'
  exact ⟨fun i hi hp ↦ key ((wT.tls i hi).2.1 hp) fun b' hb' ↦ (hw hT).2.buf (t' := tb) (Nat.le_refl _) hi hp hb',
    fun b0 hb0 hnl hnr ↦ key (wT.live b0 hb0 hnl hnr) fun b' hb' e ↦ hnr (e ▸
      List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (CallG.mem_sfBlks (CallG.buf_sfBlk hb')))))⟩

omit [Host] in
/-- The tasks' block is one of `hv`'s. -/
theorem task_mem (h0 : hv.cap.toNat ≠ 0) : (hv.ptr, 32 * hv.cap.toNat) ∈ hv.block 32 := by
  have hc0 : hv.cap ≠ 0 := fun e ↦ h0 (by rw [e]; rfl)
  simp only [VecHdr.block, hc0, ↓reduceIte, List.mem_singleton]

/-- **The tasks' block**, with two threads or more: none of the lines, and none of the blocks live at the entry that `PoolWayNew` keeps. It is
made of bytes the runtime's at the loop's start or unmapped there, where those blocks are live. -/
theorem TRaw.taskNe (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) (hT : 2 ≤ C.T) (h0 : hv.cap.toNat ≠ 0) :
    (∀ i < C.T, 0 < (ln i).2 → lineBlock (ln i) ≠ (hv.ptr, 32 * hv.cap.toNat)) ∧
      ∀ b0 ∈ C.σ.live, (∀ i < C.T, b0 ≠ lineBlock (C.lines i)) → b0 ∉ C.regs → b0 ≠ (hv.ptr, 32 * hv.cap.toNat) := by
  obtain ⟨hl, -, -, -, -, -, -, -, -, -, -, -, -, -, hw, -, -⟩ := id hE
  have key : ∀ {b0 : BitVec 64 × Nat}, b0 ∈ σL.live → b0 ≠ (hv.ptr, 32 * hv.cap.toNat) := fun {b0} hb0 e ↦ by
    have hq0 : InRange b0.1 b0.2 b0.1 := by
      have := (hl.laL.2.2 _ hb0).2.2.2.2.1
      unfold InRange; simp; exact this
    rw [e] at hq0 hb0
    rcases hl.freshT _ ⟨_, task_mem h0, hq0⟩ with h1 | h1
    · exact InLive.not_own hl.laL ⟨_, hb0, hq0⟩ h1
    · exact isSome_not_isNone (InLive.mapped hl.laL ⟨_, hb0, hq0⟩) h1
  exact ⟨fun i hi hp ↦ key (((hw hT).1.tls i hi).2.1 hp), fun b0 hb0 hnl hnr ↦ key ((hw hT).1.live b0 hb0 hnl hnr)⟩

/-- The tasks' block is not `dst`'s. -/
theorem TRaw.taskDst (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md)
    (h0 : hv.cap.toNat ≠ 0) : (hv.ptr, 32 * hv.cap.toNat) ≠ (dp, 8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) := fun e ↦ by
  obtain ⟨hl, -, -, -, -, g, -⟩ := id hE
  have hq : InRange hv.ptr (32 * hv.cap.toNat) hv.ptr := by unfold InRange; simp; omega
  have hd : InRange dp (8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) hv.ptr := by
    have e1 := congrArg Prod.fst e
    have e2 := congrArg Prod.snd e
    simp only at e1 e2
    rw [← e1, ← e2]
    exact hq
  refine (r.dst.off _ hd).2 ⟨⟨_, (hl.live _ (task_mem h0)).1, hq⟩, fun ⟨b, hb, hin⟩ ↦ ?_⟩
  exact (hl.freshT _ ⟨_, task_mem h0, hq⟩).elim (g.buf _ ⟨b, hb, hin⟩).2
    (isSome_not_isNone (InLive.mapped hl.laL ⟨b, g.bufLive b hb, hin⟩))

/-! ## The inline path -/

/-- **A table's rows done on its inline path**: the runtime and the lines are the job's; memory is the job's with every task's rows
written, outside the spill slot at `F + 32`. -/
theorem jobDone_inline (h : AppendCallSite rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {d : DataMem} (hk : Kept md.dmem d)
    (hm : MemAt (xSpillM C.F md) 16 (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 md.dmem) d) :
    JobDone tb rt S C m ln σ md hv cp dp (fun o ↦ o + 8 ≤ 32 ∨ (48 ≤ o ∧ o + 8 ≤ 168)) md.dmem d σ ln := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hcon := (tabCtxK rfl (by cases tb <;> decide) (by cases tb <;> decide) hP r.job).hc
  have hs : SameOutside md.dmem d (fun q ↦ InRange (slot C.F 32) 16 q ∨ ¬ OffRows tb.kind (tLayout tb C hv dp cp) q) := fun q hq ↦ by
    rw [hm q fun hsc ↦ hq (.inl (xSpillM_scratch.mp hsc))]
    exact doneTo_out hcon (Classical.not_not.mp fun h' ↦ hq (.inr h')) 0 _ 0 md.dmem
  -- A row's byte is the table's.
  have rowT : ∀ {q}, ¬ OffRows tb.kind (tLayout tb C hv dp cp) q → TTab tb C hc cp q := fun hq ↦
    Classical.not_not.mp fun h' ↦ hq (r.offRows h')
  have wr : ∀ q, (InRange (slot C.F 32) 16 q ∨ ¬ OffRows tb.kind (tLayout tb C hv dp cp) q) → ¬ σ.own q ∧ GotApart q 1 := by
    rintro q (hq | hq)
    · have hlow := slot_range_low hF (by omega) hq
      exact ⟨(r.a.rs.lowOk q hlow).2.1,
        GotApart.mono hP.got fun p hp ↦ by rw [eq_of_inRange_one hp]; exact inRange_le hlow (by omega)⟩
    · have t := r.tabAt h hE (rowT hq)
      exact ⟨t.2.1, t.2.2.2.2.1⟩
  exact
    { rtAt := RtAt.of_same (r.rtAt hP hE) hk hs (fun q hq ↦ (wr q hq).1) fun l hl i hi hq ↦ (wr _ hq).2 l hl i hi (by simp [InRange])
      threads := ⟨rfl, rfl⟩
      base := fun _ _ _ _ _ ↦ rfl
      keep := fun q _ hlo hmq ho ↦ ⟨hm q fun hsc ↦ hlo (slot_range_low hF (by omega) (xSpillM_scratch.mp hsc)), hk q hmq, ho⟩
      lowOk := fun q hq ↦ ⟨hk q (r.job.lowOk q hq).1, (r.a.rs.lowOk q hq).2⟩
      word := fun o v ho hw ↦ hw.of_agree fun i hi ↦ hs _ fun hq ↦ by
        have ho8 : o + 8 ≤ 168 := by omega
        have hin := inRange_off0 (a := slot C.F o) (n := 8) hi (by decide)
        rcases hq with hq | hq
        · have e1 := hF.slot_toNat (o := 32) (by omega)
          have e2 := hF.slot_toNat (o := o) (by omega)
          have hh := hF.hi
          rw [Sym.inRange_iff (by omega)] at hin hq
          omega
        · exact (r.tabAt h hE (rowT hq)).2.2.1 (slot_range_low hF ho8 hin)
      notLive := fun _ _ _ hn ↦ hn
      live := fun _ hb _ ↦ hb
      lines := fun _ _ _ hne ↦ hne
      way := fun hT ↦ PoolWayNew.of_writeL h hT tb (r.way h hT hE) hk hs fun q hq ↦ ⟨by
        rcases hq with hq | hq
        · exact .inl (hP.low_scr (slot_range_low hF (by omega) hq))
        · rcases rowT hq with h' | h'
          · exact .inr (.inr (.inl h'))
          · exact .inr (.inl (r.outPool h hT hE h').1), wr q hq⟩ }

/-- **What the table's end reads** (`XClG`), from the job's memory to the start of the dispatch's end: the frame's words and the
header's are the job's; the frame, the header, `IN_TASK` and the chunks' entries are still mapped. -/
theorem JobDone.clG (h : AppendCallSite rt S Sw Sd C m) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln)
    (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md) {fr : Nat → Prop} {dM d : DataMem} {σ2 : RtState} {lF : Nat → BitVec 64 × Nat}
    (jd : JobDone tb rt S C m ln σ md hv cp dp fr dM d σ2 lF) (h8 : fr 8) (h16 : fr 16) (h80 : fr 80)
    (c : XClG C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it tb.H (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)
      (C.start tb) (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) md.dmem) :
    XClG C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it tb.H (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)
      (C.start tb) (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hcon := (tabCtxK rfl (by cases tb <;> decide) (by cases tb <;> decide) hP r.job).hc
  have map : ∀ {q}, TTab tb C hc cp q → (d.get? q).isSome := fun {q} hq ↦
    have t := r.tabAt h hE hq
    (jd.keep q t.2.2.2.1 t.2.2.1 t.1 t.2.1).2.1
  have hdrE : ∀ {o i : Nat}, o + i < 32 →
      d.get? (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) =
        md.dmem.get? (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := fun {o i} hoi ↦ by
    have hH : C.Hdr tb (C.sf + BitVec.ofNat 64 tb.H + BitVec.ofNat 64 o + BitVec.ofNat 64 i) := hdr_byte hoi
    have t := r.tabAt h hE (.inr (.inl hH))
    exact (jd.keep _ t.2.2.2.1 t.2.2.1 t.1 t.2.1).1.trans
      ((doneTo_out hcon (r.off _ (r.hdrNL _ hH)) 0 _ 0 dM).trans (jd.base _ t.2.2.2.1 t.2.2.1 t.1 t.2.1))
  exact
    { c with
      fIt := jd.word _ _ h8 c.fIt
      fSf := jd.word _ _ h80 c.fSf
      fE := jd.word _ _ h16 c.fE
      hPtr := c.hPtr.of_agree fun i hi ↦ hdrE (o := 8) (by omega)
      hCn := c.hCn.of_agree fun i hi ↦ hdrE (o := 16) (by omega)
      hLen := c.hLen.of_agree fun i hi ↦ hdrE (o := 24) (by omega)
      frameM := fun i hi ↦ (jd.lowOk _ (low_of_frame hF (inRange_off0 hi (by decide)))).1
      hdrM := fun i hi ↦ map (.inr (.inl (show InRange _ 32 _ from inRange_off0 hi (by decide))))
      itM := fun i hi ↦ map (.inl (inRange_off0 hi (by decide)))
      entM := fun e he i hi ↦ map (.inr (.inr (.inr (by
        have hcap : (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) ≤ hc.cap.toNat := r.a.capC
        have h63 : 24 * hc.cap.toNat < 2 ^ 63 := r.a.cap63
        unfold centry
        rw [show (16#64 : BitVec 64) = BitVec.ofNat 64 16 from rfl, add_ofNat_add_ofNat, add_ofNat_add_ofNat]
        exact inRange_off0 (by omega) (by omega))))) }

/-! ## The end's writes and the frees -/

variable {fr : Nat → Prop} {dM d : DataMem} {σ2 : RtState} {lF : Nat → BitVec 64 × Nat}

/-- **The end's writes and the two frees** (x86-64), for any table, from its rows done by either path (`JobDone`): from the state `st`
after the end's writes (`FixMem`), at directive 2 of the frees' code `seg` (the `XOR` table's, `XDropCode`, at `kD`), under `free`'s
contract: `TabFreed`. No other end. -/
theorem tab_frees (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) {seg : List Directive} (hX : XDropCode seg) {kD : Nat}
    (hp : Placed seg kD) (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md)
    (jd : JobDone tb rt S C m ln σ md hv cp dp fr dM d σ2 lF) (hfr : ∀ o, fr o → o + 8 ≤ 168)
    (h56 : fr 56) (h64 : fr 64) (h104 : fr 104) (h112 : fr 112) {st : MachineState}
    (hf : FixMem (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d st.data.dmem)
    (hpc : st.pc = Host.addrOf (kD + 2)) (hrsp : reg st.data .rsp = C.F) (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun st' ↦ ∃ σF, TabFreed tb kD rt S C m σ md hv hc cp dp fr d σ2 lF st σF st') st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have hcon := (tabCtxK rfl (by cases tb <;> decide) (by cases tb <;> decide) hP r.job).hc
  obtain ⟨hl, -, -, -, -, g, -, -, -, -, -, -, -, hcapT, -, -, -⟩ := id hE
  set N := (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) with hN
  have tabD : ∀ {q}, TTab tb C hc cp q → _ := fun {q} hq ↦
    have t := r.tabAt h hE hq
    jd.keep q t.2.2.2.1 t.2.2.1 t.1 t.2.1
  have fixT := r.fixTab
  have fixOut : ∀ {q}, ¬ TTab tb C hc cp q → st.data.dmem.get? q = d.get? q := fun {q} hq ↦ hf.same q fun h' ↦ hq (fixT q h')
  have lowT : ∀ {q}, low C.F S q → ¬ TTab tb C hc cp q := fun hq h' ↦ (r.tabAt h hE h').2.2.1 hq
  -- The runtime's state after the writes.
  have rtE : RtAt rt σ2 st.data.dmem := RtAt.of_same jd.rtAt hf.kept hf.same (fun q hq ↦ (tabD (fixT q hq)).2.2)
    fun l hl' i hi hq ↦ (r.tabAt h hE (fixT _ hq)).2.2.2.2.1 l hl' i hi (by simp [InRange])
  have ht := (append_call_pre hP).rtab tb
  have hyy := (append_call_pre hP).thyp tb
  have hry : RHyp S C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 tb.H) :=
    ⟨hyy.frame, hyy.got, ht.gotHdr, ht.hdrNw, fun q hq ↦ hyy.keepLow q (hyy.zKeep q (ht.zHdr q hq)),
      fun _ h ↦ h.elim, fun _ h ↦ h.elim⟩
  have hrE : RsRt rt S m C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 tb.H) σ2 st.data.dmem :=
    ⟨rtE, fun q hq ↦ ⟨hf.kept q (jd.lowOk q hq).1, (jd.lowOk q hq).2⟩, fun q hq ↦ by
      have hH : C.Hdr tb q := show InRange _ 32 q from inRange_le (show InRange _ 24 q from hq) (by omega)
      have t := r.tabAt h hE (.inr (.inl hH))
      have k := tabD (.inr (.inl hH))
      exact ⟨hf.kept q k.2.1, k.2.2, jd.notLive q t.1 t.2.1 (r.hdrNL q hH)⟩, fun _ h ↦ h.elim⟩
  -- The frame's words after the writes.
  have fw : ∀ {o v : Nat}, fr o → WordAt md.dmem (slot C.F o) 8 v → WordAt st.data.dmem (slot C.F o) 8 v := fun {o v} ho hw ↦
    (jd.word o v ho hw).of_agree fun i hi ↦ fixOut (lowT (slot_range_low hF (hfr o ho) (inRange_off0 hi (by decide))))
  have hEn : (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) < 2 ^ 62 := hP.rowsLt tb
  have hc64 : N < 2 ^ 64 := by rw [hN]; unfold chunksOf; omega
  have hcw : WordAt st.data.dmem (slot C.F 104) 8 N := fw h104 r.words.dcap
  have hpw : WordAt st.data.dmem (slot C.F 112) 8 dp.toNat := fw h112 r.words.dptr
  have htc : WordAt st.data.dmem (slot C.F 56) 8 hv.cap.toNat := fw h56 (r.frameW hP (by omega) hcapT)
  have htp : WordAt st.data.dmem (slot C.F 64) 8 hv.ptr.toNat := fw h64 r.job.ptr
  have hl1 : N ≠ 0 → (dp, 8 * N) ∈ σ2.live := fun h0 ↦
    jd.live _ (r.dst.live (Nat.pos_of_ne_zero h0)) fun hT ↦ (r.dstNe h hE hT).1
  -- `dst`'s free.
  refine (xd_44G hX hp hfree hry hrE hpc hrsp hdf hc64 hcw hpw hl1).bind fun st1 hst1 ↦ ?_
  obtain ⟨hpc1, hrsp1, hdf1, hrbx1, hr141, hcase1⟩ := hst1
  obtain ⟨σ1, hr1, hdst⟩ : ∃ σ1, RsRt rt S m C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 tb.H) σ1 st1.data.dmem ∧
      ((N = 0 ∧ σ1 = σ2 ∧ st1.data.dmem = st.data.dmem) ∨
        (N ≠ 0 ∧ XFree rt S C.F σ2 st.data.dmem σ1 st1.data.dmem (dp, 8 * N))) := by
    rcases hcase1 with ⟨h0, hd⟩ | ⟨h0, σ1, x, hr1⟩
    · exact ⟨σ2, hd ▸ hrE, .inl ⟨h0, rfl, hd⟩⟩
    · exact ⟨σ1, hr1, .inr ⟨h0, x⟩⟩
  have w1 : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt st.data.dmem (slot C.F o) 8 v → WordAt st1.data.dmem (slot C.F o) 8 v :=
    fun ho hw ↦ by
      rcases hdst with ⟨-, -, hd⟩ | ⟨h0, x⟩
      · rw [hd]; exact hw
      · exact x.frameWord hF hrE (hl1 h0) ho hw
  have hl2 : hv.cap.toNat ≠ 0 → (hv.ptr, 32 * hv.cap.toNat) ∈ σ1.live := fun h0 ↦ by
    have h1 : (hv.ptr, 32 * hv.cap.toNat) ∈ σ2.live :=
      jd.live _ (r.job.tlive _ (task_mem h0)).1 fun hT ↦ (TRaw.taskNe hE hT h0).1
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact h1
    · rw [x.live]; exact (List.mem_erase_of_ne (r.taskDst hE h0)).mpr h1
  -- The tasks' free.
  refine (xd_103G hX hp hfree hry hr1 hpc1 hrsp1 hdf1 hv.cap.isLt (w1 (by omega) htc) (w1 (by omega) htp) hl2).mono fun st2 hst2 ↦ ?_
  obtain ⟨hpc2, hrsp2, hdf2, hrbx2, hr142, hcase2⟩ := hst2
  obtain ⟨σF, hrF, htask⟩ : ∃ σF, RsRt rt S m C.F (fun _ ↦ False) (C.sf + BitVec.ofNat 64 tb.H) σF st2.data.dmem ∧
      ((hv.cap.toNat = 0 ∧ σF = σ1 ∧ st2.data.dmem = st1.data.dmem) ∨
        (hv.cap.toNat ≠ 0 ∧ XFree rt S C.F σ1 st1.data.dmem σF st2.data.dmem (hv.ptr, 32 * hv.cap.toNat))) := by
    rcases hcase2 with ⟨h0, hd⟩ | ⟨h0, σF, x, hrF⟩
    · exact ⟨σ1, hd ▸ hr1, .inl ⟨h0, rfl, hd⟩⟩
    · exact ⟨σF, hrF, .inr ⟨h0, x⟩⟩
  have w2 : ∀ {o v : Nat}, o + 8 ≤ 168 → WordAt st1.data.dmem (slot C.F o) 8 v → WordAt st2.data.dmem (slot C.F o) 8 v :=
    fun ho hw ↦ by
      rcases htask with ⟨-, -, hd⟩ | ⟨h0, x⟩
      · rw [hd]; exact hw
      · exact x.frameWord hF hr1 (hl2 h0) ho hw
  -- The live blocks after the frees: `σ2`'s but the freed ones.
  have subF : ∀ b ∈ σF.live, b ∈ σ2.live := fun b hb ↦ by
    have h1 : b ∈ σ1.live := by
      rcases htask with ⟨-, rfl, -⟩ | ⟨-, x⟩
      · exact hb
      · rw [x.live] at hb; exact List.mem_of_mem_erase hb
    rcases hdst with ⟨-, rfl, -⟩ | ⟨-, x⟩
    · exact h1
    · rw [x.live] at h1; exact List.mem_of_mem_erase h1
  have notLiveF : ∀ q, (md.dmem.get? q).isSome → ¬ σ.own q → ¬ InLive σ q → ¬ InLive σF q := fun q hm ho hn ⟨b, hb, hin⟩ ↦
    jd.notLive q hm ho hn ⟨b, subF b hb, hin⟩
  have tabF : ∀ q, TTab tb C hc cp q → st2.data.dmem.get? q = st.data.dmem.get? q ∧ ¬ σF.own q := fun q hq ↦
    have t := r.tabAt h hE hq
    have k := frees_keep hdst htask (hf.kept q (tabD hq).2.1) (tabD hq).2.2 t.2.2.1 t.2.2.2.2.2.1 t.2.2.2.2.2.2
    ⟨k.1, k.2.2⟩
  -- The pool's way: the end's writes, then each free.
  have wayF : 2 ≤ C.T → PoolWayNew rt C m σF lF st2.data.dmem := fun hT ↦ by
    obtain ⟨-, -, -, lds, ltk⟩ := r.loose h hT hE
    have wE : PoolWayNew rt C m σ2 lF st.data.dmem := PoolWayNew.of_writeL h hT tb (jd.way hT) hf.kept hf.same fun q hq ↦ ⟨by
      rcases fixT q hq with h' | h'
      · exact .inr (.inr (.inl h'))
      · exact .inr (.inl (r.outPool h hT hE h').1), (tabD (fixT q hq)).2.2, (r.tabAt h hE (fixT q hq)).2.2.2.2.1⟩
    have w1 : PoolWayNew rt C m σ1 lF st1.data.dmem := by
      rcases hdst with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
      · rw [hd]; exact wE
      · have o := r.dstNe h hE hT
        exact PoolWayNew.of_freeW h hT wE x (hl1 h0) lds o.2 (jd.lines hT _ (r.dst.live (Nat.pos_of_ne_zero h0)) o.1)
    rcases htask with ⟨-, rfl, hd⟩ | ⟨h0, x⟩
    · rw [hd]; exact w1
    · have o := TRaw.taskNe hE hT h0
      exact PoolWayNew.of_freeW h hT w1 x (hl2 h0) ltk o.2 (jd.lines hT _ (r.job.tlive _ (task_mem h0)).1 o.1)
  refine ⟨σF, ⟨σ1, st1.data.dmem, hdst, htask⟩, hpc2, hrsp2, hdf2, hrbx2.trans hrbx1, hr142.trans hr141, hrF, tabF,
    fun o v ho hw ↦ w2 (hfr o ho) (w1 (hfr o ho) (fw ho hw)), notLiveF, wayF, fun hT q hq ↦ ?_, ?_⟩
  · -- The `Pool`'s bytes: not `Loose`, so none of the table's, `dst`'s or the tasks'.
    have hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q := Or.inl (Or.inl ⟨hT, .inl hq⟩)
    have E := h.entry hT .xor
    have nL : ¬ Loose C.σ C.T C.lines C.regs m.dmem q := fun hL ↦ (loose_pool h hT hL).1 ⟨hT, .inl hq⟩
    obtain ⟨-, -, -, lds, ltk⟩ := r.loose h hT hE
    have nT : ¬ TTab tb C hc cp q := fun hq' ↦ ((r.tabAt h hE hq').2.2.2.1 hT).1.1 ⟨hT, .inl hq⟩
    have hm : (d.get? q).isSome := (jd.way hT).since.kept q nL (E.poolBytes_mapped hT hpb)
    have e := fixOut nT
    exact (frees_keep hdst htask (by rw [e]; exact hm) (fun ho ↦ nL ((jd.way hT).since.own q ho))
      (fun hl' ↦ (E.shared.2.2.2.1 q hpb).1 (hP.low_scr hl')) (fun hd ↦ nL (lds q hd)) fun ht ↦ nL (ltk q ht)).1.trans e
  · refine r.outAt h hE (jd.threads.trans (frees_threads hdst htask)) (fun q ho hlo hmq hoq nT nd nt ↦ ?_)
      notLiveF (fun b hb hne hk ↦ frees_live hdst htask (jd.live b hb hne) (r.job.la.2.2 _ hb).2.2.2.2.1 hk)
      jd.lines (fun hT ↦ (wayF hT).tls)
      (r.tabOut hP hE (dM := dM) (d1 := d)
        (fun q hq ↦
          have t := r.tabAt h hE (.inr hq)
          jd.base q t.2.2.2.1 t.2.2.1 t.1 t.2.1) (fun q hq ↦ (tabD (.inr hq)).1) hf fun q hq ↦ (tabF q (.inr hq)).1)
      fun q hq ↦ (tabF q (.inr (.inl hq))).2
    have k := jd.keep q ho hlo hmq hoq
    have e := fixOut nT
    have k2 := frees_keep hdst htask (by rw [e]; exact k.2.1) k.2.2 hlo nd nt
    exact ⟨k2.1.trans (e.trans (k.1.trans ((doneTo_out hcon (r.offRows nT) 0 _ 0 dM).trans (jd.base q ho hlo hmq hoq)))), k2.2.2⟩

end

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData}

/-- **A table's frees** (x86-64): from the end of its dispatch on the inline path (`XJEndGC fc` at `kE`, after `TLoopEndAt`
and `TRaw`), for a call with `AppendCallSite`, under `free`'s contract `FreeSpec` at the call's stack, the frees' code `seg`
(the `XOR` table's, `XDropCode`), placed at `kD` with its first test at `kE + fc.iEnd`, frees `dst` and the tasks (each unless its
capacity is `0`) and reaches directive 13 (`AtTDroppedAt`), with `PoolWayNew` kept for the lines `ln`: `tab_frees` after `jobDone_inline`.
`tb` is not `KECCAK`: the clauses for the next table do not hold for it. -/
theorem tab_drop_at (h : AppendCallSite rt S Sw Sd C m) (hfree : FreeSpec rt S) {tb : Tbl} (hne : tb ≠ .kec) {K : BitVec 64 → Prop}
    {ln : Nat → BitVec 64 × Nat} (hpcO : tb.kind.pcOff + 4 ≤ tb.kind.size) (hbrO : tb.kind.brOff + 4 ≤ tb.kind.size)
    (hK : ∀ q, K q → ¬ InRange C.it 1 q ∧ ¬ C.Hdr tb q) {fc : FixCuts} {kE kD : Nat} {seg : List Directive}
    (hX : XDropCode seg) (hp : Placed seg kD) (hkD : kE + fc.iEnd = kD + 2) {σT : RtState} {dT : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} {σ : RtState} {hc : VecHdr} {cp : Nat → BitVec 64} {dp : BitVec 64}
    {dJ : DataMem} {md : MachineData} {d203 : DataMem} {st : MachineState}
    (hE : TLoopEndAt tb K rt S C m σT dT m0 σL hv ln) (r : TRaw tb K rt S C m σT dT hv σ hc cp dp dJ md)
    (hk : Kept md.dmem d203)
    (hm : MemAt (xSpillM C.F md) 16 (doneTo tb.kind (tLayout tb C hv dp cp) 0 (tLayout tb C hv dp cp).n 0 md.dmem) d203)
    (hx : XJEndGC fc kE C.F C.sf (C.sf + BitVec.ofNat 64 tb.H) hc.ptr C.it
      (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0) (C.start tb)
      (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0)) d203 (C.Q tb).pp st) :
    Eventually (step1 Host.exe) (AtTDroppedAt fc kE (kD + 13) tb K rt S C m m0 ln) st := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨-, -, -, -, -, g, -, -, hwtlsT, hwsfT, -, hwppT, -, -, -, hlastT, hPT⟩ := id hE
  have hf := hx.mem
  have hx' := hx
  obtain ⟨⟨hpc, hrsp, hdf, hrbx, -⟩, hr14⟩ := hx'
  have jd := jobDone_inline h hE r hk hm
  refine (tab_frees h hfree hX hp hE r jd (fun o ho ↦ by omega) (by omega) (by omega) (by omega) (by omega) hf
    (by rw [hpc, hkD]) hrsp hdf).mono fun st2 ⟨σF, x⟩ ↦ ?_
  obtain ⟨σ1, d1, hdst, htask⟩ := x.frees
  have hii : InRange C.it 1 C.it := by
    show (C.it - C.it).toNat < 1
    rw [BitVec.sub_self]
    decide
  have hcon := (tabCtxK rfl hpcO hbrO hP r.job).hc
  -- A byte off the frame and the table's bytes, `dst`'s and the tasks': kept from the job to the frees' end.
  have keep : ∀ q, ¬ low C.F S q → (md.dmem.get? q).isSome → ¬ σ.own q → ¬ TTab tb C hc cp q →
      ¬ InRange dp (8 * (chunksOf (C.start tb + (C.Q tb).rowsBefore (C.Q tb).P 0))) q → ¬ InRange hv.ptr (32 * hv.cap.toNat) q →
      st2.data.dmem.get? q = md.dmem.get? q ∧ ¬ σF.own q := fun q hlo hmq ho nT nd nt ↦ by
    have e1 : d203.get? q = md.dmem.get? q :=
      (hm q fun hsc ↦ hlo (slot_range_low hF (by omega) (xSpillM_scratch.mp hsc))).trans (doneTo_out hcon (r.offRows nT) 0 _ 0 md.dmem)
    have e2 : st.data.dmem.get? q = d203.get? q := hf.same q fun h' ↦ nT (r.fixTab q h')
    have k := frees_keep hdst htask (by rw [e2, e1]; exact hmq) ho hlo nd nt
    exact ⟨k.1.trans (e2.trans e1), k.2.2⟩
  refine ⟨σT, dT, σL, hv, σ, hc, cp, dp, dJ, md, d203, st, σ1, d1, σF, hE, r, hk, hm, hx, hdst, htask,
    x.pc, x.rsp, x.df, x.rbx.trans hrbx, x.r14.trans hr14, x.rs, x.tab, fun q hq ↦ ?_, ?_, fun b hb ↦ ?_,
    x.word _ _ (by omega) (r.frameW hP (by omega) hwtlsT), x.word _ _ (by omega) (r.frameW hP (by omega) hwsfT),
    x.word _ _ (by omega) (r.frameW hP (by omega) (hwppT hne)),
    x.word _ _ (by omega) (r.frameW hP (.inr (.inr (.inr ⟨hne, by omega, by omega⟩))) hlastT),
    x.word _ _ (by omega) (r.frameW hP (by omega) hPT), x.way, x.out⟩
  · -- The bytes the resize keeps.
    obtain ⟨e, hm0, ho, hnl⟩ := r.keepK hP hE hK hq
    obtain ⟨nT, nd, nt⟩ := r.offTab hnl (hK q hq).1 (hK q hq).2
    have hmq : (md.dmem.get? q).isSome := by rw [e]; exact hm0
    have k := keep q (g.keepLow q hq) hmq ho nT nd nt
    exact ⟨k.1.trans e, k.2, x.notLive q hmq ho hnl⟩
  · have t := r.tabAt h hE (.inl hii)
    exact x.notLive _ t.1 t.2.1 r.itNL
  · -- A later block: live at `σ`, neither `dst`'s nor the tasks'.
    obtain ⟨-, -, hbJ, hbq⟩ := r.later hP hE hb
    refine ⟨frees_live hdst htask hbJ (r.job.la.2.2 _ hbJ).2.2.2.2.1 fun q hq ↦ (hbq q hq).2.2.2, fun q hq ↦ ?_⟩
    obtain ⟨e, hm0, nT, nd, nt⟩ := hbq q hq
    have hL : InLive σ q := ⟨b, hbJ, hq⟩
    exact (keep q (fun hlw ↦ (r.job.lowOk q hlw).2 hL) (by rw [e]; exact hm0) (InLive.not_own r.job.la hL) nT nd nt).1.trans e

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.TRaw.tabAt
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.jobDone_inline
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.JobDone.clG
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_frees
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.tab_drop_at
