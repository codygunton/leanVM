module

public import ProverX64V3Clmul.Trace.Append.Body.SetDrain
public import ProverX64V3Clmul.Trace.Append.Body.SetOpenCert
public import ProverX64V3Clmul.Trace.Append.Body.MulOpenSite
public import ProverX64V3Clmul.Trace.Append.Body.SetClear
public import Elf.X64.Sym.WalkCmd
public meta import Elf.X64.Sym.WalkCmd
public meta import ProverX64V3Clmul.Trace.Append.Body.SetPool
public meta import ProverX64V3Clmul.Trace.Append.States

/-!
# The `SET` table's opening and its site (x86-64)

`set_open`: from the guard's end (block 313), the `SET` window's head writes the job's words (the environment `F + 96`,
`SET`'s vtable, the task count loaded from the frame's `F + 24`), `counter` and `exited` `0`, and is at the opening store
`movq $0, 256(%r13)` (block 313 directive 9, `wSOpen` on `setWinSeg` with the cut `[9]`), `Pool::entry` still closed:
`OpenG C 160 .set n` (`sopenG_post`, `openG_post` for `SET`'s window environment, whose frame is region 1).

`set_pooledOpen`: `SPool` with `PoolWayFree` through the `POOL` test, the lock, the guard and the window's head to the opening.

`AtSOpen`: the opening, with the tasks' loop's end (`SLoopEndAt`), `SPool` and `PoolWayFree` at `POOL`'s test, for the layout's
task count (`SPool.count`).
What the window's check (`scert`) reads there, as `AtMOpen` says it for `MUL`: `AtSOpen.cert`, `AtSOpen.slot8` (the frame's
word at `F + 8` is `IN_TASK`'s address: the tasks' end's, kept by the job's words and `IN_TASK`'s set, `SPool.slot8`, and by the
lock, the guard and the window's head), `AtSOpen.mapAll`, `AtSOpen.sat` and `AtSOpen.quietOpen` (`Open.quietOpen_view` on `scert`
for the site `sctx`).
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

set_option Elab.async false

-- The `SET` window's head, to the opening store.
sym_walk wSOpen := run setWinSeg (jumpTable setWinSeg) [9] 0 setWinS

@[expose] public section

section
variable [Host]

/-- **At the `SET` table's opening store** (`movq $0, 256(%r13)`, block 313's directive 9): the tasks' loop's end (`SLoopEndAt`,
from `m0` and `σL`, the tasks' `Vec` `hv`), `POOL`'s test `st` (`SPool`) with `PoolWayFree` there for the same lines `l`, the
lock's machine `mL` (its memory `st`'s), and `OpenG` from there for the task count (two at least). -/
def AtSOpen (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (o : MachineState) : Prop :=
  ∃ (σT : RtState) (d0 : DataMem) (m0 : MachineData) (σL : RtState) (hv : VecHdr) (l : Nat → BitVec 64 × Nat) (σ : RtState)
    (st : MachineState) (mL : MachineData),
    SLoopEndAt rt S C m σT d0 m0 σL hv l ∧ SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st ∧
    PoolWayFree rt C m σ l st.data.dmem ∧ mL.dmem = st.data.dmem ∧ reg mL .rsp = C.F ∧ mL.df = false ∧
    o.pc = Host.addrOf (K0 + b313Offset + 9) ∧ 2 ≤ (C.Q .set).idx (C.Q .set).P 0 ∧
    OpenG C 160 .set ((C.Q .set).idx (C.Q .set).P 0) mL o.data

/-- **The `SET` site at the opening, with its slot's value**: `xopenCtx` for `scert`, `sl 8` `IN_TASK`'s address. -/
def sctx [Kraken.Labels] (C : CallG) (Sd : Nat) (o : MachineData) : Open.Ctx :=
  { xopenCtx C Sd scert C.σ.thr o with sl := fun o' ↦ if o' = 8 then C.it else 0 }

end

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {σ : RtState} {l : Nat → BitVec 64 × Nat}
  {d : DataMem} {K0 : Nat}

/-! ## The window's head -/

/-- **The `SET` window's head's leaf gives `OpenG`** (`openG_post` for `SET`'s window environment `setWinEnv`, the frame region 1
read only), from the guard's end `ms` with `Pool::entry` closed there. -/
theorem sopenG_post {n : Nat} {mL ms : MachineData} (x : GuardedG C 160 mL ms)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt ms.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v)
    (hwf : (setWinEnv C ms).WFRo) (winOff : ∀ q, WinP C.p q → ¬ InRange (slot C.F 160) 8 q)
    (hsp : setLay.sp.eval (setWinEnv C ms) = reg ms .rsp) (hdat : setLay.dat.eval (setWinEnv C ms) = slot C.F 96)
    (hcnt : (setLay.cnt.eval (setWinEnv C ms)).toNat = n) {S' : SState} {d : MachineData}
    (hm : Match (setWinEnv C ms) S' d) (hl : OpenLeaf setLay .set S') : OpenG C 160 .set n mL d := by
  obtain ⟨hwi, hko, w128, w384, w512, w520, w528, hsp', h15, h13, hbp⟩ := hl
  have hb0 : (setWinEnv C ms).regions[0]? = some (C.p, ProverAsm.Runtime.poolBytes) := rfl
  have kept : Kept ms.dmem d.dmem := hm.kept_ro hwf
  have wr : ∀ {o : Nat} {v : Sym}, o + 8 ≤ 640 → wroteAt 0 o 8 v S'.mem = true →
      WordAt d.dmem (C.p + BitVec.ofNat 64 o) 8 (v.eval (setWinEnv C ms)).toNat := fun ho hw ↦
    wordAt_of_bytesAt (hm.bytesAt_write hb0 ho (wroteAt_get hw))
  -- Off `WinP`, memory is as at the guard.
  have sameW : ∀ q, ¬ WinP C.p q → d.dmem.get? q = ms.dmem.get? q := fun q hq ↦ by
    by_cases hin : InRange C.p ProverAsm.Runtime.poolBytes q
    · have hi : (q - C.p).toNat < 640 := hin
      have hoff : ∀ ab ∈ [((128 : Nat), (136 : Nat)), (384, 392), (512, 536)],
          ¬ (ab.1 ≤ (q - C.p).toNat ∧ (q - C.p).toNat < ab.2) := by
        intro ab hab ⟨h1, h2⟩
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hab
        refine hq ?_
        unfold WinP InRange poolCounter poolExited poolJob
        rcases hab with rfl | rfl | rfl <;> simp only at h1 h2 <;> bv_omega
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
  have hdata := wr (by decide) w512
  rw [hdat] at hdata
  have htasks := wr (by decide) w528
  rw [hcnt] at htasks
  obtain ⟨v, hv1, hwv⟩ := hshut
  exact ⟨fun q hq ↦ kept q (x.kept q hq), fun q hq ↦ by
      simp only [not_or] at hq
      exact (sameW q hq.2.2).trans (x.same q (not_or.2 ⟨hq.1, hq.2.1⟩)),
    x.lock.of_agree fun i hi ↦ sameW _ fun hw ↦ hw.win.pool.2 (inRange_ofLt hi),
    x.guard.of_agree fun i hi ↦ sameW _ fun hw ↦ winOff _ hw (inRange_ofLt hi),
    wr (by decide) w128, wr (by decide) w384, hdata, wr (by decide) w520, htasks,
    ⟨v, hv1, hwv.of_agree fun i hi ↦ sameW _ fun hw ↦ by
      unfold WinP InRange poolCounter poolExited poolJob poolEntry at hw; bv_omega⟩,
    hm.df.trans x.df, ((hm.regs .rsp _ hsp').trans hsp).trans x.rsp, (hm.regs .r15 _ h15).trans x.r15,
    (hm.regs .r13 _ h13).trans (add_ofInt_zero C.p), (hm.regs .rbp _ hbp).trans x.rbp⟩

/-- **The `SET` table's window's head** (x86-64): from the guard's end (block 313, `GuardedG C 160` and `WinPre C 160`) with the
task count `n` at `F + 24` and `Pool::entry` closed, the pinned code writes the job's words, `counter` and `exited` and reaches
the opening store (block 313 directive 9), `OpenG C 160 .set n`. -/
theorem set_open (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) {n : Nat} {mL : MachineData}
    {st : MachineState} (g : GuardedG C 160 mL st.data) (x : WinPre C 160 mL st.data)
    (hpc : st.pc = Host.addrOf (K0 + b313Offset + 0)) (hwf : (setWinEnv C st.data).WFRo)
    (hn : WordAt st.data.dmem (slot C.F 24) 8 n)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v) :
    Eventually (step1 Host.exe) (fun st' ↦ st'.pc = Host.addrOf (K0 + b313Offset + 9) ∧
      OpenG C 160 .set n mL st'.data) st := by
  have hF : FrameFit S C.F := h.frameFit
  have hm0 : Match (setWinEnv C st.data) setWinS st.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg st.data .r13 = C.p + BitVec.ofInt 64 0
      rw [x.r13, add_ofInt_zero]
    · show reg st.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [x.rsp]; bv_omega
  have hsp : setLay.sp.eval (setWinEnv C st.data) = reg st.data .rsp := by
    show C.F - 8#64 + BitVec.ofInt 64 8 = _
    rw [x.rsp]; bv_omega
  have hdat : setLay.dat.eval (setWinEnv C st.data) = slot C.F 96 := by
    show C.F - 8#64 + BitVec.ofInt 64 104 = _
    unfold slot; bv_omega
  have hcnt : (setLay.cnt.eval (setWinEnv C st.data)).toNat = n := by
    have e : (C.F - 8#64) + BitVec.ofNat 64 32 = slot C.F 24 := by unfold slot; bv_omega
    have hw' : WordAt (setWinEnv C st.data).mem0 ((setWinEnv C st.data).base 1 + BitVec.ofNat 64 32) 8 n := by
      show WordAt st.data.dmem ((C.F - 8#64) + BitVec.ofNat 64 32) 8 n
      rw [e]; exact hn
    show ((setWinEnv C st.data).load 1 32 8).toNat = n
    rw [eval_load hw', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by rw [← hn.2]; exact (wordOf_lt_pow _ _ 8).trans_eq (by decide))
  have winOff : ∀ q, WinP C.p q → ¬ InRange (slot C.F 160) 8 q := fun q hw hs ↦
    pool_notLow h hT hw.win.pool.1 (slot_range_low hF (by omega) hs)
  refine walk_then (setWinSeg_placed hcode) wSOpen hwf ⟨trivial, trivial⟩ hpc hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  exact .done _ ⟨hpc', sopenG_post g hshut hwf winOff hsp hdat hcnt hm' ⟨by decide, by decide +kernel, by decide,
    by decide, by decide, by decide, by decide, rfl, rfl, rfl, rfl⟩⟩

/-- **The `SET` table's pooled prologue to its opening** (x86-64): from `SPool` with `PoolWayFree` at its memory `d`, `POOL`'s test,
the lock, the guard and the window's head to the opening store (`OpenG C 160 .set n`, from the lock's machine `mL` of memory `d`, RSP
`C.F`, DF clear). No other end: `POOL` is set up, the lock free and not poisoned, `GLOBAL_PANIC_COUNT` `0`. -/
theorem set_pooledOpen (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {K : BitVec 64 → Prop}
    {σT : RtState} {dT : DataMem} {st : MachineState} (hs : SPool K0 rt S m K (tblCtx C .set σT dT) C.T σ st)
    (wf : PoolWayFree rt C m σ l st.data.dmem) :
    Eventually (step1 Host.exe) (fun st' ↦
      ∃ (mL : MachineData) (n : Nat), mL.dmem = st.data.dmem ∧ (WordAt st.data.dmem (slot C.F 24) 8 n ∧ 2 ≤ n) ∧
        reg mL .rsp = C.F ∧ mL.df = false ∧
        st'.pc = Host.addrOf (K0 + b313Offset + 9) ∧ OpenG C 160 .set n mL st'.data) st := by
  have hF : FrameFit S C.F := h.frameFit
  have w : PoolWay rt C m σ l st.data.dmem := wf.way
  obtain ⟨hpc, ⟨n, hn, hn2⟩, hT, ⟨-, -, -, -, hrsp, hdf, -⟩⟩ := hs
  have hrsp' : reg st.data .rsp = C.F := hrsp
  have hpc0 : st.pc = Host.addrOf (K0 + b309Offset + 0) := by rw [hpc, ← spool_eq, Nat.add_zero, Nat.add_assoc]; rfl
  have hfree4 : WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0 := wf.free.word
  have lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F 160) 8 q :=
    fun q hq hs' ↦ pool_notLow h hT (BarFix.sub hq (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide)
      (by decide)) (slot_range_low hF (by omega) hs')
  refine (set_pool_test hcode h hT w hpc0 rfl).bind fun s1 ⟨hpc1, hd1, hsp1, hdf1⟩ ↦ ?_
  have hsp1' : reg s1.data .rsp = C.F := hsp1.trans hrsp'
  -- The lock.
  refine (set_lock hcode (C := C) (hpc1.trans (by rw [Nat.add_zero])) (lock_wf h hT w hd1) (lock_hL0 h hT w hd1)).bind
    fun s2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, x⟩ | ⟨-, hc⟩
  swap
  · exact absurd (hd1 ▸ hfree4) hc
  -- The guard.
  refine (set_guard hcode hF x (hpc2.trans (by rw [Nat.add_zero])) (guard_wf h hT w (fun q hq ↦ x.kept q (hd1 ▸ hq)))
    hsp1' lockOff).bind fun s3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, g⟩ | ⟨hpc3, hp3⟩ | ⟨hpc3, hp3⟩
  rotate_left
  · -- `GLOBAL_PANIC_COUNT` is `0`: a static, off the lock's word.
    refine absurd ((gpc_zero h hT w).of_agree fun i hi ↦ (x.same _ fun hl ↦ ?_).trans (by rw [hd1])) hp3
    exact (h.pool hT).not_statics ⟨hT, .inl (xlockIn hl)⟩ (.inr (.inr (inRange_off0 hi (by decide))))
  · -- The poison byte is `0`: `PoolWayFree.free`, off the lock's word.
    refine absurd (wf.free.poison.of_agree fun i hi ↦ (x.same _ fun hl ↦ ?_).trans (by rw [hd1])) hp3
    unfold InRange poolDispatchLock at hl
    bv_omega
  -- `Pool::entry` closed at the guard's end: `d`'s (`PoolWayFree.closed`), off the lock's word and `F + 160`.
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v := by
    obtain ⟨v, hv1, hw⟩ := wf.closed
    refine ⟨v, hv1, hw.of_agree fun i hi ↦ ?_⟩
    have hin : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := by
      unfold InRange ProverAsm.Runtime.poolBytes poolEntry; bv_omega
    refine (g.same _ fun hw' ↦ hw'.elim (fun hl ↦ ?_) fun hs' ↦
      pool_notLow h hT hin (slot_range_low hF (by omega) hs')).trans (by rw [hd1])
    unfold InRange poolDispatchLock poolEntry at hl; bv_omega
  -- The window's head.
  have hnL : WordAt s1.data.dmem (slot C.F 24) 8 n := hd1 ▸ hn
  refine (set_open hcode h hT g (set_winPre h hT w hd1 hsp1' g) (hpc3.trans (by rw [Nat.add_zero]))
    (win_wf h hT w (fun q hq ↦ g.kept q (hd1 ▸ hq))) (count_win h hT g hnL) hshut).mono fun s4 ⟨hpc4, og⟩ ↦
    ⟨s1.data, n, hd1, ⟨hn, hn2⟩, hsp1', hdf1.trans hdf, hpc4, og⟩

/-- **The task count at `POOL`'s test is the tasks' count at the tasks' end** (the frame's word at `F + 72`): the job's head
stored it (`SJobAt`) to `F + 24`, the resize kept the frame (`AState.frame`), `IN_TASK`'s set is off the frame. -/
theorem SPool.count (h : AppendCallSite rt S Sw Sd C m) {σT : RtState} {dT : DataMem} {k : Nat}
    (hwn : WordAt dT (slot C.F 72) 8 k) {K : BitVec 64 → Prop} {st : MachineState}
    (hs : SPool K0 rt S m K (tblCtx C .set σT dT) C.T σ st) {n : Nat} (hn : WordAt st.data.dmem (slot C.F 24) 8 n) :
    n = k := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨-, -, -, s, r15, hj, -, -, -, -, -, -, -, hso, -⟩ := hs
  obtain ⟨-, hc, cp, dp, dJ, ha, -, -, -, -, ⟨n', hn', hv'⟩, -⟩ := hj
  have hfr : ∀ i < 8, InRange C.F 168 (slot C.F 72 + BitVec.ofNat 64 i) := fun i hi ↦ by
    have := hF.hi
    unfold slot InRange
    bv_omega
  have hk : WordAt dJ (slot C.F 72) 8 k := hwn.of_agree fun i hi ↦ ha.frame _ (hfr i hi)
  have hit : ∀ i < 8, ¬ InRange C.it 1 (slot C.F 24 + BitVec.ofNat 64 i) := fun i hi hi' ↦
    (hP.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inl hi')))))).2.2.2.1
      (hP.low_scr (slot_range_low hF (by omega) (inRange_ofLt hi)))
  have e : n = n' := by
    rw [← hn.2, ← hn'.2]
    exact wordOf_congr fun i hi ↦ hso _ (hit i hi)
  exact e.trans (hv' k hk)

/-- **From `POOL`'s test to the `SET` opening** (x86-64): `set_pooledOpen` for `SPool` at the tasks' end's runtime `σT` and memory
`d0`, with the tasks' loop's end there (`SLoopEndAt`): `AtSOpen` on the same witnesses. -/
theorem set_atOpen (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {σT : RtState} {d0 : DataMem}
    {m0 : MachineData} {σL : RtState} {hv : VecHdr} (hE : SLoopEndAt rt S C m σT d0 m0 σL hv l) {st : MachineState}
    (hs : SPool K0 rt S m (setKr C m) (tblCtx C .set σT d0) C.T σ st) (wf : PoolWayFree rt C m σ l st.data.dmem) :
    Eventually (step1 Host.exe) (AtSOpen K0 rt S C m) st :=
  (set_pooledOpen hcode h hs wf).mono fun _ ⟨mL, n, hd, ⟨hn, hn2⟩, hsp, hdf, hpc, og⟩ ↦ by
    obtain rfl := SPool.count h hE.2.2.2.1 hs hn
    exact ⟨σT, d0, m0, σL, hv, l, σ, st, mL, hE, hs, wf, hd, hsp, hdf, hpc, hn2, og⟩

/-! ## The site at the opening -/

/-- **The frame's word at `F + 8` at the `SET` table's `POOL` test is the tasks' end's**: `SPubAt` changed only `IN_TASK`, the
job's words only `sJobW` and the call's stack (`SJobAt`), and the resize kept the frame (`AState.frame`). -/
theorem SPool.slot8 (h : AppendCallSite rt S Sw Sd C m) {σT : RtState} {dT : DataMem}
    (hw8 : WordAt dT (slot C.F 8) 8 C.it.toNat) {K : BitVec 64 → Prop} {st : MachineState}
    (hs : SPool K0 rt S m K (tblCtx C .set σT dT) C.T σ st) :
    WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat := by
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  obtain ⟨-, -, -, s, r15, hj, -, -, -, -, -, -, -, hso, -⟩ := hs
  obtain ⟨-, hc, cp, dp, dJ, ha, -, hkJ, hsJ, -⟩ := hj
  refine hw8.of_agree fun i hi ↦ ?_
  have hq : InRange (slot C.F 8) 8 (slot C.F 8 + BitVec.ofNat 64 i) := inRange_ofLt hi
  have hlow : low C.F S (slot C.F 8 + BitVec.ofNat 64 i) := slot_range_low hF (by omega) hq
  have hit : ¬ InRange C.it 1 (slot C.F 8 + BitVec.ofNat 64 i) := fun hi' ↦
    (hP.fixed _ (.inl (CallG.fixed_of (.inr (.inr (.inl hi')))))).2.2.2.1 (hP.low_scr hlow)
  obtain ⟨j1, j2⟩ := slot_off_sjob hF (o := 8) (n := 8) (.inl (by omega)) hq
  have hin : InRange C.F 168 (slot C.F 8 + BitVec.ofNat 64 i) := by
    have := hF.hi
    unfold slot InRange
    bv_omega
  rw [hso _ hit, hsJ _ fun h' ↦ h'.elim j1 j2]
  exact ha.frame _ hin

/-- **The frame's word at `F + 8` at the `SET` opening is `IN_TASK`'s address**: `SPool.slot8`, kept by the lock, the guard and
the window's head (`OpenG`). -/
theorem AtSOpen.slot8 {o : MachineState} (ho : AtSOpen K0 rt S C m o) (h : AppendCallSite rt S Sw Sd C m) :
    WordAt o.data.dmem (slot C.F 8) 8 C.it.toNat := by
  obtain ⟨σT, d0, m0, σL, hv, l, σ, st, mL, hE, hs, -, hd, -, -, -, -, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  refine (SPool.slot8 h hE.2.2.2.2.2.2.2.2.1 hs).of_agree fun i hi ↦ ?_
  have hq : InRange (slot C.F 8) 8 (slot C.F 8 + BitVec.ofNat 64 i) := inRange_ofLt hi
  have hl : low C.F S (slot C.F 8 + BitVec.ofNat 64 i) := slot_range_low hF (by omega) hq
  refine (x.same _ fun hw ↦ ?_).trans (by rw [hd])
  rcases hw with hw | hw | hw
  · exact pool_notLow h hT (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)) hl
  · have := hF.lo
    have := hF.hi
    unfold slot InRange at hw hq
    bv_omega
  · exact pool_notLow h hT hw.win.pool.1 hl

/-- **A byte of the pool's or a worker's memory at the `SET` opening** is mapped and off `low`: mapped where `PoolWay` holds
(not loose at the entry), kept by the lock, the guard and the window's head. -/
theorem AtSOpen.pb (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtSOpen K0 rt S C m o) {q : BitVec 64}
    (hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q) : (o.data.dmem.get? q).isSome ∧ ¬ low C.F S q := by
  obtain ⟨σT, d0, m0, σL, hv, l, σ, st, mL, -, hs, wf, hd, -, -, -, -, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  have E := h.entry hT .xor
  have h' := E.shared.2.2.2.1 _ hpb
  exact ⟨x.kept q (by rw [hd]; exact way_mapped wf.way (E.poolBytes_mapped hT hpb) h'.2.1 h'.2.2.2),
    fun hl ↦ h'.1 (h.toAppendCallPre.low_scr hl)⟩

/-- **A low byte at the `SET` opening is mapped**: `PoolWay` at `POOL`'s test (`stack_since`), kept. -/
theorem AtSOpen.lowMapped (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtSOpen K0 rt S C m o) {q : BitVec 64}
    (hl : low C.F S q) : (o.data.dmem.get? q).isSome := by
  obtain ⟨σT, d0, m0, σL, hv, l, σ, st, mL, -, hs, wf, hd, -, -, -, -, x⟩ := ho
  have hT : 2 ≤ C.T := hs.2.2.1
  exact x.kept q (by
    rw [hd]
    exact (stack_since (md := { m with dmem := st.data.dmem }) (h.entry hT .xor) wf.way.since
      (h.toAppendCallPre.low_scr hl)).1)

/-- **The `SET` opening's state for the check**, but the workers' records: what `Open.Sat` and `Open.Mem` ask of `o` for the
site `xopenCtx C Sd scert C.σ.thr o.data`. -/
theorem AtSOpen.cert (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtSOpen K0 rt S C m o) :
    Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 576) 8 C.wp ∧
      Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 584) 8 (BitVec.ofNat 64 C.T) ∧
      Open.Bytes o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec ∧
      Open.Bytes o.data.dmem C.p 8 (xopenCtx C Sd scert C.σ.thr o.data).g0 ∧
      o.data.regs.get64 .rsp = C.F ∧ o.data.regs.get64 .r13 = C.p ∧ o.data.df = false ∧
      (∀ z q, z ≠ .recd → z ≠ .own → (xopenCtx C Sd scert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome) ∧
      (∀ i, 0 < i → i < C.T → WordAt o.data.dmem (onceAddr C.wp i) 4 0 →
        Open.Bytes o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8 (C.σ.thr i)) := by
  have pbO := fun {q} (hq : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q) ↦ AtSOpen.pb h ho hq
  have lowO := fun {q} (hl : low C.F S q) ↦ AtSOpen.lowMapped h ho hl
  obtain ⟨σT, d0, m0, σL, hv, l, σ, st, mL, -, hs, wf, hd, hrspL, hdfL, -, -, x⟩ := ho
  have w : PoolWay rt C m σ l st.data.dmem := wf.way
  have hT : 2 ≤ C.T := hs.2.2.1
  have hP := h.toAppendCallPre
  have hF : FrameFit S C.F := hP.frameFit
  have PP := h.pool hT
  have hpa := PP.pool
  have hsys : "syscall" ∈ runtimeSyms := by simp [runtimeSyms]
  have hn1 := (PoolAt.bytes hpa).2
  have lockPool : ∀ {q}, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → InRange C.p ProverAsm.Runtime.poolBytes q :=
    fun hq ↦ BarFix.sub hq (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)
  -- A byte of the pool's or a worker's memory off the lock's word and `WinP` is `POOL`'s test's.
  have eqO : ∀ q, PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q → ¬ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q →
      ¬ WinP C.p q → o.data.dmem.get? q = st.data.dmem.get? q := fun q hq hl hw ↦
    (x.same q fun h' ↦ h'.elim hl fun h' ↦ h'.elim (fun hs' ↦ (pbO hq).2 (slot_range_low hF (by omega) hs')) hw).trans
      (by rw [hd])
  have hiW : ∀ {o' v : Nat}, 540 ≤ o' → o' + 8 ≤ 640 → WordAt st.data.dmem (C.p + BitVec.ofNat 64 o') 8 v →
      WordAt o.data.dmem (C.p + BitVec.ofNat 64 o') 8 v := fun {o' v} h1 h2 hw ↦ hw.of_agree fun i hi ↦ by
    refine eqO _ (Or.inl (Or.inl ⟨hT, .inl ?_⟩)) ?_ ?_
    · unfold InRange ProverAsm.Runtime.poolBytes; bv_omega
    · unfold InRange poolDispatchLock; bv_omega
    · unfold WinP InRange poolCounter poolExited poolJob; bv_omega
  -- The workers' array: off the `Pool`, so `POOL`'s test's.
  have arrOff : ∀ q, InRange C.wp (workerBytes * C.T) q → ¬ InRange C.p ProverAsm.Runtime.poolBytes q := fun q h1 h2 ↦ by
    have hA := PP.workers
    have n2 := (PoolAt.array hpa).2
    unfold NoWrap at hn1 n2
    rw [Sym.inRange_iff n2] at h1
    rw [Sym.inRange_iff hn1] at h2
    unfold Apart at hA
    omega
  have hArr : ∀ q, InRange C.wp (workerBytes * C.T) q → o.data.dmem.get? q = st.data.dmem.get? q := fun q hq ↦
    eqO q (Or.inl (Or.inl ⟨hT, .inr (.inl hq)⟩)) (fun hl ↦ arrOff q hq (lockPool hl)) fun hw ↦ arrOff q hq hw.win.pool.1
  -- `syscall`'s GOT slot: `PoolWay.rt` at `POOL`'s test, kept to the opening.
  have hgs := w.rt.2.2.1 "syscall" hsys
  have hgot : WordAt o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgs.1.of_agree fun i hi ↦ by
      refine (x.same _ fun hw ↦ ?_).trans (by rw [hd])
      have hpool : ∀ q, InRange C.p ProverAsm.Runtime.poolBytes q → q ≠ gotAddr "syscall" + BitVec.ofNat 64 i :=
        fun q hq e ↦ PP.got _ hsys i hi (e ▸ ⟨hT, .inl hq⟩)
      rcases hw with hl | hs' | hw
      · exact hpool _ (lockPool hl) rfl
      · refine hP.got _ hsys i hi ?_
        have hl := slot_range_low hF (by omega) hs'
        unfold low InRange at hl
        unfold InRange
        omega
      · exact hpool _ hw.win.pool.1 rfl
  have hwp := hiW (by decide) (by decide) w.workers
  have hlen := hiW (by decide) (by decide) w.len
  have hT64 : C.T < 2 ^ 64 := by
    have := (PoolAt.array hpa).2; unfold NoWrap workerBytes at this; omega
  have hpm : ∀ i < 640, (o.data.dmem.get? (C.p + BitVec.ofNat 64 i)).isSome := fun i hi ↦
    (pbO (Or.inl (Or.inl ⟨hT, .inl (inRange_ofLt hi)⟩))).1
  have hgen : WordAt o.data.dmem C.p 8 (wordOf o.data.dmem C.p 8) := ⟨fun i hi ↦ hpm i (by omega), rfl⟩
  have hlive := (h.entry hT .xor).ready.1.2.2.2.2.2.2.1 hT
  refine ⟨?_, Open.Bytes.of_wordAt hlen hT64, ?_, by rw [xopenCtx_g0]; exact Open.Bytes.of_wordAt hgen (Quiet.WordAt.lt64 hgen),
    x.rsp.trans hrspL, x.r13, x.df.trans hdfL, fun z q h1 h2 hq ↦ ?_, fun i h0 hi ho' ↦ ?_⟩
  · have := Open.Bytes.of_wordAt hwp C.wp.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := Open.Bytes.of_wordAt hgot (Kraken.label! "syscall").toBitVec.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · cases z with
    | pool =>
      have hq : InRange (xopenCtx C Sd scert C.σ.thr o.data).p ProverAsm.Runtime.poolBytes q := hq
      rw [xopenCtx_p] at hq
      have := hpm (q - C.p).toNat hq
      rwa [Open.at_off] at this
    | arr =>
      have hq : InRange (xopenCtx C Sd scert C.σ.thr o.data).wp (24 * (xopenCtx C Sd scert C.σ.thr o.data).T) q := hq
      rw [xopenCtx_wp, xopenCtx_T] at hq
      exact (pbO (Or.inl (Or.inl ⟨hT, .inr (.inl hq)⟩))).1
    | recd => exact absurd rfl h1
    | own => exact absurd rfl h2
    | stk =>
      have hq : InRange ((xopenCtx C Sd scert C.σ.thr o.data).F - 8#64 - BitVec.ofNat 64 (xopenCtx C Sd scert C.σ.thr o.data).N)
          ((xopenCtx C Sd scert C.σ.thr o.data).N + 8) q := hq
      rw [xopenCtx_F, xopenCtx_N] at hq
      have hsd : Sd + drainFrame ≤ S := hP.sd
      have hl : low C.F S q := by
        have := hF.lo
        have := hF.hi
        unfold drainFrame at hsd hq
        unfold low InRange at *
        bv_omega
      exact lowO hl
    | got =>
      have hq : InRange (gotAddr "syscall") 8 q := hq
      have := hgot.1 (q - gotAddr "syscall").toNat hq
      rwa [Open.at_off] at this
  · -- A started worker's handle: `PoolWay.since.started` from the entry's `PoolLive`; the array `POOL`'s test's.
    have ho0 : WordAt st.data.dmem (onceAddr C.wp i) 4 0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho'
    have hthr : threadOf st.data.dmem C.wp i = C.σ.thr i := by
      rcases w.since.started i hi ho0 with ⟨hm, e⟩ | ⟨-, e⟩
      · exact e.trans ((hlive.2.2.2 i h0 hi).2.2 hm)
      · exact e
    have harrB : ∀ j < 8, InRange C.wp (workerBytes * C.T) (C.wp + BitVec.ofNat 64 (24 * i) + BitVec.ofNat 64 j) :=
      fun j hj ↦ by
        have := (PoolAt.array hpa).2
        unfold NoWrap workerBytes at this
        unfold InRange workerBytes; bv_omega
    have heq : threadOf o.data.dmem C.wp i = C.σ.thr i := by
      rw [← hthr]
      show BitVec.ofNat 64 (wordOf o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8) =
        BitVec.ofNat 64 (wordOf st.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8)
      rw [wordOf_congr fun j hj ↦ hArr _ (harrB j hj)]
    have hb := Open.thr_bytes (K := xopenCtx C Sd scert C.σ.thr o.data) (d := o.data.dmem) (j := i) (x := C.σ.thr i)
      (fun j hj ↦ by rw [xopenCtx_wp]; exact (pbO (Or.inl (Or.inl ⟨hT, .inr (.inl (harrB j hj))⟩))).1)
      (by rw [xopenCtx_wp]; exact heq)
    rwa [xopenCtx_wp] at hb

/-- **`Open.Mem.map` at the `SET` opening, all six zones**: `AtSOpen.cert`, the records (a worker's memory, `AtSOpen.pb`) and the
own slot (the frame, `AtSOpen.lowMapped`). -/
theorem AtSOpen.mapAll (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtSOpen K0 rt S C m o)
    (hT : (xopenCtx C Sd scert C.σ.thr o.data).T = C.T) (hthr : (xopenCtx C Sd scert C.σ.thr o.data).thr = C.σ.thr)
    (hF : (xopenCtx C Sd scert C.σ.thr o.data).F = C.F) (hC : (xopenCtx C Sd scert C.σ.thr o.data).C = scert) :
    ∀ z q, (xopenCtx C Sd scert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome := by
  have hc := (AtSOpen.cert (Sd := Sd) h ho).2.2.2.2.2.2.2.1
  have hT2 : 2 ≤ C.T := by obtain ⟨_, _, _, _, _, _, _, _, _, -, hs, -⟩ := ho; exact hs.2.2.1
  have hP := h.toAppendCallPre
  intro z q hq
  by_cases hr : z = .recd
  · subst hr
    obtain ⟨i, h0, hi, hq⟩ := hq
    rw [hT] at hi
    rw [hthr] at hq
    exact (AtSOpen.pb h ho (q := q) (.inr (.inr ⟨hT2, .inl ⟨i, h0, hi, .inl hq⟩⟩))).1
  by_cases hw : z = .own
  · subst hw
    obtain ⟨off, hoff, hq⟩ := hq
    rw [hC] at hoff
    rw [hF] at hq
    have hoff : off = 8 := List.mem_singleton.mp hoff
    subst hoff
    exact AtSOpen.lowMapped h ho (slot_range_low hP.frameFit (by omega) hq)
  exact hc z q hr hw hq

/-- **The check's state at the `SET` opening** (`Open.sat_open`), for the site `sctx`: the pool in R13, no own slot holding it. -/
theorem AtSOpen.sat (h : AppendCallSite rt S Sw Sd C m) {o : MachineState} (ho : AtSOpen K0 rt S C m o)
    (hp : (xopenCtx C Sd scert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd scert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd scert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd scert C.σ.thr o.data).T = C.T)
    (hthr : (xopenCtx C Sd scert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd scert C.σ.thr o.data).C = scert)
    (hini : (xopenCtx C Sd scert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r) :
    Open.Sat (sctx C Sd o.data) 0 1#64 (Open.openSt .r13 [] scert) o.data := by
  obtain ⟨hwpB, hlenB, hgotB, hg0, hrsp, hr13, hdf, -, hhdl⟩ := AtSOpen.cert (Sd := Sd) h ho
  have hmap := AtSOpen.mapAll h ho hT hthr hF hC
  have h8 := AtSOpen.slot8 ho h
  have hp' : (sctx C Sd o.data).p = C.p := hp
  have hwp' : (sctx C Sd o.data).wp = C.wp := hwp
  have hF' : (sctx C Sd o.data).F = C.F := hF
  have hT' : (sctx C Sd o.data).T = C.T := hT
  have hthr' : (sctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (sctx C Sd o.data).C = scert := hC
  have hsl : (sctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    simp
  have hst := Open.sat_open (K := sctx C Sd o.data) (pR := .r13) (ps := [])
    (d := o.data) ⟨by rw [hp', hwp']; exact hwpB, by rw [hp', hT']; exact hlenB, hgotB, fun z q hq ↦ hmap z q hq,
      fun i h0 hi ho' ↦ by
        rw [hT'] at hi
        rw [hwp'] at ho' ⊢
        rw [hthr']
        exact hhdl i h0 hi ho'⟩ (by rw [hF']; exact hrsp) (by rw [hp']; exact hr13) hini (by rw [hp']; exact hg0)
    (fun o' ho' ↦ by
      rw [hC'] at ho'
      have ho' : o' = 8 := List.mem_singleton.mp ho'
      subst ho'
      rw [hsl, hF']
      have := Open.Bytes.of_wordAt h8 C.it.isLt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this) (fun _ ho' ↦ absurd ho' List.not_mem_nil) hdf
  rw [hC'] at hst
  exact hst

/-- **`QuietOpen` for the `SET` site** at the opening, from `Open.quietOpen_view` on `scert`, for the site `sctx` and a runtime
`σ` with the entry's threads. -/
theorem AtSOpen.quietOpen (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) {o : MachineState}
    (ho : AtSOpen K0 rt S C m o)
    (hp : (xopenCtx C Sd scert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd scert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd scert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd scert C.σ.thr o.data).T = C.T)
    (hN : (xopenCtx C Sd scert C.σ.thr o.data).N = Sd + drainFrame)
    (hthr : (xopenCtx C Sd scert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd scert C.σ.thr o.data).C = scert)
    (hini : (xopenCtx C Sd scert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r)
    (hbud : rt.budget ≤ Sd + drainFrame) {slot : BitVec 64 → Prop}
    (hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → slot q)
    {σ' : RtState} (hσ : σ'.thr = C.σ.thr) :
      QuietOpen Host.exe rt Sd C.T C.wp σ' slot (fun _ ↦ False) o
        ((sctx C Sd o.data).view sfin (Host.addrOf (K0 + scert.call + 1)) o.data)
        (fun st ↦ ∃ r, Open.Pos ((sctx C Sd o.data).seen sfin (Host.addrOf (K0 + scert.call + 1)) o.data) sfin code K0 shead 60
          r st)
        (Open.bound ((sctx C Sd o.data).seen sfin (Host.addrOf (K0 + scert.call + 1)) o.data) sfin code K0 shead 60) := by
  have hp' : (sctx C Sd o.data).p = C.p := hp
  have hwp' : (sctx C Sd o.data).wp = C.wp := hwp
  have hF' : (sctx C Sd o.data).F = C.F := hF
  have hT' : (sctx C Sd o.data).T = C.T := hT
  have hN' : (sctx C Sd o.data).N = Sd + drainFrame := hN
  have hthr' : (sctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (sctx C Sd o.data).C = scert := hC
  have hSat := ho.sat h hp hwp hF hT hthr hC hini
  have hfrag : Quiet.Frag code K0 := by
    have := Quiet.Frag.of_placed hcode 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  obtain ⟨_, _, _, _, _, _, _, _, mL, -, hs, -, -, -, -, hpc, -, x⟩ := ho
  have hT2 : 2 ≤ C.T := hs.2.2.1
  have hOk := site_ctxOk h hT2 hp' hwp' hF' hT' hN' hthr' (by rw [hC']; rfl)
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem ((sctx C Sd o.data).p + BitVec.ofNat 64 poolEntry) 8 v := by
    rw [hp']
    exact x.shut
  have hpc' : o.pc = Host.addrOf (K0 + (b313Offset + 9)) := by rw [hpc, Nat.add_assoc]
  have hal : (sctx C Sd o.data).p.toNat % 128 = 0 := by
    rw [hp']
    exact (h.pool hT2).align
  have hchk : Open.check (sctx C Sd o.data).C sfin code shead 60 (b313Offset + 9) (Open.openSt .r13 [] scert) = true := by
    rw [hC']; exact scert_check
  have hfix : sfin.fixed (sctx C Sd o.data).C = true := by rw [hC']; exact scert_fixed
  have q := Open.quietOpen_view (K := sctx C Sd o.data) (rt := rt) (S := Sd) (σ := σ') (slot := slot)
    (priv := fun _ ↦ False) hfrag hOk hchk hfix hpc' hSat (hthr'.trans hσ.symm) hN' hbud hal
    (fun q ⟨o', ho', hq⟩ ↦ by
      rw [hC'] at ho'
      have ho' : o' = 8 := List.mem_singleton.mp ho'
      subst ho'
      rw [hF'] at hq
      exact hslot q hq)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho', _⟩ ↦ by rw [hC'] at ho'; exact absurd ho' List.not_mem_nil⟩) hshut
  rw [hT', hwp', hC'] at q
  exact q

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.sopenG_post
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_open
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_pooledOpen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SPool.count
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.set_atOpen
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.SPool.slot8
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.slot8
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.pb
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.lowMapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.cert
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.mapAll
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.sat
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.AtSOpen.quietOpen
