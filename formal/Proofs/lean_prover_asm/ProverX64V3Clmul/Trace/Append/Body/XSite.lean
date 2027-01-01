module

public import ProverX64V3Clmul.Trace.Append.Body.SetJoin
public import ProverX64V3Clmul.Trace.Append.Body.DrowSite
public import ProverX64V3Clmul.Trace.Append.Body.XPost

/-!
# A table's pooled dispatch as data: from `POOL`'s test to the opening store (x86-64)

`PSite`: what a table's pooled path is, but for its walks: the layout `L` (`LockLay`), the opening store, the window's certificate,
the wait. `PSite.Ok` is what is checked of the pinned code there, each a decision on the code. `PSite.Code`: the walks of `POOL`'s test, the lock,
the guard and the window's head, for a window whose frame is region 1.

`PSite.At`: at the opening store, from `POOL`'s test `st` with `PoolWayFreeNew` there, the lock's machine `mL` and `OpenL`.
`PSite.open_run`: the lock, the guard and the window's head reach it, from `POOL`'s test. No other end: the lock is free and not poisoned,
`GLOBAL_PANIC_COUNT` is `0`. `PSite.At.quietOpen`: `QuietOpen` there, by the certificate.
-/

namespace ProverX64V3Clmul.Trace.Append.Body

open NativeRustcX64 NativeRustcX64.Sym ProverAsm.Runtime ProverX64V3Clmul.Runtime ProverX64V3Clmul.Trace
open ProverAsm.Statement.TranscriptTier ProverAsm.Statement.RawVec ProverX64V3Clmul.Execute.RowSetAppend

@[expose] public section

/-- **A table's pooled dispatch**: its layout `L` and table `tb`; the opening store `movq $0, 256(pool)` at directive `win` and the
window's certificate `cert`, to `drain`'s call; the wait's `last` directives from the call's return to its end, and what the code
knows of the registers at the call (`kn`). -/
structure PSite where
  L : LockLay
  tb : Tbl
  win : Nat
  cert : Open.Cert
  last : Nat
  kn : List (Reg64 × Nat)

namespace PSite
variable (P : PSite)

/-- At the read of worker `t + 1`'s flag. -/
def head : Open.St := Open.cutOf P.cert code 60 P.win (Open.openSt P.L.pr [] P.cert)

/-- The callee-saved registers at `drain`'s call. -/
def fin : Open.Vals := Open.finalsOf P.cert code 60 [] P.head

/-- `drain`'s return. -/
def ret : Nat := P.cert.call + 1

/-- The frame's words that the wait reads or keeps: `F + 8` and the guard's. -/
def slots : List Nat := [8, P.L.gs]

/-- The wait's directives. -/
def waitCode : List Directive := (code.drop P.ret).take (P.last + 1)

/-- The checker's states of the wait. -/
def waitTable : List (Nat × Quiet.AS) := Quiet.table P.L.pr P.slots P.waitCode P.last (Quiet.start P.kn)

/-- The wait's site: its call entered at `m`, for the pool at `p`. -/
def waitCtx (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, P.L.pr, P.slots⟩

/-- The wait's table keeps RSP and the registers `rs` at its end, a check. -/
def waitKeeps (rs : List Reg64) : Bool := P.waitTable.all fun x ↦ decide (x.1 ≤ P.last) && (decide (x.1 ≠ P.last) ||
  (decide (x.2.ph = .waited) && ((.rsp, .ini .rsp 0) :: rs.map fun r ↦ (r, Quiet.AV.ini r 0)).all fun y ↦
    decide (Quiet.getR x.2.regs y.1 = some y.2)))

/-- **What is checked of the pinned code** at a table's pooled dispatch. -/
structure Ok (P : PSite) : Prop where
  rd : ∀ o ∈ P.cert.rd, o = 8
  wr : P.cert.wr = []
  check : Open.check P.cert P.fin code P.head 60 P.win (Open.openSt P.L.pr [] P.cert) = true
  fixed : P.fin.fixed P.cert = true
  finP : P.L.pr ∈ Open.callee ∧ P.fin.regs.lookup P.L.pr = some (.var 1)
  finF : P.L.guard.fr ∈ Open.callee ∧ ∃ i < 16, (allRegs[i]?).getD .rax = P.L.guard.fr ∧
    P.fin.regs.lookup P.L.guard.fr = some (.var (20 + i))
  wb : P.L.wb ∉ [.rsp, .r15, P.L.pr, P.L.guard.fr]
  gs : 16 ≤ P.L.gs ∧ P.L.gs + 8 ≤ 168
  kn : P.kn.all (fun x ↦ Open.callee.any (fun r ↦ decide (r = x.1)) &&
    decide (P.fin.regs.lookup x.1 = some (.lit x.2))) = true
  waitCheck : Quiet.check P.L.pr P.slots P.waitCode P.last (Quiet.start P.kn) = true
  waitRegs : P.waitKeeps [P.L.pr, P.L.guard.fr] = true
  waitLast : Quiet.isInstr P.waitCode[P.last - 1]? = true

/-- The window's start with the frame as region 1 (RSP its `8`), read only: region 0 the `Pool`. -/
def winS : SState := initRo [1] [640, 176] [(P.L.pr, .ptr 0 0), (.rsp, .ptr 1 8)]

/-- **The walks from `POOL`'s test** (directive `oP`) to the opening store: the test (3 directives), the attempt (7), the guard
(`iG`) and the window's head (`iO`), the task count in the frame's word at `F + oN`. -/
structure Code (P : PSite) (oP iG iO oN : Nat) : Prop where
  pool : ∃ seg S0 S1 lp, SegAt seg oP ∧ run seg (jumpTable seg) [3] 0 xpoolS =
    some [{ conds := [(cOnce, true)], S := S0, stop := .out lp }, { conds := [(cOnce, false)], S := S1, stop := .at 3 }] ∧
    S1.mem = [] ∧ S1.reg .rsp = some (.reg .rsp)
  lock : ∃ seg S0 S1 lc, SegAt seg (oP + 3) ∧ run seg (jumpTable seg) [7] 0 xlockS =
    some [{ conds := [(cLock, true)], S := S0, stop := .at 7 },
      { conds := [(cLock, false)], S := S1, stop := .out lc }] ∧ LockLeaf P.L S0
  guard : ∃ seg G0 G1 lp lq, SegAt seg (oP + 3 + 7) ∧ run seg (jumpTable seg) [iG] 0 (guardS P.L.pr) =
    some [{ conds := [(cPan, true)], S := G0, stop := .out lp },
      { conds := [(cPoi, true), (cPan, false)], S := G1, stop := .out lq },
      { conds := [(cPoi, false), (cPan, false)], S := G1, stop := .at iG }] ∧ GuardLeaf P.L G1
  win : ∃ seg S0, SegAt seg (oP + 3 + 7 + iG) ∧ run seg (jumpTable seg) [iO] 0 P.winS =
    some [{ conds := [], S := S0, stop := .at iO }] ∧ OpenLeaf P.L P.tb S0
  at_win : oP + 3 + 7 + iG + iO = P.win
  sp : P.L.sp = .ptr 1 8
  dat : P.L.dat = .ptr 1 104
  cnt : P.L.cnt = .load 1 (oN + 8) 8
  oN : oN + 8 ≤ P.L.gs ∨ P.L.gs + 8 ≤ oN ∧ oN + 8 ≤ 168

section
variable [Host]

/-- **At the opening store**, for `n` tasks: `POOL`'s test `st` with two threads or more and `PoolWayFreeNew` there, `IN_TASK`'s
address at `F + 8` when the window reads it, the runtime owning no byte of the frame's stack; the lock's machine `mL` (its memory
`st`'s, RSP the frame, DF clear) and `OpenL` from there. -/
structure At (K0 : Nat) (rt : Runtime) (S : Nat) (C : CallG) (m : MachineData) (σ : RtState) (l : Nat → BitVec 64 × Nat)
    (st : MachineState) (mL : MachineData) (n : Nat) (o : MachineState) : Prop where
  two : 2 ≤ C.T
  free : PoolWayFreeNew rt C m σ l st.data.dmem
  it8 : 8 ∈ P.cert.rd → WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat
  own : ∀ q, low C.F S q → ¬ σ.own q
  dmem : mL.dmem = st.data.dmem
  rsp : reg mL .rsp = C.F
  df : mL.df = false
  pc : o.pc = Host.addrOf (K0 + P.win)
  op : OpenL C P.L.guard P.tb n mL o.data

/-- **The site at the opening** (`xopenCtx` for `P.cert`), its slot `F + 8` `IN_TASK`'s address. -/
def ctx [Kraken.Labels] (C : CallG) (Sd : Nat) (o : MachineData) : Open.Ctx :=
  { xopenCtx C Sd P.cert C.σ.thr o with sl := fun o' ↦ if o' = 8 then C.it else 0 }

end

end PSite

end

public section

section
variable [Host] {rt : Runtime} {S Sw Sd : Nat} {C : CallG} {m : MachineData} {K0 : Nat} {P : PSite} {σ : RtState}
  {l : Nat → BitVec 64 × Nat} {st o : MachineState} {mL : MachineData} {n : Nat}

omit [Host] in
/-- The known registers are callee-saved, with their values at `drain`'s call. -/
theorem PSite.Ok.knFin (hX : P.Ok) : ∀ x ∈ P.kn, x.1 ∈ Open.callee ∧ P.fin.regs.lookup x.1 = some (.lit x.2) := fun x hx ↦ by
  have h := List.all_eq_true.mp hX.kn x hx
  rw [Bool.and_eq_true, List.any_eq_true] at h
  obtain ⟨⟨r, hr, e⟩, h⟩ := h
  exact ⟨of_decide_eq_true e ▸ hr, of_decide_eq_true h⟩

/-- **The opening's writes, with 8 bytes for the guard's word.** -/
theorem PSite.At.same (x : P.At K0 rt S C m σ l st mL n o) : SameOutside mL.dmem o.data.dmem
    (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F P.L.gs) 8 q ∨ WinP C.p q) :=
  fun q hq ↦ x.op.same q fun h ↦ hq (h.imp_right (.imp_left fun h ↦ Nat.lt_of_lt_of_le h P.L.guard_n))

/-! ## From `POOL`'s test to the opening -/

/-- **From `POOL`'s test to the opening store** (x86-64), with `PoolWayFreeNew` at `st`, two threads or more and the task count `n` at
`F + oN`: `POOL` is set up, the attempt succeeds, the guard is set up and the window's head writes the job's words. -/
theorem PSite.open_run {oP iG iO oN : Nat} (hX : P.Ok) (hW : P.Code oP iG iO oN) (hcode : Placed code K0)
    (h : AppendCallSite rt S Sw Sd C m) (hT : 2 ≤ C.T) (wf : PoolWayFreeNew rt C m σ l st.data.dmem)
    (hit : 8 ∈ P.cert.rd → WordAt st.data.dmem (slot C.F 8) 8 C.it.toNat) (hown : ∀ q, low C.F S q → ¬ σ.own q)
    (hn : WordAt st.data.dmem (slot C.F oN) 8 n) (hpc : st.pc = Host.addrOf (K0 + oP)) (hsp0 : reg st.data .rsp = C.F)
    (hdf : st.data.df = false) :
    Eventually (step1 Host.exe) (fun o ↦ ∃ mL, P.At K0 rt S C m σ l st mL n o) st := by
  have hF : FrameFit S C.F := h.frameFit
  have hgs := hX.gs
  have hoN := hW.oN
  have w : PoolWayNew rt C m σ l st.data.dmem := wf.way
  have hfree4 : WordAt st.data.dmem (C.p + BitVec.ofNat 64 poolDispatchLock) 4 0 := wf.free.word
  have lockOff : ∀ q, InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q → ¬ InRange (slot C.F P.L.gs) 8 q :=
    fun q hq hs' ↦ pool_notLow h hT (BarFix.sub hq (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide)
      (by decide)) (slot_range_low hF (by omega) hs')
  obtain ⟨seg, S0, S1, lp, hs, hw, hmem, hrsp⟩ := hW.pool
  refine (pool_test_run (hs.placed hcode) hw hmem hrsp h hT w (hpc.trans (by rw [Nat.add_zero])) rfl).bind
    fun s1 ⟨hpc1, hd1, hsp1, hdf1⟩ ↦ ?_
  have hsp1' : reg s1.data .rsp = C.F := hsp1.trans hsp0
  -- The lock.
  obtain ⟨seg, S0, S1, lc, hs, hw, hl⟩ := hW.lock
  refine (lock_run (hs.placed hcode) hw hl (hpc1.trans (congrArg Host.addrOf (by omega))) (lock_wf h hT w hd1) (lock_hL0 h hT w hd1)).bind
    fun s2 h2 ↦ ?_
  rcases h2 with ⟨hpc2, x⟩ | ⟨-, hc⟩
  swap
  · exact absurd (hd1 ▸ hfree4) hc
  -- The guard.
  obtain ⟨seg, G0, G1, lp, lq, hs, hw, hl⟩ := hW.guard
  refine (guard_run (hs.placed hcode) hw hl hF x (hpc2.trans (congrArg Host.addrOf (by omega)))
    (guard_wf h hT w (fun q hq ↦ x.kept q (hd1 ▸ hq))) hsp1' (by omega) lockOff).bind fun s3 h3 ↦ ?_
  rcases h3 with ⟨hpc3, g⟩ | ⟨hpc3, hp3⟩ | ⟨hpc3, hp3⟩
  rotate_left
  · -- `GLOBAL_PANIC_COUNT` is `0`: a static, off the lock's word.
    refine absurd ((gpc_zero h hT w).of_agree fun i hi ↦ (x.same _ fun hl ↦ ?_).trans (by rw [hd1])) hp3
    exact (h.pool hT).not_statics ⟨hT, .inl (xlockIn hl)⟩ (.inr (.inr (inRange_off0 hi (by decide))))
  · -- The poison byte is `0`: `PoolWayFreeNew.free`, off the lock's word.
    refine absurd (wf.free.poison.of_agree fun i hi ↦ (x.same _ fun hl ↦ ?_).trans (by rw [hd1])) hp3
    unfold InRange poolDispatchLock at hl
    bv_omega
  have gsame : SameOutside s1.data.dmem s3.data.dmem
      (fun q ↦ InRange (C.p + BitVec.ofNat 64 poolDispatchLock) 4 q ∨ InRange (slot C.F P.L.gs) 8 q) :=
    fun q hq ↦ g.same q fun h ↦ hq (h.imp_right fun h ↦ Nat.lt_of_lt_of_le h P.L.guard_n)
  -- `Pool::entry` closed at the guard's end: `d`'s (`PoolWayFreeNew.closed`), off the lock's word and the guard's.
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt s3.data.dmem (C.p + BitVec.ofNat 64 poolEntry) 8 v := by
    obtain ⟨v, hv1, hw⟩ := wf.closed
    refine ⟨v, hv1, hw.of_agree fun i hi ↦ ?_⟩
    have hin : InRange C.p ProverAsm.Runtime.poolBytes (C.p + BitVec.ofNat 64 poolEntry + BitVec.ofNat 64 i) := by
      unfold InRange ProverAsm.Runtime.poolBytes poolEntry; bv_omega
    refine (gsame _ fun hw' ↦ hw'.elim (fun hl ↦ ?_) fun hs' ↦
      pool_notLow h hT hin (slot_range_low hF (by omega) hs')).trans (by rw [hd1])
    unfold InRange poolDispatchLock poolEntry at hl; bv_omega
  -- The window's head.
  obtain ⟨seg, S0, hs, hw, hl⟩ := hW.win
  have hwf : (setWinEnv C s3.data).WFRo := win_wf h hT w fun q hq ↦ g.kept q (hd1 ▸ hq)
  have hrsp3 : reg s3.data .rsp = C.F := g.rsp.trans hsp1'
  have hpr3 : reg s3.data P.L.pr = C.p := g.pr
  have hn3 : WordAt s3.data.dmem (slot C.F oN) 8 n := by
    refine (hd1 ▸ hn : WordAt s1.data.dmem (slot C.F oN) 8 n).of_agree fun i hi ↦ gsame _ ?_
    have hq : InRange (slot C.F oN) 8 (slot C.F oN + BitVec.ofNat 64 i) := inRange_ofLt hi
    rintro (hl | hs)
    · exact pool_notLow h hT (BarFix.sub hl (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide))
        (slot_range_low hF (by omega) hq)
    · have := hF.hi
      unfold InRange slot at hs hq
      bv_omega
  have hm0 : Match (setWinEnv C s3.data) P.winS s3.data := by
    refine match_ofMachine_ro ⟨rfl, rfl, trivial⟩ ⟨?_, ?_, trivial⟩ trivial trivial trivial
    · show reg s3.data P.L.pr = C.p + BitVec.ofInt 64 0
      rw [hpr3, add_ofInt_zero]
    · show reg s3.data .rsp = C.F - 8#64 + BitVec.ofInt 64 8
      rw [hrsp3]; bv_omega
  have hsp : P.L.sp.eval (setWinEnv C s3.data) = reg s3.data .rsp := by
    rw [hW.sp]
    show C.F - 8#64 + BitVec.ofInt 64 8 = _
    rw [hrsp3]; bv_omega
  have hdat : P.L.dat.eval (setWinEnv C s3.data) = slot C.F 96 := by
    rw [hW.dat]
    show C.F - 8#64 + BitVec.ofInt 64 104 = _
    unfold slot; bv_omega
  have hcnt : (P.L.cnt.eval (setWinEnv C s3.data)).toNat = n := by
    have hw' : WordAt (setWinEnv C s3.data).mem0 ((setWinEnv C s3.data).base 1 + BitVec.ofNat 64 (oN + 8)) 8 n := by
      show WordAt s3.data.dmem ((C.F - 8#64) + BitVec.ofNat 64 (oN + 8)) 8 n
      rw [slot_eq]; exact hn3
    rw [hW.cnt]
    show ((setWinEnv C s3.data).load 1 (oN + 8) 8).toNat = n
    rw [eval_load hw', BitVec.toNat_ofNat]
    exact Nat.mod_eq_of_lt (by rw [← hn3.2]; exact (wordOf_lt_pow _ _ 8).trans_eq (by decide))
  have winOff : ∀ q, WinP C.p q → ¬ InRange (slot C.F P.L.gs) 8 q := fun q hw hs ↦
    pool_notLow h hT hw.win.pool.1 (slot_range_low hF (by omega) hs)
  refine walk_then (hs.placed hcode) hw hwf ⟨trivial, trivial⟩
    (hpc3.trans (congrArg Host.addrOf (by omega))) hm0 ⟨?_, trivial⟩
  rintro ⟨d, pc⟩ ⟨hm', -, hpc'⟩
  exact .done _ ⟨s1.data, hT, wf, hit, hown, hd1, hsp1', hdf1.trans hdf, Eq.trans hpc' (by rw [Nat.add_assoc, hW.at_win]),
    openG_post g hshut hwf winOff hsp hdat hcnt hm' hl⟩

/-! ## The site at the opening -/

/-- **The frame's word at `F + 8` at the opening is `IN_TASK`'s address**, when the window reads it: kept by the lock, the guard
and the window's head. -/
theorem PSite.At.slot8 (hX : P.Ok) (ho : P.At K0 rt S C m σ l st mL n o) (h : AppendCallSite rt S Sw Sd C m)
    (h8 : 8 ∈ P.cert.rd) : WordAt o.data.dmem (slot C.F 8) 8 C.it.toNat := by
  have hT : 2 ≤ C.T := ho.two
  have hgs := hX.gs
  have hF : FrameFit S C.F := h.frameFit
  refine (ho.it8 h8).of_agree fun i hi ↦ ?_
  have hq : InRange (slot C.F 8) 8 (slot C.F 8 + BitVec.ofNat 64 i) := inRange_ofLt hi
  have hl : low C.F S (slot C.F 8 + BitVec.ofNat 64 i) := slot_range_low hF (by omega) hq
  refine (ho.same _ fun hw ↦ ?_).trans (by rw [ho.dmem])
  rcases hw with hw | hw | hw
  · exact pool_notLow h hT (BarFix.sub hw (show poolDispatchLock + 4 ≤ ProverAsm.Runtime.poolBytes by decide) (by decide)) hl
  · have := hF.lo
    have := hF.hi
    unfold slot InRange at hw hq
    bv_omega
  · exact pool_notLow h hT hw.win.pool.1 hl

/-- **A byte of the pool's or a worker's memory at the opening** is mapped and off `low`: mapped where `PoolWayNew` holds
(not loose at the entry), kept by the lock, the guard and the window's head. -/
theorem PSite.At.pb (_ : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o) {q : BitVec 64}
    (hpb : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q) : (o.data.dmem.get? q).isSome ∧ ¬ low C.F S q := by
  have hT : 2 ≤ C.T := ho.two
  have wf := ho.free
  have hd := ho.dmem
  have x := ho.op
  have E := h.entry hT .xor
  have h' := E.shared.2.2.2.1 _ hpb
  exact ⟨x.kept q (by rw [hd]; exact way_mapped wf.way (E.poolBytes_mapped hT hpb) h'.2.1 h'.2.2.2),
    fun hl ↦ h'.1 (h.toAppendCallPre.low_scr hl)⟩

/-- **A low byte at the opening is mapped**: `PoolWayNew` at `POOL`'s test (`stack_since`), kept. -/
theorem PSite.At.lowMapped (_ : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o) {q : BitVec 64}
    (hl : low C.F S q) : (o.data.dmem.get? q).isSome := by
  have hT : 2 ≤ C.T := ho.two
  have wf := ho.free
  have hd := ho.dmem
  have x := ho.op
  exact x.kept q (by
    rw [hd]
    exact (stack_since (md := { m with dmem := st.data.dmem }) (h.entry hT .xor) wf.way.since
      (h.toAppendCallPre.low_scr hl)).1)

/-- **The opening's state for the check**, but the workers' records: what `Open.Sat` and `Open.Mem` ask of `o` for the
site `xopenCtx C Sd P.cert C.σ.thr o.data`. -/
theorem PSite.At.cert (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o) :
    Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 576) 8 C.wp ∧
      Open.Bytes o.data.dmem (C.p + BitVec.ofNat 64 584) 8 (BitVec.ofNat 64 C.T) ∧
      Open.Bytes o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec ∧
      Open.Bytes o.data.dmem C.p 8 (xopenCtx C Sd P.cert C.σ.thr o.data).g0 ∧
      o.data.regs.get64 .rsp = C.F ∧ o.data.regs.get64 P.L.pr = C.p ∧ o.data.df = false ∧
      (∀ z q, z ≠ .recd → z ≠ .own → (xopenCtx C Sd P.cert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome) ∧
      (∀ i, 0 < i → i < C.T → WordAt o.data.dmem (onceAddr C.wp i) 4 0 →
        Open.Bytes o.data.dmem (C.wp + BitVec.ofNat 64 (24 * i)) 8 (C.σ.thr i)) := by
  have pbO := fun {q} (hq : PoolBytes C.σ C.T C.p C.wp C.cell C.tbs m.dmem q) ↦ PSite.At.pb hX h ho hq
  have lowO := fun {q} (hl : low C.F S q) ↦ PSite.At.lowMapped hX h ho hl
  have wf := ho.free
  have hd := ho.dmem
  have x := ho.op
  have hrspL := ho.rsp
  have hdfL := ho.df
  have hgs := hX.gs
  have w : PoolWayNew rt C m σ l st.data.dmem := wf.way
  have hT : 2 ≤ C.T := ho.two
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
    (ho.same q fun h' ↦ h'.elim hl fun h' ↦ h'.elim (fun hs' ↦ (pbO hq).2 (slot_range_low hF (by omega) hs')) hw).trans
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
  -- `syscall`'s GOT slot: `PoolWayNew.rt` at `POOL`'s test, kept to the opening.
  have hgs := w.rt.2.2.1 "syscall" hsys
  have hgot : WordAt o.data.dmem (gotAddr "syscall") 8 (Kraken.label! "syscall").toBitVec.toNat :=
    hgs.1.of_agree fun i hi ↦ by
      refine (ho.same _ fun hw ↦ ?_).trans (by rw [hd])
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
    x.rsp.trans hrspL, x.pr, x.df.trans hdfL, fun z q h1 h2 hq ↦ ?_, fun i h0 hi ho' ↦ ?_⟩
  · have := Open.Bytes.of_wordAt hwp C.wp.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · have := Open.Bytes.of_wordAt hgot (Kraken.label! "syscall").toBitVec.isLt
    rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this
  · cases z with
    | pool =>
      have hq : InRange (xopenCtx C Sd P.cert C.σ.thr o.data).p ProverAsm.Runtime.poolBytes q := hq
      rw [xopenCtx_p] at hq
      have := hpm (q - C.p).toNat hq
      rwa [Open.at_off] at this
    | arr =>
      have hq : InRange (xopenCtx C Sd P.cert C.σ.thr o.data).wp (24 * (xopenCtx C Sd P.cert C.σ.thr o.data).T) q := hq
      rw [xopenCtx_wp, xopenCtx_T] at hq
      exact (pbO (Or.inl (Or.inl ⟨hT, .inr (.inl hq)⟩))).1
    | recd => exact absurd rfl h1
    | own => exact absurd rfl h2
    | stk =>
      have hq : InRange ((xopenCtx C Sd P.cert C.σ.thr o.data).F - 8#64 - BitVec.ofNat 64 (xopenCtx C Sd P.cert C.σ.thr o.data).N)
          ((xopenCtx C Sd P.cert C.σ.thr o.data).N + 8) q := hq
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
  · -- A started worker's handle: `PoolWayNew.since.started` from the entry's `PoolLive`; the array `POOL`'s test's.
    have ho0 : WordAt st.data.dmem (onceAddr C.wp i) 4 0 := once_congr hi (fun q hq ↦ (hArr q hq).symm) ho'
    have hthr : threadOf st.data.dmem C.wp i = C.σ.thr i := by
      rcases w.since.started i hi ho0 with ⟨hm, e⟩ | ⟨-, e⟩
      · exact e.trans ((hlive.2.2.2 i h0 hi).2.2.1 hm)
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
    have hb := Open.thr_bytes (K := xopenCtx C Sd P.cert C.σ.thr o.data) (d := o.data.dmem) (j := i) (x := C.σ.thr i)
      (fun j hj ↦ by rw [xopenCtx_wp]; exact (pbO (Or.inl (Or.inl ⟨hT, .inr (.inl (harrB j hj))⟩))).1)
      (by rw [xopenCtx_wp]; exact heq)
    rwa [xopenCtx_wp] at hb

/-- **`Open.Mem.map` at the opening, all six zones**: `PSite.At.cert`, the records (a worker's memory, `PSite.At.pb`) and the
own slot (the frame, `PSite.At.lowMapped`). -/
theorem PSite.At.mapAll (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o)
    (hT : (xopenCtx C Sd P.cert C.σ.thr o.data).T = C.T) (hthr : (xopenCtx C Sd P.cert C.σ.thr o.data).thr = C.σ.thr)
    (hF : (xopenCtx C Sd P.cert C.σ.thr o.data).F = C.F) (hC : (xopenCtx C Sd P.cert C.σ.thr o.data).C = P.cert) :
    ∀ z q, (xopenCtx C Sd P.cert C.σ.thr o.data).In z q → (o.data.dmem.get? q).isSome := by
  have hc := (PSite.At.cert (Sd := Sd) hX h ho).2.2.2.2.2.2.2.1
  have hT2 : 2 ≤ C.T := ho.two
  have hP := h.toAppendCallPre
  intro z q hq
  by_cases hr : z = .recd
  · subst hr
    obtain ⟨i, h0, hi, hq⟩ := hq
    rw [hT] at hi
    rw [hthr] at hq
    exact (PSite.At.pb hX h ho (q := q) (.inr (.inr ⟨hT2, .inl ⟨i, h0, hi, .inl hq⟩⟩))).1
  by_cases hw : z = .own
  · subst hw
    obtain ⟨off, hoff, hq⟩ := hq
    rw [hC] at hoff
    rw [hF] at hq
    have hoff : off = 8 := hX.rd _ (by
      unfold Open.Cert.own at hoff
      rwa [hX.wr, List.append_nil] at hoff)
    subst hoff
    exact PSite.At.lowMapped hX h ho (slot_range_low hP.frameFit (by omega) hq)
  exact hc z q hr hw hq

/-- **The check's state at the opening** (`Open.sat_open`), for the site `P.ctx`: the pool in `P.L.pr`, no own slot holding it. -/
theorem PSite.At.sat (hX : P.Ok) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o)
    (hp : (xopenCtx C Sd P.cert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd P.cert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd P.cert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd P.cert C.σ.thr o.data).T = C.T)
    (hthr : (xopenCtx C Sd P.cert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd P.cert C.σ.thr o.data).C = P.cert)
    (hini : (xopenCtx C Sd P.cert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r) :
    Open.Sat (P.ctx C Sd o.data) 0 1#64 (Open.openSt P.L.pr [] P.cert) o.data := by
  obtain ⟨hwpB, hlenB, hgotB, hg0, hrsp, hr13, hdf, -, hhdl⟩ := PSite.At.cert (Sd := Sd) hX h ho
  have hmap := PSite.At.mapAll hX h ho hT hthr hF hC
  have hp' : (P.ctx C Sd o.data).p = C.p := hp
  have hwp' : (P.ctx C Sd o.data).wp = C.wp := hwp
  have hF' : (P.ctx C Sd o.data).F = C.F := hF
  have hT' : (P.ctx C Sd o.data).T = C.T := hT
  have hthr' : (P.ctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (P.ctx C Sd o.data).C = P.cert := hC
  have hsl : (P.ctx C Sd o.data).sl 8 = C.it := by
    show (if (8 : Nat) = 8 then C.it else 0) = C.it
    simp
  have hst := Open.sat_open (K := P.ctx C Sd o.data) (pR := P.L.pr) (ps := [])
    (d := o.data) ⟨by rw [hp', hwp']; exact hwpB, by rw [hp', hT']; exact hlenB, hgotB, fun z q hq ↦ hmap z q hq,
      fun i h0 hi ho' ↦ by
        rw [hT'] at hi
        rw [hwp'] at ho' ⊢
        rw [hthr']
        exact hhdl i h0 hi ho',
      fun q hq ↦ by
        rw [hF', ← BitVec.add_zero C.F] at hq
        exact PSite.At.lowMapped hX h ho (slot_range_low h.toAppendCallPre.frameFit (o := 0) (by decide) hq)⟩ (by rw [hF']; exact hrsp) (by rw [hp']; exact hr13) hini (by rw [hp']; exact hg0)
    (fun o' ho' ↦ by
      rw [hC'] at ho'
      have ho'' := ho'
      have ho' : o' = 8 := hX.rd _ ho'
      rw [ho'] at ho'' ⊢
      rw [hsl, hF']
      have := Open.Bytes.of_wordAt (ho.slot8 hX h ho'') C.it.isLt
      rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq] at this) (fun _ ho' ↦ absurd ho' List.not_mem_nil) hdf
  rw [hC'] at hst
  exact hst

/-- **`QuietOpen` for the site** at the opening, from `Open.quietOpen_view` on `P.cert`, for the site `P.ctx` and a runtime
`σ` with the entry's threads. -/
theorem PSite.At.quietOpen (hX : P.Ok) (hcode : Placed code K0) (h : AppendCallSite rt S Sw Sd C m) (ho : P.At K0 rt S C m σ l st mL n o)
    (hp : (xopenCtx C Sd P.cert C.σ.thr o.data).p = C.p) (hwp : (xopenCtx C Sd P.cert C.σ.thr o.data).wp = C.wp)
    (hF : (xopenCtx C Sd P.cert C.σ.thr o.data).F = C.F) (hT : (xopenCtx C Sd P.cert C.σ.thr o.data).T = C.T)
    (hN : (xopenCtx C Sd P.cert C.σ.thr o.data).N = Sd + drainFrame)
    (hthr : (xopenCtx C Sd P.cert C.σ.thr o.data).thr = C.σ.thr) (hC : (xopenCtx C Sd P.cert C.σ.thr o.data).C = P.cert)
    (hini : (xopenCtx C Sd P.cert C.σ.thr o.data).ini = fun r ↦ o.data.regs.get64 r)
    (hbud : rt.budget ≤ Sd + drainFrame) {slot : BitVec 64 → Prop}
    (hslot : ∀ q, InRange (C.F + BitVec.ofNat 64 8) 8 q → slot q)
    {σ' : RtState} (hσ : σ'.thr = C.σ.thr) :
      QuietOpen Host.exe rt Sd C.T C.wp σ' slot (fun _ ↦ False) o
        ((P.ctx C Sd o.data).view P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data)
        (fun st ↦ ∃ r, Open.Pos ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) P.fin code K0 P.head 60
          r st)
        (Open.bound ((P.ctx C Sd o.data).seen P.fin (Host.addrOf (K0 + P.cert.call + 1)) o.data) P.fin code K0 P.head 60) := by
  have hp' : (P.ctx C Sd o.data).p = C.p := hp
  have hwp' : (P.ctx C Sd o.data).wp = C.wp := hwp
  have hF' : (P.ctx C Sd o.data).F = C.F := hF
  have hT' : (P.ctx C Sd o.data).T = C.T := hT
  have hN' : (P.ctx C Sd o.data).N = Sd + drainFrame := hN
  have hthr' : (P.ctx C Sd o.data).thr = C.σ.thr := hthr
  have hC' : (P.ctx C Sd o.data).C = P.cert := hC
  have hSat := ho.sat hX h hp hwp hF hT hthr hC hini
  have hfrag : Quiet.Frag code K0 := by
    have := Quiet.Frag.of_placed hcode 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  have hT2 : 2 ≤ C.T := ho.two
  have hOk := site_ctxOk_of h hT2 hp' hwp' hF' hT' hN' hthr' (by
    rw [hC']; unfold Open.Cert.own; rw [hX.wr, List.append_nil]; exact hX.rd)
  have hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem ((P.ctx C Sd o.data).p + BitVec.ofNat 64 poolEntry) 8 v := by
    rw [hp']
    exact ho.op.shut
  have hpc' : o.pc = Host.addrOf (K0 + P.win) := ho.pc
  have hal : (P.ctx C Sd o.data).p.toNat % 128 = 0 := by
    rw [hp']
    exact (h.pool hT2).align
  have hchk : Open.check (P.ctx C Sd o.data).C P.fin code P.head 60 (P.win) (Open.openSt P.L.pr [] P.cert) = true := by
    rw [hC']; exact hX.check
  have hfix : P.fin.fixed (P.ctx C Sd o.data).C = true := by rw [hC']; exact hX.fixed
  have q := Open.quietOpen_view (K := P.ctx C Sd o.data) (rt := rt) (S := Sd) (σ := σ') (slot := slot)
    (priv := fun _ ↦ False) hfrag hOk hchk hfix hpc' hSat (hthr'.trans hσ.symm) hN' hbud hal (by rw [hF']; exact h.frameFit.al)
    (fun q ⟨o', ho', hq⟩ ↦ by
      rw [hC'] at ho'
      have ho' : o' = 8 := hX.rd _ ho'
      subst ho'
      rw [hF'] at hq
      exact hslot q hq)
    (fun q ↦ ⟨False.elim, fun ⟨_, ho', _⟩ ↦ by rw [hC'] at ho'; rw [hX.wr] at ho'; exact absurd ho' List.not_mem_nil⟩) hshut
  rw [hT', hwp', hC'] at q
  exact q

end

end

end ProverX64V3Clmul.Trace.Append.Body

#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.open_run
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.slot8
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.pb
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.lowMapped
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.cert
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.mapAll
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.sat
#guard_axioms ProverX64V3Clmul.Trace.Append.Body.PSite.At.quietOpen
