module

public import ProverX64V3Clmul.Ntt.Transform.TpPub
public import ProverX64V3Clmul.Ntt.Transform.TpWindow
public import ProverAsm.Runtime.OpenView
import ProverAsm.Heavy

/-!
# `transform`'s transpose: from directive 305 to `drain`'s entry

`tc_open`: the lock and the job's words (`tc_pub`), the thread alone, to the store that opens the dispatch (335).

`TcEntry` is what the pool's contract (`DrainSpecMachine`) asks at the opening `o` and at the sequential view `m` of
`drain`'s entry, but three premises: the wait after the call (`QuietWait`), its stops (`StopsOk`), and the job's `Safe`
at the claims' footprints. `tcEntry_of` proves it. From 335 on the other threads run, so the window up to the call
(346) is not a run of this thread alone: `opened` says what the site does there (`QuietOpen`), by the certificate of
`TpWindow.lean`. `m` is the state in which the site would call `drain` if no other thread had written anything.

**The stack bounds** are premises: `S + drainFrame + 624 ≤ c.S` for a claim's stack of `S` bytes, and the runtime's
callees' `budget ≤ S`.
-/

namespace ProverX64V3Clmul.Ntt.Transform

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Contract.Commit.TransformJobs

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The site at the opening `o`, for the check of the window: RSP the frame's base plus `8`, no slot of its own. -/
def Call.tcCtx (c : Call) (S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := c.pool
  wp := c.wp
  F := c.fbase + 8#64
  T := c.T
  N := S + drainFrame
  ini := fun r => o.regs.get64 r
  sl := fun _ => 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem c.pool 8)
  thr := thr
  C := tcCert
  m := o

end

section
variable [Host]

/-- **The sequential view of `drain`'s entry** from the opening `o`: it returns to 347. -/
def Call.tcView (c : Call) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (c.tcCtx S thr o).view tcFin (Host.addrOf (k + 347)) o

/-- The states of the window. -/
def Call.tcJ (c : Call) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((c.tcCtx S thr o).seen tcFin (Host.addrOf (k + 347)) o) tcFin AdditiveNttF64Transform.code k tcHead 60
    r st

/-- The bound on the steps that are left in the window. -/
noncomputable def Call.tcMu (c : Call) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineState → Nat :=
  Open.bound ((c.tcCtx S thr o).seen tcFin (Host.addrOf (k + 347)) o) tcFin AdditiveNttF64Transform.code k tcHead 60

/-- **At `drain`'s entry**, `m` the sequential view from the opening `o`, `d0` the memory at 305, a claim's stack of `S`
bytes: the premises of `DrainSpecMachine` but the wait after the call, its stops and the job's `Safe`; the return
address, the callee-saved registers that the code after the call reads, and memory. -/
structure TcEntry (c : Call) (it : BitVec 64) (k S : Nat) (σ : RtState) (d0 : DataMem) (o : MachineState)
    (m : MachineData) : Prop where
  pre : DrainPre S c.T c.tlmJob c.cell 0 0 m
  rdi : reg m .rdi = c.pool
  rsp : rspOf m = c.fbase
  cellEq : c.cell = c.sc.tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt c.rt σ m.dmem
  tls : TlsScratch σ c.T c.sc.tbs c.sc.off c.sc.lines m.dmem
  cells : CellsGot c.T c.sc.tbs c.sc.off
  stk : ∀ q, scratchRet m (S + drainFrame) q → OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q
  there : PoolThere S c.T c.sc.tbs c.sc.off c.cell σ c.sc.lines c.tlmJob c.wp m
  room : CounterRoom c.T c.tlmJob.tasks 0
  entry0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  opened : ∀ slot : BitVec 64 → Prop,
    QuietOpen Host.exe c.rt S c.T c.wp σ slot (fun _ => False) o m (c.tcJ k S σ.thr o.data) (c.tcMu k S σ.thr o.data)
  saved : ∀ st, c.tcJ k S σ.thr o.data st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m →
    reg st.data .rdi = c.pool → ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g
  ret : retOf m = Host.addrOf (k + 347)
  rbx : reg m .rbx = c.pool
  mem : TcMem c it d0 m.dmem

variable {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState}

/-! ## To the opening -/

/-- **From 305 to the store that opens the dispatch**, the thread alone. -/
theorem tc_open (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hs : c.PubShared it)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 305)) (h : TcSite c it σ st.data) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 335) ∧
      TcOut c.fbase c.pool (reg st.data) st.data.dmem o.data ∧
      ∃ x, entryClosed ≤ x ∧ WordAt o.data.dmem (c.pool + BitVec.ofNat 64 poolEntry) 8 x) st := by
  obtain ⟨hpanic, rs, -, hSA⟩ := hp.sharedApart
  refine tc_pub hk hpc h.rsp h.df h.two h.pool hp.fr_nw (fun i hi => h.stk _ (hp.fr_stk ?_)) hSA.2.2.1 hpanic
    fun q hq => ?_
  · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  · have ho := h.stack_off hp hs (hp.fr_stk hq)
    exact ⟨ho.1, ho.2.1⟩

/-! ## The view -/

/-- The view's registers, return address and memory, from the opening's. -/
theorem tc_view_facts {S : Nat} {R : Reg64 → BitVec 64} {d0 : DataMem} {o : MachineData}
    (hO : TcOut c.fbase c.pool R d0 o) (thr : Nat → BitVec 64) :
    reg (c.tcView k S thr o) .rdi = c.pool ∧ rspOf (c.tcView k S thr o) = c.fbase ∧
      retOf (c.tcView k S thr o) = Host.addrOf (k + 347) ∧ (c.tcView k S thr o).df = false ∧
      reg (c.tcView k S thr o) .rbx = c.pool := by
  have hvr := Open.viewRegs_get (K := c.tcCtx S thr o) (fin := tcFin) o.regs
  have hmr : ∀ (r : Reg64) (x : Sym), r ∈ Open.callee → tcFin.regs.lookup r = some x →
      reg (c.tcView k S thr o) r = x.eval ((c.tcCtx S thr o).E 0 1#64) := fun r x hr hx => by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hx]
    rfl
  have hsp : rspOf (c.tcView k S thr o) = c.fbase := by
    have h1 : rspOf (c.tcView k S thr o) = c.fbase + 8#64 - 8#64 := hvr.2.1
    rw [h1, BitVec.add_sub_cancel]
  have hdf : (c.tcView k S thr o).df = false := by
    have h1 : (c.tcView k S thr o).df = o.df :=
      Open.view_df (K := c.tcCtx S thr o) (fin := tcFin) (ret := Host.addrOf (k + 347)) (d := o)
    rw [h1]
    exact hO.df
  exact ⟨hvr.1, hsp, Open.view_ret, hdf, hmr .rbx (.var 1) (by simp [Open.callee]) tc_regs.1⟩

/-- The view's memory is the opening's but in the return slot, the generation and `Pool::entry`. -/
theorem tc_view_mem {S : Nat} {thr : Nat → BitVec 64} {o : MachineData} :
    Kept o.dmem (c.tcView k S thr o).dmem ∧
      SameOutside o.dmem (c.tcView k S thr o).dmem fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
        InRange (c.pool + BitVec.ofNat 64 256) 8 q := by
  refine ⟨fun q hq => Open.view_kept hq, fun q hq => Open.viewMem_off fun hw => ?_⟩
  rcases hw with ⟨x, hx, -⟩ | hw | hw | hw
  · exact absurd hx List.not_mem_nil
  · exact hq (.inr (.inr hw))
  · exact hq (.inr (.inl hw))
  · have hw1 : InRange (c.fbase + 8#64 - 8#64) 8 q := hw
    rw [BitVec.add_sub_cancel] at hw1
    exact hq (.inl hw1)

/-! ## `drain`'s precondition -/

/-- **`drain`'s precondition** in a memory with the job published. -/
theorem tc_drainPre (hp : Pre c) (hs : c.PubShared it) (hv : c.TpShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 m : MachineData} (h : TcSite c it σ m0) (hM : TcMem c it m0.dmem m.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hdf : m.df = false) : DrainPre S c.T c.tlmJob c.cell 0 0 m := by
  have hT := h.two
  obtain ⟨hst, hal⟩ := hp.callee_ok hS hsp fun q hq => hM.kept q (h.stk q hq)
  refine ⟨hst, hal, hM.topo h hp hs, ?_, ?_, ?_, hM.cell h hp hs, by omega, hdf⟩
  · rw [hdi]
    exact (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  · rw [hdi]
    exact hM.counter
  · rw [hdi]
    exact hM.jobAt h hp hv

/-- **The pool that `drain` runs is there.** -/
theorem tc_there (hp : Pre c) (hs : c.PubShared it) (hv : c.TpShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 m : MachineData} (h : TcSite c it σ m0) (hM : TcMem c it m0.dmem m.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hst : StackOk m (S + drainFrame)) :
    PoolThere S c.T c.sc.tbs c.sc.off c.cell σ c.sc.lines c.tlmJob c.wp m := by
  have hw := ProverX64V3Clmul.Runtime.PoolAt.workers h.pool.pool
  have hO : SiteOn c.m0 m c.S S c.pool (fun _ => False) fun _ => False :=
    ⟨hdi, hst, fun q hq => (hp.callee_stk hS hsp hq).1, fun q hq => False.elim (hq.elim id id)⟩
  refine poolThere_of_since h.two (hp.tlmEntryOk h.two hs hv) (hM.since h hp hs) hO (fun q hq => ?_)
    (fun b hb _ _ => by rw [h.live]; exact hb) ?_ ?_ fun q hq => hM.ro h hp hs hq
  · obtain ⟨-, -, -, -, -, h6, h7⟩ := hv.vt h.two q hq
    exact ⟨h6, h7⟩
  · exact ProverX64V3Clmul.Runtime.wordAt_pool hM.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega) hw.1
  · exact ProverX64V3Clmul.Runtime.wordAt_pool hM.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkersLen; omega) hw.2

/-- The counter has room for the transpose's tasks. -/
theorem tlmJob_room (hp : Pre c) {m : MachineData} (h : TcSite c it σ m) :
    CounterRoom c.T c.tlmJob.tasks 0 := by
  have hnw : c.wp.toNat + workerBytes * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array h.pool.pool).2
  have hwb : workerBytes = 24 := rfl
  rw [hwb] at hnw
  obtain ⟨-, -, -, -, -, -, -, -, -, -, _, _, -, -, -, -, h1, hsN, hN63, -⟩ := hp.pre
  have hpow : c.tpTasks ≤ 2 ^ 62 :=
    Nat.le_trans (Nat.div_le_self _ _) (Nat.pow_le_pow_right (by decide) (by omega))
  refine ⟨Nat.zero_le _, ?_⟩
  show c.tpTasks + max c.T (c.tpTasks / 4) < 2 ^ 64
  omega

/-! ## The window -/

/-- **The site at the opening meets what the check of the window asks.** -/
theorem tcCtx_ok (hp : Pre c) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 o m : MachineData} (h : TcSite c it σ m0) (hM0 : TcMem c it m0.dmem o.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hth : PoolThere S c.T c.sc.tbs c.sc.off c.cell σ c.sc.lines c.tlmJob c.wp m) :
    (c.tcCtx S σ.thr o).Ok := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hF : (c.fbase + 8#64).toNat = c.fbase.toNat + 8 := po_add (a := c.fbase) (o := 8) (by omega)
  refine Open.ctx_ok_of (K := c.tcCtx S σ.thr o) (hM0.rtAt h hp hs) hth hdi
    (hsp.trans (BitVec.add_sub_cancel c.fbase 8#64).symm) rfl rfl h.pool.workers
    (fun q hq => (h.stack_off hp hs (hp.callee_stk hS hsp hq).1).2.2.1) ?_ (fun _ ho => absurd ho List.not_mem_nil)
    (fun _ ho => absurd ho List.not_mem_nil) fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  show S + drainFrame + 8 ≤ (c.fbase + 8#64).toNat
  omega

/-- **The state at the opening is the one that the check starts from.** -/
theorem tcCtx_sat (hp : Pre c) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 o m : MachineData} {R : Reg64 → BitVec 64} (h : TcSite c it σ m0)
    (hO : TcOut c.fbase c.pool R m0.dmem o) (hM0 : TcMem c it m0.dmem o.dmem) (hsp : rspOf m = c.fbase) :
    Open.Sat (c.tcCtx S σ.thr o) 0 1#64 (Open.openSt .rbx [] tcCert) o := by
  have hw := ProverX64V3Clmul.Runtime.PoolAt.workers h.pool.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool
  have hnw : c.wp.toNat + workerBytes * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array h.pool.pool).2
  have hwb : workerBytes = 24 := rfl
  rw [hwb] at hnw
  have hlive : PoolLive σ c.pool c.wp c.T o.dmem :=
    (since_facts h.two (hp.entryOk h.two hs) (hM0.since h hp hs) fun b hb _ _ => by rw [h.live]; exact hb).live
  have hMem : Open.Mem (c.tcCtx S σ.thr o) o.dmem := by
    refine Open.mem_of (K := c.tcCtx S σ.thr o) (hM0.rtAt h hp hs) hlive rfl (by show 24 * c.T ≤ 2 ^ 64; omega)
      (ProverX64V3Clmul.Runtime.wordAt_pool hM0.pool (by decide)
        (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega) hw.1)
      (ProverX64V3Clmul.Runtime.wordAt_pool hM0.pool (by decide)
        (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkersLen; omega) hw.2)
      (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil) fun q hq => ?_
    have hq1 : InRange (c.fbase + 8#64 - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q := hq
    rw [BitVec.add_sub_cancel, ← hsp] at hq1
    exact hM0.kept q (h.stk q ((hp.callee_stk hS hsp hq1).1))
  have hgen : Open.Bytes o.dmem c.pool 8 (BitVec.ofNat 64 (wordOf o.dmem c.pool 8)) := by
    have hg : WordAt o.dmem c.pool 8 (wordOf o.dmem c.pool 8) :=
      ⟨fun i hi => hM0.kept _ (hb.1 i (Nat.lt_of_lt_of_le hi (by decide))), rfl⟩
    exact Open.Bytes.of_wordAt hg (Quiet.WordAt.lt64 hg)
  exact Open.sat_open (K := c.tcCtx S σ.thr o) (pR := .rbx) (ps := []) hMem hO.rsp hO.rbx rfl hgen
    (fun _ ho => absurd ho List.not_mem_nil) (fun _ ho => absurd ho List.not_mem_nil) hO.df

/-- **`drain`'s entry**: from the opening `o` that `tc_open` reaches, with a claim's stack of `S` bytes. -/
theorem tcEntry_of (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hs : c.PubShared it)
    (hv : c.TpShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) {m0 : MachineData}
    (h : TcSite c it σ m0) {o : MachineState} (hpc : o.pc = Host.addrOf (k + 335))
    (hO : TcOut c.fbase c.pool (reg m0) m0.dmem o.data)
    (hshut : ∃ x, entryClosed ≤ x ∧ WordAt o.data.dmem (c.pool + BitVec.ofNat 64 poolEntry) 8 x) :
    TcEntry c it k S σ m0.dmem o (c.tcView k S σ.thr o.data) := by
  obtain ⟨hdi, hsp, hret, hdf, hbx⟩ := tc_view_facts (k := k) (S := S) hO σ.thr
  have hM0 : TcMem c it m0.dmem o.data.dmem := .of_out hO h.rbx h.r14
  have hM : TcMem c it m0.dmem (c.tcView k S σ.thr o.data).dmem :=
    hM0.view hp (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
      (fun q hq hin => (h.stack_off hp hs hq).1 ⟨h.two, .inl hin⟩) tc_view_mem.1 tc_view_mem.2
  have hPre := tc_drainPre hp hs hv hS h hM hdi hsp hdf
  have hth := tc_there hp hs hv hS h hM hdi hsp hPre.1
  have hOk := tcCtx_ok hp hs hS h hM0 hdi hsp hth
  have hSat := tcCtx_sat hp hs hS h hO hM0 hsp
  have hal : c.pool.toNat % 128 = 0 := h.pool.align
  have hal2 : (reg (c.tcView k S σ.thr o.data) .rdi).toNat % 128 = 0 := by
    rw [hdi]
    exact hal
  have hfrag : Quiet.Frag AdditiveNttF64Transform.code k := by
    have := Quiet.Frag.of_placed hk 0 AdditiveNttF64Transform.code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  refine ⟨hPre, hdi, hsp, h.ready.1.2.2.2.2.1, hM.rtAt h hp hs, hM.tls h hp hs, h.ready.2.1, fun q hq => ?_, hth,
    tlmJob_room hp h, ?_, by rw [hdi]; exact hM.exited, fun slot => ?_, ?_, hret, hbx,
    hM⟩
  · have ho := h.stack_off hp hs (hp.callee_stk hS hsp hq).1
    exact ⟨ho.2.2.2.1, ho.2.2.1, ho.2.2.2.2⟩
  · rw [hdi]
    exact (Open.view_entry hOk).wordAt (by decide)
  · exact Open.quietOpen_view (K := c.tcCtx S σ.thr o.data) hfrag hOk tc_check tc_fixed hpc hSat rfl rfl
      (Nat.le_trans hbud (Nat.le_add_right _ _)) hal (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil)
      (fun q => ⟨False.elim, fun ⟨_, ho, _⟩ => absurd ho List.not_mem_nil⟩) hshut
  · exact Open.saved_of (K := (c.tcCtx S σ.thr o.data).seen tcFin (Host.addrOf (k + 347)) o.data)
      hal2 hdi (Open.viewRegs_get (K := c.tcCtx S σ.thr o.data) (fin := tcFin) o.data.regs).2.1

/-- **The pool's path to `drain`'s entry**: from directive 305, the thread alone, to the opening (335), where every
premise of the pool's contract that `TcEntry` lists holds of the sequential view. -/
theorem tc_to_drain (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hs : c.PubShared it)
    (hv : c.TpShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 305)) (h : TcSite c it σ st.data) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 335) ∧
      TcEntry c it k S σ st.data.dmem o (c.tcView k S σ.thr o.data)) st :=
  (tc_open hk hp hs hpc h).mono fun _ ⟨ho, hO, hx⟩ => ⟨ho, tcEntry_of hk hp hs hv hS hbud h ho hO hx⟩

/-- **From the cut at 305 to `drain`'s entry**, for some state of the runtime. -/
theorem Call.PoolT.to_drain (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) {Sc : Nat}
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) (hv : c.TpShared it) {S : Nat}
    (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c305 (c.PoolT Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 335) ∧
      ∃ σ d0, TcEntry c it k S σ d0 o (c.tcView k S σ.thr o.data)) s := by
  obtain ⟨σ, h⟩ := Call.PoolT.site hp hSc hsh hs hv hA
  exact (tc_to_drain hk hp hs hv hS hbud hA.pc h).mono fun _ ⟨h1, h2⟩ => ⟨h1, σ, _, h2⟩

end

end

#guard_axioms tc_to_drain
#guard_axioms Call.PoolT.to_drain

end ProverX64V3Clmul.Ntt.Transform
