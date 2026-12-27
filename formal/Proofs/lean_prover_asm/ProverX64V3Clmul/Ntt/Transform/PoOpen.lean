module

public import ProverX64V3Clmul.Ntt.Transform.PoSite
public import ProverX64V3Clmul.Ntt.Transform.PoWindow
public import ProverAsm.Runtime.OpenView
import ProverAsm.Heavy

/-!
# `transform`'s first dispatch: from directive 619 to `drain`'s entry

`site_open`: the lock and the job's words (`pub_spec`), the thread alone, to the store that opens the dispatch (648).

`DrainEntry` is what the pool's contract (`DrainSpecMachine`) asks at the opening `o` and at the sequential view `m` of
`drain`'s entry, but three premises: the wait after the call (`QuietWait`), its stops (`StopsOk`), and the job's `Safe`
at the claims' footprints. `drainEntry_of` proves it. From 648 on the other threads run, so the window up to the call
(659) is not a run of this thread alone: `opened` says what the site does there (`QuietOpen`), by the certificate of
`PoWindow.lean`. `m` is the state in which the site would call `drain` if no other thread had written anything.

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
def Call.poCtx (c : Call) (S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := c.pool
  wp := c.wp
  F := c.fbase + 8#64
  T := c.T
  N := S + drainFrame
  ini := fun r => o.regs.get64 r
  sl := fun _ => 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem c.pool 8)
  thr := thr
  C := poCert
  m := o

end

section
variable [Host]

/-- **The sequential view of `drain`'s entry** from the opening `o`: it returns to 660. -/
def Call.poView (c : Call) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (c.poCtx S thr o).view poFin (Host.addrOf (k + 660)) o

/-- The states of the window. -/
def Call.poJ (c : Call) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((c.poCtx S thr o).seen poFin (Host.addrOf (k + 660)) o) poFin AdditiveNttF64Transform.code k poHead 60
    r st

/-- The bound on the steps that are left in the window. -/
noncomputable def Call.poMu (c : Call) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineState → Nat :=
  Open.bound ((c.poCtx S thr o).seen poFin (Host.addrOf (k + 660)) o) poFin AdditiveNttF64Transform.code k poHead 60

/-- **At `drain`'s entry**, `m` the sequential view from the opening `o`, `d0` the memory at 619, a claim's stack of `S`
bytes: the premises of `DrainSpecMachine` but the wait after the call, its stops and the job's `Safe`; the return
address, the callee-saved registers that the code after the call reads, and memory. -/
structure DrainEntry (c : Call) (k S : Nat) (σ : RtState) (d0 : DataMem) (o : MachineState) (m : MachineData) :
    Prop where
  pre : DrainPre S c.T c.passJob c.cell 0 0 m
  rdi : reg m .rdi = c.pool
  rsp : rspOf m = c.fbase
  cellEq : c.cell = c.sc.tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt c.rt σ m.dmem
  tls : TlsScratch σ c.T c.sc.tbs c.sc.off c.sc.lines m.dmem
  cells : CellsGot c.T c.sc.tbs c.sc.off
  stk : ∀ q, scratchRet m (S + drainFrame) q → OffRt σ c.T c.sc.tbs c.sc.off c.sc.lines q
  there : PoolThere S c.T c.sc.tbs c.sc.off c.cell σ c.sc.lines c.passJob c.wp m
  room : CounterRoom c.T c.passJob.tasks 0
  entry0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  opened : ∀ slot : BitVec 64 → Prop,
    QuietOpen Host.exe c.rt S c.T c.wp σ slot (fun _ => False) o m (c.poJ k S σ.thr o.data) (c.poMu k S σ.thr o.data)
  saved : ∀ st, c.poJ k S σ.thr o.data st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m →
    reg st.data .rdi = c.pool → ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g
  ret : retOf m = Host.addrOf (k + 660)
  r14 : reg m .r14 = c.pool
  rbp : reg m .rbp = BitVec.ofNat 64 (2 ^ 63)
  r12 : (reg m .r12).toNat = c.passG
  mem : PubMem c d0 m.dmem

variable {k : Nat} {c : Call} {it : BitVec 64} {σ : RtState}

/-! ## To the opening -/

/-- **From 619 to the store that opens the dispatch**, the thread alone. -/
theorem site_open (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hs : c.PubShared it)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 619)) (h : PoolSite c it σ st.data) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 648) ∧
      PubOut c.fbase c.pool it.toNat (reg st.data) st.data.dmem o.data ∧
      ∃ x, entryClosed ≤ x ∧ WordAt o.data.dmem (c.pool + BitVec.ofNat 64 poolEntry) 8 x) st := by
  obtain ⟨hpanic, rs, -, hSA⟩ := hp.sharedApart
  refine pub_spec hk hpc h.rsp h.df h.two h.pool hp.fr_nw (fun i hi => h.stk _ (hp.fr_stk ?_)) hSA.2.2.1 hpanic
    (fun q hq => ?_) h.itw
  · exact ProverX64V3Clmul.Runtime.inRange_add (by decide) hi
  · have ho := h.stack_off hp hs (hp.fr_stk hq)
    exact ⟨ho.1, ho.2.1⟩

/-! ## The view -/

/-- The view's registers, return address and memory, from the opening's. -/
theorem view_facts {S v : Nat} {R : Reg64 → BitVec 64} {d0 : DataMem} {o : MachineData}
    (hO : PubOut c.fbase c.pool v R d0 o) (thr : Nat → BitVec 64) :
    reg (c.poView k S thr o) .rdi = c.pool ∧ rspOf (c.poView k S thr o) = c.fbase ∧
      retOf (c.poView k S thr o) = Host.addrOf (k + 660) ∧ (c.poView k S thr o).df = false ∧
      reg (c.poView k S thr o) .r14 = c.pool ∧ reg (c.poView k S thr o) .rbp = BitVec.ofNat 64 (2 ^ 63) ∧
      reg (c.poView k S thr o) .r12 = R .r12 := by
  have hvr := Open.viewRegs_get (K := c.poCtx S thr o) (fin := poFin) o.regs
  have hmr : ∀ (r : Reg64) (x : Sym), r ∈ Open.callee → poFin.regs.lookup r = some x →
      reg (c.poView k S thr o) r = x.eval ((c.poCtx S thr o).E 0 1#64) := fun r x hr hx => by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hx]
    rfl
  have hsp : rspOf (c.poView k S thr o) = c.fbase := by
    have h1 : rspOf (c.poView k S thr o) = c.fbase + 8#64 - 8#64 := hvr.2.1
    rw [h1, BitVec.add_sub_cancel]
  have hdf : (c.poView k S thr o).df = false := by
    have h1 : (c.poView k S thr o).df = o.df :=
      Open.view_df (K := c.poCtx S thr o) (fin := poFin) (ret := Host.addrOf (k + 660)) (d := o)
    rw [h1]
    exact hO.df
  have h14 : reg (c.poView k S thr o) .r14 = c.pool := hmr .r14 (.var 1) (by simp [Open.callee]) po_regs.1
  have hbp : reg (c.poView k S thr o) .rbp = BitVec.ofNat 64 (2 ^ 63) := by
    have h1 : (Sym.var 27).eval ((c.poCtx S thr o).E 0 1#64) = reg o .rbp :=
      Open.v_reg (K := c.poCtx S thr o) (t := 0) (w := 1#64) (i := 7) (by decide)
    rw [hmr .rbp (.var 27) (by simp [Open.callee]) po_regs.2.1, h1, hO.rbp]
  have h12 : reg (c.poView k S thr o) .r12 = R .r12 := by
    have h1 : (Sym.var 32).eval ((c.poCtx S thr o).E 0 1#64) = reg o .r12 :=
      Open.v_reg (K := c.poCtx S thr o) (t := 0) (w := 1#64) (i := 12) (by decide)
    rw [hmr .r12 (.var 32) (by simp [Open.callee]) po_regs.2.2, h1, hO.r12]
  exact ⟨hvr.1, hsp, Open.view_ret, hdf, h14, hbp, h12⟩

/-- The view's memory is the opening's but in the return slot, the generation and `Pool::entry`. -/
theorem view_mem {S : Nat} {thr : Nat → BitVec 64} {o : MachineData} :
    Kept o.dmem (c.poView k S thr o).dmem ∧
      SameOutside o.dmem (c.poView k S thr o).dmem fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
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
theorem drainPre_of (hp : Pre c) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 m : MachineData} (h : PoolSite c it σ m0) (hM : PubMem c m0.dmem m.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hdf : m.df = false) : DrainPre S c.T c.passJob c.cell 0 0 m := by
  have hT := h.two
  obtain ⟨hst, hal⟩ := hp.callee_ok hS hsp fun q hq => hM.kept q (h.stk q hq)
  refine ⟨hst, hal, hM.topo h hp hs, ?_, ?_, ?_, hM.cell h hp hs, by omega, hdf⟩
  · rw [hdi]
    exact (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  · rw [hdi]
    exact hM.counter
  · rw [hdi]
    exact hM.jobAt h hp hs

/-- **The pool that `drain` runs is there.** -/
theorem poolThere_of (hp : Pre c) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 m : MachineData} (h : PoolSite c it σ m0) (hM : PubMem c m0.dmem m.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hst : StackOk m (S + drainFrame)) :
    PoolThere S c.T c.sc.tbs c.sc.off c.cell σ c.sc.lines c.passJob c.wp m := by
  have hw := ProverX64V3Clmul.Runtime.PoolAt.workers h.pool.pool
  have hO : SiteOn c.m0 m c.S S c.pool (fun _ => False) fun _ => False :=
    ⟨hdi, hst, fun q hq => (hp.callee_stk hS hsp hq).1, fun q hq => False.elim (hq.elim id id)⟩
  refine poolThere_of_since h.two (hp.entryOk h.two hs) (hM.since h hp hs) hO (fun q hq => ?_)
    (fun b hb _ _ => by rw [h.live]; exact hb) ?_ ?_ fun q hq => hM.ro h hp hs hq
  · obtain ⟨-, -, -, -, -, h6, h7⟩ := hs.vt h.two q hq
    exact ⟨h6, h7⟩
  · exact ProverX64V3Clmul.Runtime.wordAt_pool hM.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega) hw.1
  · exact ProverX64V3Clmul.Runtime.wordAt_pool hM.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkersLen; omega) hw.2

/-- The counter has room for the pass's tasks. -/
theorem passJob_room (hp : Pre c) {m : MachineData} (h : PoolSite c it σ m) :
    CounterRoom c.T c.passJob.tasks 0 := by
  have hnw : c.wp.toNat + workerBytes * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array h.pool.pool).2
  have hwb : workerBytes = 24 := rfl
  rw [hwb] at hnw
  obtain ⟨_, _, -, -, -, -, -, hN63, -⟩ := hp.args
  have hpow : c.passStep ≤ 2 ^ 63 := by
    unfold Call.passStep
    exact Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨Nat.zero_le _, ?_⟩
  show c.passStep / 8 + max c.T (c.passStep / 8 / 4) < 2 ^ 64
  omega

/-! ## The window -/

/-- **The site at the opening meets what the check of the window asks.** -/
theorem poCtx_ok (hp : Pre c) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 o m : MachineData} (h : PoolSite c it σ m0) (hM0 : PubMem c m0.dmem o.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hth : PoolThere S c.T c.sc.tbs c.sc.off c.cell σ c.sc.lines c.passJob c.wp m) :
    (c.poCtx S σ.thr o).Ok := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hF : (c.fbase + 8#64).toNat = c.fbase.toNat + 8 := po_add (a := c.fbase) (o := 8) (by omega)
  refine Open.ctx_ok_of (K := c.poCtx S σ.thr o) (hM0.rtAt h hp hs) hth hdi
    (hsp.trans (BitVec.add_sub_cancel c.fbase 8#64).symm) rfl rfl h.pool.workers
    (fun q hq => (h.stack_off hp hs (hp.callee_stk hS hsp hq).1).2.2.1) ?_ (fun _ ho => absurd ho List.not_mem_nil)
    (fun _ ho => absurd ho List.not_mem_nil) fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil
  show S + drainFrame + 8 ≤ (c.fbase + 8#64).toNat
  omega

/-- **The state at the opening is the one that the check starts from.** -/
theorem poCtx_sat (hp : Pre c) (hs : c.PubShared it) {S v : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    {m0 o m : MachineData} {R : Reg64 → BitVec 64} (h : PoolSite c it σ m0)
    (hO : PubOut c.fbase c.pool v R m0.dmem o) (hM0 : PubMem c m0.dmem o.dmem) (hsp : rspOf m = c.fbase) :
    Open.Sat (c.poCtx S σ.thr o) 0 1#64 (Open.openSt .r14 [] poCert) o := by
  have hw := ProverX64V3Clmul.Runtime.PoolAt.workers h.pool.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool
  have hnw : c.wp.toNat + workerBytes * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array h.pool.pool).2
  have hwb : workerBytes = 24 := rfl
  rw [hwb] at hnw
  have hlive : PoolLive σ c.pool c.wp c.T o.dmem :=
    (since_facts h.two (hp.entryOk h.two hs) (hM0.since h hp hs) fun b hb _ _ => by rw [h.live]; exact hb).live
  have hMem : Open.Mem (c.poCtx S σ.thr o) o.dmem := by
    refine Open.mem_of (K := c.poCtx S σ.thr o) (hM0.rtAt h hp hs) hlive rfl (by show 24 * c.T ≤ 2 ^ 64; omega)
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
  exact Open.sat_open (K := c.poCtx S σ.thr o) (pR := .r14) (ps := []) hMem hO.rsp hO.r14 rfl hgen
    (fun _ ho => absurd ho List.not_mem_nil) (fun _ ho => absurd ho List.not_mem_nil) hO.df

/-- **`drain`'s entry**: from the opening `o` that `site_open` reaches, with a claim's stack of `S` bytes. -/
theorem drainEntry_of (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hs : c.PubShared it)
    {S v : Nat} (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) {m0 : MachineData}
    (h : PoolSite c it σ m0) {o : MachineState} (hpc : o.pc = Host.addrOf (k + 648))
    (hO : PubOut c.fbase c.pool v (reg m0) m0.dmem o.data)
    (hshut : ∃ x, entryClosed ≤ x ∧ WordAt o.data.dmem (c.pool + BitVec.ofNat 64 poolEntry) 8 x) :
    DrainEntry c k S σ m0.dmem o (c.poView k S σ.thr o.data) := by
  obtain ⟨hdi, hsp, hret, hdf, h14, hbp, h12⟩ := view_facts (k := k) (S := S) hO σ.thr
  have hM0 : PubMem c m0.dmem o.data.dmem := .of_out hO h.r13
  have hM : PubMem c m0.dmem (c.poView k S σ.thr o.data).dmem :=
    hM0.view hp (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
      (fun q hq hin => (h.stack_off hp hs hq).1 ⟨h.two, .inl hin⟩) view_mem.1 view_mem.2
  have hPre := drainPre_of hp hs hS h hM hdi hsp hdf
  have hth := poolThere_of hp hs hS h hM hdi hsp hPre.1
  have hOk := poCtx_ok hp hs hS h hM0 hdi hsp hth
  have hSat := poCtx_sat hp hs hS h hO hM0 hsp
  have hal : c.pool.toNat % 128 = 0 := h.pool.align
  have hal2 : (reg (c.poView k S σ.thr o.data) .rdi).toNat % 128 = 0 := by
    rw [hdi]
    exact hal
  have hfrag : Quiet.Frag AdditiveNttF64Transform.code k := by
    have := Quiet.Frag.of_placed hk 0 AdditiveNttF64Transform.code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  refine ⟨hPre, hdi, hsp, h.ready.1.2.2.2.2.1, hM.rtAt h hp hs, hM.tls h hp hs, h.ready.2.1, fun q hq => ?_, hth,
    passJob_room hp h, ?_, by rw [hdi]; exact hM.exited, fun slot => ?_, ?_, hret, h14, hbp,
    by rw [h12]; exact h.r12, hM⟩
  · have ho := h.stack_off hp hs (hp.callee_stk hS hsp hq).1
    exact ⟨ho.2.2.2.1, ho.2.2.1, ho.2.2.2.2⟩
  · rw [hdi]
    exact (Open.view_entry hOk).wordAt (by decide)
  · exact Open.quietOpen_view (K := c.poCtx S σ.thr o.data) hfrag hOk po_check po_fixed hpc hSat rfl rfl
      (Nat.le_trans hbud (Nat.le_add_right _ _)) hal (fun q ⟨_, ho, _⟩ => absurd ho List.not_mem_nil)
      (fun q => ⟨False.elim, fun ⟨_, ho, _⟩ => absurd ho List.not_mem_nil⟩) hshut
  · exact Open.saved_of (K := (c.poCtx S σ.thr o.data).seen poFin (Host.addrOf (k + 660)) o.data)
      hal2 hdi (Open.viewRegs_get (K := c.poCtx S σ.thr o.data) (fin := poFin) o.data.regs).2.1

/-- **The pool's path to `drain`'s entry**: from directive 619, the thread alone, to the opening (648), where every
premise of the pool's contract that `DrainEntry` lists holds of the sequential view. -/
theorem pool_to_drain (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) (hs : c.PubShared it)
    {S : Nat} (hS : S + drainFrame + 624 ≤ c.S) (hbud : c.rt.budget ≤ S) {st : MachineState}
    (hpc : st.pc = Host.addrOf (k + 619)) (h : PoolSite c it σ st.data) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 648) ∧
      DrainEntry c k S σ st.data.dmem o (c.poView k S σ.thr o.data)) st :=
  (site_open hk hp hs hpc h).mono fun _ ⟨ho, hO, hx⟩ => ⟨ho, drainEntry_of hk hp hs hS hbud h ho hO hx⟩

/-- **From the cut at 619 to `drain`'s entry**, for some state of the runtime. -/
theorem Call.PoolAt.to_drain (hk : NativeRustcX64.Placed AdditiveNttF64Transform.code k) (hp : Pre c) {Sc : Nat}
    (hSc : Sc + 624 ≤ c.S) (hsh : c.OffShared it) (hs : c.PubShared it) {S : Nat} (hS : S + drainFrame + 624 ≤ c.S)
    (hbud : c.rt.budget ≤ S) {g : Nat → BitVec 64} {s : MachineState}
    (hA : At2 k c.m0 fsz c.Out (fun _ _ => False) c619 (c.PoolAt Sc it) g s (rtRel c.σ.own)) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + 648) ∧
      ∃ σ d0, DrainEntry c k S σ d0 o (c.poView k S σ.thr o.data)) s := by
  obtain ⟨σ, h⟩ := Call.PoolAt.site hp hSc hsh hs hA
  exact (pool_to_drain hk hp hs hS hbud hA.pc h).mono fun _ ⟨h1, h2⟩ => ⟨h1, σ, _, h2⟩

end

end

#guard_axioms pool_to_drain
#guard_axioms Call.PoolAt.to_drain

end ProverX64V3Clmul.Ntt.Transform
