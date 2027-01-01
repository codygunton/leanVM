module

public import ProverX64V3Clmul.Ntt.RowsDisp.Lock
public import ProverAsm.Runtime.OpenView
public import ProverAsm.Runtime.OpenSite
import ProverAsm.Heavy

/-!
# A dispatch of `rows`: from a site's first directive to `drain`'s entry

`DrainEntry` is what the pool's contract (`DrainSpecMachine`) asks at the opening `o` and at the sequential view `m` of
`drain`'s entry, but three premises: the wait after the call (`QuietWait`), its stops (`StopsOk`), and the job's `Safe`
at the claims' footprints. `Opened.drainEntry` proves it. From the opening on the other threads run, so the window up to
the call is not a run of this thread alone: `opened` says what the site does there (`QuietOpen`), by the certificate of
the site (`PubSite.Ok.check`). `m` is the state in which the site would call `drain` if no other thread had written
anything. `PoolSite.to_drain` joins it to the lock's run.

**The stack bounds** are premises: `S + drainFrame + 608 ≤ c.S` for a claim's stack of `S` bytes, and the runtime's
callees' `budget ≤ S`.
-/

namespace ProverX64V3Clmul.Ntt.RowsDisp

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg
open ProverAsm.Runtime ProverAsm.Statement ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverX64V3Clmul.Ntt.AdditiveNttF64Rows (code)
open ProverX64V3Clmul.Ntt.Transform (po_add po_in po_sum po_off)

set_option Elab.async false

@[expose] public section

section
variable [Kraken.Labels]

/-- The site at the opening `o`, for the check of the window: RSP the frame's base plus `8`, no slot of its own. -/
def Call.poCtx (c : Call) (X : PubSite) (S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : Open.Ctx where
  p := c.pool
  wp := c.wp
  F := c.fbase + 8#64
  T := c.T
  N := S + drainFrame
  ini := fun r => o.regs.get64 r
  sl := fun _ => 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem c.pool 8)
  thr := thr
  C := X.cert
  m := o

end

section
variable [Host]

/-- **The sequential view of `drain`'s entry** from the opening `o`: it returns to `X.ret`. -/
def Call.poView (c : Call) (X : PubSite) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (c.poCtx X S thr o).view X.fin (Host.addrOf (k + X.ret)) o

/-- The states of the window. -/
def Call.poJ (c : Call) (X : PubSite) (k S : Nat) (thr : Nat → BitVec 64) (o : MachineData)
    (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((c.poCtx X S thr o).seen X.fin (Host.addrOf (k + X.ret)) o) X.fin code k X.head
    60 r st

/-- The bound on the steps that are left in the window. -/
noncomputable def Call.poMu (c : Call) (X : PubSite) (k S : Nat) (thr : Nat → BitVec 64)
    (o : MachineData) : MachineState → Nat :=
  Open.bound ((c.poCtx X S thr o).seen X.fin (Host.addrOf (k + X.ret)) o) X.fin code k X.head 60

/-- **At `drain`'s entry**, `m` the sequential view from the opening `o`, `m0` the state at the site's start, a claim's
stack of `S` bytes, the workers' lines `ls`: the premises of `DrainSpecMachine` but the wait after the call, its stops
and the job's `Safe`; the return address, the callee-saved registers that the code after the call reads, and memory. -/
structure DrainEntry (X : PubSite) (c : Call) (k S : Nat)
    (ls : Nat → BitVec 64 × Nat) (σ : RtState) (m0 : MachineData) (o : MachineState) (m : MachineData) : Prop where
  pre : DrainPre S c.T (X.job c) c.cell 0 0 m
  rdi : reg m .rdi = c.pool
  rsp : rspOf m = c.fbase
  cellEq : c.cell = c.sc.tbs 0 + addrOf workerIdDtpoffLabel
  rtAt : RtAt c.rt σ m.dmem
  tls : TlsScratch σ c.T c.sc.tbs c.sc.off ls m.dmem
  cells : CellsGot c.T c.sc.tbs c.sc.off
  stk : ∀ q, scratchRet m (S + drainFrame) q → OffRt σ c.T c.sc.tbs c.sc.off ls q
  there : PoolThere S c.T c.sc.tbs c.sc.off c.cell σ ls (X.job c) c.wp m
  room : CounterRoom c.T (X.job c).tasks 0
  entry0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolEntry) 8 0
  exited0 : WordAt m.dmem (reg m .rdi + BitVec.ofNat 64 poolExited) 8 0
  opened : ∀ slot : BitVec 64 → Prop,
    QuietOpen Host.exe c.rt S c.T c.wp σ slot (fun _ => False) o m (c.poJ X k S σ.thr o.data)
      (c.poMu X k S σ.thr o.data)
  saved : ∀ st, c.poJ X k S σ.thr o.data st → st.pc = Kraken.label! drainLabel → rspOf st.data = rspOf m →
    reg st.data .rdi = c.pool → ∀ g, calleeSaved g = true → st.data.regs.get64 g = m.regs.get64 g
  ret : retOf m = Host.addrOf (k + X.ret)
  pool : reg m X.pR = c.pool
  regs : ∀ r ∈ X.saved, reg m r = reg m0 r
  saves : ∀ y ∈ X.saves, WordAt m.dmem (c.fr y.1) 8 (reg m0 y.2).toNat
  mem : PubMem X c m0.dmem m.dmem

variable {k : Nat} {X : PubSite} {c : Call} {ls : Nat → BitVec 64 × Nat} {σ : RtState}

/-! ## The view -/

/-- The view's registers and return address, from the opening's. -/
theorem view_facts (hX : X.Ok) {S : Nat} {m0 o : MachineData} (hO : Opened X c m0 o)
    (thr : Nat → BitVec 64) :
    reg (c.poView X k S thr o) .rdi = c.pool ∧ rspOf (c.poView X k S thr o) = c.fbase ∧
      retOf (c.poView X k S thr o) = Host.addrOf (k + X.ret) ∧ (c.poView X k S thr o).df = false ∧
      reg (c.poView X k S thr o) X.pR = c.pool ∧ ∀ r ∈ X.saved, reg (c.poView X k S thr o) r = reg m0 r := by
  have hvr := Open.viewRegs_get (K := c.poCtx X S thr o) (fin := X.fin) o.regs
  have hmr : ∀ (r : Reg64) (x : Sym), r ∈ Open.callee → X.fin.regs.lookup r = some x →
      reg (c.poView X k S thr o) r = x.eval ((c.poCtx X S thr o).E 0 1#64) := fun r x hr hx => by
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hx]
    rfl
  have hsp : rspOf (c.poView X k S thr o) = c.fbase := by
    have h1 : rspOf (c.poView X k S thr o) = c.fbase + 8#64 - 8#64 := hvr.2.1
    rw [h1, BitVec.add_sub_cancel]
  have hdf : (c.poView X k S thr o).df = false := by
    have h1 : (c.poView X k S thr o).df = o.df :=
      Open.view_df (K := c.poCtx X S thr o) (fin := X.fin) (ret := Host.addrOf (k + X.ret)) (d := o)
    rw [h1]
    exact hO.df
  refine ⟨hvr.1, hsp, Open.view_ret, hdf, hmr X.pR (.var 1) hX.pool.1 hX.pool.2,
    fun r hr => Eq.trans ?_ (hO.regs r hr)⟩
  obtain ⟨hc, i, hi, hir, hl⟩ := hX.saved r hr
  have h1 : (Sym.var (20 + i)).eval ((c.poCtx X S thr o).E 0 1#64) = o.regs.get64 ((allRegs[i]?).getD .rax) :=
    Open.v_reg (K := c.poCtx X S thr o) (t := 0) (w := 1#64) hi
  rw [hir] at h1
  exact (hmr r _ hc hl).trans h1

/-- The view's memory is the opening's but in the return slot, the generation and `Pool::entry`. -/
theorem view_mem (hX : X.Ok) {S : Nat} {thr : Nat → BitVec 64} {o : MachineData} :
    Kept o.dmem (c.poView X k S thr o).dmem ∧
      SameOutside o.dmem (c.poView X k S thr o).dmem fun q => InRange c.fbase 8 q ∨ InRange c.pool 8 q ∨
        InRange (c.pool + BitVec.ofNat 64 256) 8 q := by
  refine ⟨fun q hq => Open.view_kept hq, fun q hq => Open.viewMem_off fun hw => ?_⟩
  rcases hw with ⟨x, hx, -⟩ | hw | hw | hw
  · exact hX.wr_off x hx
  · exact hq (.inr (.inr hw))
  · exact hq (.inr (.inl hw))
  · have hw1 : InRange (c.fbase + 8#64 - 8#64) 8 q := hw
    rw [BitVec.add_sub_cancel] at hw1
    exact hq (.inl hw1)

/-! ## `drain`'s precondition -/

/-- **`drain`'s precondition** in a memory with the job published. -/
theorem drainPre_of (hX : X.Ok) (hp : Pre X c) {S : Nat}
    (hS : S + drainFrame + 608 ≤ c.S) {m0 m : MachineData} (h : PoolSite X c ls σ m0)
    (hM : PubMem X c m0.dmem m.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hdf : m.df = false) : DrainPre S c.T (X.job c) c.cell 0 0 m := by
  have hT := h.two
  obtain ⟨hst, hal⟩ := hp.callee_ok hS hsp fun q hq => hM.kept q (h.stk q hq)
  refine ⟨hst, hal, hM.topo h hX hp, ?_, ?_, ?_, hM.cell h hX hp, by omega, hdf⟩
  · rw [hdi]
    exact (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
  · rw [hdi]
    exact hM.counter
  · rw [hdi]
    exact hM.jobAt h hX hp

/-- **The pool that `drain` runs is there.** -/
theorem poolThere_of (hX : X.Ok) (hp : Pre X c) {S : Nat}
    (hS : S + drainFrame + 608 ≤ c.S) {m0 m : MachineData} (h : PoolSite X c ls σ m0)
    (hM : PubMem X c m0.dmem m.dmem) (hdi : reg m .rdi = c.pool)
    (hsp : rspOf m = c.fbase) (hst : StackOk m (S + drainFrame)) :
    PoolThere S c.T c.sc.tbs c.sc.off c.cell σ ls (X.job c) c.wp m := by
  have hw := ProverX64V3Clmul.Runtime.PoolAt.workers h.pool.pool
  have hO : SiteOn c.m0 m c.S S c.pool (fun _ => False) fun _ => False :=
    ⟨hdi, hst, fun q hq => (hp.callee_stk hS hsp hq).1, fun q hq => False.elim (hq.elim id id)⟩
  refine poolThere_of_since h.two hp.entry (hM.since h hX hp) hO (fun q hq => ?_)
    (fun b hb h1 _ => h.live b hb h1) ?_ ?_ fun q hq => hM.ro h hX hp hq
  · obtain ⟨h6, h7, -⟩ := hp.vtOff h.two q hq
    exact ⟨h6, h7⟩
  · exact ProverX64V3Clmul.Runtime.wordAt_pool hM.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega) hw.1
  · exact ProverX64V3Clmul.Runtime.wordAt_pool hM.pool (by decide)
      (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkersLen; omega) hw.2

/-- The counter has room for the job's tasks. -/
theorem job_room (hp : Pre X c) {m : MachineData} (h : PoolSite X c ls σ m) :
    CounterRoom c.T (X.job c).tasks 0 := by
  have hnw : c.wp.toNat + workerBytes * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array h.pool.pool).2
  have hwb : workerBytes = 24 := rfl
  rw [hwb] at hnw
  have hn := hp.tasks
  refine ⟨Nat.zero_le _, ?_⟩
  show c.n + max c.T (c.n / 4) < 2 ^ 64
  omega

/-! ## The window -/

/-- **The site at the opening meets what the check of the window asks.** -/
theorem poCtx_ok (hX : X.Ok) (hp : Pre X c) {S : Nat} (hS : S + drainFrame + 608 ≤ c.S)
    {m0 o m : MachineData} (h : PoolSite X c ls σ m0) (hM0 : PubMem X c m0.dmem o.dmem)
    (hdi : reg m .rdi = c.pool) (hsp : rspOf m = c.fbase)
    (hth : PoolThere S c.T c.sc.tbs c.sc.off c.cell σ ls (X.job c) c.wp m) :
    (c.poCtx X S σ.thr o).Ok := by
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hF : (c.fbase + 8#64).toNat = c.fbase.toNat + 8 := po_add (a := c.fbase) (o := 8) (by omega)
  refine Open.ctx_ok_of (K := c.poCtx X S σ.thr o) (hM0.rtAt h hX hp) hth hdi
    (hsp.trans (BitVec.add_sub_cancel c.fbase 8#64).symm) rfl rfl h.pool.workers
    (fun q hq => (h.stack_off hp (hp.callee_stk hS hsp hq).1).2.2.1) ?_ (fun o ho => absurd ho (hX.own_off o))
    (fun o ho => absurd ho (hX.own_off o)) fun q ⟨o, ho, _⟩ => absurd ho (hX.own_off o)
  show S + drainFrame + 8 ≤ (c.fbase + 8#64).toNat
  omega

/-- **The state at the opening is the one that the check starts from.** -/
theorem poCtx_sat (hX : X.Ok) (hp : Pre X c) {S : Nat} (hS : S + drainFrame + 608 ≤ c.S)
    {m0 o m : MachineData} (h : PoolSite X c ls σ m0)
    (hO : Opened X c m0 o) (hsp : rspOf m = c.fbase) :
    Open.Sat (c.poCtx X S σ.thr o) 0 1#64 (Open.openSt X.pR [] X.cert) o := by
  have hM0 := hO.mem
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hF : (c.fbase + 8#64).toNat = c.fbase.toNat + 8 := po_add (a := c.fbase) (o := 8) (by omega)
  have hw := ProverX64V3Clmul.Runtime.PoolAt.workers h.pool.pool
  have hb := ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool
  have hnw : c.wp.toNat + workerBytes * c.T ≤ 2 ^ 64 := (ProverX64V3Clmul.Runtime.PoolAt.array h.pool.pool).2
  have hwb : workerBytes = 24 := rfl
  rw [hwb] at hnw
  have hlive : PoolLive σ c.pool c.wp c.T o.dmem :=
    (since_facts h.two hp.entry (hM0.since h hX hp) fun b hb h1 _ => h.live b hb h1).live
  obtain ⟨g1, g2, g3, g4⟩ := hp.geo
  have hF8 : (c.fbase + 8#64).toNat = c.fbase.toNat + 8 := po_add (a := c.fbase) (o := 8) (by omega)
  have hMem : Open.Mem (c.poCtx X S σ.thr o) o.dmem := by
    refine Open.mem_of (K := c.poCtx X S σ.thr o) (htop := fun q hq => hM0.kept q (h.stk q
      (Open.top_stk (F := c.fbase + 8#64) (by omega) (by omega) (by omega) (by omega) hq))) (hM0.rtAt h hX hp) hlive rfl (by show 24 * c.T ≤ 2 ^ 64; omega)
      (ProverX64V3Clmul.Runtime.wordAt_pool hM0.pool (by decide)
        (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkers; omega) hw.1)
      (ProverX64V3Clmul.Runtime.wordAt_pool hM0.pool (by decide)
        (fun j hj => by unfold ProverX64V3Clmul.Runtime.PubOff poolWorkersLen; omega) hw.2)
      (fun q ⟨o, ho, _⟩ => absurd ho (hX.own_off o)) fun q hq => ?_
    have hq1 : InRange (c.fbase + 8#64 - 8#64 - BitVec.ofNat 64 (S + drainFrame)) (S + drainFrame + 8) q := hq
    rw [BitVec.add_sub_cancel, ← hsp] at hq1
    exact hM0.kept q (h.stk q ((hp.callee_stk hS hsp hq1).1))
  have hgen : Open.Bytes o.dmem c.pool 8 (BitVec.ofNat 64 (wordOf o.dmem c.pool 8)) := by
    have hg : WordAt o.dmem c.pool 8 (wordOf o.dmem c.pool 8) :=
      ⟨fun i hi => hM0.kept _ (hb.1 i (Nat.lt_of_lt_of_le hi (by decide))), rfl⟩
    exact Open.Bytes.of_wordAt hg (Quiet.WordAt.lt64 hg)
  exact Open.sat_open (K := c.poCtx X S σ.thr o) (pR := X.pR) (ps := []) hMem hO.rsp hO.pool rfl hgen
    (fun o ho => absurd ho (hX.rd_off o)) (fun _ ho => absurd ho List.not_mem_nil) hO.df

/-- **`drain`'s entry**, from the opening `o`, with a claim's stack of `S` bytes. -/
theorem Opened.drainEntry {m0 : MachineData} {o : MachineState} (hO : Opened X c m0 o.data)
    (hk : NativeRustcX64.Placed code k) (hX : X.Ok) (hp : Pre X c)
    {S : Nat} (hS : S + drainFrame + 608 ≤ c.S) (hbud : c.rt.budget ≤ S)
    (h : PoolSite X c ls σ m0) (hpc : o.pc = Host.addrOf (k + X.opens)) :
    DrainEntry X c k S ls σ m0 o (c.poView X k S σ.thr o.data) := by
  obtain ⟨hdi, hsp, hret, hdf, hpR, hreg⟩ := view_facts (k := k) hX (S := S) hO σ.thr
  have hvm := view_mem (k := k) (c := c) hX (S := S) (thr := σ.thr) (o := o.data)
  have hM : PubMem X c m0.dmem (c.poView X k S σ.thr o.data).dmem :=
    hO.mem.view hX hp (ProverX64V3Clmul.Runtime.PoolAt.bytes h.pool.pool).2
      (fun q hq hin => (h.stack_off hp hq).1 ⟨h.two, .inl hin⟩) hvm.1 hvm.2
  have hPre := drainPre_of hX hp hS h hM hdi hsp hdf
  have hth := poolThere_of hX hp hS h hM hdi hsp hPre.1
  have hOk := poCtx_ok hX hp hS h hO.mem hdi hsp hth
  have hSat := poCtx_sat hX hp hS h hO hsp
  have hal : c.pool.toNat % 128 = 0 := h.pool.align
  have hal2 : (reg (c.poView X k S σ.thr o.data) .rdi).toNat % 128 = 0 := by
    rw [hdi]
    exact hal
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hk 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  refine ⟨hPre, hdi, hsp, h.ready.1.2.2.2.2.1, hM.rtAt h hX hp, hM.tls h hX hp, h.ready.2.1, fun q hq => ?_, hth,
    job_room hp h, ?_, by rw [hdi]; exact hM.exited, fun slot => ?_, ?_, hret, hpR, hreg, fun y hy => ?_, hM⟩
  · have ho := h.stack_off hp (hp.callee_stk hS hsp hq).1
    exact ⟨ho.2.2.2.1, ho.2.2.1, ho.2.2.2.2⟩
  · rw [hdi]
    exact (Open.view_entry hOk).wordAt (by decide)
  · have hr : k + X.ret = k + (c.poCtx X S σ.thr o.data).C.call + 1 := (Nat.add_assoc k X.cert.call 1).symm
    have hq := Open.quietOpen_view (K := c.poCtx X S σ.thr o.data) (S := S) (slot := slot) (priv := fun _ => False)
      hfrag hOk hX.check hX.fixed hpc hSat rfl rfl (Nat.le_trans hbud (Nat.le_add_right _ _)) hal
      (by
        show (rspOf c.m0 - BitVec.ofNat 64 608 + 8#64).toNat % 16 = 0
        rw [BitVec.toNat_add, BitVec.toNat_sub]; have := hp.align; simp only [BitVec.toNat_ofNat]; omega)
      (fun q ⟨o, ho, _⟩ => absurd ho (hX.rd_off o))
      (fun q => ⟨False.elim, fun ⟨o, ho, _⟩ => absurd ho (hX.wr_off o)⟩) hO.shut
    rw [← hr] at hq
    exact hq
  · exact Open.saved_of (K := (c.poCtx X S σ.thr o.data).seen X.fin (Host.addrOf (k + X.ret)) o.data)
      hal2 hdi (Open.viewRegs_get (K := c.poCtx X S σ.thr o.data) (fin := X.fin) o.data.regs).2.1
  · have hB : c.fbase.toNat + 616 ≤ 2 ^ 64 := hp.fr_nw
    have hy1 := hX.saves y hy
    refine (hO.saves y hy).of_agree fun i hi => hvm.2 _ fun hw => ?_
    have hfr := (h.stack_off hp (hp.fr_stk (ProverX64V3Clmul.Runtime.inRange_add (a := c.fbase) (n := 616)
      (i := y.1 + i) (by decide) (by omega)))).1
    rw [po_off] at hw
    rcases hw with hw | hw | hw
    · rw [NativeRustcX64.Sym.inRange_iff (by omega), po_add (by omega)] at hw
      omega
    · exact hfr ⟨h.two, .inl (Nat.lt_of_lt_of_le hw (by decide))⟩
    · exact hfr ⟨h.two, .inl (BarFix.sub hw (by decide) (by decide))⟩

/-- **The pool's path to `drain`'s entry**: from the site's first directive, the thread alone, to the opening, where
every premise of the pool's contract that `DrainEntry` lists holds of the sequential view. -/
theorem PoolSite.to_drain {st : MachineState} (h : PoolSite X c ls σ st.data)
    (hk : NativeRustcX64.Placed code k) (hX : X.Ok) (hp : Pre X c)
    {S : Nat} (hS : S + drainFrame + 608 ≤ c.S) (hbud : c.rt.budget ≤ S)
    (hpc : st.pc = Host.addrOf (k + X.start)) :
    Eventually (step1 Host.exe) (fun o => o.pc = Host.addrOf (k + X.opens) ∧
      DrainEntry X c k S ls σ st.data o (c.poView X k S σ.thr o.data)) st :=
  (h.opened hk hX hp hpc).mono fun _ ⟨ho, hO⟩ => ⟨ho, hO.drainEntry hk hX hp hS hbud h ho⟩

end

end

#guard_axioms PoolSite.to_drain

end ProverX64V3Clmul.Ntt.RowsDisp
