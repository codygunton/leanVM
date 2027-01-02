import ProverX64V3Clmul.Runtime.Threads.Pool.SiteForm
import ProverX64V3Clmul.Runtime.DispKit.SiteCert
import ProverAsm.Runtime.X64.DispSite.Site

/-!
# A dispatch site's form from its sequential proof (threads, step 2)

A site is proved sequentially by one of two kits: `DispSite` (`SiteC`, a site's numbers, with its checks `SiteC.Ok`) or `DispKit` (`SiteCert`). From either, this file gives
the site's row and the two halves of its state at the opening, in the form of `Pool/SiteForm.lean`, for any job:

| | `DispSite` | `DispKit` |
|---|---|---|
| the row (`SiteRow`) | `SiteC.row` | `SiteCert.row` |
| its kit checks | `SiteC.row_kit`, from `SiteC.Ok` and `SiteC.Plain` | one `decide` for each site |
| the function's half | `siteAtOpen` | `SiteCert.siteAtOpen` |
| the pool's half, for a sequential run | `poolAtOpen` | `SiteCert.poolAtOpen` |
| the dispatch from the halves | `site_dispatch` | `Open.dispatchAt_of` |

`SiteJob` is what a site says of its claims for the pool's invariant.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Threads.Pool ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64

/-! ## The claims -/

section
variable [Host]

/-- **What a site says of its claims**, as the pool's invariant asks it: the job's invariant `JInv` at the call, each claim's confined run off the library's places (`run`), no streaming store unfenced at
a claim's return (`fenced`), and no stop but an end of the process (`noPanic`). -/
structure SiteJob (lib : Int64 → Prop) (rt : Runtime) (Sd T : Nat) (job : Job) (JobAt JInv : DataMem → Prop) (J R : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem)
    (W : Claim → BitVec 64 → Prop) (stop : MachineState → Prop) : Prop where
  inv : ∀ d, JobAt d → JInv d
  run : ∀ cell, (∀ q, InRange cell 8 q → ¬ J q ∧ ¬ R q) →
    ProverAsm.Threads.Site.Shape T job JInv J R eff W ∧ ProverAsm.Threads.Site.SeqOffLib.Claims lib rt Sd T job cell JInv J eff W (fun _ ↦ R) stop
  fenced : ∀ cell c m (tr : List MachineState),
    (ClaimPre Sd job cell JInv J (fun _ _ ↦ True) c m ∧ tr.head? = some ⟨m, job.entry⟩ ∧
      (∀ k s s', tr[k]? = some s → tr[k + 1]? = some s' →
        ∀ post, ProverAsm.Threads.Site.RunStepOff lib Host.exe rt.loose (fun q ↦ R q ∨ W c q ∨ scratchRet m Sd q) (fun q ↦ W c q ∨ scratchRet m Sd q) s post → post s') ∧
      ∃ s, tr.getLast? = some s ∧ RetOf (fun _ _ ↦ True) m s) → ProverAsm.Threads.X64.NtFenced Host.exe tr
  noPanic : ∀ st, stop st → ProverAsm.Threads.X64.EndStop lib st

end

/-! ## A site of `DispSite` -/

/-- **The site's row.** -/
def SiteC.row (C : SiteC) : SiteRow where
  code := C.code
  o := C.openI
  pR := C.pR
  ret := C.ret
  n := C.out
  offs := C.slots
  kn := C.lits
  C := C.cert
  ps := []
  M := 60

/-- **The window uses no word of the frame**, the pool's register is the same at the opening and after it, and no register is known before the opening. -/
structure SiteC.Plain (C : SiteC) : Prop where
  rd : C.cert.rd = []
  wrs : C.wrs = []
  pslot : C.pslot = none
  pO : C.pO = C.pR
  kn : C.kn = []

namespace SiteC.Plain
variable {C : SiteC}

theorem wr (h : C.Plain) (hC : C.Ok) : C.cert.wr = [] := by rw [hC.cert.1, h.wrs]; rfl

theorem start (h : C.Plain) : C.row.start = Open.openSt C.pO C.pslot.toList C.cert := by
  rw [h.pslot, h.pO]; rfl

theorem head (h : C.Plain) : C.row.head = C.hd := by
  unfold SiteRow.head SiteC.hd
  rw [h.start]; rfl

theorem fin (h : C.Plain) : C.row.fin = C.fins := by
  unfold SiteRow.fin SiteC.fins
  rw [h.head, h.wrs]; rfl

theorem known (h : C.Plain) : C.known = C.lits := by
  unfold SiteC.known
  rw [h.kn]; rfl

/-- The site's checks are the row's. -/
theorem kit (h : C.Plain) (hC : C.Ok) : C.row.KitSlotsOk = true := by
  have hfin := hC.fin
  unfold SiteC.finOk at hfin
  simp only [Bool.and_eq_true, beq_iff_eq] at hfin
  obtain ⟨⟨⟨⟨hc, hp⟩, -⟩, hfl⟩, -⟩ := hfin
  have cal : ∀ {r : Reg64}, SiteC.isCallee r = true → calleeB r = true := fun {r} hr ↦ by cases r <;> first | rfl | exact absurd hr (by decide)
  have h1 : C.row.ret = C.row.C.call + 1 := hC.cert.2.1.symm
  have h2 : C.row.C.rd = [] := h.rd
  have h3 : C.row.C.wr = [] := h.wr hC
  have h4 : Open.check C.row.C C.row.fin C.row.code C.row.head C.row.M C.row.o C.row.start = true := by
    rw [h.fin, h.head, h.start]; exact hC.opn
  have h5 : C.row.fin.fixed C.row.C = true := by rw [h.fin]; exact hC.fixed
  have h6 : C.row.fin.regs.lookup C.row.pR = some (.var 1) := by rw [h.fin]; exact hp
  have h7 : Quiet.check C.row.pR C.row.offs C.row.wait C.row.n (Quiet.start C.row.kn) = true := by
    have := hC.chk
    rwa [h.known] at this
  unfold SiteRow.KitSlotsOk
  simp only [Bool.and_eq_true, beq_iff_eq, List.isEmpty_iff, decide_eq_true_eq, List.all_eq_true]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, rfl⟩, h2⟩, h3⟩, h4⟩, h5⟩, cal hc⟩, h6⟩, fun r _ ↦ ?_⟩, h7⟩
  split
  · rename_i v hv
    have := List.all_eq_true.1 hfl _ (lookup_mem hv)
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨cal this.1, by rw [h.fin]; exact this.2⟩
  · rfl

section
variable [Host] {k S T Sd : Nat} {pool wp F : BitVec 64} {thr : Nat → BitVec 64} {o : MachineData}

/-- The row's view of `drain`'s call is the site's. -/
theorem view (h : C.Plain) : C.row.view k Sd T pool wp F thr o = callView C k pool wp F T Sd thr o := by
  have e : C.row.ctx Sd T pool wp F thr o = openCtx C pool wp F T Sd thr o := by
    unfold SiteRow.ctx openCtx
    congr 1
    funext c
    rw [h.rd, h.pslot]
    rfl
  unfold SiteRow.view callView
  rw [e, h.fin]
  rfl

end

end SiteC.Plain

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec 64} {sc : Scratches} {mE : MachineData}
  {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {s : MachineData} {o : MachineState} {job : Job} {J Wr : BitVec 64 → Prop} {JobAt : DataMem → Prop}

/-- **The function's half of a site's state at its opening**, from the site's sequential proof up to there (`at_open`, `at_call`). `JobAt` is what the job asks of memory; it
speaks of the job's bytes only (`hjob`). -/
theorem siteAtOpen (h : C.Plain) (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs) (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o)
    (A : AtCall C k rt S T pool wp cell sc mE F Sd l σ job J Wr s o (callView C k pool wp F T Sd σ.thr o.data)) (hbud : rt.budget ≤ Sd + drainFrame)
    (hjob : ∀ d : DataMem, (∀ q, J q → d.get? q = s.dmem.get? q) → JobAt d) :
    SiteAtOpen C.row k rt Sd T cell pool F job JobAt o (C.row.view k Sd T pool wp F σ.thr o.data) where
  pc := O.pub.pc
  rsp := O.pub.rsp
  pool := by have := O.pub.pR; rwa [h.pO] at this
  df := O.pub.df
  room := P.low
  budget := hbud
  tasks := A.room
  pre := by rw [h.view]; exact A.pre
  stk := A.stk
  top := A.top
  jobAt := by rw [h.view]; exact hjob _ A.jview

/-- **The pool's half**, where the site runs alone. -/
theorem poolAtOpen (h : C.Plain) (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o)
    (A : AtCall C k rt S T pool wp cell sc mE F Sd l σ job J Wr s o (callView C k pool wp F T Sd σ.thr o.data)) (hW : ∀ q, Wr q → J q) :
    PoolAtOpen rt Sd T sc.tbs sc.off cell σ l pool wp job J Wr o (C.row.view k Sd T pool wp F σ.thr o.data) := by
  rw [h.view]
  exact
    { shut := O.shut
      exited := O.pub.exited
      rtO := O.rt
      live := A.live
      array := ⟨O.workers, O.len⟩
      poolN := A.poolN
      cellEq := A.cellEq
      cells := A.cells
      rtAt := A.rtAt
      tls := A.tls
      loc := fun q hq ↦ ⟨A.loc q hq, (A.loc q hq).2.1⟩
      there := A.there
      bar := fun slot hn stk mem ↦ A.bar (slot := slot) (priv := fun _ ↦ False) (fun q hq ↦ (hq.elim (hn q) id).elim) AtStop stk mem
      bytes := fun slot hn stk mem ↦ ⟨fun q hq ↦ by
        exact A.bytes (slot := slot) (priv := fun _ ↦ False) (fun _ _ ↦ id) AtStop stk mem q hq, fun q hq ↦ A.free (slot := slot) (priv := fun _ ↦ False) (fun q hx ↦ (hn q hx).elim) AtStop stk mem q (hW q hq) hq⟩ }

/-- **The site's own slots**, which its wait reads, stay as they are: what the form asks of a site with such slots besides its two halves. -/
theorem siteSlots (h : C.Plain) (A : AtCall C k rt S T pool wp cell sc mE F Sd l σ job J Wr s o (callView C k pool wp F T Sd σ.thr o.data))
    (Stp : MachineState → Prop) (stk : Nat → BitVec 64) (mem : DataMem) :
    (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 (C.row.view k Sd T pool wp F σ.thr o.data) (C.row.waitCtx pool (C.row.view k Sd T pool wp F σ.thr o.data)).Slot
      (fun _ ↦ False) Stp stk mem).SlotsOk := by
  rw [h.view]
  exact A.slots (slot := (waitCtx C pool (callView C k pool wp F T Sd σ.thr o.data)).Slot) (priv := fun _ ↦ False) (fun q hq ↦ A.own q (hq.imp_right False.elim)) Stp stk mem

/-- **The site's dispatch is a function of the two halves**, whoever gives the pool's: from the site's checks alone. -/
theorem site_dispatch (h : C.Plain) (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) (hF : F.toNat + C.N ≤ 2 ^ 64) {Stp : MachineState → Prop} (hStp : StopsOk Stp)
    {tbs : Nat → BitVec 64} {off : Nat} {lines : Nat → BitVec 64 × Nat} {Z : BitVec 64 → Prop}
    (hsl : ∀ stk mem, (dispOf rt Sd T tbs off job cell σ lines 0 (C.row.view k Sd T pool wp F σ.thr o.data) (C.row.waitCtx pool (C.row.view k Sd T pool wp F σ.thr o.data)).Slot
      (fun _ ↦ False) Stp stk mem).SlotsOk)
    (hA : PoolAtOpen rt Sd T tbs off cell σ lines pool wp job J Z o (C.row.view k Sd T pool wp F σ.thr o.data))
    (hS : SiteAtOpen C.row k rt Sd T cell pool F job JobAt o (C.row.view k Sd T pool wp F σ.thr o.data)) :
    DispatchAt rt Sd T tbs off job cell σ lines wp o (C.row.view k Sd T pool wp F σ.thr o.data) (C.row.waitCtx pool (C.row.view k Sd T pool wp F σ.thr o.data)).Slot (fun _ ↦ False)
      (Host.addrOf (k + C.row.out)) (C.row.JO k Sd T pool wp F σ.thr o.data)
      (Quiet.Inv (C.row.waitCtx pool (C.row.view k Sd T pool wp F σ.thr o.data)) (k + C.row.ret) C.row.table) Stp :=
  Open.dispatchAt_slots hStp (h.kit hC) hp (fun x hx ↦ by have := hC.slots x hx; omega) hsl hA hS

end

end ProverAsm.Runtime.X64.DispSite

/-! ## A site of `DispKit` -/

namespace ProverX64V3Clmul.DispKit.SiteCert

open NativeRustcX64 hiding rcAddr
open NativeRustcX64.Sym ProverAsm.Runtime ProverAsm.Threads.Pool

/-- **The site's row.** Its kit checks are `(C.row code).KitOk = true := by decide +kernel`, for each site. -/
def row (C : SiteCert) (code : List Directive) : SiteRow where
  code := code
  o := C.opn
  pR := C.pR
  ret := C.ret
  n := C.over
  offs := []
  kn := C.kn
  C := C.cert
  ps := []
  M := C.fuel

section
variable [Host] {C : SiteCert} {code : List Directive} {k : Nat} {c : DispCtx} {K : DispSite} {lines : Nat → BitVec 64 × Nat} {σc : RtState} {d0 : MachineData} {n Sd : Nat}
  {o : MachineState} {JobAt : DataMem → Prop} {J Z : BitVec 64 → Prop}

/-- The row's view of `drain`'s call is the site's. -/
theorem row_view {thr : Nat → BitVec 64} {o : MachineData} : (C.row code).view k Sd c.X.T c.X.p c.X.wp (c.base + 16#64) thr o = C.view code k c Sd thr o := rfl

/-- **The function's half of a site's state at its opening**, from the lock's walk to there (`open_stepK`) and `facts`. -/
theorem siteAtOpen (hI : HeadInv K c σc lines d0) (hSd : Sd + drainFrame + 8 ≤ c.S) (hbud : c.rt.budget ≤ Sd + drainFrame) (hcore : AtCore K k c C.pR C.opn n d0 o)
    (hn : CounterRoom c.X.T n 0) (hw0 : c.X.w0 = 0) (OF : OpenFacts K c σc lines n Sd d0 o.data (C.view code k c Sd σc.thr o.data))
    (hjob : JobAt (C.view code k c Sd σc.thr o.data).dmem) :
    SiteAtOpen (C.row code) k c.rt Sd c.X.T c.X.cell c.X.p (c.base + 16#64) (K.job c n) JobAt o (C.view code k c Sd σc.thr o.data) where
  pc := hcore.pc
  rsp := hcore.rsp
  pool := hcore.pool
  df := hcore.df
  room := by
    have hf := hI.fr
    have := hf.lo; have := hf.top; have := hf.f24; have := hf.S8
    rw [show (c.base + 16#64).toNat = c.base.toNat + 16 from toNat_add_ofNat _ _ (by omega)]
    omega
  budget := hbud
  tasks := hn
  pre := by have := OF.pre; rwa [hw0] at this
  stk := OF.stk
  top := OF.top
  jobAt := hjob

/-- **The pool's half**, where the site runs alone. `hJ` is each byte's `JobByte` (`JobByte.off`, `JobByte.fixed`). -/
theorem poolAtOpen (hI : HeadInv K c σc lines d0) (hT : 2 ≤ c.X.T)
    (hshut : ∃ v, entryClosed ≤ v ∧ WordAt o.data.dmem (c.X.p + BitVec.ofNat 64 poolEntry) 8 v) (hcellE : c.X.cell = c.X.tbs 0 + addrOf workerIdDtpoffLabel)
    (hcells : CellsGot c.X.T c.X.tbs c.X.off) (OF : OpenFacts K c σc lines n Sd d0 o.data (C.view code k c Sd σc.thr o.data))
    (hJ : ∀ slot, (∀ q, ¬ slot q) → ∀ stk mem, JobBytes J Z (dispOf c.rt Sd c.X.T c.X.tbs c.X.off (K.job c n) c.X.cell σc lines 0 (C.view code k c Sd σc.thr o.data) slot
      (fun _ ↦ False) AtStop stk mem)) :
    PoolAtOpen c.rt Sd c.X.T c.X.tbs c.X.off c.X.cell σc lines c.X.p c.X.wp (K.job c n) J Z o (C.view code k c Sd σc.thr o.data) where
  shut := hshut
  exited := OF.memO.exited
  rtO := OF.rtO
  live := OF.live
  array := OF.array
  poolN := ⟨(ProverX64V3Clmul.Runtime.PoolAt.bytes (hI.pool hT).pool).2, (ProverX64V3Clmul.Runtime.PoolAt.array (hI.pool hT).pool).2, (hI.pool hT).workers⟩
  cellEq := hcellE
  cells := hcells
  rtAt := OF.rtV
  tls := OF.tls
  loc := OF.loc
  there := OF.there
  bar := fun slot hs stk mem ↦ OF.bar slot hs AtStop stk mem
  bytes := hJ

end

end ProverX64V3Clmul.DispKit.SiteCert

#guard_axioms ProverAsm.Runtime.X64.DispSite.siteAtOpen
#guard_axioms ProverAsm.Runtime.X64.DispSite.poolAtOpen
#guard_axioms ProverAsm.Runtime.X64.DispSite.siteSlots
#guard_axioms ProverAsm.Runtime.X64.DispSite.site_dispatch
#guard_axioms ProverX64V3Clmul.DispKit.SiteCert.siteAtOpen
#guard_axioms ProverX64V3Clmul.DispKit.SiteCert.poolAtOpen
