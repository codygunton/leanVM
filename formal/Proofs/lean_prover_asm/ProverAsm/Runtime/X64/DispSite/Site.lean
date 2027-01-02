module

public import ProverAsm.Runtime.X64.DispSite.Open
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot

/-!
# A pool's dispatch inlined in a function: from the opening to the end of the wait (x86-64)

`JobTo`: what a job must say at a site: its environment, vtable and tasks, the bytes `J` that its claims use
(`JobByte`), the bytes `Wr` that they
write, that its claims run under the pool's contract to `JobEnd` (`run`), with any end `End` of the job's own.
`AtCall`, `at_call`: the sequential half of the dispatch, for any job (`JobSt`): the state at the store that opens the dispatch and at the sequential view of `drain`'s call.
`disp_run`: from that store to the locks' release, or to a stop.
-/

namespace ProverAsm.Runtime.X64.DispSite

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverX64V3Clmul.Runtime
open ProverX64V3Clmul.Trace.Append.Body (slotsOk_since)

@[expose] public section

/-- **A byte that a job's claims may use** at `d`: data memory, none of the pool's, the runtime's or the workers'
scratches', and not on the stack
below the frame at `F`. -/
structure JobByte [Kraken.Labels] (C : SiteC) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (mE : MachineData)
    (F : BitVec 64) (Sd : Nat) (l : Nat → BitVec 64 × Nat) (σ : RtState) (d : MachineData) (q : BitVec 64) : Prop where
  mapped : (d.dmem.get? q).isSome
  pool : ¬ PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q
  off : OffRt σ T sc.tbs sc.off l q
  stack : ¬ (F.toNat - (Sd + drainFrame + 8) ≤ q.toNat ∧ q.toNat < F.toNat)
  frW : ¬ FrW C F q

/-- What a dispatch changes, but what its claims write: the bytes below the frame, the counts, what the workers' starts
leave, the runtime's memory. -/
def Hole [Kraken.Labels] (Sd T : Nat) (σ : RtState) (l : Nat → BitVec 64 × Nat) (Free : BitVec 64 → Prop)
    (m : MachineData) (q : BitVec 64) : Prop :=
  scratch m (Sd + drainFrame) q ∨ (InRange (reg m .rdi + BitVec.ofNat 64 poolCounter) 8 q ∨ Counts
      (reg m .rdi) q) ∨ Free q ∨ RtMem σ T l m.dmem q

/-- **What a job leaves**, from the view `m` of `drain`'s call to the memory `d` at the end of the wait: the runtime's
step, no new hole, what is not the
runtime's still mapped, each byte that no part of the dispatch and no claim (`Wr`) writes as in the view; and the job's
own end `End`. -/
structure JobEnd [Kraken.Labels] (rt : Runtime) (T : Nat) (wp : BitVec 64) (sc : Scratches) (Sd : Nat)
    (l : Nat → BitVec 64 × Nat) (σ : RtState)
    (Wr : BitVec 64 → Prop) (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop) (m : MachineData)
        (d : DataMem) (σ1 : RtState)
    (l1 : Nat → BitVec 64 × Nat) : Prop where
  step : RtStep rt T sc.tbs sc.off σ l σ1 l1 m { m with dmem := d }
  hole : HoleKept m { m with dmem := d }
  kept : KeptOff (RtMem σ T l m.dmem) m.dmem d
  loc : ∀ q, ¬ Hole Sd T σ l (LateFree σ wp T sc.tbs) m q → ¬ Wr q → d.get? q = m.dmem.get? q
  val : End m d σ1 l1

/-- **What a job says of itself at a site**, from the state `s` before the publication, for `Sd` bytes of stack a claim: its environment, vtable and tasks, the bytes `J` that its claims
use and the bytes `Wr` that they write. -/
structure JobSt [Kraken.Labels] (C : SiteC) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (mE : MachineData) (F : BitVec 64) (Sd : Nat)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (job : Job) (J Wr : BitVec 64 → Prop) (s : MachineData) : Prop where
  data : job.data = F + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  /-- The vtable's entry is the job's. -/
  entry : VtableSlotAt mE.dmem (addrOf C.vt) vtableCall job.entry
  tasks : job.tasks = (C.tkVal s F).toNat
  small : job.tasks < 2 ^ 62
  byte : ∀ q, J q → JobByte C σ0 T pool wp cell sc mE F Sd l σ s q
  wr : ∀ q, Wr q → ¬ scratchRet mE S q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q ∧ ¬ ReadOnly cell C.vt q

/-- **A job at a site**, from the state `s` before the publication, for `Sd` bytes of stack a claim, to an end as `End`
says. -/
structure JobTo [Host] (C : SiteC) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (mE : MachineData)
    (F : BitVec 64) (Sd : Nat) (l : Nat → BitVec 64 × Nat) (σ : RtState) (job : Job) (J : BitVec 64 → Prop)
    (R W : Claim → BitVec 64 → Prop) (End : MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop)
        (Wr : BitVec 64 → Prop)
    (stop : MachineState → Prop) (s : MachineData) : Prop extends JobSt C S σ0 T pool wp cell sc mE F Sd l σ job J Wr s where
  reads : ∀ c q, ClaimOf T job.tasks c → R c q → J q ∨ CallGot q
  writes : ∀ c q, ClaimOf T job.tasks c → W c q → J q ∧ Wr q
  run : ∀ {o : MachineState} {m : MachineData} {slot : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop},
    DispatchAt rt Sd T sc.tbs sc.off job cell σ l wp o m slot (PrivW C F) out J₀ I stop → (∀ q,
        J q → m.dmem.get? q = s.dmem.get? q) →
    (∀ q, (m.dmem.get? q).isSome = (s.dmem.get? q).isSome) →
    (∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot (PrivW C F) stop stk mem) J R W) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' l', JobEnd rt T wp sc Sd l σ Wr End m st.data.dmem σ' l') ∧
      Woken T wp σ.thr m.dmem st.data.dmem ∧ (WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs st.data.dmem)) o


/-- The site at the opening `o`, for the check of the window. -/
def openCtx [Kraken.Labels] (C : SiteC) (pool wp F : BitVec 64) (T Sd : Nat) (thr : Nat → BitVec 64)
    (o : MachineData) : Open.Ctx where
  p := pool
  wp := wp
  F := F
  T := T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun c ↦ if c ∈ C.cert.rd ++ C.pslot.toList then BitVec.ofNat 64 (wordOf o.dmem (F + BitVec.ofNat 64 c) 8) else 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem pool 8)
  thr := thr
  C := C.cert
  m := o

/-- **The sequential view of `drain`'s call** from the opening `o`. -/
def callView [Host] (C : SiteC) (k : Nat) (pool wp F : BitVec 64) (T Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) : MachineData :=
  (openCtx C pool wp F T Sd thr o).view C.fins (Host.addrOf (k + C.ret)) o

/-- The site's states between the opening and the call. -/
def openStates [Host] (C : SiteC) (k : Nat) (pool wp F : BitVec 64) (T Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) (st : MachineState) : Prop :=
  ∃ r, Open.Pos ((openCtx C pool wp F T Sd thr o).seen C.fins (Host.addrOf (k + C.ret)) o) C.fins C.code k C.hd 60 r st

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (C : SiteC) (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, C.pR, C.slots⟩

/-- **The sequential half of a dispatch**: what the publication leaves at the opening `o` and at the view `m` of `drain`'s call, for any job (`JobSt`); what the claims do is not said here.
`site` to `slots` hold for any slots that are in the function's frame. -/
structure AtCall [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S T : Nat) (pool wp cell : BitVec 64) (sc : Scratches) (mE : MachineData) (F : BitVec 64) (Sd : Nat)
    (l : Nat → BitVec 64 × Nat) (σ : RtState) (job : Job) (J Wr : BitVec 64 → Prop) (s : MachineData) (o : MachineState) (m : MachineData) : Prop where
  rspm : rspOf m = F - 8#64
  rdim : reg m .rdi = pool
  ret : retOf m = Host.addrOf (k + C.ret)
  /-- The callee-saved registers, as the window's check says. -/
  regs : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → C.fins.regs.lookup r = some v → reg m r = v.eval ((openCtx C pool wp F T Sd σ.thr o.data).E 0 1#64)
  kept : Kept o.data.dmem m.dmem
  mapO : ∀ q, (m.dmem.get? q).isSome = (o.data.dmem.get? q).isSome
  map : ∀ q, (m.dmem.get? q).isSome = (s.dmem.get? q).isSome
  view : SameOutside o.data.dmem m.dmem fun q ↦ InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q ∨ PrivW C F q
  jview : ∀ q, J q → m.dmem.get? q = s.dmem.get? q
  /-- The view's generation is the one at the opening, one higher. -/
  gen : WordAt m.dmem pool 8 ((wordOf o.data.dmem pool 8 + 1) % 2 ^ 64)
  entry : WordAt m.dmem (pool + BitVec.ofNat 64 poolEntry) 8 0
  exited : WordAt m.dmem (pool + BitVec.ofNat 64 poolExited) 8 0
  pre : DrainPre Sd T job cell 0 0 m
  room : CounterRoom T job.tasks 0
  rtAt : RtAt rt σ m.dmem
  tls : TlsScratch σ T sc.tbs sc.off l m.dmem
  cellEq : cell = sc.tbs 0 + addrOf workerIdDtpoffLabel
  cells : CellsGot T sc.tbs sc.off
  loc : ∀ q, scratchRet m (Sd + drainFrame) q → OffRt σ T sc.tbs sc.off l q
  there : PoolThere Sd T sc.tbs sc.off cell σ l job wp m
  live : PoolLive σ pool wp T o.data.dmem
  poolN : NoWrap pool poolBytes ∧ NoWrap wp (workerBytes * T) ∧ Apart pool poolBytes wp (workerBytes * T)
  align : pool.toNat % 128 = 0
  /-- The stack of `drain` and of the claims, and the word at the frame's start. -/
  stk : ∀ q, InRange (F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q → (o.data.dmem.get? q).isSome
  top : ∀ q, InRange F 8 q → (o.data.dmem.get? q).isSome
  ctx : (openCtx C pool wp F T Sd σ.thr o.data).Ok
  mem : Open.Mem (openCtx C pool wp F T Sd σ.thr o.data) o.data.dmem
  sat : Open.Sat (openCtx C pool wp F T Sd σ.thr o.data) 0 1#64 (Open.openSt C.pO C.pslot.toList C.cert) o.data
  /-- The site's own slots are in the function's frame, above `drain`'s stack. -/
  own : ∀ q, (waitCtx C pool m).Slot q ∨ PrivW C F q → scratchRet mE S q ∧ F.toNat ≤ q.toNat
  site : ∀ {slot priv : BitVec 64 → Prop}, (∀ q, slot q ∨ priv q → scratchRet mE S q ∧ F.toNat ≤ q.toNat) → SiteOn mE m S Sd pool slot priv
  bar : ∀ {slot priv : BitVec 64 → Prop}, (∀ q, slot q ∨ priv q → scratchRet mE S q ∧ F.toNat ≤ q.toNat) → ∀ stop stk mem,
    BarFix (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop stk mem)
  slots : ∀ {slot priv : BitVec 64 → Prop}, (∀ q, slot q ∨ priv q → scratchRet mE S q ∧ F.toNat ≤ q.toNat) → ∀ stop stk mem,
    (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop stk mem).SlotsOk
  /-- The job's bytes are none of the dispatch's. -/
  bytes : ∀ {slot priv : BitVec 64 → Prop}, (∀ q, J q → ¬ priv q) → ∀ stop stk mem, ∀ q, J q →
    ¬ scratch m (Sd + drainFrame) q ∧ ¬ (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop stk mem).Id q ∧
      ¬ (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop stk mem).Barred q ∧ OffRt σ T sc.tbs sc.off l q
  /-- The bytes that the claims write are none that the pool fixes. -/
  free : ∀ {slot priv : BitVec 64 → Prop}, (∀ q, slot q → scratchRet mE S q) → ∀ stop stk mem, ∀ q, J q → Wr q →
    ¬ (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot priv stop stk mem).Fixed q

/-- **At the end of the wait**, from the state `s` before the publication and `o` at the opening, with the view `m` of
`drain`'s call. -/
structure WaitEnd [Host] (C : SiteC) (k : Nat) (rt : Runtime) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (F : BitVec 64) (l : Nat → BitVec 64 × Nat)
    (σ : RtState) (Sd : Nat) (J : BitVec 64 → Prop) (End : MachineData → DataMem → RtState →
        (Nat → BitVec 64 × Nat) → Prop) (Wr : BitVec 64 → Prop) (s : MachineData) (d : DataMem) (m : MachineData)
    (st : MachineState) : Prop where
  rspm : rspOf m = F - 8#64
  ret : retOf m = Host.addrOf (k + C.ret)
  /-- The view's generation is the one at the opening, one higher. -/
  gen : WordAt m.dmem pool 8 ((wordOf d pool 8 + 1) % 2 ^ 64)
  rdim : reg m .rdi = pool
  map : ∀ q, (m.dmem.get? q).isSome = (d.get? q).isSome
  view : SameOutside d m.dmem fun q ↦ InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange
      (pool + BitVec.ofNat 64 256) 8 q ∨ PrivW C F q
  /-- The registers that the window stores. -/
  wins : ∀ p ∈ C.wrs, WordAt m.dmem (F + BitVec.ofNat 64 p.1) 8 (C.winV pool s p.2).toNat
  jview : ∀ q, J q → m.dmem.get? q = s.dmem.get? q
  pc : st.pc = Host.addrOf (k + (C.ret + C.out))
  rsp : rspOf st.data = F
  pR : reg st.data C.pR = pool
  lk : ∀ r ∈ C.lk.toList ++ C.lkW, reg st.data r = pool + BitVec.ofNat 64 536
  kept : ∀ r, (r, RV.kept) ∈ C.regs → reg st.data r = reg s r
  waits : ∀ r j, (r, RV.wait j) ∈ C.regs ∨ (∃ o, (r, RV.wsav o j) ∈ C.regs) → reg st.data r = BitVec.ofNat 64 (wordOf m.dmem (F + BitVec.ofNat 64
      (C.slots.getD j 0)) 8)
  vias : ∀ p ∈ C.vias, reg st.data p.2 = reg s p.1
  df : st.data.df = false
  waited : ∃ j, Waited pool j st.data.dmem
  ends : ∃ σ1 l1, JobEnd rt T wp sc Sd l σ Wr End m st.data.dmem σ1 l1
  woken : Woken T wp σ.thr m.dmem st.data.dmem
  ids : WorkerIdsSet T wp sc.tbs m.dmem → WorkerIdsSet T wp sc.tbs st.data.dmem

end

public section

theorem lookup_mem {r : Reg64} {n : Nat} : ∀ {kn : List (Reg64 × Nat)}, kn.lookup r = some n → (r, n) ∈ kn
  | (r', n') :: kn, h => by
    rw [List.lookup_cons] at h
    by_cases e : (r == r') = true
    · rw [e] at h
      cases h
      have e : r = r' := by cases r <;> cases r' <;> first | rfl | cases e
      rw [e]
      exact List.mem_cons_self
    · rw [Bool.not_eq_true] at e
      rw [e] at h
      exact List.mem_cons_of_mem _ (lookup_mem h)

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S Sd : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell F : BitVec
    64} {sc : Scratches}
  {mE : MachineData} {rs : List (BitVec 64 × Nat)} {l : Nat → BitVec 64 × Nat} {s : MachineData} {o : MachineState}

/-- **At the locks' release**: the wait over, the registers as the site keeps them. -/
theorem wait_out (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) {m : MachineData} {st : MachineState} (h : Quiet.Inv
    (waitCtx C pool m) (k + C.ret) C.table st)
    (hpc : st.pc = Host.addrOf (k + C.ret + C.out)) :
    (∀ r ∈ C.lkW, reg st.data r = reg m C.pR + BitVec.ofNat 64 536) ∧ rspOf st.data = rspOf m + 8#64 ∧ (∀ r, r ≠ .rsp → r = C.pR ∨ r ∈ C.lk.toList ++ C.keptE ++ C.vias.map (·.2) → reg st.data r = reg m r)
        ∧ st.data.df = false ∧
      ∀ r j, (r, RV.wait j) ∈ C.regs ∨ (∃ o, (r, RV.wsav o j) ∈ C.regs) → reg st.data r = BitVec.ofNat 64 (wordOf m.dmem (rspOf m + 8#64 + BitVec.ofNat 64
          (C.slots.getD j 0)) 8) := by
  have hall := List.all_eq_true.mp hC.wait
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := C.out) (Quiet.Frag.of_placed hp C.ret (C.out + 1)) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hC.last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy ↦ hs.regs y (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp
      (Bool.and_eq_true_iff.mp h).2 y hy)))
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx C pool m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx C pool m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨fun r hr ↦ ?_, ?_, fun r hne hr ↦ ?_, hs.df, fun r j hr ↦ ?_⟩
  · have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx C pool m) C.pR + BitVec.ofNat 64 536 := hreg (r, .ini C.pR 536)
      (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_right _ (List.mem_map_of_mem hr)))))
    rw [Quiet.Ctx.ini, ite_eq_right hC.cert.2.2.1] at h
    exact h
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx C pool m) .rsp + BitVec.ofNat 64 0 := hreg (.rsp,
      .ini .rsp 0) List.mem_cons_self
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h
  · refine hini hne (hreg (r, .ini r 0) ?_)
    rcases hr with rfl | hr
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun r ↦
        (r, Quiet.AV.ini r 0)) hr)))
  · obtain ⟨c, hc, h⟩ := hreg (r, .slot j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_filterMap.2 (hr.elim (fun hr ↦ ⟨(r, .wait j), hr, rfl⟩) fun ⟨o, hr⟩ ↦ ⟨(r, .wsav o j), hr, rfl⟩))))))
    have hc : C.slots[j]? = some c := hc
    rw [List.getD_eq_getElem?_getD, hc]
    exact h

section
variable {rt₀ : Runtime} {S' c0 : Nat} {tbs : Nat → BitVec 64} {off : Nat} {job : Job} {σ : RtState} {md : MachineData}
  {slot priv : BitVec 64 → Prop} {stop : MachineState → Prop} {stk : Nat → BitVec 64} {mem : DataMem}

omit [Host] in
/-- The pool's facts at a dispatch say nothing of the runtime's invariant. -/
theorem barFix_rt [Kraken.Labels] (h : BarFix (dispOf rt₀ S' T tbs off job cell σ l c0 md slot priv stop stk mem)) :
    BarFix (dispOf rt S' T tbs off job cell σ l c0 md slot priv stop stk mem) := ⟨h.bar, h.fix, h.got⟩

omit [Host] in
theorem slotsOk_rt [Kraken.Labels]
    (h : (dispOf rt₀ S' T tbs off job cell σ l c0 md slot priv stop stk mem).SlotsOk) :
    (dispOf rt S' T tbs off job cell σ l c0 md slot priv stop stk mem).SlotsOk := h

end

omit [Host] in
/-- The register `r`'s variable at the opening. -/
theorem regVar_eval [Kraken.Labels] {thr : Nat → BitVec 64} {d : MachineData} (r : Reg64) : (Sym.var (SiteC.regVar r)).eval ((openCtx C pool wp F T Sd thr d).E 0 1#64) = reg d r := by
  cases r <;> rfl

/-- **The sequential half**, from the opening. -/
theorem at_call (hC : C.Ok) (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o) {job : Job} {J Wr : BitVec 64 → Prop}
    (hJ : JobSt C S σ0 T pool wp cell sc mE F Sd l σ job J Wr s) :
    AtCall C k rt S T pool wp cell sc mE F Sd l σ job J Wr s o (callView C k pool wp F T Sd σ.thr o.data) := by
  have hT := P.two
  obtain ⟨rt₀, E⟩ := P.entry
  have hF := P.top
  have hSd := P.low
  have h16 := P.align
  have L := O.since
  have hd128 : drainFrame = 128 := rfl
  have hlv := P.live
  have PF := since_facts hT E L hlv
  have PP := E.ready.1.2.1 hT
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (O.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (O.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  have hstk := fun q hq ↦ P.stk_byte (q := q) L hq
  have hpb := fun q hq ↦ P.pool_byte (q := q) L hq
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := P.pool_in
  have np : ∀ {q}, ReadOnly cell C.vt q → ¬ InRange pool poolBytes q := fun hq hx ↦ P.ro_pool hq ⟨hT, .inl hx⟩
  have ns : ∀ {q}, ReadOnly cell C.vt q → ¬ scratchRet mE S q := fun {q} hq ↦ P.ro_stk hq
  -- The view of `drain`'s call.
  let KO := openCtx C pool wp (F) T Sd σ.thr o.data
  have wr_of : ∀ {c}, c ∈ KO.C.wr → ∃ x ∈ C.wrs, x.1 = c := fun {c} hc ↦ by
    have hc : c ∈ C.cert.wr := hc
    rw [hC.cert.1] at hc
    obtain ⟨x, hx, e⟩ := List.mem_map.1 hc
    exact ⟨x, hx, e⟩
  have wr_sl : ∀ {c}, c ∈ KO.C.wr → c + 8 ≤ C.N ∧ ∀ o ∈ C.slots, c + 8 ≤ o ∨ o + 8 ≤ c := fun {c} hc ↦ by
    obtain ⟨x, hx, rfl⟩ := wr_of hc
    exact ⟨(hC.frW _ (hC.cert.2.2.2.1 x hx)).1, fun o ho ↦ hC.cert.2.2.2.2.2.2 o (List.mem_append_right _ ho) x hx⟩
  have own_N : ∀ {c}, c ∈ KO.C.own → c + 8 ≤ C.N := fun {c} hc ↦
    (List.mem_append.1 hc).elim (fun h ↦ hC.slots c (hC.rd.1.1 c h)) fun h ↦ (wr_sl h).1
  obtain ⟨m, hm⟩ : ∃ m, m = KO.view C.fins (Host.addrOf (k + C.ret)) o.data := ⟨_, rfl⟩
  have hvr := Open.viewRegs_get (K := KO) (fin := C.fins) o.data.regs
  have hrspm : rspOf m = F - 8#64 := by rw [hm]; exact hvr.2.1
  have hrdi : reg m .rdi = pool := by rw [hm]; exact hvr.1
  have hret1 : retOf m = Host.addrOf (k + C.ret) := by rw [hm]; exact Open.view_ret
  rw [show callView C k pool wp F T Sd σ.thr o.data = m from hm.symm]
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → C.fins.regs.lookup r = some v → reg m r = v.eval
      (KO.E 0 1#64) := fun r v hr hv ↦ by
    rw [hm]
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hdfm : m.df = false := by rw [hm, Open.view_df]; exact O.pub.df
  have hk1 : Kept o.data.dmem m.dmem := fun q hq ↦ by rw [hm]; exact Open.view_kept hq
  have hF8 : (F - 8#64).toNat = F.toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have hW : SameOutside o.data.dmem m.dmem (fun q ↦ InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨
      InRange (pool + BitVec.ofNat 64 256) 8 q ∨ PrivW C F q) := fun q hq ↦ by
    rw [hm]
    refine Open.viewMem_off fun hs ↦ ?_
    rcases hs with ⟨_, ho, hi⟩ | hs | hs | hs
    · exact hq (.inr (.inr (.inr ⟨_, ho, hi⟩)))
    · exact hq (.inr (.inr (.inl hs)))
    · exact hq (.inr (.inl hs))
    · exact hq (.inl hs)
  have hrow : ∀ {q}, InRange (F - 8#64) 8 q → scratchRet mE S q ∧ F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat :=
    fun {q} hq ↦ by
      rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at hq
      exact ⟨P.stk q (by omega) (by omega), by omega⟩
  have hWp : ∀ {q}, InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q → InRange pool poolBytes q := fun {q}
      hq ↦ by
    rcases hq with hq | hq
    · exact Nat.lt_of_lt_of_le hq (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have hprv : ∀ {q}, PrivW C F q → scratchRet mE S q ∧ F.toNat ≤ q.toNat := fun hq ↦
    (P.frame (frW_frame hC (hq.frW hC))).imp_right (·.1)
  have hWo : ∀ q, (InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q ∨ PrivW C F q) →
      OffRt σ T sc.tbs sc.off l q := fun q hq ↦
    hq.elim (fun hq ↦ (hstk q (hrow hq).1).2) fun hq ↦ hq.elim (fun hq ↦ (hpb q (hpl (hWp (.inl hq)))).2.1) fun hq ↦
      hq.elim (fun hq ↦ (hpb q (hpl (hWp (.inr hq)))).2.1) fun hq ↦ (hstk q (hprv hq).1).2
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → ¬ (F.toNat - 8 ≤ q.toNat ∧ q.toNat < F.toNat) → ¬ PrivW C F q →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 h3 ↦ hW q fun hq ↦ hq.elim (fun hq ↦ h2 (hrow hq).2) fun hq ↦
        hq.elim (fun hq ↦ h1 (hWp (.inl hq))) fun hq ↦ hq.elim (fun hq ↦ h1 (hWp (.inr hq))) h3
  have hpw : ∀ {c w v : Nat}, 8 ≤ c → (c + w ≤ 256 ∨ 264 ≤ c) → c + w ≤ 640 → WordAt o.data.dmem
      (pool + BitVec.ofNat 64 c) w v →
      WordAt m.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 h3 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (pool + BitVec.ofNat 64 (c + i)).toNat = pool.toNat + (c + i) := toNat_add_ofNat _ _ (by omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 (c + i)) := inRange_ofLt (by unfold poolBytes; omega)
    refine hW _ fun hq ↦ ?_
    rcases hq with hq | hq | hq | hq
    · exact (hpb _ (hpl hin)).1 (hrow hq).1
    · rw [Sym.inRange_iff (by omega), e] at hq
      omega
    · rw [in_iff (by omega) (by decide), e] at hq
      omega
    · exact (hpb _ (hpl hin)).1 (hprv hq).1
  have hno : ∀ q, ReadOnly cell C.vt q → m.dmem.get? q = mE.dmem.get? q := fun q hq ↦
    (hkeep q (np hq) (fun hs ↦ ns hq (P.stk q (by omega) (by omega))) fun hs ↦ ns hq (hprv hs).1).trans (O.fixed q hq)
  have hJm : ∀ q, J q → m.dmem.get? q = s.dmem.get? q := fun q hq ↦ by
    have hb := hJ.byte q hq
    have hpq : ¬ InRange pool poolBytes q := fun hx ↦ hb.pool (hpl hx)
    exact (hkeep q hpq (fun hx ↦ hb.stack (by omega)) fun hx ↦ hb.frW (hx.frW hC)).trans (O.keep q hpq hb.frW)
  -- `drain`'s stack.
  have hsm : ∀ q, scratchRet m (Sd + drainFrame) q ↔ F.toNat - 8 -
      (Sd + 128) ≤ q.toNat ∧ q.toNat < F.toNat := fun q ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = F.toNat - 8 - (Sd + 128) := by
      rw [hrspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  have hsub : ∀ q, scratchRet m (Sd + drainFrame) q → scratchRet mE S q := fun q hq ↦ by
    rw [hsm] at hq
    exact P.stk q (by omega) (by omega)
  have hrspn : (rspOf m).toNat = F.toNat - 8 := by rw [hrspm, hF8]
  have hstkm : StackOk m (Sd + drainFrame) := ⟨by omega, by omega,
      fun i hi ↦ hk1 _ (hstk _ (hsub _ (show InRange _ _ _ from inRange_ofLt hi))).1⟩
  let K := waitCtx C pool m
  have hKsp : K.sp = F := by
    show rspOf m + 8#64 = _
    rw [hrspm, BitVec.sub_add_cancel]
  have hsN : ∀ {c}, c + 8 ≤ C.N → ∀ q, InRange (F + BitVec.ofNat 64 c) 8 q → scratchRet mE S q ∧ F.toNat ≤ q.toNat := fun {c}
      hc q hq ↦ by
    rw [in_iff (by omega) (by decide)] at hq
    exact ⟨P.stk q (by omega) (by omega), by omega⟩
  have hsl : ∀ c ∈ C.slots, ∀ q, InRange (F + BitVec.ofNat 64 c) 8 q → scratchRet mE S q ∧ F.toNat ≤ q.toNat := fun c hc ↦
    hsN (hC.slots c hc)
  have hKs : ∀ q, K.Slot q → scratchRet mE S q ∧ F.toNat ≤ q.toNat := fun q ⟨c, hc, hq⟩ ↦ by
    rw [hKsp] at hq
    exact hsl c hc q hq
  have hown : ∀ q, K.Slot q ∨ PrivW C F q → scratchRet mE S q ∧ F.toNat ≤ q.toNat := fun q hq ↦ hq.elim (hKs q) hprv
  have hon : ∀ {slot priv : BitVec 64 → Prop}, (∀ q, slot q ∨ priv q → scratchRet mE S q ∧ F.toNat ≤ q.toNat) → SiteOn mE m S Sd pool slot priv := fun h ↦
    ⟨hrdi, hstkm, hsub, fun q hq ↦ ⟨(h q hq).1, fun hs ↦ by
      have := (h q hq).2
      rw [hsm] at hs
      omega⟩⟩
  have hSO := hon hown
  have E' : EntryOk rt₀ S σ0 T pool wp cell sc rs job.vtable mE := by rw [hJ.vtable]; exact E
  have Lm : CallSince T pool wp rs σ0 sc.lines mE.dmem σ l m.dmem := L.trans (CallSince.write hk1 hanw (fun q hq ↦ by
    rcases hq with hq | hq
    · have e := hpw (c := poolWorkers) (w := 8) (by decide) (by decide) (by decide) O.workers
      have hb := O.workers
      have hin : (q - (pool + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
      have he := e.byte hin
      have hb' := hb.byte hin
      rw [BarFix.at_off] at he hb'
      rw [he, hb']
    · have hb : PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := .inl (.inl ⟨hT, .inr (.inl hq)⟩)
      refine hkeep q (fun hin ↦ ?_) (fun hs ↦ (hpb q hb).1 (P.stk q (by omega) (by omega))) fun hs ↦ (hpb q hb).1 (hprv hs).1
      exact Fragment.not_apart (show NoWrap pool poolBytes from hpnw) hanw hin hq PP.workers)
    fun q ⟨i, h0, hi, hx⟩ ↦ by
      -- a worker's `WORKER_ID`: late memory, off the pool, and a byte of the pool's threads, off the stack
      rw [L.threads.1, (E.ready.1.2.2.2.1 i hi).2.2.2.2.1] at hx
      have hb : PoolBytes σ0 T pool wp cell sc.tbs mE.dmem q := .inr (.inl ⟨i, hi, .inr hx⟩)
      exact hkeep q (E.ready.2.2.1 hT q (Or.inr ⟨i, h0, hi, hx⟩)).1 (fun hs ↦ (hpb q hb).1 (P.stk q (by omega) (by omega)))
        fun hs ↦ (hpb q hb).1 (hprv hs).1)
  -- `drain`'s precondition.
  have hda : (F + BitVec.ofNat 64 C.env).toNat = F.toNat + C.env := toNat_add_ofNat _ _ (by have := hC.env; omega)
  have hDP : DrainPre Sd T job cell 0 0 m := by
    refine ⟨hstkm, by rw [hrspn]; omega, ?_, by rw [hrdi]; exact hpnw,
        by rw [hrdi]; exact hpw (by decide) (by decide) (by decide) O.pub.counter, ?_, ?_,
      by omega, hdfm⟩
    · have ht : TopologyAt T mE.dmem := E.ready.1.1
      exact ProverX64V3Clmul.Runtime.TopologyAt.of_agree ht fun i hi ↦ hno _ (.inl (.inl (inRange_ofLt hi)))
    · rw [hrdi]
      refine ⟨fun h0 ↦ ?_, by rw [hJ.data]; exact hpw (by decide) (by decide) (by decide) O.pub.data,
        by rw [hJ.vtable]; exact hpw (by decide) (by decide) (by decide) O.pub.vtable,
        by rw [hJ.tasks]; exact hpw (by decide) (by decide) (by decide) O.pub.tasks, ?_⟩
      · rw [hJ.data] at h0
        have := congrArg BitVec.toNat h0
        rw [hda] at this
        have e0 : (0 : BitVec 64).toNat = 0 := rfl
        omega
      · rw [hJ.vtable]
        exact ⟨hJ.entry.1.of_agree fun i hi ↦ hno _ (.inr (.inr (.inl (inRange_ofLt hi)))), hJ.entry.2⟩
    · have hw : WordAt mE.dmem cell 8 0 := E.ready.1.2.2.1
      exact hw.of_agree fun i hi ↦ hno _ (.inl (.inr (.inr (inRange_ofLt hi))))
  have hrt1 : RtAt rt σ m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same O.rt hk1 hW (fun q hq ↦ (hWo q hq).1)
    fun x hx i hi hq ↦ (hWo _ hq).2.1 x hx i hi (BarFix.self _)
  have htls1 : TlsScratch σ T sc.tbs sc.off l m.dmem := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside O.tls
      hk1 hW
    fun i hi q hq hw ↦ (hWo q hw).2.2 i hi (.inl hq)
  have hthere : PoolThere Sd T sc.tbs sc.off cell σ l job wp m :=
    poolThere_of_since hT E' Lm hSO (fun q hq ↦ by
        rw [hJ.vtable] at hq
        exact ⟨fun hm ↦ P.vt q hq (.inl (.inl hm)), fun hl ↦ P.vt q hq (PF.late q hl).1⟩)
      hlv (hpw (by decide) (by decide) (by decide) O.workers) (hpw (by decide) (by decide) (by decide) O.len)
      fun q hq ↦ hno q (.inr (.inl hq))
  have hmo : ∀ q, (o.data.dmem.get? q).isSome = (s.dmem.get? q).isSome := fun q ↦ by
    by_cases h1 : InRange pool poolBytes q
    · rw [(hpb q (hpl h1)).2.2, (P.pool_byte P.since (hpl h1)).2.2]
    · by_cases h2 : FrW C F q
      · have h3 := (P.frame (frW_frame hC h2)).1
        rw [(hstk q h3).1, (P.stk_byte P.since h3).1]
      · rw [O.keep q h1 h2]
  -- The site at the opening.
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) O.rt hthere hrdi hrspm rfl rfl PP.workers (fun q hq ↦ (hstk q
      (hsub q hq)).2.2.1)
    (by show Sd + drainFrame + 8 ≤ F.toNat; omega)
    (fun c ho ↦ by have := own_N ho; show F.toNat + c + 8 ≤ _; omega)
    (fun c ho c' ho' hne ↦ by
      rcases List.mem_append.1 ho with ho | ho <;> rcases List.mem_append.1 ho' with ho' | ho'
      · exact hC.rd.2 c ho c' ho' hne
      · exact ((wr_sl ho').2 c (hC.rd.1.1 c ho)).symm
      · exact (wr_sl ho).2 c' (hC.rd.1.1 c' ho')
      · obtain ⟨x, hx, rfl⟩ := wr_of ho
        obtain ⟨y, hy, rfl⟩ := wr_of ho'
        exact hC.cert.2.2.2.2.1 x hx y hy hne) fun q ⟨c, ho, hq⟩ ↦ by
      obtain ⟨h1, h2⟩ := hsN (own_N ho) q hq
      have PM := since_facts hT E' Lm hlv
      exact ⟨fun hx ↦ (hpb q (PM.poolB q hx).1).1 h1, fun hx ↦ (hpb q (PF.late q (lateMem_same L.threads hx)).1).1 h1,
          (hstk q h1).2.2.1,
        fun hx ↦ by have := (hsm q).1 hx; omega⟩
  have hentry1 : WordAt m.dmem (pool + BitVec.ofNat 64 poolEntry) 8 0 := by
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hMem : Open.Mem KO o.data.dmem := Open.mem_of (K := KO) (htop := fun q hq ↦ by
      have hq : InRange (F + BitVec.ofNat 64 0) 8 q := by rw [BitVec.add_zero]; exact hq
      rw [in_iff (by omega) (by decide)] at hq
      have h8 := hC.pos
      exact (hstk q (P.stk q (by omega) (by omega))).1) O.rt PF.live rfl hTb O.workers O.len (fun q ⟨c, ho,
      hq⟩ ↦ (hstk q (hsN (own_N ho) q hq).1).1)
    fun q hq ↦ by
    have hq : InRange (F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
    refine (hstk q (hsub q ?_)).1
    unfold scratchRet
    rw [hrspm]
    exact hq
  have hgen : Open.Bytes o.data.dmem pool 8 KO.g0 := by
    have hw : WordAt o.data.dmem pool 8 (wordOf o.data.dmem pool 8) :=
      ⟨fun i hi ↦ (O.rt.2.1.2.2 _ PF.live.1).1 i (Nat.lt_of_lt_of_le hi (show 8 ≤ 640 by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt C.pO C.pslot.toList C.cert) o.data :=
    Open.sat_open (K := KO) (pR := C.pO) (ps := C.pslot.toList) hMem O.pub.rsp O.pub.pR rfl hgen (fun c ho ↦ by
        have hw : WordAt o.data.dmem (F + BitVec.ofNat 64 c) 8 (wordOf o.data.dmem (F + BitVec.ofNat 64 c) 8) :=
          ⟨fun i hi ↦ (hstk _ (hsl c (hC.rd.1.1 c ho) _ (inRange_ofLt hi)).1).1, rfl⟩
        rw [show KO.sl c = _ from ite_eq_left (List.mem_append_left _ ho)]
        exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)) (fun c ho ↦ by
        rw [show KO.sl c = _ from ite_eq_left (List.mem_append_right _ ho)]
        show BitVec.ofNat 64 (wordOf o.data.dmem (F + BitVec.ofNat 64 c) 8) = pool
        rw [(O.pub.pslot c ho).2.2, BitVec.ofNat_toNat, BitVec.setWidth_eq])
      O.pub.df
  have hroom : CounterRoom T job.tasks 0 := by
    have := hJ.small
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Nat.le_total T (job.tasks / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hstkF : ∀ q, InRange (F - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q → (o.data.dmem.get? q).isSome := fun q hq ↦ by
    refine (hstk q (hsub q ?_)).1
    unfold scratchRet
    rw [hrspm]
    exact hq
  have htopF : ∀ q, InRange F 8 q → (o.data.dmem.get? q).isSome := fun q hq ↦ by
    have hq : InRange (F + BitVec.ofNat 64 0) 8 q := by rw [BitVec.add_zero]; exact hq
    rw [in_iff (by omega) (by decide)] at hq
    have h8 := hC.pos
    exact (hstk q (P.stk q (by omega) (by omega))).1
  exact {
    rspm := hrspm
    rdim := hrdi
    ret := hret1
    regs := hmr
    kept := hk1
    mapO := fun q ↦ by rw [hm]; exact Open.view_mapped hKOk hMem q
    map := fun q ↦ by rw [hm]; exact (Open.view_mapped hKOk hMem q).trans (hmo q)
    view := hW
    jview := hJm
    gen := by
      have h1 : WordAt m.dmem pool 8 (KO.g0 + 1#64).toNat := by
        rw [hm]
        exact (Open.view_gen hKOk).wordAt (BitVec.isLt _)
      rwa [show (KO.g0 + 1#64).toNat = (wordOf o.data.dmem pool 8 + 1) % 2 ^ 64 by
        show (BitVec.ofNat 64 (wordOf o.data.dmem pool 8) + 1#64).toNat = _
        rw [BitVec.toNat_add, BitVec.toNat_ofNat, show (1#64 : BitVec 64).toNat = 1 from rfl]
        omega] at h1
    entry := hentry1
    exited := hpw (by decide) (by decide) (by decide) O.pub.exited
    pre := hDP
    room := hroom
    rtAt := hrt1
    tls := htls1
    cellEq := E.ready.1.2.2.2.2.1
    cells := E.ready.2.1
    loc := fun q hq ↦ (hstk q (hsub q hq)).2
    there := hthere
    live := PF.live
    poolN := ⟨hpnw, hanw, PP.workers⟩
    align := PP.align
    stk := hstkF
    top := htopF
    ctx := hKOk
    mem := hMem
    sat := hSat
    own := hown
    site := hon
    bar := fun h stop stk mem ↦ barFix_rt (barFix_of_since hT E' Lm (hon h))
    slots := fun h stop stk mem ↦ slotsOk_rt (slotsOk_since hT E' Lm (hon h))
    bytes := fun {slot priv} h stop stk mem q hq ↦ by
      have hb := hJ.byte q hq
      obtain ⟨h1, h2⟩ := free_byte (job := job) (slot := slot) (S' := Sd) (c0 := 0) (stk := stk) (mem := mem) (stop := stop) hT E' Lm hrdi hb.pool hb.off.2.1 (h q hq)
      exact ⟨fun hs ↦ hb.stack (by have := (hsm q).1 (ProverX64V3Clmul.Trace.scratchRet_of_scratch hs); omega), h2, h1, hb.off⟩
    free := fun h stop stk mem q hj hw ↦ by
      have hb := hJ.byte q hj
      obtain ⟨w1, -, w3⟩ := hJ.wr q hw
      refine free_write (rt := rt) (S' := Sd) (σ := σ) (sc := sc) (md := m) (job := job) (lines := l) (c0 := 0) (stk := stk) (mem := mem) (stop := stop) hb.pool hb.off.2.1
        (fun hv ↦ ?_) (fun hr ↦ ?_) (fun hsl ↦ w1 (h q hsl)) fun hr ↦ w3 (.inr (.inl hr))
      · rw [hJ.vtable] at hv
        exact w3 (.inr (.inr (.inl hv)))
      · rw [hrspm] at hr
        exact w1 (hrow hr).1 }

section
variable {job : Job} {J Wr : BitVec 64 → Prop} {m : MachineData}

/-- **The registers at `drain`'s call**: the pool's, those that the site keeps, those kept in another one, those of a known value. -/
theorem AtCall.keeps (hC : C.Ok) (A : AtCall C k rt S T pool wp cell sc mE F Sd l σ job J Wr s o m) :
    reg m C.pR = pool ∧ (∀ r ∈ C.keep, reg m r = reg o.data r ∧ r ≠ .rsp) ∧ (∀ p ∈ C.vias, reg m p.2 = reg o.data p.1 ∧ p.2 ≠ .rsp) ∧
      ∀ x ∈ C.lits, reg m x.1 = BitVec.ofNat 64 x.2 := by
  have hfin := hC.fin
  unfold SiteC.finOk at hfin
  simp only [Bool.and_eq_true, beq_iff_eq] at hfin
  obtain ⟨⟨⟨hfin, ⟨hfk, hfv⟩⟩, hfl⟩, -⟩ := hfin
  have callee : ∀ {r}, SiteC.isCallee r = true → r ∈ Open.callee := fun hr ↦ by
    obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hr
    exact of_decide_eq_true he ▸ hx
  have ne : ∀ {r : Reg64}, r ∈ Open.callee → r ≠ .rsp := fun hr he ↦ by
    rw [he] at hr
    simp [Open.callee] at hr
  refine ⟨A.regs C.pR (.var 1) (callee hfin.1) hfin.2, fun r hr ↦ ?_, fun p hp ↦ ?_, fun x hx ↦ ?_⟩
  · have := List.all_eq_true.1 hfk r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨(A.regs r _ (callee this.1) this.2).trans (regVar_eval r), ne (callee this.1)⟩
  · have := List.all_eq_true.1 hfv p hp
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact ⟨(A.regs p.2 _ (callee this.1) this.2).trans (regVar_eval p.1), ne (callee this.1)⟩
  · have := List.all_eq_true.1 hfl x hx
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    exact A.regs x.1 (.lit x.2) (callee this.1) this.2

/-- **The site is a dispatch** for the pool's contract, from its opening to the end of its wait. -/
theorem AtCall.dispatchAt (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o) (hbud : rt.budget ≤ Sd + drainFrame) {stop : MachineState → Prop} (hst : StopsOk stop)
    (A : AtCall C k rt S T pool wp cell sc mE F Sd l σ job J Wr s o (callView C k pool wp F T Sd σ.thr o.data)) :
    DispatchAt rt Sd T sc.tbs sc.off job cell σ l wp o (callView C k pool wp F T Sd σ.thr o.data) (waitCtx C pool (callView C k pool wp F T Sd σ.thr o.data)).Slot (PrivW C F)
      (Host.addrOf (k + C.ret + C.out)) (openStates C k pool wp F T Sd σ.thr o.data)
      (Quiet.Inv (waitCtx C pool (callView C k pool wp F T Sd σ.thr o.data)) (k + C.ret) C.table) stop := by
  have hF := P.top
  obtain ⟨hpR, hkp, -, hlit⟩ := A.keeps hC
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := A.poolN.1
  have hfrag : Quiet.Frag C.code k := by
    have := Quiet.Frag.of_placed hp 0 C.code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  let KO := openCtx C pool wp F T Sd σ.thr o.data
  have ecall : k + KO.C.call + 1 = k + C.ret := by
    have : C.cert.call + 1 = C.ret := hC.cert.2.1
    show k + C.cert.call + 1 = _
    omega
  let K := waitCtx C pool (callView C k pool wp F T Sd σ.thr o.data)
  have hKsp : K.sp = F := by
    show rspOf (callView C k pool wp F T Sd σ.thr o.data) + 8#64 = _
    rw [A.rspm, BitVec.sub_add_cancel]
  have hopen : QuietOpen Host.exe rt Sd T wp σ K.Slot (PrivW C F) o (callView C k pool wp F T Sd σ.thr o.data) (openStates C k pool wp F T Sd σ.thr o.data)
      (Open.bound (KO.seen C.fins (Host.addrOf (k + C.ret)) o.data) C.fins C.code k C.hd 60) := by
    have := Open.quietOpen_view (K := KO) (slot := K.Slot) (priv := PrivW C F) hfrag A.ctx hC.opn hC.fixed O.pub.pc A.sat rfl rfl hbud A.align P.align
      (fun q ⟨c, ho, hq⟩ ↦ ⟨c, hC.rd.1.1 c ho, by rw [hKsp]; exact hq⟩) (fun q ↦ Iff.rfl) O.shut
    rw [ecall] at this
    exact this
  have hsl : ∀ c ∈ C.slots, ∀ q, InRange (F + BitVec.ofNat 64 c) 8 q → K.Slot q := fun c hc q hq ↦ ⟨c, hc, by rw [hKsp]; exact hq⟩
  have hSl := A.slots A.own (fun _ ↦ False) (fun _ ↦ 0) ∅
  have hKok : K.Ok := by
    refine ⟨hpR, hC.cert.2.2.1, by show pool.toNat + (poolExited + 8) ≤ 2 ^ 64; unfold poolExited; omega, ?_, ?_, ?_⟩ <;>
      (intro c hc; have hc : c ∈ C.slots := hc; have hcb := hC.slots c hc
       have hs : (F + BitVec.ofNat 64 c).toNat = F.toNat + c := toNat_add_ofNat _ _ (by omega)
       rw [hKsp])
    · rw [hs]; omega
    · exact fun i hi ↦ (hSl _ (.inl (hsl c hc _ (inRange_ofLt hi)))).1
    · refine ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide) fun i hi hin ↦ ?_)
      refine (hSl _ (.inl (hsl c hc _ hin))).2.2.2.1 (.inl ?_)
      show InRange (reg (callView C k pool wp F T Sd σ.thr o.data) .rdi) poolBytes _
      rw [A.rdim]
      exact BarFix.sub (inRange_ofLt hi) (by decide) (by decide)
  exact {
    pre := A.pre
    cellEq := A.cellEq
    rtAt := A.rtAt
    tls := A.tls
    cells := A.cells
    loc := A.loc
    there := A.there
    room := A.room
    entry0 := by rw [A.rdim]; exact A.entry
    exited0 := by rw [A.rdim]; exact A.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [A.rdim]
      refine Quiet.quietWait_of (K := K) (o := C.out) (kn := C.known) (Quiet.Frag.of_placed hp C.ret (C.out + 1)) hKok
        (Open.saved_of (K := KO.seen C.fins (Host.addrOf (k + C.ret)) o.data) ?_ A.rdim A.rspm)
        (fun r n h ↦ (List.mem_append.1 (lookup_mem h)).elim (fun hx ↦ ?_) fun hx ↦ hlit _ hx) A.ret hC.chk
      · show (reg (callView C k pool wp F T Sd σ.thr o.data) .rdi).toNat % 128 = 0
        rw [A.rdim]
        exact A.align
      · exact ((hkp r (keep_or.2 (.inr (keptR_kn hx)))).1.trans (O.pub.kept' r (keptR_kn hx))).trans (P.kn _ hx)
    stops := hst
    slots := fun stk mem ↦ A.slots A.own stop stk mem
    pool := fun stk mem ↦ A.bar A.own stop stk mem }

end

/-- **From the opening to the end of the wait**, or to a stop. -/
theorem disp_run (hC : C.Ok) (hp : NativeRustcX64.Placed C.code k) (P : Pt C rt S σ0 T pool wp cell sc mE F Sd l σ s rs)
    (O : AtOpen C k rt σ0 T pool wp cell sc mE rs F l σ s o) (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {End : MachineData → DataMem → RtState →
        (Nat → BitVec 64 × Nat) → Prop}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop)
    (hJ : JobTo C rt S σ0 T pool wp cell sc mE F Sd l σ job J R W End Wr stop s) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ m, WaitEnd C k rt T pool wp sc F l σ Sd J End Wr s o.data.dmem m
        st) o := by
  have A := at_call hC P O hJ.toJobSt
  have hDA := A.dispatchAt hC hp P O hbud hst
  have hwin : ∀ p ∈ C.wrs, WordAt (callView C k pool wp F T Sd σ.thr o.data).dmem (F + BitVec.ofNat 64 p.1) 8 (C.winV pool s p.2).toNat := fun p hp ↦ by
    have hfw := hC.fin
    unfold SiteC.finOk at hfw
    have ho : p.1 ∈ C.cert.wr := by rw [hC.cert.1]; exact List.mem_map_of_mem hp
    have hv := beq_iff_eq.1 (List.all_eq_true.1 (Bool.and_eq_true_iff.1 (Bool.and_eq_true_iff.1 hfw).2).2 p hp)
    have hb := ((Open.view_ok A.ctx hC.fixed (ret := Host.addrOf (k + C.ret)) (d := o.data)).wr p.1 ho _ hv).2
    have hr : (C.winSym p.2).eval ((openCtx C pool wp F T Sd σ.thr o.data).E 0 1#64) = reg o.data p.2 := by
      unfold SiteC.winSym
      split
      · rename_i e
        rw [e]
        exact O.pub.pR.symm
      · exact regVar_eval p.2
    rw [Open.eval_seen (K := openCtx C pool wp F T Sd σ.thr o.data) (by unfold SiteC.winSym; split <;> rfl), hr, O.pub.wrs p hp] at hb
    exact hb.wordAt (BitVec.isLt _)
  generalize callView C k pool wp F T Sd σ.thr o.data = m at A hDA hwin
  obtain ⟨hpRm, hkpm, hvim, -⟩ := A.keeps hC
  refine (hJ.run hDA A.jview A.map fun stk mem ↦ ⟨fun q hq ↦ ?_, A.bytes (fun q hq hx ↦ (hJ.byte q hq).frW (hx.frW hC)) stop stk mem, hJ.reads, fun c q hc hq ↦
    ⟨(hJ.writes c q hc hq).1, A.free (fun q hq ↦ (A.own q (.inl hq)).1) stop stk mem q (hJ.writes c q hc hq).1 (hJ.writes c q hc hq).2⟩⟩).mono fun st3 h3 ↦ ?_
  · show (m.dmem.get? q).isSome
    rw [A.jview q hq]
    exact (hJ.byte q hq).mapped
  · rcases h3 with hstop | ⟨hpc3, hI3, hw3, hend, hwk, hid⟩
    · exact .inl hstop
    obtain ⟨o0, o1, o2, o3, o4⟩ := wait_out hC hp hI3 hpc3
    have e8 : rspOf m + 8#64 = F := by rw [A.rspm, BitVec.sub_add_cancel]
    have kp : ∀ r ∈ C.lk.toList ++ C.keptE, reg st3.data r = reg o.data r := fun r hr ↦ by
      have hk := hkpm r (keep_or.2 ((List.mem_append.1 hr).imp_right keptR_of))
      exact (o2 r hk.2 (.inr (List.mem_append_left _ hr))).trans hk.1
    refine .inr ⟨m, {
      rspm := A.rspm
      ret := A.ret
      gen := A.gen
      rdim := A.rdim
      map := A.mapO
      view := A.view
      wins := hwin
      jview := A.jview
      pc := by rw [hpc3, Nat.add_assoc]
      rsp := o1.trans e8
      pR := (o2 _ hC.cert.2.2.1 (.inl rfl)).trans hpRm
      lk := fun r hr ↦ (List.mem_append.1 hr).elim (fun hr ↦ (kp r (List.mem_append_left _ hr)).trans (O.pub.lk r hr)) fun hr ↦ by
        rw [o0 r hr, show reg m C.pR = pool from hpRm]
      kept := fun r hr ↦ (kp r (List.mem_append_right _ (keptE_of hr))).trans (O.pub.kept' r (keptR_of (keptE_of hr)))
      waits := fun r j hr ↦ by rw [o4 r j hr, e8]
      vias := fun p hp ↦ ((o2 p.2 (hvim p hp).2 (.inr (List.mem_append_right _ (List.mem_map_of_mem hp)))).trans (hvim p hp).1).trans (O.pub.vias p hp)
      df := o3
      waited := by rwa [A.rdim] at hw3
      ends := hend
      woken := hwk
      ids := hid }⟩

end

end

#guard_axioms ProverAsm.Runtime.X64.DispSite.at_call
#guard_axioms ProverAsm.Runtime.X64.DispSite.AtCall.dispatchAt
#guard_axioms ProverAsm.Runtime.X64.DispSite.disp_run

end ProverAsm.Runtime.X64.DispSite
