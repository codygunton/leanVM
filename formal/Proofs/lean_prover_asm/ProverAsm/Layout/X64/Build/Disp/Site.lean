module

public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.X64.Build.Jobs.WordsEff
public import ProverX64V3Clmul.Trace.Append.Body.Dispatch
public import ProverX64V3Clmul.Trace.Append.Body.XStopsSlot

/-!
# A dispatch of the build, whatever its job: from the opening to the end of the wait (x86-64)

`JobAt`: what a job must say at a site: its environment, vtable and tasks, the bytes `J` that its claims use
(`JobByte`), the bytes `Wr` that they
write (loose ones, or a worker's `SCRATCH` cell for claims that allocate), that its claims run under the pool's contract
(`run`), and what it
leaves (`loc`). `disp_run`: from the store that opens the dispatch to the locks' release, or to a stop.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout (WordsHole)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)
open ProverX64V3Clmul.Trace.Append.Body (stack_since slotsOk_since)

@[expose] public section

/-- **A job at a site**, from the state `s` before the publication, for `Sd` bytes of stack a claim. -/
structure JobAt [Host] (C : SiteC) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec 64)
    (sc : Scratches) (m0 : MachineData)
    (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat)) (σ : RtState) (Sd : Nat) (job : Job) (J : BitVec 64 →
    Prop)
    (R W : Claim → BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 → Prop) (stop : MachineState →
    Prop)
    (s : MachineData) : Prop where
  data : job.data = rspOf m0 + BitVec.ofNat 64 C.env
  vtable : job.vtable = addrOf C.vt
  tasks : job.tasks = (reg s .rbx).toNat
  small : job.tasks < 2 ^ 62
  byte : ∀ q, J q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ FrW C (rspOf m0) q
  reads : ∀ c q, ClaimOf T job.tasks c → R c q → J q ∨ CallGot q
  writes : ∀ c q, ClaimOf T job.tasks c → W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q
  run : ∀ {o : MachineState} {m : MachineData} {slot : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop},
    DispatchAt rt Sd T sc.tbs sc.off job cell σ l wp o m slot (fun _ ↦ False) out J₀ I stop →
        (∀ q, J q → m.dmem.get? q = s.dmem.get? q) →
    (∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot (fun _ ↦ False) stop stk mem) J R W) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' l', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := st.data.dmem }
          σ' l') ∧
      Woken T wp σ.thr m.dmem st.data.dmem) o
  loc : ∀ {m m' : MachineData} {σ' : RtState} {l' : Nat → BitVec 64 × Nat},
    DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ' l' →
        (∀ q, J q → m.dmem.get? q = s.dmem.get? q) →
    ∀ q, ¬ WordsHole Sd T σ l (LateFree σ wp T sc.tbs) m q → ¬ Wr q → m'.dmem.get? q = m.dmem.get? q

/-- The site at the opening `o`, for the check of the window. -/
def openCtx [Kraken.Labels] (C : SiteC) (pool wp F : BitVec 64) (T Sd : Nat) (thr : Nat → BitVec 64) (o : MachineData) :
    Open.Ctx where
  p := pool
  wp := wp
  F := F
  T := T
  N := Sd + drainFrame
  ini := fun r ↦ o.regs.get64 r
  sl := fun _ ↦ 0
  g0 := BitVec.ofNat 64 (wordOf o.dmem pool 8)
  thr := thr
  C := C.cert
  m := o

/-- The site: its call entered at `m`, for the pool at `p`. -/
abbrev waitCtx (C : SiteC) (p : BitVec 64) (m : MachineData) : Quiet.Ctx := ⟨p, m, C.pR, C.slots⟩

/-- **At the end of the wait**, from the state `s` before the publication and `o` at the opening, with the view `m` of
`drain`'s call. -/
structure WaitEnd [Host] (C : SiteC) (k : Nat) (rt : Runtime) (T : Nat) (pool wp : BitVec 64) (sc : Scratches)
    (F : BitVec 64) (l : Nat → BitVec 64 × Nat)
    (σ : RtState) (Sd : Nat) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (s : MachineData)
    (d : DataMem) (m : MachineData)
    (st : MachineState) : Prop where
  rspm : rspOf m = F - 8#64
  rdim : reg m .rdi = pool
  map : ∀ q, (m.dmem.get? q).isSome = (d.get? q).isSome
  view : SameOutside d m.dmem fun q ↦ InRange (F - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8
      q
  jview : ∀ q, J q → m.dmem.get? q = s.dmem.get? q
  pc : st.pc = Host.addrOf (k + (C.ret + C.out))
  rsp : rspOf st.data = F
  pR : reg st.data C.pR = pool
  lk : ∀ r ∈ C.lk.toList, reg st.data r = pool + BitVec.ofNat 64 536
  kept : ∀ r, (r, RV.kept) ∈ C.regs → reg st.data r = reg s r
  waits : ∀ r j, (r, RV.wait j) ∈ C.regs → reg st.data r = BitVec.ofNat 64
      (wordOf m.dmem (F + BitVec.ofNat 64 (C.slots.getD j 0)) 8)
  df : st.data.df = false
  waited : ∃ j, Waited pool j st.data.dmem
  ends : ∃ σ1 l1, DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m
      { m with dmem := st.data.dmem } σ1 l1
  woken : Woken T wp σ.thr m.dmem st.data.dmem

end

public section

/-- A byte of a word at an offset. -/
theorem in_iff {x q : BitVec 64} {c w : Nat} (h : x.toNat + c + w ≤ 2 ^ 64) (hw : 0 < w) :
    InRange (x + BitVec.ofNat 64 c) w q ↔ x.toNat + c ≤ q.toNat ∧ q.toNat < x.toNat + c + w := by
  have e : (x + BitVec.ofNat 64 c).toNat = x.toNat + c := toNat_add_ofNat _ _ (by omega)
  rw [Sym.inRange_iff (by rw [e]; exact h), e]

section
variable [Host] {C : SiteC} {k : Nat} {rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell tb : BitVec 64}
    {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {l : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}
      {s : MachineData}
  {o : MachineState}

/-- **At the locks' release**: the wait over, the registers as the site keeps them. -/
theorem wait_out (hC : C.Ok) (hp : Placed code k) {m : MachineData} {st : MachineState}
    (h : Quiet.Inv (waitCtx C pool m) (k + C.ret) C.table st)
    (hpc : st.pc = Host.addrOf (k + C.ret + C.out)) :
    rspOf st.data = rspOf m + 8#64 ∧ (∀ r, r ≠ .rsp → r = C.pR ∨ r ∈ C.keep → reg st.data r = reg m r) ∧
        st.data.df = false ∧
      ∀ r j, (r, RV.wait j) ∈ C.regs → reg st.data r = BitVec.ofNat 64 (wordOf m.dmem (rspOf m + 8#64 + BitVec.ofNat 64
          (C.slots.getD j 0)) 8) := by
  have hall := List.all_eq_true.mp hC.wait
  obtain ⟨x, hx, hxo, t, hs⟩ := Quiet.Inv.out (o := C.out) (Quiet.Frag.of_placed hp C.ret (C.out + 1)) h hpc
    (fun x hx ↦ of_decide_eq_true (Bool.and_eq_true_iff.mp (hall x hx)).1) hC.last
  rcases Bool.or_eq_true_iff.mp (Bool.and_eq_true_iff.mp (hall x hx)).2 with h | h
  · exact absurd hxo (of_decide_eq_true h)
  have hreg := fun y hy ↦ hs.regs y
      (Quiet.getR_mem (of_decide_eq_true (List.all_eq_true.mp (Bool.and_eq_true_iff.mp h).2 y hy)))
  have hini : ∀ {r : Reg64}, r ≠ .rsp → (Quiet.AV.ini r 0).Ok (waitCtx C pool m) t st.data.dmem (st.data.regs.get64 r) →
      st.data.regs.get64 r = m.regs.get64 r := by
    intro r hne h
    have h : st.data.regs.get64 r = Quiet.Ctx.ini (waitCtx C pool m) r + BitVec.ofNat 64 0 := h
    rw [h, BitVec.add_zero, Quiet.Ctx.ini, ite_eq_right hne]
  refine ⟨?_, fun r hne hr ↦ ?_, hs.df, fun r j hr ↦ ?_⟩
  · have h : st.data.regs.get64 .rsp = Quiet.Ctx.ini (waitCtx C pool m) .rsp + BitVec.ofNat 64 0 :=
      hreg (.rsp, .ini .rsp 0) List.mem_cons_self
    rw [BitVec.add_zero, Quiet.Ctx.ini, ite_eq_left rfl] at h
    exact h
  · refine hini hne (hreg (r, .ini r 0) ?_)
    rcases hr with rfl | hr
    · exact List.mem_cons_of_mem _ List.mem_cons_self
    · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ (List.mem_map_of_mem (f := fun r ↦
        (r, Quiet.AV.ini r 0)) hr)))
  · obtain ⟨c, hc, h⟩ := hreg (r, .slot j) (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
      (List.mem_filterMap.2 ⟨(r, .wait j), hr, rfl⟩))))
    have hc : C.slots[j]? = some c := hc
    rw [List.getD_eq_getElem?_getD, hc]
    exact h

/-- **The entry of the call that holds the frame**, with what the site's proofs use of it. -/
theorem entry_at (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0) {tr : Label}
    (hv : (C.vt, tr) ∈ buildJobVtables) :
    ∃ mE, EntryOk rt (S + 2880) σ0 T pool wp cell sc a.taken (addrOf C.vt) mE ∧ mE.dmem = m0.dmem ∧
      ∀ q, scratchRet mE (S + 2880) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 2888 :=
  ⟨entryM m0, h.entryOk hv, entryM_dmem m0, fun _ ↦ entry_scratch h⟩

/-- **The dispatching call's stack and the pool's bytes** at the opening: the stack's are data memory off the runtime;
the pool's too, and off the stack. -/
theorem base_facts (hT : 2 ≤ T) {vt : BitVec 64} {mE : MachineData} (E : EntryOk rt (S + 2880) σ0 T pool wp cell sc
    a.taken vt mE)
    (ed : mE.dmem = m0.dmem) {d : MachineData} (L : CallSince T pool wp a.taken σ0 sc.lines m0.dmem σ l d.dmem)
    (hlive : ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ.live) :
    (∀ q, scratchRet mE (S + 2880) q → (d.dmem.get? q).isSome ∧ OffRt σ T sc.tbs sc.off l q) ∧
      ∀ q, PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ scratchRet mE (S + 2880) q ∧ OffRt σ T sc.tbs sc.off l q ∧
          (d.dmem.get? q).isSome := by
  have L : CallSince T pool wp a.taken σ0 sc.lines mE.dmem σ l d.dmem := by rw [ed]; exact L
  have PF := since_facts hT E L hlive
  refine ⟨fun q hq ↦ stack_since (md := d) E L hq, fun q hq ↦ ?_⟩
  rw [← ed] at hq
  have := PF.shared q hq (E.poolBytes_mapped hT hq)
  exact ⟨this.2.1, this.1, this.2.2⟩

/-- The live blocks of the start but its lines and the blocks of `a.taken` are live. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastL.liveT {it : BitVec 64} (P : PastL rt S σ0 T pool wp cell sc a it m0 l fr
    Ex σ s) :
    ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ.live := fun b hb h1 h2 ↦
  P.live b hb (fun hx ↦ by
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
    exact h1 i (List.mem_range.1 hi) he.symm) fun hx ↦ h2 (P.sub b hx)

/-- **From the opening to the end of the wait**, or to a stop. -/
theorem disp_run (hC : C.Ok) (hp : Placed code k) (h : BuildPre rt S σ0 T pool wp cell tb sc proveBuildLoc a m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    (O : AtOpen C k rt S σ0 T pool wp cell sc a m0 l σ s o) {Sd : Nat} (hSd : Sd + drainFrame + 8 ≤ S)
    (hbud : rt.budget ≤ Sd + drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ m, WaitEnd C k rt T pool wp sc (rspOf m0) l σ Sd job J eff s
        o.data.dmem m st) o := by
  obtain ⟨mE, E, ed, hsc⟩ := entry_at h hv
  have hSF := h.rtPre.1.1
  have hF : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have h16 := h.2.1
  have hvw := h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hv
  have stc := fun {q} hq ↦ P.statics h (by omega) hT hv (q := q) hq
  have npo := fun {q} hq ↦ pool_off h (by omega) hT hv (q := q) hq
  have stk0 : ∀ q, scratchRet mE (S + 2880) q → (m0.dmem.get? q).isSome ∧ ¬ LooseA σ0 T sc a m0 q := fun q hq ↦ by
    by_cases hlt : q.toNat < (rspOf m0).toNat
    · refine stack_firm h ?_
      have := (hsc q).1 hq
      unfold scratchRet
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat hSF]; omega), Fragment.sub_toNat hSF]
      omega
    · exact frame_firm h (by omega) (.inl (h.frame.inFrag_iff.2 (by have := (hsc q).1 hq; omega)))
  have wrL : ∀ q, Wr q → J q → LooseA σ0 T sc a m0 q := fun q hq hj ↦ (hJ.wr q hq).elim (loose_mono P.sub) fun ⟨i, hi,
      hin⟩ ↦
    absurd (.inl hin) ((hJ.byte q hj).1.off.2.2 i hi)
  have rol : ∀ q, ReadOnly cell C.vt q → ¬ LooseA σ0 T sc a m0 q := fun q hq hl ↦ by
    have hm := (stc hq).2.1
    have key : ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧ ¬ InRegions a.taken q := by
      have sh : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧
          ¬ InRegions a.taken q := fun hb ↦
        have := pool_byte h hb; ⟨this.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
      rcases hq with (hq | hq | hq) | hq | hq | hq
      · exact sh (.inl (.inr (.inl hq)))
      · exact sh (.inl (.inr (.inr (.inl hq))))
      · exact sh (.inl (.inr (.inr (.inr (.inl hq)))))
      · obtain ⟨-, a2, -, a4, -⟩ := E.shared.2.2.2.2.1 hT q hq
        exact ⟨a2, a4, E.ro hT q hq⟩
      · have hr : (addrOf C.vt, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
            ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
                List.mem_append_left _ (List.mem_append_left _
          (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)))
        exact ⟨(region_off h (List.mem_append_right _ hr) hq).2.1, back_scratch h hr hq, back_taken h hr hq⟩
      · exact sh (.inl (.inr (.inr (.inr (.inr hq)))))
    rcases hl with (h1 | h1 | ⟨i, hi, h1⟩) | h1
    · exact key.1 h1
    · exact unm_none h1 hm
    · exact key.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
    · exact key.2.2 h1
  have L : CallSince T pool wp a.taken σ0 sc.lines mE.dmem σ l o.data.dmem := by rw [ed]; exact O.since
  have hd128 : drainFrame = 128 := rfl
  have hlv := P.liveT
  have PF := since_facts hT E L hlv
  have PP := E.ready.1.2.1 hT
  have hpnw : pool.toNat + 640 ≤ 2 ^ 64 := (O.rt.2.1.2.2 _ PF.live.1).2.1
  have hanw : NoWrap wp (workerBytes * T) := (O.rt.2.1.2.2 _ PF.live.2.1).2.1
  have hTb : 24 * T ≤ 2 ^ 64 := by unfold NoWrap workerBytes at hanw; omega
  obtain ⟨hstk, hpb⟩ := base_facts hT E ed O.since hlv
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inl ⟨hT, .inl hq⟩)
  have np : ∀ {q}, ReadOnly cell C.vt q → ¬ InRange pool poolBytes q := fun hq hx ↦ npo hq ⟨hT, .inl hx⟩
  have ns : ∀ {q}, ReadOnly cell C.vt q → ¬ scratchRet mE (S + 2880) q := fun {q} hq hx ↦ by
    rcases hq with (hq | hq | hq) | hq | hq | hq
    · exact (hpb q (.inl (.inr (.inl hq)))).1 hx
    · exact (hpb q (.inl (.inr (.inr (.inl hq))))).1 hx
    · exact (hpb q (.inl (.inr (.inr (.inr (.inl hq)))))).1 hx
    · exact (E.shared.2.2.2.2.1 hT q hq).1 hx
    · have hy := (E.vt q)
      have hr : (addrOf C.vt, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
          ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
              List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)))
      have hz := (region_off h (List.mem_append_right _ hr) hq).1
      rw [entry_scratch h] at hz
      exact hz ((hsc q).1 hx)
    · exact (hpb q (.inl (.inr (.inr (.inr (.inr hq)))))).1 hx
  clear npo
  have hfrag : Quiet.Frag code k := by
    have := Quiet.Frag.of_placed hp 0 code.length
    rwa [List.drop_zero, List.take_length, Nat.add_zero] at this
  -- The view of `drain`'s call.
  let KO := openCtx C pool wp (rspOf m0) T Sd σ.thr o.data
  have nord : ∀ {c}, c ∉ KO.C.rd := fun {c} hc ↦ by
    have hc : c ∈ C.cert.rd := hc
    rw [hC.cert.1] at hc
    exact absurd hc List.not_mem_nil
  have nowr : ∀ {c}, c ∉ KO.C.wr := fun {c} hc ↦ by
    have hc : c ∈ C.cert.wr := hc
    rw [hC.cert.2.1] at hc
    exact absurd hc List.not_mem_nil
  have noown : ∀ {c}, c ∉ KO.C.own := fun {c} hc ↦ (List.mem_append.1 hc).elim nord nowr
  have ecall : k + KO.C.call + 1 = k + C.ret := by
    have : C.cert.call + 1 = C.ret := hC.cert.2.2.1
    show k + C.cert.call + 1 = _
    omega
  obtain ⟨m, hm⟩ : ∃ m, m = KO.view C.fins (Host.addrOf (k + C.ret)) o.data := ⟨_, rfl⟩
  have hvr := Open.viewRegs_get (K := KO) (fin := C.fins) o.data.regs
  have hrspm : rspOf m = rspOf m0 - 8#64 := by rw [hm]; exact hvr.2.1
  have hrdi : reg m .rdi = pool := by rw [hm]; exact hvr.1
  have hret1 : retOf m = Host.addrOf (k + C.ret) := by rw [hm]; exact Open.view_ret
  have hfin := hC.fin
  unfold SiteC.finOk at hfin
  simp only [Bool.and_eq_true, beq_iff_eq] at hfin
  have callee : ∀ {r}, SiteC.isCallee r = true → r ∈ Open.callee := fun hr ↦ by
    obtain ⟨x, hx, he⟩ := List.any_eq_true.1 hr
    exact of_decide_eq_true he ▸ hx
  have hmr : ∀ (r : Reg64) (v : Sym), r ∈ Open.callee → C.fins.regs.lookup r = some v →
      reg m r = v.eval (KO.E 0 1#64) := fun r v hr hv ↦ by
    rw [hm]
    refine (hvr.2.2 r hr).trans ?_
    unfold Open.Ctx.regV
    rw [hv]
    rfl
  have hpRm : reg m C.pR = pool := hmr C.pR (.var 1) (callee hfin.1.1) hfin.1.2
  have hvi : ∀ r : Reg64, (Sym.var (SiteC.regVar r)).eval (KO.E 0 1#64) = reg o.data r := fun r ↦ by cases r <;> rfl
  have hkpm : ∀ r ∈ C.keep, reg m r = reg o.data r ∧ r ≠ .rsp := fun r hr ↦ by
    have := List.all_eq_true.1 hfin.2 r hr
    simp only [Bool.and_eq_true, beq_iff_eq] at this
    refine ⟨(hmr r _ (callee this.1) this.2).trans (hvi r), fun he ↦ ?_⟩
    have := callee this.1
    rw [he] at this
    simp [Open.callee] at this
  have hdfm : m.df = false := by rw [hm, Open.view_df]; exact O.pub.df
  have hk1 : Kept o.data.dmem m.dmem := fun q hq ↦ by rw [hm]; exact Open.view_kept hq
  have hF8 : (rspOf m0 - 8#64).toNat = (rspOf m0).toNat - 8 := Fragment.sub_toNat (n := 8) (by omega)
  have hW : SameOutside o.data.dmem m.dmem (fun q ↦ InRange (rspOf m0 - 8#64) 8 q ∨ InRange pool 8 q ∨
      InRange (pool + BitVec.ofNat 64 256) 8 q) := fun q hq ↦ by
    rw [hm]
    refine Open.viewMem_off fun hs ↦ ?_
    rcases hs with ⟨_, ho, -⟩ | hs | hs | hs
    · exact nowr ho
    · exact hq (.inr (.inr hs))
    · exact hq (.inr (.inl hs))
    · exact hq (.inl hs)
  have hrow : ∀ {q}, InRange (rspOf m0 - 8#64) 8 q → scratchRet mE (S + 2880) q ∧ (rspOf m0).toNat - 8 ≤ q.toNat ∧
      q.toNat < (rspOf m0).toNat :=
    fun {q} hq ↦ by
      rw [Sym.inRange_iff (by rw [hF8]; omega), hF8] at hq
      exact ⟨(hsc q).2 (by omega), by omega⟩
  have hWp : ∀ {q}, InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q → InRange pool poolBytes q :=
      fun {q} hq ↦ by
    rcases hq with hq | hq
    · exact Nat.lt_of_lt_of_le hq (by decide)
    · exact BarFix.sub hq (by decide) (by decide)
  have hWo : ∀ q, (InRange (rspOf m0 - 8#64) 8 q ∨ InRange pool 8 q ∨ InRange (pool + BitVec.ofNat 64 256) 8 q) →
      OffRt σ T sc.tbs sc.off l q := fun q hq ↦
    hq.elim (fun hq ↦ (hstk q (hrow hq).1).2) fun hq ↦ (hpb q (hpl (hWp hq))).2.1
  have hkeep : ∀ q, ¬ InRange pool poolBytes q → ¬ ((rspOf m0).toNat - 8 ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat) →
      m.dmem.get? q = o.data.dmem.get? q := fun q h1 h2 ↦ hW q fun hq ↦ hq.elim (fun hq ↦ h2 (hrow hq).2) fun hq ↦
          h1 (hWp hq)
  have hpw : ∀ {c w v : Nat}, 8 ≤ c → (c + w ≤ 256 ∨ 264 ≤ c) → c + w ≤ 640 → WordAt o.data.dmem (pool + BitVec.ofNat 64
      c) w v →
      WordAt m.dmem (pool + BitVec.ofNat 64 c) w v := fun {c w v} h1 h2 h3 hw ↦ hw.of_agree fun i hi ↦ by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add]
    have e : (pool + BitVec.ofNat 64 (c + i)).toNat = pool.toNat + (c + i) := toNat_add_ofNat _ _ (by omega)
    have hin : InRange pool poolBytes (pool + BitVec.ofNat 64 (c + i)) := inRange_ofLt (by unfold poolBytes; omega)
    refine hW _ fun hq ↦ ?_
    rcases hq with hq | hq | hq
    · exact (hpb _ (hpl hin)).1 (hrow hq).1
    · rw [Sym.inRange_iff (by omega), e] at hq
      omega
    · rw [in_iff (by omega) (by decide), e] at hq
      omega
  have hno : ∀ q, ReadOnly cell C.vt q → m.dmem.get? q = m0.dmem.get? q := fun q hq ↦
    (hkeep q (np hq) fun hs ↦ ns hq ((hsc q).2 (by omega))).trans (O.fixed q hq)
  have hJm : ∀ q, J q → m.dmem.get? q = s.dmem.get? q := fun q hq ↦ by
    obtain ⟨hb, hf⟩ := hJ.byte q hq
    have hpq : ¬ InRange pool poolBytes q := fun hx ↦ hb.pool (.inl ⟨hT, .inl hx⟩)
    exact (hkeep q hpq fun hx ↦ hb.stack (by omega)).trans (O.keep q hpq hf)
  -- `drain`'s stack.
  have hsm : ∀ q, scratchRet m (Sd + drainFrame) q ↔ (rspOf m0).toNat - 8 - (Sd + 128) ≤ q.toNat ∧
      q.toNat < (rspOf m0).toNat := fun q ↦ by
    have e : (rspOf m - BitVec.ofNat 64 (Sd + drainFrame)).toNat = (rspOf m0).toNat - 8 - (Sd + 128) := by
      rw [hrspm, Fragment.sub_toNat (by rw [hF8]; omega), hF8, hd128]
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [e]; omega), e]
    omega
  have hsub : ∀ q, scratchRet m (Sd + drainFrame) q → scratchRet mE (S + 2880) q := fun q hq ↦ by
    rw [hsm] at hq
    exact (hsc q).2 (by omega)
  have hrspn : (rspOf m).toNat = (rspOf m0).toNat - 8 := by rw [hrspm, hF8]
  have hstkm : StackOk m (Sd + drainFrame) := stackOk_of (by omega) (by omega) fun q hq ↦ hk1 q (hstk q (hsub q hq)).1
  let K := waitCtx C pool m
  have hKsp : K.sp = rspOf m0 := by
    show rspOf m + 8#64 = _
    rw [hrspm, BitVec.sub_add_cancel]
  have hsl : ∀ c ∈ C.slots, ∀ q, InRange (rspOf m0 + BitVec.ofNat 64 c) 8 q → scratchRet mE (S + 2880) q ∧
      (rspOf m0).toNat ≤ q.toNat := fun c hc q hq ↦ by
    have := hC.slots c hc
    rw [in_iff (by omega) (by decide)] at hq
    exact ⟨(hsc q).2 (by omega), by omega⟩
  have hKs : ∀ q, K.Slot q → scratchRet mE (S + 2880) q ∧ (rspOf m0).toNat ≤ q.toNat := fun q ⟨c, hc, hq⟩ ↦ by
    rw [hKsp] at hq
    exact hsl c hc q hq
  have hSO : SiteOn mE m (S + 2880) Sd pool K.Slot (fun _ ↦ False) := ⟨hrdi, hstkm, hsub, fun q hq ↦ by
    have hq := hKs q (hq.elim id False.elim)
    exact ⟨hq.1, fun hs ↦ by rw [hsm] at hs; omega⟩⟩
  have E' : EntryOk rt (S + 2880) σ0 T pool wp cell sc a.taken job.vtable mE := by rw [hJ.vtable]; exact E
  have Lm : CallSince T pool wp a.taken σ0 sc.lines mE.dmem σ l m.dmem := L.trans (CallSince.write hk1 hanw fun q hq ↦
      by
    rcases hq with hq | hq
    · have e := hpw (c := poolWorkers) (w := 8) (by decide) (by decide) (by decide) O.workers
      have hb := O.workers
      have hin : (q - (pool + BitVec.ofNat 64 poolWorkers)).toNat < 8 := hq
      have he := e.byte hin
      have hb' := hb.byte hin
      rw [BarFix.at_off] at he hb'
      rw [he, hb']
    · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inl ⟨hT, .inr (.inl hq)⟩)
      refine hkeep q (fun hin ↦ ?_) fun hs ↦ (hpb q hb).1 ((hsc q).2 (by omega))
      exact Fragment.not_apart (show NoWrap pool poolBytes from hpnw) hanw hin hq PP.workers)
  -- `drain`'s precondition.
  have hda : (rspOf m0 + BitVec.ofNat 64 C.env).toNat = (rspOf m0).toNat + C.env :=
      toNat_add_ofNat _ _ (by have := hC.env; omega)
  have hDP : DrainPre Sd T job cell 0 0 m := by
    refine ⟨hstkm, by rw [hrspn]; omega, ?_, by rw [hrdi]; exact hpnw, by
        rw [hrdi]; exact hpw (by decide) (by decide) (by decide) O.pub.counter, ?_, ?_,
      by omega, hdfm⟩
    · have ht : TopologyAt T m0.dmem := by rw [← ed]; exact E.ready.1.1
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
      · rw [hJ.vtable, hent]
        exact ⟨hvw.1.of_agree fun i hi ↦ hno _ (.inr (.inr (.inl (slot_vtable (inRange_ofLt hi))))), hvw.2⟩
    · have hw : WordAt m0.dmem cell 8 0 := by rw [← ed]; exact E.ready.1.2.2.1
      exact hw.of_agree fun i hi ↦ hno _ (.inl (.inr (.inr (inRange_ofLt hi))))
  have hrt1 : RtAt rt σ m.dmem := ProverX64V3Clmul.Runtime.RtAt.of_same O.rt hk1 hW (fun q hq ↦ (hWo q hq).1)
    fun x hx i hi hq ↦ (hWo _ hq).2.1 x hx i hi (BarFix.self _)
  have htls1 : TlsScratch σ T sc.tbs sc.off l m.dmem := ProverX64V3Clmul.Mle.FillTab.TlsScratch.of_sameOutside O.tls hk1
      hW
    fun i hi q hq hw ↦ (hWo q hw).2.2 i hi (.inl hq)
  have hthere : PoolThere Sd T sc.tbs sc.off cell σ l job wp m :=
    poolThere_of_since hT E' Lm hSO (fun q hq ↦ by
        rw [hJ.vtable] at hq
        rw [ed]
        have hb := vtable_free h (jobVtable_mem hv) (slot_vtable hq)
        exact ⟨fun hm ↦ hb (.inl (.inl hm)), fun hl ↦ hb (lateMem_bytes hT hl)⟩)
      hlv (hpw (by decide) (by decide) (by decide) O.workers) (hpw (by decide) (by decide) (by decide) O.len)
      fun q hq ↦ by rw [ed]; exact hno q (.inr (.inl hq))
  -- The site at the opening.
  have hKOk : KO.Ok := Open.ctx_ok_of (K := KO) O.rt hthere hrdi hrspm rfl rfl PP.workers (fun q hq ↦
      (hstk q (hsub q hq)).2.2.1)
    (by show Sd + drainFrame + 8 ≤ (rspOf m0).toNat; omega) (fun _ ho ↦ (noown ho).elim) (fun _ ho ↦ (noown ho).elim)
    fun q ⟨_, ho, _⟩ ↦ (noown ho).elim
  have hentry1 : WordAt m.dmem (pool + BitVec.ofNat 64 poolEntry) 8 0 := by
    rw [hm]
    exact (Open.view_entry hKOk).wordAt (by decide)
  have hMem : Open.Mem KO o.data.dmem := Open.mem_of O.rt PF.live rfl hTb O.workers O.len (fun q ⟨_, ho, _⟩ ↦
      (noown ho).elim) fun q hq ↦ by
    have hq : InRange (rspOf m0 - 8#64 - BitVec.ofNat 64 (Sd + drainFrame)) (Sd + drainFrame + 8) q := hq
    refine (hstk q (hsub q ?_)).1
    unfold scratchRet
    rw [hrspm]
    exact hq
  have hgen : Open.Bytes o.data.dmem pool 8 KO.g0 := by
    have hw : WordAt o.data.dmem pool 8 (wordOf o.data.dmem pool 8) :=
      ⟨fun i hi ↦ (O.rt.2.1.2.2 _ PF.live.1).1 i (Nat.lt_of_lt_of_le hi (show 8 ≤ 640 by decide)), rfl⟩
    exact Open.Bytes.of_wordAt hw (Quiet.WordAt.lt64 hw)
  have hSat : Open.Sat KO 0 1#64 (Open.openSt C.pR [] C.cert) o.data :=
    Open.sat_open (K := KO) (pR := C.pR) (ps := []) hMem O.pub.rsp O.pub.pR rfl hgen (fun _ ho ↦ (nord ho).elim)
        (fun _ ho ↦ absurd ho List.not_mem_nil)
      O.pub.df
  let JO : MachineState → Prop := fun st' ↦ ∃ r, Open.Pos (KO.seen C.fins (Host.addrOf (k + C.ret)) o.data) C.fins code
      k C.hd 60 r st'
  have hal : pool.toNat % 128 = 0 := PP.align
  have hopen : QuietOpen Host.exe rt Sd T wp σ K.Slot (fun _ ↦ False) o m JO
      (Open.bound (KO.seen C.fins (Host.addrOf (k + C.ret)) o.data) C.fins code k C.hd 60) := by
    have := Open.quietOpen_view (K := KO) (slot := K.Slot) (priv := fun _ ↦ False) hfrag hKOk hC.opn hC.fixed O.pub.pc
        hSat rfl rfl hbud hal
      (fun q ⟨_, ho, _⟩ ↦ (nord ho).elim) (fun q ↦ ⟨False.elim, fun ⟨_, ho, _⟩ ↦ (nowr ho).elim⟩) O.shut
    rw [ecall] at this
    rw [hm]
    exact this
  have hKok : K.Ok := by
    refine ⟨hpRm, hC.cert.2.2.2, by show pool.toNat + (poolExited + 8) ≤ 2 ^ 64; unfold poolExited; omega, ?_, ?_, ?_⟩
        <;>
      (intro c hc; have hc : c ∈ C.slots := hc; have hcb := hC.slots c hc
       have hs : (rspOf m0 + BitVec.ofNat 64 c).toNat = (rspOf m0).toNat + c := toNat_add_ofNat _ _ (by omega)
       rw [hKsp])
    · rw [hs]; omega
    · exact fun i hi ↦ hk1 _ (hstk _ (hsl c hc _ (inRange_ofLt hi)).1).1
    · refine ProverX64V3Clmul.Trace.apart_symm (ProverX64V3Clmul.Trace.apart_of_not_inRange (by decide) (by decide)
        fun i hi hin ↦ ?_)
      exact (hpb _ (hpl (hWp (.inr (inRange_ofLt hi))))).1 (hsl c hc _ hin).1
  -- The job.
  have hroom : CounterRoom T job.tasks 0 := by
    have := hJ.small
    refine ⟨Nat.zero_le _, ?_⟩
    rcases Nat.le_total T (job.tasks / 4) with hle | hle
    · rw [Nat.max_eq_right hle]; omega
    · rw [Nat.max_eq_left hle]; omega
  have hDA : DispatchAt rt Sd T sc.tbs sc.off job cell σ l wp o m K.Slot (fun _ ↦ False)
      (Host.addrOf (k + C.ret + C.out)) JO
      (Quiet.Inv K (k + C.ret) C.table) stop := {
    pre := hDP
    cellEq := E.ready.1.2.2.2.2.1
    rtAt := hrt1
    tls := htls1
    cells := E.ready.2.1
    loc := fun q hq ↦ (hstk q (hsub q hq)).2
    there := hthere
    room := hroom
    entry0 := by rw [hrdi]; exact hentry1
    exited0 := by rw [hrdi]; exact hpw (by decide) (by decide) (by decide) O.pub.exited
    opened := ⟨_, hopen⟩
    quiet := by
      rw [hrdi]
      refine Quiet.quietWait_of (K := waitCtx C pool m) (o := C.out) (kn := []) (Quiet.Frag.of_placed hp C.ret
          (C.out + 1)) hKok ?_
        (fun r n h ↦ by cases h) hret1 hC.chk
      have hal : (reg (KO.view C.fins (Host.addrOf (k + C.ret)) o.data) .rdi).toNat % 128 = 0 := by
        rw [show reg (KO.view C.fins (Host.addrOf (k + C.ret)) o.data) .rdi = pool from hvr.1]
        exact hal
      rw [hm]
      exact Open.saved_of (K := KO.seen C.fins (Host.addrOf (k + C.ret)) o.data) hal hvr.1 hvr.2.1
    stops := hst
    slots := fun _ _ ↦ slotsOk_since hT E' Lm hSO
    pool := fun _ _ ↦ barFix_of_since hT E' Lm hSO }
  refine (hJ.run hDA hJm fun stk mem ↦ ⟨fun q hq ↦ ?_, fun q hq ↦ ?_, hJ.reads, fun c q hc hq ↦ ?_⟩).mono fun st3 h3 ↦
      ?_
  · show (m.dmem.get? q).isSome
    rw [hJm q hq]
    exact (hJ.byte q hq).1.mapped
  · have hb := (hJ.byte q hq).1
    obtain ⟨h1, h2⟩ := BarFix.free_net (job := job) (S' := Sd) (c0 := 0) (stk := stk) (mem := mem) (slot := K.Slot)
      (priv := fun _ ↦ False) (stop := stop) hT E' Lm hSO.rdi (by rw [ed]; exact hb.pool) hb.off.2.1 not_false
    exact ⟨fun hs ↦ hb.stack (by have := (hsm q).1 (ProverX64V3Clmul.Trace.scratchRet_of_scratch hs); omega), h2, h1,
        hb.off⟩
  · obtain ⟨hj, hw⟩ := hJ.writes c q hc hq
    have hb := (hJ.byte q hj).1
    have hlo := wrL q hw hj
    refine ⟨hj, free_write (rt := rt) (S' := Sd) (σ := σ) (sc := sc) (md := m) (job := job) (lines := l) (c0 := 0)
      (stk := stk) (mem := mem) (slot := K.Slot) (priv := fun _ ↦ False) (stop := stop)
      (by rw [ed]; exact fun hx ↦ (pool_firm h hx (pool_mapped h hT hx)).1 hlo) hb.off.2.1 (fun hv ↦ ?_)
      (fun hr ↦ ?_) (fun hsl ↦ ?_) fun hr ↦ ?_⟩
    · rw [hJ.vtable] at hv
      exact rol q (.inr (.inr (.inl (slot_vtable hv)))) hlo
    · rw [hrspm] at hr
      exact (stk0 q (hrow hr).1).2 hlo
    · exact (stk0 q (hKs q hsl).1).2 hlo
    · exact rol q (.inr (.inl hr)) hlo
  · rcases h3 with hstop | ⟨hpc3, hI3, hw3, hend, hwk⟩
    · exact .inl hstop
    obtain ⟨o1, o2, o3, o4⟩ := wait_out hC hp hI3 hpc3
    have e8 : rspOf m + 8#64 = rspOf m0 := by rw [hrspm, BitVec.sub_add_cancel]
    have kp : ∀ r ∈ C.keep, reg st3.data r = reg o.data r := fun r hr ↦ (o2 r (hkpm r hr).2 (.inr hr)).trans
        (hkpm r hr).1
    refine .inr ⟨m, {
      rspm := hrspm
      rdim := hrdi
      map := fun q ↦ by rw [hm]; exact Open.view_mapped hKOk hMem q
      view := hW
      jview := hJm
      pc := by rw [hpc3, Nat.add_assoc]
      rsp := o1.trans e8
      pR := (o2 _ hC.cert.2.2.2 (.inl rfl)).trans hpRm
      lk := fun r hr ↦ (kp r (keep_or.2 (.inl hr))).trans (O.pub.lk r hr)
      kept := fun r hr ↦ (kp r (keep_or.2 (.inr hr))).trans (O.pub.kept' r (keptR_iff.2 hr))
      waits := fun r j hr ↦ by rw [o4 r j hr, e8]
      df := o3
      waited := by rwa [hrdi] at hw3
      ends := hend
      woken := hwk }⟩

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.disp_run

end ProverAsm.Layout.X64.Build.Disp
