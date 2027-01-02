module

public import ProverAsm.Layout.X64.Build.Disp.Open
public import ProverAsm.Layout.Jobs.WordsEff
public import ProverAsm.Bus.X64.Kit
public import ProverAsm.Runtime.ClaimIn
public import ProverAsm.Heavy
public import ProverAsm.Layout.X64.Build.Jobs.WordsEff
public import ProverAsm.Runtime.X64.DispSite.End
public import ProverAsm.Runtime.X64.DispSite.On
public import ProverAsm.Runtime.X64.PlacedBut
public import ProverAsm.Runtime.X64.DispSite.Site

/-!
# A dispatch of the build, whatever its job (x86-64)

- `JobAt`: what a job must say at a site of the build; `SiteEnd`: the state at the site's end, a point along the build
(`PastL`).
- `pt_of`: a point along the build is one before a dispatch (`Runtime.X64.DispSite.Pt`), whose function gives back
`a.taken`.
- `site_run`: **a whole site**, from the generic `Runtime.X64.DispSite.site_run`.
-/

namespace ProverAsm.Layout.X64.Build.Disp

open NativeRustcX64 NativeRustcX64.Sym
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64 ProverAsm.Contract.Layout
open ProverAsm.Statement.Build.X64
open ProverAsm.Contract.Layout (WordsHole)
open ProverX64V3Clmul.Prove.CpuProveExecution (code)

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
  tasks : job.tasks = (reg s C.tk).toNat
  small : job.tasks < 2 ^ 62
  byte : ∀ q, J q → JobByte S σ0 T pool wp cell sc m0 l σ s q ∧ ¬ FrW C (rspOf m0) q
  reads : ∀ c q, ClaimOf T job.tasks c → R c q → J q ∨ CallGot q
  writes : ∀ c q, ClaimOf T job.tasks c → W c q → J q ∧ Wr q
  wr : ∀ q, Wr q → LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q
  run : ∀ {o : MachineState} {m : MachineData} {slot : BitVec 64 → Prop} {out : Int64} {J₀ I : MachineState → Prop},
    DispatchAt rt Sd T sc.tbs sc.off job cell σ l wp o m slot (ProverAsm.Runtime.X64.DispSite.PrivW C (rspOf m0)) out J₀ I stop →
        (∀ q, J q → m.dmem.get? q = s.dmem.get? q) →
    (∀ q, (m.dmem.get? q).isSome = (s.dmem.get? q).isSome) →
    (∀ stk mem, JobOk (dispOf rt Sd T sc.tbs sc.off job cell σ l 0 m slot (ProverAsm.Runtime.X64.DispSite.PrivW C (rspOf m0)) stop stk mem) J R W) →
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ st.pc = out ∧ I st ∧ (∃ j, Waited (reg m .rdi) j st.data.dmem) ∧
      (∃ σ' l', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m { m with dmem := st.data.dmem }
          σ' l') ∧
      Woken T wp σ.thr m.dmem st.data.dmem) o
  loc : ∀ {m m' : MachineData} {σ' : RtState} {l' : Nat → BitVec 64 × Nat},
    DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ' l' →
        (∀ q, J q → m.dmem.get? q = s.dmem.get? q) →
    ∀ q, ¬ WordsHole Sd T σ l (LateFree σ wp T sc.tbs) m q → ¬ Wr q → m'.dmem.get? q = m.dmem.get? q

/-- **The site's end**, from the state `s` before the publication. -/
structure SiteEnd [Host] (C : SiteC) (k : Nat) (rt : Runtime) (S : Nat) (σ0 : RtState) (T : Nat) (pool wp cell : BitVec
    64) (sc : Scratches)
    (a : BuildArgs) (it : BitVec 64) (m0 : MachineData) (l : Nat → BitVec 64 × Nat) (fr : List (BitVec 64 × Nat))
    (Ex : BitVec 64 → Prop)
    (σ : RtState) (Sd : Nat) (job : Job) (J : BitVec 64 → Prop) (eff : Claim → DataMem → DataMem) (Wr : BitVec 64 →
    Prop) (s : MachineData)
    (σ1 : RtState) (l1 : Nat → BitVec 64 × Nat) (st : MachineState) : Prop where
  pc : st.pc = Host.addrOf (k + C.fin)
  rsp : rspOf st.data = rspOf m0
  df : st.data.df = false
  regs : ∀ p ∈ C.regs, reg st.data p.1 = p.2.val C.slots s (rspOf m0) p.1
  past : PastL rt S σ0 T pool wp cell sc a it m0 l1 fr Ex σ1 st.data
  live : ∀ b ∈ σ.live, (∀ i < T, b ≠ lineBlock (l i)) → b ∈ σ1.live
  lines : (∀ i < T, ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → ¬ Wr q) → ∀ i < T, l1 i = l i
  same : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → ¬ Wr q → ¬ FrW C (rspOf m0) q → st.data.dmem.get? q =
      s.dmem.get? q
  mapped : ∀ q, JobByte S σ0 T pool wp cell sc m0 l σ s q → (st.data.dmem.get? q).isSome
  ends : ∃ m m', DrainEnd Sd T job 0 eff (LateFree σ wp T sc.tbs) rt σ sc.tbs sc.off l m m' σ1 l1 ∧
      (∀ q, J q → m.dmem.get? q = s.dmem.get? q) ∧
    (∀ q, J q → ¬ WordsHole Sd T σ l (LateFree σ wp T sc.tbs) m q) ∧ ∀ q, J q → st.data.dmem.get? q = m'.dmem.get? q

end

public section

section
variable [Kraken.Labels] {rt₀ rt : Runtime} {S : Nat} {σ0 σ : RtState} {T : Nat} {cold : Option Nat} {pool wp cell tb
    : BitVec 64}
    {sc : Scratches} {a : BuildArgs}
  {m0 d : MachineData} {l l' : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)} {Ex : BitVec 64 → Prop}

/-- `PastL` reads the lines of the `T` workers only. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.congr_lines (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc a
    m0)
    (P : PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ d) (he : ∀ i < T,
        l' i = l i) :
    PastLAt cold rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l' fr Ex σ d := by
  refine .of_parts h P.sub P.tab P.rt.1 P.live P.own (fun i hi q hq ↦ P.lines i hi q (by rwa [he i hi] at hq)) P.new
      P.threads P.hole P.kept
    (fun hT ↦ ?_) (fun i hi ↦ ?_) P.idle (fun q hq hm ↦ P.same q ?_) P.same
  · have L := P.since hT
    exact ⟨L.kept, L.own, fun i hi q hq ↦ L.lines i hi q (by rwa [he i hi] at hq), L.threads, L.workers, L.started, L.ids⟩
  · obtain ⟨t1, t2, t3, t4, t5, t6, t7⟩ := P.tls i hi
    rw [he i hi]
    refine ⟨t1, t2, fun j hj hne ↦ ?_, t4, t5, t6, t7⟩
    rw [he j hj]
    exact t3 j hj hne
  · have hb : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := .inl (.inr hq)
    have hx := pool_byte h hb
    have hf := pool_firm h hb hm
    rintro (hy | hy | hy | ⟨r, hr, hy⟩ | hy)
    · exact static_dispatch h hq hm hy
    · exact hx.2.2.1 hy
    · exact hx.2.2.2.1 hy
    · exact hx.2.2.2.2.2.2 ⟨r, P.sub r hr, hy⟩
    · exact hf.2 (P.tab q hy)

/-- **No line now is a live block of the start** that is none of its lines and that the fragment has not given back.
-/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.live_ne (h : BuildPreAt cold rt₀ S σ0 T pool wp cell tb sc
    proveBuildLoc
    a m0)
    {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr Ex σ d) {b : BitVec 64 × Nat} (hb : b ∈ σ0.live)
    (h1 : b ∉ sc.blocks T) (h2 : b ∉ fr) {i : Nat}
    (hi : i < T) : b ≠ lineBlock (l i) := fun he ↦ by
  obtain ⟨hla, hld, hlm⟩ := h.rtPre.2.2.1
  have hbm := hlm b hb
  have h0 : InRange b.1 b.2 b.1 := by
    unfold InRange
    rw [BitVec.sub_self]
    exact hbm.2.2.2.2.1
  rcases P.lines i hi b.1 (he ▸ h0) with (hx | hx | ⟨j, hj, hx⟩) | ⟨r, hr, hx⟩
  · have := hla b hb _ h0
    rw [BarFix.at_off] at this
    exact this hx
  · exact unm_none hx (BarFix.mapped hbm.1 h0)
  · exact live_not_both ⟨hla, hld, hlm⟩ hb ((lines0 h j hj).2.1 (line_pos hx)) (fun hbe ↦
      h1 (List.mem_map.2 ⟨j, List.mem_range.2 hj, hbe.symm⟩)) h0
      hx
  · exact live_not_both ⟨hla, hld, hlm⟩ hb (taken_live h (P.sub r hr)) (fun hbe ↦ h2 (hbe ▸ hr)) h0 hx

end

section
variable [Host] {C : SiteC} {k : Nat} {rt₀ rt : Runtime} {S Sd : Nat} {σ0 σ σ1 : RtState} {T : Nat} {cold : Option Nat}
    {pool wp cell tb : BitVec 64} {sc : Scratches}
  {a : BuildArgs} {m0 : MachineData} {l l1 : Nat → BitVec 64 × Nat} {fr : List (BitVec 64 × Nat)}
      {Ex : BitVec 64 → Prop} {s : MachineData}
  {st : MachineState} {q : BitVec 64}

/-- The live blocks of the start but its lines and the blocks of `a.taken` are live. -/
theorem _root_.ProverAsm.Layout.X64.Build.PastLAt.liveT {it : BitVec 64}
    (P : PastLAt cold rt S σ0 T pool wp cell sc a it m0 l fr
    Ex σ s) :
    ∀ b ∈ σ0.live, (∀ i < T, b ≠ lineBlock (sc.lines i)) → b ∉ a.taken → b ∈ σ.live := fun b hb h1 h2 ↦
  P.live b hb (fun hx ↦ by
    obtain ⟨i, hi, he⟩ := List.mem_map.1 hx
    exact h1 i (List.mem_range.1 hi) he.symm) fun hx ↦ h2 (P.sub b hx)

/-- What a dispatch only reads is not loose, and no byte of the scratches. -/
theorem ro_firm (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    {v : Label × Label}
    (hv : v ∈ buildJobVtables) (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    (hq : ReadOnly cell v.1 q) :
    ¬ LooseA σ0 T sc a m0 q ∧ ¬ InRegions (sc.regions T) q := by
  have hm := (P.statics h hS8 hT hv hq).2.1
  have key : ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧ ¬ InRegions a.taken q := by
    have sh : PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q → ¬ σ0.own q ∧ ¬ InRegions (sc.regions T) q ∧
        ¬ InRegions a.taken q := fun hb ↦
      have := pool_byte h hb; ⟨this.1, this.2.2.2.2.2.1, this.2.2.2.2.2.2⟩
    rcases hq with (hq | hq | hq) | hq | hq | hq
    · exact sh (.inl (.inr (.inl hq)))
    · exact sh (.inl (.inr (.inr (.inl hq))))
    · exact sh (.inl (.inr (.inr (.inr (.inl hq)))))
    · have hx := ro_byte h hT hq
      exact ⟨hx.1, (h.frame.sharedApart.2.2.2.2.1 hT q hq).2.2.2.1, (h.entryOk hv).ro hT q hq⟩
    · have hr : (addrOf v.1, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
          ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
              List.mem_append_left _ (List.mem_append_left _
        (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)))
      exact ⟨(region_off h (List.mem_append_right _ hr) (vt_in hq)).2.1, back_scratch h hr (vt_in hq), back_taken h hr
          (vt_in hq)⟩
    · exact sh (.inl (.inr (.inr (.inr (.inr hq)))))
  refine ⟨fun hl ↦ ?_, key.2.1⟩
  rcases hl with (h1 | h1 | ⟨i, hi, h1⟩) | h1
  · exact key.1 h1
  · exact unm_none h1 hm
  · exact key.2.1 ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_of_mem _ List.mem_cons_self⟩, h1⟩
  · exact key.2.2 h1

/-- **A point along the build is one before a dispatch.** -/
theorem pt_of (hC : SiteB C) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    {tr : Label}
    (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s) (hSd : Sd + drainFrame + 8 ≤
    S) :
    ProverAsm.Runtime.X64.DispSite.Pt C rt (S + 2880) σ0 T pool wp cell sc (entryM m0) (rspOf m0) Sd l σ s a.taken := by
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have ed := entryM_dmem m0
  have hr : (addrOf C.vt, vtableCall + 8) ∈ ProverAsm.Statement.vtableRegions buildVtables ++
      ProverAsm.Statement.tlsIndexRegions [addrOf inTaskTlsIndexLabel] ++ buildRod :=
          List.mem_append_left _ (List.mem_append_left _
    (List.mem_map_of_mem (f := fun v : Label × Nat ↦ (addrOf v.1, v.2)) (jobVtable_mem hv)))
  exact {
    two := hT
    entry := ⟨_, h.entryOk hv⟩
    top := by rw [hC.frame]; exact h2
    low := by omega
    align := h.2.1
    stk := fun q hq1 hq2 ↦ (entry_scratch h).2 (by rw [hC.frame] at hq2; omega)
    since := by rw [ed]; exact P.since hT
    live := P.liveT
    rt := P.rt.1
    tls := P.tls
    idle := P.idle hT
    ro := fun q hq ↦ by rw [ed]; exact (P.statics h (by omega) hT hv hq).1
    vt := fun q hq ↦ by rw [ed]; exact (back_byte h (by omega) hr (vt_in hq)).2
    gpc := (lab_ok h (by omega) (q := (globalPanicCountLabel, 82, 8)) (by decide)).1
    kn := fun x hx ↦ by rw [hC.kn] at hx; cases hx }

/-- What the workers' starts leave free is the pool's. -/
theorem late_free (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hT : 2 ≤ T)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s) (hq : LateFree σ wp T sc.tbs
    q) :
    PoolLate σ0 pool wp T sc.tbs m0.dmem q := by
  have hanw : NoWrap wp (workerBytes * T) := (h.2.2.2.2.1.1.2.1 hT).pool.2.2.2.2.2.2.2.2.2.2.1
  rcases hq with hq | ⟨i, -, hi, hq⟩
  · exact .inr ⟨hT, lateMem_same (P.since hT).threads hq⟩
  · refine .inl ⟨hT, .inr (.inl ?_)⟩
    have h1 := Nat.mul_le_mul_left workerBytes (Nat.succ_le_of_lt hi)
    unfold NoWrap workerBytes at hanw
    unfold InRange workerBytes at hq ⊢
    unfold workerBytes at h1
    bv_omega

/-- **A byte that a claim writes** is off the site's stack, the pool and what the dispatch only reads. -/
theorem wr_ok (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S) (hT : 2 ≤ T)
    {tr : Label}
    (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    (hq : LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q) :
    ¬ scratchRet (entryM m0) (S + 2880) q ∧ ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q ∧ ¬ ReadOnly cell C.vt q :=
        by
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hscr : ∀ {q}, scratchRet (entryM m0) (S + 2880) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat +
      2888 := entry_scratch h
  have hsR : ∀ {q}, scratchRet m0 S q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat + 8 := fun {q} ↦ by
    unfold scratchRet
    rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
    omega
  rw [hscr]
  rcases hq with hl | ⟨i, hi, hc⟩
  · have hl := loose_mono P.sub hl
    refine ⟨fun hx ↦ ?_, fun hx ↦ (pool_firm h hx (pool_mapped h hT hx)).1 hl, fun hx ↦ (ro_firm h hS8 hT hv P hx).1 hl⟩
    by_cases hlt : q.toNat < (rspOf m0).toNat
    · exact (stack_firm h (hsR.2 (by omega))).2 hl
    · exact (frame_firm h hS8 (.inl (h.frame.inFrag_iff.2 (by omega)))).2 hl
  · have hr : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hc⟩
    exact ⟨fun hx ↦ (h.entryOk hv).scr q hr (hscr.2 hx), fun hx ↦ (pool_byte h hx).2.2.2.2.2.1 hr, fun hx ↦
        (ro_firm h hS8 hT hv P hx).2 hr⟩

/-- The site's job vtable at the entry. -/
theorem vt_entry (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) {v : Label × Label}
    (hv : v ∈ buildJobVtables) :
    VtableSlotAt m0.dmem (addrOf v.1) vtableCall (Kraken.Labels.label! v.2) :=
        h.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 _ hv

/-- **The build's job is one of the generic site's.** -/
theorem job_of (hC : C.tkO = none ∧ C.cert.wr = []) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSd : Sd + drainFrame + 8 ≤
    S) (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hent : job.entry = Kraken.label! tr) (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ
    Sd job J R W eff Wr stop s) :
    ProverAsm.Runtime.X64.DispSite.JobAt C rt (S + 2880) σ0 T pool wp cell sc (entryM m0) (rspOf m0) Sd l σ job J R W
        eff Wr stop s where
  data := hJ.data
  vtable := hJ.vtable
  entry := by
    rw [hent, entryM_dmem m0]
    exact vt_entry (v := (C.vt, tr)) h hv
  tasks := by unfold ProverAsm.Runtime.X64.DispSite.SiteC.tkVal; rw [hC.1]; exact hJ.tasks
  small := hJ.small
  byte := fun q hq ↦ by
    obtain ⟨hb, hf⟩ := hJ.byte q hq
    exact ⟨hb.mapped, by rw [entryM_dmem m0]; exact hb.pool, hb.off, fun hx ↦ hb.stack (by omega), hf⟩
  reads := hJ.reads
  writes := hJ.writes
  wr := fun q hq ↦ by rw [entryM_dmem m0]; exact wr_ok (C := C) h hS8 hT hv P (hJ.wr q hq)
  run := fun {_ _ _ _ _ _} ↦ by
    rw [show ProverAsm.Runtime.X64.DispSite.PrivW C (rspOf m0) = fun _ ↦ False from funext fun _ ↦ eq_false fun ⟨_, hx, _⟩ ↦ by rw [hC.2] at hx; exact absurd hx List.not_mem_nil]
    exact hJ.run
  loc := hJ.loc

/-- **The point after a site.** -/
theorem past_of (hC : SiteB C) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a m0) (hS8 : 8 ≤ S)
    (hSd : Sd + drainFrame + 8 ≤ S)
    (hT : 2 ≤ T) {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables)
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s)
    {job : Job} {J : BitVec 64 → Prop} {eff : Claim → DataMem → DataMem} {Wr : BitVec 64 → Prop}
    (hwr : ∀ q, Wr q → LooseF σ0 T sc fr m0 q ∨ ∃ i < T, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q)
    (E : ProverAsm.Runtime.X64.DispSite.SiteEnd C k rt T pool wp cell sc (rspOf m0) Sd l σ job J eff Wr s σ1 l1 st) :
    PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l1 fr Ex σ1 st.data := by
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have hfrs : ∀ {q}, FrW C (rspOf m0) q → Fragment.InFrag m0 2888 q := fun hq ↦ h.frame.inFrag_iff.2 (by
    have := (frame_iff h).1 (frW_frame hC hq)
    omega)
  obtain ⟨s1, s2, s3, s4, s5, s6, s7⟩ := E.step
  have rl : ∀ {q}, RtMem σ T l s.dmem q → LooseF σ0 T sc fr m0 q := fun {q} hx ↦ by
    rcases hx with hx | hx | ⟨i, hi, hx⟩
    · exact P.own q hx
    · exact P.none hx
    · exact P.lines i hi q hx
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inl ⟨hT, .inl hq⟩)
  have late : ∀ {q}, PoolLate σ0 pool wp T sc.tbs m0.dmem q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hx ↦
    hx.elim (fun hx ↦ .inl (.inl hx)) fun hx ↦ lateMem_bytes hx.1 hx.2
  have hstat : ∀ {q}, DispatchStatics cell q ∨ InRange (addrOf globalPanicCountLabel) 8 q → st.data.dmem.get? q =
      m0.dmem.get? q := fun hx ↦
    (E.statics _ hx).trans (P.statics h hS8 hT hv (hx.imp_right fun hx ↦ .inr (.inr hx))).1
  have etb : ∀ i < T, σ.tls i = sc.tbs i := fun i hi ↦ by
    rw [P.threads.1]; exact (h.2.2.2.2.1.tls i hi).2.2.2.2.1
  refine .of_parts h P.sub P.tab s1 (fun b hb h1 h2 ↦ s4 b (P.live b hb h1 h2) fun i hi ↦ P.live_ne h hb h1 h2 hi)
      (fun q hq ↦ rl (s5 q hq))
    (fun i hi q hq ↦ rl (s3 i hi q hq)) (fun b hb hn q hq ↦ ?_) ⟨s7.1.trans P.threads.1, s7.2.trans P.threads.2⟩
    (fun q hh hu ↦ E.hole q hh (P.hole q hh hu)) (fun q hn hm ↦ E.kept q (fun hx ↦ hn (rl hx)) (P.kept q hn hm))
    (fun _ ↦ (P.since hT).trans ⟨fun q hn hm ↦ E.kept q (fun hx ↦ hn (.inl hx)) hm, fun q hq ↦ .inl (s5 q hq),
    fun w hw q hq ↦ .inl (s3 w hw q hq),
      s7,
      E.idle.workers.2.trans (P.idle hT).workers.2.symm, fun i hi ho ↦ E.woken.started E.arr0 hi ho,
      fun h0 ↦ (E.ids (h0.congr_tbs etb)).congr_tbs fun i hi ↦ (etb i hi).symm⟩) s2 (fun _ ↦
          E.idle) (fun q hq _ ↦ ?_) fun q hn ↦
        ?_
  · by_cases hb1 : b ∈ σ.live
    · exact P.new b hb1 hn q hq
    · exact rl (s6 b hb hb1 q hq)
  · rcases hq with hq | hq | hq | hq
    · exact hstat (.inl (.inl hq))
    · exact hstat (.inl (.inr (.inl hq)))
    · exact hstat (.inl (.inr (.inr hq)))
    · exact hstat (.inr hq)
  · have nl : ¬ LooseF σ0 T sc fr m0 q := by
      rintro ((hx | hx | ⟨i, hi, hx⟩) | hx)
      · exact hn (.inl (.inr (.inl hx)))
      · exact hn (.inl (.inr (.inr (.inl hx))))
      · exact hn (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inr hx⟩))))))
      · exact hn (.inr (.inr (.inr (.inl hx))))
    refine (E.off q (fun hx ↦ hn (.inl (.inr (.inr (.inr (.inl (.inl ⟨hT, .inl hx⟩))))))) (fun hx ↦
        hn (.inl (.inr (.inr (.inr (.inl
      (late_free h hT P hx))))))) (fun hx ↦ hn (.inl (.inl ?_))) (fun hx ↦ nl (rl hx)) (fun hw ↦ ?_) fun hx ↦
          hn (.inr (.inl (hfrs hx)))).trans
        (P.same q hn)
    · unfold scratch
      rw [Sym.inRange_iff (by rw [Fragment.sub_toNat h1]; omega), Fragment.sub_toNat h1]
      omega
    · rcases hwr q hw with hx | ⟨i, hi, hx⟩
      · exact nl hx
      · exact hn (.inl (.inr (.inr (.inr (.inr (.inl ⟨i, hi, .inl hx⟩))))))

/-- **A whole site**, from the test of `POOL` to its end, or to a stop of the job's claims, with the opening and the end of the wait on the way. -/
theorem site_visitsOf (hC : SiteB C) {f : List Directive} (hp : Placed f k) (hf : (C.on f).Ok) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables) {s : MachineState}
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd +
    drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun o ↦ ProverAsm.Runtime.X64.DispSite.AtOpen C k rt σ0 T pool wp cell sc (entryM m0) a.taken (rspOf m0) l σ s.data o ∧
      Eventually (step1 Host.exe) (fun w ↦ stop w ∨
        ProverAsm.Runtime.X64.DispSite.JoinAt C k rt T pool wp sc (rspOf m0) l σ Sd job J eff Wr s.data o w ∧
        Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
          (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ Sd job J eff Wr s.data σ1 l1 st) w) o) s := by
  have hS8 : 8 ≤ S := by omega
  have h1 := h.rtPre.1.1
  have h2 : (rspOf m0).toNat + 2888 ≤ 2 ^ 64 := h.frame.2.1
  have Q := pt_of hC h hT hv P hSd
  have hfrs : ∀ {q}, FrW C (rspOf m0) q → Fragment.InFrag m0 2888 q := fun hq ↦ h.frame.inFrag_iff.2 (by
    have := (frame_iff h).1 (frW_frame hC hq)
    omega)
  have hscr : ∀ {q}, scratchRet (entryM m0) (S + 2880) q ↔ (rspOf m0).toNat - S ≤ q.toNat ∧ q.toNat < (rspOf m0).toNat +
      2888 := entry_scratch h
  refine (ProverAsm.Runtime.X64.DispSite.site_visits_on hf hp Q hpc hrsp hdf hbud hst (job_of hC.plain h hS8 hSd hT hv
      P hent hJ)).mono fun o ⟨O, ho⟩ ↦ ⟨O, ho.mono fun w hw ↦ hw.imp_right fun ⟨hw, hs⟩ ↦ ⟨hw, hs.mono fun st ⟨σ1, l1, E⟩ ↦ ⟨σ1, l1, ?_⟩⟩⟩
  have past := past_of hC h hS8 hSd hT hv P hJ.wr E
  obtain ⟨-, s2, -, s4, -⟩ := E.step
  have hpl : ∀ {q}, InRange pool poolBytes q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hq ↦
      .inl (.inl ⟨hT, .inl hq⟩)
  have late : ∀ {q}, PoolLate σ0 pool wp T sc.tbs m0.dmem q → PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hx ↦
    hx.elim (fun hx ↦ .inl (.inl hx)) fun hx ↦ lateMem_bytes hx.1 hx.2
  have nrt : ∀ {q}, (s.data.dmem.get? q).isSome → OffRt σ T sc.tbs sc.off l q → ¬ RtMem σ T l s.data.dmem q := by
    rintro q h1 h2 (h3 | h3 | ⟨i, hi, h3⟩)
    · exact h2.1 h3
    · rw [← Option.not_isSome, h1] at h3; cases h3
    · exact h2.2.2 i hi (.inr h3)
  refine {
    pc := E.pc
    rsp := E.rsp
    df := E.df
    regs := E.regs
    past := past
    live := s4
    lines := fun hnw i hi ↦ ?_
    same := fun q hb hw hf ↦ E.off q (fun hx ↦ hb.pool (hpl hx)) (fun hx ↦ hb.pool (late (late_free h hT P hx)))
        (fun hx ↦ hb.stack (by omega))
      (nrt hb.mapped hb.off) hw hf
    mapped := fun q hb ↦ E.kept q (nrt hb.mapped hb.off) hb.mapped
    ends := E.ends }
  -- a line is what its cell says, and the dispatch writes no cell
  obtain ⟨t1, -, t3, t4, -⟩ := P.tls i hi
  obtain ⟨u1, -⟩ := s2 i hi
  have hs6 : ∀ q, InRange (scratchCell (sc.tbs i) sc.off) scratchCellBytes q → st.data.dmem.get? q = s.data.dmem.get?
      q := fun q hq ↦ by
    have hreg : InRegions (sc.regions T) q := ⟨_, List.mem_flatMap.2 ⟨i, List.mem_range.2 hi, List.mem_cons_self⟩, hq⟩
    have npb : ¬ PoolBytes σ0 T pool wp cell sc.tbs m0.dmem q := fun hb ↦ (pool_byte h hb).2.2.2.2.2.1 hreg
    refine E.off q (fun hx ↦ npb (hpl hx)) (fun hx ↦ npb (late (late_free h hT P hx))) (fun hx ↦ (h.entryOk hv).scr q
        hreg (hscr.2 (by omega))) ?_
      (hnw i hi q hq) fun hx ↦ (h.frame.byte (hfrs hx)).2 hreg
    rintro (hx | hx | ⟨w, hw, hx⟩)
    · exact (t4 q hq).1 hx
    · rw [← Option.not_isSome, BarFix.mapped t1.2.2.2.2.2.2.2.2.1 hq] at hx; cases hx
    · by_cases hiw : i = w
      · exact (t4 q hq).2 (hiw ▸ hx)
      · exact t3 w hw hiw q (.inl hq) (.inr hx)
  have word : ∀ {c x y : Nat}, c + 8 ≤ scratchCellBytes → WordAt st.data.dmem (scratchCell (sc.tbs i) sc.off +
      BitVec.ofNat 64 c) 8 x →
      WordAt s.data.dmem (scratchCell (sc.tbs i) sc.off + BitVec.ofNat 64 c) 8 y → x = y := fun hc hx hy ↦
    hx.2.symm.trans ((hy.of_agree fun j hj ↦ hs6 _ (by
      rw [BitVec.add_assoc, ← BitVec.ofNat_add]
      exact inR _ (by omega))).2)
  exact Prod.ext (BitVec.eq_of_toNat_eq (word (c := 16) (by decide) u1.2.2.1 t1.2.2.1)) (word (c := 8) (by decide)
      u1.2.1 t1.2.1)

/-- `site_visitsOf` where the function is placed. -/
theorem site_visits (hC : SiteB C) (hp : Placed code k) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables) {s : MachineState}
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd +
    drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun o ↦ ProverAsm.Runtime.X64.DispSite.AtOpen C k rt σ0 T pool wp cell sc (entryM m0) a.taken (rspOf m0) l σ s.data o ∧
      Eventually (step1 Host.exe) (fun w ↦ stop w ∨
        ProverAsm.Runtime.X64.DispSite.JoinAt C k rt T pool wp sc (rspOf m0) l σ Sd job J eff Wr s.data o w ∧
        Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
          (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ Sd job J eff Wr s.data σ1 l1 st) w) o) s :=
  site_visitsOf hC hp (hC.code ▸ hC.toOk) h hT hv P hpc hrsp hdf hSd hbud hst hent hJ

/-- `site_visitsOf` where the function is placed but for its directive `c`: the checks hold whatever `c` is (`hX`). -/
theorem site_visitsB (hC : SiteB C) {c : Nat} (hX : ∀ d, (C.on (List.set code c d)).Ok)
    (hp : PlacedBut c code k) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables) {s : MachineState}
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd +
    drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun o ↦ ProverAsm.Runtime.X64.DispSite.AtOpen C k rt σ0 T pool wp cell sc (entryM m0) a.taken (rspOf m0) l σ s.data o ∧
      Eventually (step1 Host.exe) (fun w ↦ stop w ∨
        ProverAsm.Runtime.X64.DispSite.JoinAt C k rt T pool wp sc (rspOf m0) l σ Sd job J eff Wr s.data o w ∧
        Eventually (step1 Host.exe) (fun st ↦ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
          (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ Sd job J eff Wr s.data σ1 l1 st) w) o) s := by
  rcases hp with hp | ⟨-, d, -, hp⟩
  · exact site_visits hC hp h hT hv P hpc hrsp hdf hSd hbud hst hent hJ
  · exact site_visitsOf hC hp (hX d) h hT hv P hpc hrsp hdf hSd hbud hst hent hJ

/-- **A whole site**, from the test of `POOL` to its end, or to a stop of the job's claims. -/
theorem site_run (hC : SiteB C) (hp : Placed code k) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables) {s : MachineState}
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd +
    drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
      Sd job J eff Wr s.data σ1 l1 st) s :=
  (site_visits hC hp h hT hv P hpc hrsp hdf hSd hbud hst hent hJ).bind fun _ h ↦ h.2.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦
    h.2.mono fun _ h ↦ .inr h

/-- `site_run` where the function is placed but for its directive `c`. -/
theorem site_runB (hC : SiteB C) {c : Nat} (hX : ∀ d, (C.on (List.set code c d)).Ok)
    (hp : PlacedBut c code k) (h : BuildPreAt .none rt₀ S σ0 T pool wp cell tb sc proveBuildLoc a
    m0)
    (hT : 2 ≤ T)
    {tr : Label} (hv : (C.vt, tr) ∈ buildJobVtables) {s : MachineState}
    (P : PastL rt S σ0 T pool wp cell sc a (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ s.data)
    (hpc : s.pc = Host.addrOf (k + C.start))
    (hrsp : rspOf s.data = rspOf m0) (hdf : s.data.df = false) (hSd : Sd + drainFrame + 8 ≤ S) (hbud : rt.budget ≤ Sd +
    drainFrame)
    {job : Job} {J : BitVec 64 → Prop} {R W : Claim → BitVec 64 → Prop} {eff : Claim → DataMem → DataMem}
    {Wr : BitVec 64 → Prop}
    {stop : MachineState → Prop} (hst : StopsOk stop) (hent : job.entry = Kraken.label! tr)
    (hJ : JobAt C rt S σ0 T pool wp cell sc m0 l fr σ Sd job J R W eff Wr stop s.data) :
    Eventually (step1 Host.exe) (fun st ↦ stop st ∨ ∃ σ1 l1, SiteEnd C k rt S σ0 T pool wp cell sc a
        (tb + addrOf inTaskDtpoffLabel) m0 l fr Ex σ
      Sd job J eff Wr s.data σ1 l1 st) s :=
  (site_visitsB hC hX hp h hT hv P hpc hrsp hdf hSd hbud hst hent hJ).bind fun _ h ↦ h.2.bind fun _ h ↦ h.elim (fun h ↦ .done _ (.inl h)) fun h ↦
    h.2.mono fun _ h ↦ .inr h

end

end

#guard_axioms ProverAsm.Layout.X64.Build.Disp.site_run

end ProverAsm.Layout.X64.Build.Disp
