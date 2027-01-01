module

public import ProverAsm.Commit.X64.Rows.DeepEnd
public import ProverX64V3Clmul.Ntt.RowsDisp.BrSite
public import ProverX64V3Clmul.Ntt.RowsDisp.Ends
public import ProverX64V3Clmul.Runtime.HoleDispatch
public import ProverX64V3Clmul.Ntt.Transform.PoGather
public import ProverAsm.Commit.X64.Ood.EvalCall

/-!
# `rows`: the premises of a dispatch, at a point after the entry

The record `Since` gives what a dispatch's site asks (`RowsDisp.Pre`), for the call whose base has the registers of the
entry and the memory at the site.

- `Since.back_reads`: a byte that the pool reads or its threads write is one at the entry.
- `Since.byte`: a byte off all that a dispatch may write (`RowsByte`) is so at the site.
- `Since.shared`: `SharedApart` at the site.
- `Since.pre`: the site's `Pre`, for each of the vtables of `rows`.
- `Since.taskOk`, `Since.headOk`: the facts of `IN_TASK`.
-/

namespace ProverAsm.Commit.X64.Rows

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg LeanVM.Parameters
open ProverAsm.Runtime ProverAsm.Statement.Commit ProverAsm.Statement.Commit.X64
open ProverAsm.Bus.X64.LayoutTables ProverAsm.Bus.X64.LayoutTables.Term
open ProverX64V3Clmul.Ntt.RowsDisp (Call PubSite TaskOk HeadOk)

set_option Elab.async false

@[expose] public section

/-- The dispatch's call at a site: the lines `ls`, `n` tasks, the registers of the entry, the memory `d`. -/
def siteCall (rt : Runtime) (S : Nat) (σ : RtState) (T : Nat) (pool wp cell : BitVec 64) (sc : Scratches)
    (ls : Nat → BitVec 64 × Nat) (n : Nat) (m0 : MachineData) (d : DataMem) : Call :=
  { rt, S, σ, T, pool, wp, cell, sc := { sc with lines := ls }, n, m0 := { m0 with dmem := d } }

section
variable [Host] {rt : Runtime} {S N start n nt : Nat} {σ0 σ : RtState} {T : Nat} {pool wp cell : BitVec 64}
  {sc : Scratches} {lane : Nat → Array K} {msg : List K} {ps : List Nat} {m0 : MachineData} {d : DataMem}
  {bs : List (BitVec 64 × Nat)} {W : BitVec 64 → Prop} {q : BitVec 64}

/-- The dispatcher's `WORKER_ID`. -/
theorem cell_eq (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) :
    cell = sc.tbs 0 + addrOf workerIdDtpoffLabel := hpre.2.2.2.1.1.2.2.2.2.1

/-- **What the pool reads and its threads write is data memory at the entry.** -/
theorem reads_mapped (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
    (hq : DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q) : (m0.dmem.get? q).isSome := by
  have hP := hpre.2.2.2.1
  rcases hq with hq | hq
  · exact PoolReady.reads_mapped hP (.inl hq)
  · obtain ⟨-, -, hrt, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := hpre
    exact ProverX64V3Clmul.Runtime.workerMem_mapped hP hrt.2.2.1.2.2 hsh.2.2.2.2.2 hq

/-- **A byte that the pool reads, or that its threads write, at a later point is one at the entry.** -/
theorem Since.back_reads {ls : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Since rt S σ0 T pool wp cell sc m0 σ ls bs W m)
    (hq : DispatchReads pool wp T cell m.dmem q ∨ WorkerMem σ wp T sc.tbs m.dmem q) :
    DispatchReads pool wp T cell m0.dmem q ∨ WorkerMem σ0 wp T sc.tbs m0.dmem q := by
  have hthr := h.disp.2.2.2.2.2.2.2
  have hst : ∀ {q}, StartMem σ T sc.tbs q → StartMem σ0 T sc.tbs q := fun {q} hq => by
    unfold StartMem at *
    rwa [hthr.2] at hq
  rcases hq with (hq | hq) | ⟨i, hi, ⟨hT, h0, ho, hq⟩ | hq⟩ | ⟨hT, hq⟩
  · rcases h.disp.2.2.2.1 q hq with hq | ⟨i, h0, hi, hq⟩
    · exact .inl (.inl hq)
    · exact .inr (.inr ⟨by omega, .inl ⟨i, h0, hi, .inl hq⟩⟩)
  · exact .inl (.inr hq)
  · have he := ((h.disp.2.2.1.1.2.2.2.2.2.2.1 hT).2.2.2 i h0 hi).2.2.1 ho
    rw [he, hthr.2] at hq
    exact .inr (.inr ⟨hT, .inl ⟨i, h0, hi, .inl hq⟩⟩)
  · exact .inr (.inl ⟨i, hi, .inr hq⟩)
  · exact .inr (.inr ⟨hT, hst hq⟩)

omit [Host] in
/-- A byte that is no memory of the runtime's at the entry. -/
theorem not_rtMem [Kraken.Labels] (hm : (m0.dmem.get? q).isSome) (ho : ¬σ0.own q) (hs : ¬InRegions (sc.regions T) q) :
    ¬RtMem σ0 T sc.lines m0.dmem q := by
  rintro (h | h | ⟨i, hi, h⟩)
  · exact ho h
  · exact not_none_of_some hm h
  · exact hs (Ood.inScratch_regions hi (.inr h))

theorem RowsByte.not_rt (h : RowsByte S σ0 T pool wp sc m0 q) : ¬RtMem σ0 T sc.lines m0.dmem q :=
  not_rtMem h.mapped h.own h.scr

theorem RowsByte.mine (h : RowsByte S σ0 T pool wp sc m0 q) : Mine [] σ0 S m0 q :=
  ⟨h.mapped, h.own, h.stack, not_inRegions_nil⟩

/-- **A byte of the scratches at a later point** is one of theirs at the entry, or of what the runtime could change. -/
theorem Since.lines_back {ls : Nat → BitVec 64 × Nat} {m : MachineData}
    (h : Since rt S σ0 T pool wp cell sc m0 σ ls bs W m) (hq : InRegions ({ sc with lines := ls }.regions T) q) :
    InRegions (sc.regions T) q ∨ RtMem σ0 T sc.lines m0.dmem q := by
  obtain ⟨r, hr, hx⟩ := hq
  obtain ⟨i, hi, hr⟩ := List.mem_flatMap.mp hr
  have hi := List.mem_range.mp hi
  rcases List.mem_cons.mp hr with rfl | hr
  · exact .inl (Ood.inScratch_regions hi (.inl hx))
  · rw [List.mem_singleton.mp hr] at hx
    exact .inr ((h.disp.2.2.2.2.1 i hi q hx).resolve_right not_inRegions_nil)

/-- **A region of the arguments but the result, or a table, is off all that a dispatch may write.** -/
theorem region_byte (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0) {ev tb : BitVec 64}
    (hN : NttAt m0.dmem (reg m0 .rsi) ev tb N) {r : BitVec 64 × Nat}
    (hr : r ∈ (rowsRegions m0 msg.length ps.length ev tb N ++
      ProverAsm.Statement.tableRegions runLayersTables).tail)
    (hq : InRange r.1 r.2 q) (hm : (m0.dmem.get? q).isSome) : RowsByte S σ0 T pool wp sc m0 q := by
  have hcell := cell_eq hpre
  have hstk : StackOk m0 S := hpre.2.2.1.1
  obtain ⟨-, -, -, -, ev', tb', hN', -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, hscr, -, hsh⟩ := hpre
  obtain ⟨rfl, rfl⟩ : ev = ev' ∧ tb = tb' := ProverX64V3Clmul.Ntt.Transform.ntt_unique hN hN'
  have hres : Apart (reg m0 .rdi) 24 r.1 r.2 := by
    have h := hR.pw
    rw [rowsRegions, List.cons_append, List.cons_append] at h
    rw [rowsRegions, List.cons_append, List.cons_append, List.cons_append, List.tail_cons] at hr
    rcases List.mem_append.mp hr with hr | hr
    · exact (List.pairwise_cons.mp h).1 r hr
    · exact hR.cross' (r := (reg m0 .rdi, 24)) (by
        rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self) hr
  have hrdi : NoWrap (reg m0 .rdi) 24 := (hR.entry (r := (reg m0 .rdi, 24)) (List.mem_append_left _ (by
    rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self))).1.1
  replace hr := List.mem_of_mem_tail hr
  obtain ⟨⟨hnw, hap⟩, hown, hgot⟩ := hR.entry hr
  obtain ⟨i, hi, rfl⟩ := InRange.exists hq
  refine ⟨hm, hown i hi, fun l hl j hj hx => ?_, fun hx => ?_, fun hx => hscr _ hx ⟨r, hr, hq⟩, fun hx => ?_,
    fun hx => not_both_of_apart hres hrdi hnw hx hq⟩
  · refine hgot l hl j hj ?_
    rw [BarFix.one hx]
    exact hq
  · exact Fragment.not_scratchRet_of_offStack hstk ⟨hnw, hap⟩ hq hx
  · rw [← hcell] at hx
    exact (hsh.2.2.2.1 _ hx).2.2.2 ⟨r, List.mem_append_right _ hr, hq⟩

/-! ## The site -/

section
variable (hpre : RowsPre rt S σ0 T pool wp cell sc N start n lane msg ps m0)
  (hmore : RowsMore S σ0 T pool wp sc N n ps m0) {ls : Nat → BitVec 64 × Nat}
  (hs : Since rt S σ0 T pool wp cell sc m0 σ ls bs W { m0 with dmem := d })
include hpre hs

/-- **A byte off all that a dispatch may write is so at the site.** -/
theorem Since.byte (hb : RowsByte S σ0 T pool wp sc m0 q) :
    (d.get? q).isSome ∧ ¬σ.own q ∧ GotApart q 1 ∧ ¬scratchRet m0 S q ∧
      ¬InRegions ({ sc with lines := ls }.regions T) q ∧
      ¬(DispatchReads pool wp T cell d q ∨ WorkerMem σ wp T sc.tbs d q) :=
  ⟨hs.kept q hb.not_rt hb.mapped, fun ho => hb.not_rt (hs.rtMem (.inl ho)), hb.got, hb.stack,
    fun hx => (hs.lines_back hx).elim hb.scr hb.not_rt,
    fun hx => hb.pool (by rw [← cell_eq hpre]; exact hs.back_reads hx)⟩

/-- **The memory that a dispatch reads, at the site**, where nobody has written what a worker's start only reads. -/
theorem Since.shared (hro : 2 ≤ T → ∀ q, ThreadRo q → d.get? q = m0.dmem.get? q) :
    SharedApart σ S pool wp T cell { sc with lines := ls } [] { m0 with dmem := d } [] := by
  have hmap := fun q hq => reads_mapped (q := q) hpre hq
  have hthr := hs.disp.2.2.2.2.2.2.2
  obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hsh⟩ := hpre
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hsh
  have hrg : ∀ {q}, InRegions ({ sc with lines := ls }.regions T ++ []) q →
      InRegions (sc.regions T) q ∨ RtMem σ0 T sc.lines m0.dmem q := fun h => by
    rw [List.append_nil] at h
    exact hs.lines_back h
  refine ⟨fun q hq => ?_, h2, h3, fun q hq => ?_, fun hT q hq => ?_, fun hT => ?_⟩
  · have hst := ((hs.disp.2.2.1.1.2.1 hq.1).statics q hq)
    rintro (h | h | h | h)
    · exact hst.1 (.inl h)
    · exact hst.1 (.inr (.inl h))
    · exact hst.1 (.inr (.inr h))
    · exact hst.2 h
  · have hq0 := hs.back_reads hq
    obtain ⟨ha, hb, hc, he⟩ := h4 q hq0
    have hr : ¬InRegions (sc.regions T) q := fun ⟨r, hr, hx⟩ => he ⟨r, List.mem_append_left _ hr, hx⟩
    have hno := not_rtMem (hmap q hq0) hb hr
    exact ⟨ha, fun ho => hno (hs.rtMem (.inl ho)), hc, fun hx => (hrg hx).elim hr hno⟩
  · obtain ⟨ha, hb, hc, he, -⟩ := h5 hT q hq
    have hno := not_rtMem ((h6 hT).1 q (.inr hq)) hb he
    exact ⟨ha, fun ho => hno (hs.rtMem (.inl ho)), hc, fun hx => (hs.lines_back hx).elim he hno,
      fun r hr => by cases hr⟩
  · have hst : ∀ {q}, StartMem σ T sc.tbs q → StartMem σ0 T sc.tbs q := fun {q} hq => by
      unfold StartMem at *
      rwa [hthr.2] at hq
    obtain ⟨g1, ⟨g2, g3⟩, g4⟩ := h6 hT
    have hag := (StartReady.of_agree (d' := d) h6 (fun _ q hq hm => ?_) hro) hT
    · refine ⟨fun q hq => hq.elim (fun hq => hag.1 q (.inl (hst hq))) fun hq => hag.1 q (.inr hq),
        ⟨fun q hq => g2 q (hst hq), g3⟩, hag.2.2⟩
    · obtain ⟨-, hb, -, he⟩ := h4 q (.inr (.inr ⟨hT, hq⟩))
      exact hs.kept q (not_rtMem hm hb fun ⟨r, hr, hx⟩ => he ⟨r, List.mem_append_left _ hr, hx⟩) hm

/-- **A byte off all that a dispatch may write keeps its value**, if the code itself has written the result and new
blocks only. -/
theorem Since.keeps (hW : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ RtMem σ0 T sc.lines m0.dmem q)
    (hb : RowsByte S σ0 T pool wp sc m0 q) : d.get? q = m0.dmem.get? q := hs.same q fun hx => by
  have hpool := hb.pool
  rw [← cell_eq hpre] at hpool
  rcases hx with (hx | hx | hx | (hx | ⟨hT, hx⟩) | (⟨i, hi, hx⟩ | hx | hx)) | hx
  · exact hb.stack (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact hb.own hx
  · exact not_none_of_some hb.mapped hx
  · exact hpool (.inl (.inl hx))
  · rcases hx with hx | ⟨i, -, hi, hx⟩
    · exact hpool (.inr (.inr ⟨hT, hx⟩))
    · exact hpool (.inr (.inl ⟨i, hi, .inr hx⟩))
  · exact hb.scr (Ood.inScratch_regions hi hx)
  · exact hb.own hx
  · exact not_none_of_some hb.mapped hx
  · exact (hW q hx).elim hb.res hb.not_rt

/-- **What a worker's start only reads keeps its value.** -/
theorem Since.keeps_ro (hW : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ RtMem σ0 T sc.lines m0.dmem q) (hT : 2 ≤ T)
    (hq : ThreadRo q) : d.get? q = m0.dmem.get? q := hs.same q fun hx => by
  have hP := (hpre.2.2.2.1.2.2.2.1 hT).2.2 q hq
  obtain ⟨-, -, -, -, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hR, -, -, hsh⟩ := hpre
  obtain ⟨ha, hb, -, he, hf⟩ := hsh.2.2.2.2.1 hT q hq
  have hm := (hsh.2.2.2.2.2 hT).1 q (.inr hq)
  rcases hx with (hx | hx | hx | (hx | ⟨-, hx⟩) | (⟨i, hi, hx⟩ | hx | hx)) | hx
  · exact ha (Nat.lt_of_lt_of_le hx (Nat.le_add_right _ _))
  · exact hb hx
  · exact not_none_of_some hm hx
  · exact hP.1 hx
  · exact hP.2 hx
  · exact he (Ood.inScratch_regions hi hx)
  · exact hb hx
  · exact not_none_of_some hm hx
  · rcases hW q hx with hx | hx
    · have hm : (reg m0 .rdi, 24) ∈ rowsRegions m0 msg.length ps.length ev tb N := by
        rw [rowsRegions, List.cons_append, List.cons_append]; exact List.mem_cons_self
      exact hR.not_ro hm hx (hf _ (List.mem_append_left _ hm) hx)
    · exact not_rtMem hm hb he hx

include hmore

/-- **The site's premises**, for a site whose vtable is one of `rows`'. -/
theorem Since.pre (hW : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ RtMem σ0 T sc.lines m0.dmem q) (hS : 608 ≤ S)
    (hnt : nt ≤ 2 ^ 62) {X : PubSite} (hX : (X.vtl, X.tramp) ∈ rowsVtables) :
    ProverX64V3Clmul.Ntt.RowsDisp.Pre X (siteCall rt S σ T pool wp cell sc ls nt m0 d) := by
  have hv : (addrOf X.vtl + BitVec.ofNat 64 vtableCall, 8) ∈ rowsRo :=
    List.mem_append_right _ (List.mem_map.mpr ⟨_, hX, rfl⟩)
  have hvt := fun q hq => hmore.ro _ hv q hq
  have hsh := hs.shared hpre fun hT q hq => hs.keeps_ro hpre hW hT hq
  obtain ⟨-, hal, hrt, hP, ev, tb, -, -, -, -, -, -, -, -, -, -, -, -, -, -, hvs, -, -, -, hpf, -⟩ := id hpre
  have hstkRt : ∀ q, scratchRet m0 S q →
      (d.get? q).isSome ∧ ¬σ.own q ∧ ¬RtMem σ0 T sc.lines m0.dmem q := fun q hq => by
    obtain ⟨hm, ho⟩ : (m0.dmem.get? q).isSome ∧ ¬σ0.own q := by
      refine ⟨?_, hrt.2.2.2.1 q hq⟩
      obtain ⟨j, hj, rfl⟩ := InRange.exists hq
      exact hrt.1.2.2 j hj
    have hno := not_rtMem hm ho fun hr => hmore.dispatch.2.1 q hr hq
    exact ⟨hs.kept q hno hm, fun ho => hno (hs.rtMem (.inl ho)), hno⟩
  exact
    { entry :=
        { rt := ⟨⟨hrt.1.1, hrt.1.2.1, fun j hj => (hstkRt _ (inRange_lt hj)).1⟩, hs.disp.1.1, hs.disp.1.2.1,
            fun q hq => (hstkRt q hq).2.1, hs.disp.1.2.2, hrt.2.2.2.2.2⟩
          ready := hs.disp.2.2.1
          shared := hsh
          scr := fun q hq hx => (hs.lines_back hq).elim (fun h => hmore.dispatch.2.1 q h hx) (hstkRt q hx).2.2
          given := fun q hq => absurd hq not_inRegions_nil
          ro := fun _ _ _ hq => not_inRegions_nil hq
          vt := fun q hq => by
            obtain ⟨h1, h2, -, h4, h5, -⟩ := hs.byte hpre (hvt q hq).1
            exact ⟨h1, h2, h4, fun hx => h5 (by rwa [List.append_nil] at hx)⟩ }
      align := hal
      stack := hS
      tasks := hnt
      slot := ⟨(hvs _ hX).1.of_agree fun j hj => hs.keeps hpre hW
        (hvt _ (inRange_ofNat hj (by show 8 ≤ 2 ^ 64; decide))).1,
        (hvs _ hX).2⟩
      vtOff := fun hT q hq => by
        obtain ⟨-, -, -, -, -, h6⟩ := hs.byte hpre (hvt q hq).1
        refine ⟨fun h => h6 (.inl (.inl h)), fun h => h6 (.inr ?_), (hvt q hq).2⟩
        rcases h with h | ⟨i, -, hi, h⟩
        · exact .inr ⟨hT, h⟩
        · exact .inl ⟨i, hi, .inr h⟩
      itRo := hmore.itRo
      panicNw := hpf.1.1 }

/-- **`IN_TASK`'s byte at the site.** -/
theorem Since.taskOk : TaskOk (siteCall rt S σ T pool wp cell sc ls nt m0 d) := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := hs.byte hpre hmore.inTask
  exact ⟨h2, h4, h5, h3, h6, h1⟩

/-- **`IN_TASK` is `0` at the site, and its `tls_index` is in place.** -/
theorem Since.headOk (hW : ∀ q, W q → InRange (reg m0 .rdi) 24 q ∨ RtMem σ0 T sc.lines m0.dmem q) :
    HeadOk (siteCall rt S σ T pool wp cell sc ls nt m0 d) := by
  have hix : (addrOf inTaskTlsIndexLabel, 16) ∈ rowsRo := List.mem_append_left _ List.mem_cons_self
  have hb := fun q hq => (hmore.ro _ hix q hq).1
  refine ⟨?_, fun j hj => ?_, hmore.inTaskIndex.2.1, ?_, fun q hq => (hb q hq).stack⟩
  · exact (hs.keeps hpre hW hmore.inTask).trans (Ood.get_of_wordAt1 hmore.dispatch.2.2.2.2)
  · exact (hs.byte hpre (hb _ (inRange_ofNat hj (by show 16 ≤ 2 ^ 64; decide)))).1
  · refine hmore.inTaskIndex.2.2.of_agree fun j hj => hs.keeps hpre hW (hb _ ?_)
    rw [BitVec.add_assoc]
    show InRange _ _ (_ + (BitVec.ofNat 64 8 + BitVec.ofNat 64 j))
    rw [← BitVec.ofNat_add]
    exact inRange_ofNat (by show 8 + j < 16; omega) (by show 16 ≤ 2 ^ 64; decide)

end

end

end

end ProverAsm.Commit.X64.Rows
