module

public import ProverX64V3Clmul.Execute.SegRun.Worker.Steps30Objs
public import ProverX64V3Clmul.Execute.SegWalk.Handler
public import ProverX64V3Clmul.Hints.Words

/-!
# The segment worker (x86-64): `walk::<Segment>`'s precondition at its call (node 30)

At the callee's entry (RSP the frame's base, the return address in the frame's first 8 bytes), the
worker's facts give `SegWalkPre` for segment `cc`'s start (`walkPre_of`):

- `SafeRo`: a byte that is data memory at the worker's entry, not the runtime's, off the worker's
  stack and not what it writes. Inside a segment memory holds it as at the entry (`Mid.same_ro`),
  the walk writes none of it (`SafeRo.not_walkW`), the runtime does not own it.
- The read-only data (`walkConsts`, `segConsts`), `TABLE` and its blocks, the sites and the shared
  reads are `SafeRo` (`ro_safe`, `table_safe`, `sites_safe`).
- `dlog_unique`: `TABLE`'s bytes fix its state, so the walk's `TABLE` is the worker's.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Worker

open NativeRustcX64 NativeRustcX64.Sym NativeRustcX64.Sym.Cfg ProverAsm.Runtime
open ProverAsm.Statement.TranscriptTier (VecHdr VecHdrAt InRegions Region BlocksLive NotOwned)
open ProverAsm.Model.Execute (Plan WalkState GPowTable Cell)
open ProverAsm.Model.Segments (Prediction Arg SegOut SharedGPowTable)
open ProverAsm.Runtime.HashTable (RawTable)
open ProverX64V3Clmul.Execute.SegRun
open ProverX64V3Clmul.Execute.SegRun.Args (emptyGroupLabel)

public section

/-! ## Ranges -/

variable {T : Type}

section
variable [Kraken.Labels] {c : Call T}

variable (he : c.Entry)
include he

/-- A byte of the frame is on the worker's stack. -/
theorem fw_scratchRet {o : Nat} (ho : o < frameSize + 8) :
    scratchRet c.m0 (c.S + workerFrame) (c.fw o) :=
  he.ok.frame_scratch (inRange_of_lt _ ho)

theorem fw_toNat {o : Nat} (ho : o < frameSize + 8) : (c.fw o).toNat = c.fr.base.toNat + o := by
  have h : c.fr.base.toNat + (2096 + 8) ≤ 2 ^ 64 := he.ok.frame_clean.1
  have ho' : o < 2096 + 8 := ho
  exact toNat_add_ofNat _ _ (by omega)

/-- A byte of the frame past the return address is not on the callee's stack. -/
theorem fw_not_scratchRet {d : MachineData} (hd : rspOf d = c.fr.base) {o : Nat} (h8 : 8 ≤ o)
    (ho : o < frameSize + 8) : ¬scratchRet d c.S (c.fw o) := by
  obtain ⟨r1, r2, r3, r4, hs⟩ := stack_nums he
  have hF : workerFrame = 2096 := rfl
  have e := fw_toNat he ho
  unfold scratchRet
  rw [hd, inRange_iff (by rw [hs]; omega), hs, e]
  omega

end

/-! ## Inside the segment -/

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T} (he : c.Entry) {cc : Nat}
  (hlo : c.lo ≤ cc) (hhi : cc < c.hi) {σ' : RtState} {bl0 : Nat → List Region} {xb : List Region}
  {F : Option (Nat → Cell)} {d : MachineData} (hmid : Mid c cc σ' bl0 xb F d)
include hhi hmid

include he hlo

omit [Kraken.Labels] he hlo hhi hmid in
/-- **What the walk writes, by case**: the frame's objects (frame 96 to 888), a block of the
segment's, an own cell of segment `cc`. -/
theorem walkW_cases {d' : MachineData} (hrdi : reg d' .rdi = c.fw 784)
    (hrdx : reg d' .rdx = c.fw 224) (hrcx : reg d' .rcx = c.fw 496) (hr8 : reg d' .r8 = c.fw 96)
    {bl : List Region} {q : BitVec 64}
    (hq : WalkW d' bl (c.x0 cc).2.2.1 c.pg c.n q) :
    (∃ o, 96 ≤ o ∧ o < 888 ∧ q = c.fw o) ∨ (∃ b ∈ bl, ∃ i < b.2, q = b.1 + BitVec.ofNat 64 i) ∨
      OwnCells (seg0 c.s c.p c.bs cc) c.pg c.n q := by
  rcases hq with ⟨r, hr, hin⟩ | hc
  · rcases List.mem_append.mp hr with hr | hr
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      left
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl
      · rw [hrdi]; exact ⟨784 + i, by omega, by simp only [walkResBytes] at hi; omega,
          fb_add c 784 i⟩
      · rw [hrdx]; exact ⟨224 + i, by omega, by simp only [segBytes] at hi; omega, fb_add c 224 i⟩
      · rw [hrcx]; exact ⟨496 + i, by omega, by simp only [runBytes] at hi; omega, fb_add c 496 i⟩
      · rw [hr8]; exact ⟨96 + i, by omega, by omega, fb_add c 96 i⟩
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hin
      exact .inr (.inl ⟨r, hr, i, hi, rfl⟩)
  · exact .inr (.inr hc)

/-- **The walk writes no byte** off the worker's stack, of what the runtime may hand out and of
what the worker writes, its blocks the segment's. -/
theorem not_walkW_of {d' : MachineData} (hrdi : reg d' .rdi = c.fw 784)
    (hrdx : reg d' .rdx = c.fw 224) (hrcx : reg d' .rcx = c.fw 496) (hr8 : reg d' .r8 = c.fw 96)
    {bl : List Region} (hbl : ∀ b ∈ bl, b ∈ xb) {q : BitVec 64}
    (hns : ¬scratchRet c.m0 (c.S + workerFrame) q) (hnh : ¬c.fr.Heapish q) (hnw : ¬c.W q) :
    ¬WalkW d' bl (c.x0 cc).2.2.1 c.pg c.n q := fun hw ↦ by
  rcases walkW_cases hrdi hrdx hrcx hr8 hw with ⟨o, -, ho, rfl⟩ | ⟨b, hb, i, hi, rfl⟩ | hc
  · exact hns (fw_scratchRet he (by simp only [frameSize]; omega))
  · exact hnh (hmid.rt.heapish (List.mem_append_left _ (hbl b hb)) i hi)
  · exact hnw (.inr ⟨cc, hlo, hhi, hc⟩)

/-- **The walk writes no `SafeRo` byte**, its blocks the segment's. -/
theorem SafeRo.not_walkW {d' : MachineData} (hrdi : reg d' .rdi = c.fw 784)
    (hrdx : reg d' .rdx = c.fw 224) (hrcx : reg d' .rcx = c.fw 496) (hr8 : reg d' .r8 = c.fw 96)
    {bl : List Region} (hbl : ∀ b ∈ bl, b ∈ xb) {q : BitVec 64} (hq : c.SafeRo q) :
    ¬WalkW d' bl (c.x0 cc).2.2.1 c.pg c.n q :=
  not_walkW_of he hlo hhi hmid hrdi hrdx hrcx hr8 hbl hq.2.2.1 hq.not_heapish hq.2.2.2.1

omit he hlo hhi in
/-- **`TABLE`'s memory inside a segment**: `TABLE`'s memory at the entry, or a block of the table
the done walks built (`bl tabIdx`). -/
theorem Mid.tableMem {tb : Option Hints.GPowHdr} (htb : Hints.DlogTableAt σ' d.dmem tb)
    {q : BitVec 64} (hq : Hints.TableMem tb q) :
    c.TabW q ∨ ∃ b ∈ bl0 tabIdx, InRange b.1 b.2 q := by
  obtain ⟨tb0, tb1, h0, h1, hst, hnew⟩ := hmid.table
  obtain rfl : tb1 = tb := Hints.dlog_unique h1 htb fun _ _ ↦ rfl
  rcases hq with hin | ⟨g, rfl, b, hb, hin⟩
  · exact .inl ⟨tb0, h0, .inl hin⟩
  · cases tb0 with
    | none => exact .inr ⟨b, by rw [hnew]; exact hb, hin⟩
    | some g0 =>
      obtain rfl : g = g0 := Option.some.inj (hst rfl)
      exact .inl ⟨some g, h0, .inr ⟨g, rfl, b, hb, hin⟩⟩

omit he hlo hhi in
/-- A byte of a block of the table the done walks built is what the runtime may hand out. -/
theorem Mid.tab_heapish {b : Region} (hb : b ∈ bl0 tabIdx) {q : BitVec 64}
    (hq : InRange b.1 b.2 q) : c.fr.Heapish q := by
  obtain ⟨i, hi, rfl⟩ := inRange_addr hq
  exact hmid.rt.heapish (List.mem_append_right _ (mem_doneBlocks_tab hb)) i hi

omit he hlo hhi in
/-- **A `SafeRo` byte is none of `TABLE`'s memory** inside a segment. -/
theorem SafeRo.not_tableMem {q : BitVec 64} (hq : c.SafeRo q) {tb : Option Hints.GPowHdr}
    (htb : Hints.DlogTableAt σ' d.dmem tb) : ¬Hints.TableMem tb q := fun hT ↦ by
  rcases hmid.tableMem htb hT with h | ⟨b, hb, hin⟩
  · exact hq.2.2.2.2 h
  · exact hq.not_heapish (hmid.tab_heapish hb hin)

omit he hlo hhi in
/-- **A region of `SafeRo` bytes off `TABLE` at the entry is off it inside a segment**: a block of
the table built since is what the runtime may hand out. -/
theorem Mid.offTable {r : Region}
    (hr0 : ∀ tb, Hints.DlogTableAt c.σ c.m0.dmem tb → Hints.OffTable tb [r]) (hpos : 0 < r.2)
    (hnw : NoWrap r.1 r.2) (hs : ∀ i < r.2, c.SafeRo (r.1 + BitVec.ofNat 64 i)) :
    ∀ tb, Hints.DlogTableAt σ' d.dmem tb → Hints.OffTable tb [r] := by
  intro tb htb r' hr'
  rw [List.mem_singleton.mp hr']
  obtain ⟨tb0, tb1, h0, h1, hst, hnew⟩ := hmid.table
  obtain rfl : tb1 = tb := Hints.dlog_unique h1 htb fun _ _ ↦ rfl
  have o0 := hr0 tb0 h0 r (List.mem_singleton_self _)
  refine ⟨o0.1, fun g hg b hb ↦ ?_⟩
  cases tb0 with
  | none =>
    subst hg
    have hbn : b ∈ bl0 tabIdx := by rw [hnew]; exact hb
    have hbp : 0 < b.2 := by
      obtain ⟨-, -, -, -, -, hbuilt⟩ := h1
      exact (hmid.rt.at'.2.1.2.2 b (hbuilt.2.2.1 b hb).1).2.2.2.2.1
    have hcl : c.fr.Clean r.1 r.2 := Fr.clean_of_bytes hnw fun i hi ↦
      ⟨(hs i hi).1, (hs i hi).2.1, (hs i hi).2.2.1⟩
    exact Apart.symm' (Fr.apart_of_heapish hbp hpos
      (fun i hi ↦ hmid.tab_heapish hbn (inRange_of_lt _ hi)) hcl)
  | some g0 =>
    have e : some g = some g0 := hg.symm.trans (hst rfl)
    cases e
    exact o0.2 g rfl b hb

end

/-! ## `TABLE` -/

section
variable [Kraken.Labels]

end


/-! ## The worker's read-only data -/

/-- **The program's sites' bytes in `d`** are theirs in `d0`, the two agreeing on `d0`'s. -/
theorem sitesFoot_back {d d0 : DataMem} {p q : BitVec 64}
    (hag : ∀ q, SegWalk.sitesFoot d0 p q → d.get? q = d0.get? q) (h : SegWalk.sitesFoot d p q) :
    SegWalk.sitesFoot d0 p q := by
  have back : ∀ {a : BitVec 64} {v : Nat}, (∀ j < 8, SegWalk.sitesFoot d0 p (a + BitVec.ofNat 64 j)) →
      WordAt d a 8 v → WordAt d0 a 8 v :=
    fun hf hw ↦ wordAt_of_same hw fun j hj ↦ (hag _ (hf j hj)).symm
  have foot : ∀ o j, o + j < 40 →
      SegWalk.sitesFoot d0 p (p + BitVec.ofNat 64 (32 + o) + BitVec.ofNat 64 j) :=
    fun o j h ↦ .inl ⟨o + j, h, by
      rw [BitVec.add_assoc, BitVec.add_assoc, BitVec.ofNat_add_ofNat, BitVec.ofNat_add_ofNat,
        Nat.add_assoc]⟩
  rcases h with h | ⟨fp, fl, lp, ll, hfp, hfl, hlp, hll, hq⟩
  · exact .inl h
  have hfp0 := back (fun j hj ↦ foot 0 j (by omega)) hfp
  have hfl0 := back (fun j hj ↦ foot 8 j (by omega)) hfl
  have hlp0 := back (fun j hj ↦ foot 24 j (by omega)) hlp
  have hll0 := back (fun j hj ↦ foot 32 j (by omega)) hll
  refine .inr ⟨fp, fl, lp, ll, hfp0, hfl0, hlp0, hll0, ?_⟩
  rcases hq with h | h | ⟨i, hi, h | h | ⟨sp, sl, hsp, hsl, j, hj, rfl⟩⟩
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr ⟨i, hi, .inl h⟩)
  · exact .inr (.inr ⟨i, hi, .inr (.inl h)⟩)
  · refine .inr (.inr ⟨i, hi, .inr (.inr ⟨sp, sl, back (fun k hk ↦ ?_) hsp,
      back (fun k hk ↦ ?_) hsl, j, hj, rfl⟩)⟩)
    · exact .inr ⟨fp, fl, lp, ll, hfp0, hfl0, hlp0, hll0, .inr (.inr ⟨i, hi, .inl ⟨k, hk, rfl⟩⟩)⟩
    · exact .inr ⟨fp, fl, lp, ll, hfp0, hfl0, hlp0, hll0,
        .inr (.inr ⟨i, hi, .inr (.inl ⟨k, hk, rfl⟩)⟩)⟩

section
variable [Kraken.Labels] {c : Call T} (he : c.Entry)
include he

/-- **A byte of `walk::<Segment>`'s jump tables is `SafeRo`.** -/
theorem jt_safe {r : Region} (hr : r ∈ segJtRegions) {q : BitVec 64} (hq : InRange r.1 r.2 q) :
    c.SafeRo q := by
  obtain ⟨hjt, hjr⟩ := he.jt
  have key : ∀ t < 2, ∀ i < 4 * (segJtTargets t).length,
      (c.m0.dmem.get? (addrOf (segJtLabel t) + BitVec.ofNat 64 i)).isSome := fun t ht i hi ↦ by
    obtain ⟨v, hw, -⟩ := hjt t ht (i / 4) (by omega)
    have := hw.1 (i % 4) (by omega)
    rwa [addr_add, show 4 * (i / 4) + i % 4 = i by omega] at this
  refine area_safe he (hjr r hr).1 ?_ (fun q hq hw ↦ ((hjr r hr).2.2.1 q hq).1 (.inl hw))
    (fun _ hq ↦ off_notTab (hjr r hr).2.2.2 (hjr r hr).1.1 hq) hq
  simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl
  · exact key 0 (by decide)
  · exact key 1 (by decide)

end

/-- The jump tables' regions are not empty. -/
theorem segJt_pos [Kraken.Labels] : ∀ r ∈ segJtRegions, 0 < r.2 := by
  intro r hr
  simp only [segJtRegions, List.mem_cons, List.not_mem_nil, or_false] at hr
  rcases hr with rfl | rfl <;> simp [segJtTargets]

/-- The read-only data `TABLE`'s calls read is the walk's. -/
theorem walkRo_sub [Kraken.Labels] {r : Region} (hr : r ∈ SegWalk.walkRo) : r ∈ walkConsts := by
  unfold SegWalk.walkRo at hr
  unfold walkConsts
  rcases List.mem_cons.mp hr with rfl | hr
  · simp
  · simp [hr]

/-! ## The precondition -/

section
variable [GPowTable T] [SharedGPowTable T] [Host] {c : Call T}

/-- **The program's sites are the run's to read**, and their names short if the run needs it, at the walk's call, where the plan's word names the program as at the entry. -/
theorem sites_in (he : c.Entry) {ρ : RunCfg} (hρ : On ρ c) {cc : Nat} (hhi : cc < c.hi) {σ' : RtState} {bl0 : Nat → List Region} {xb : List Region}
    {F : Option (Nat → Cell)} {d : MachineData} (hmid : Mid c cc σ' bl0 xb F d) {prog : Nat} (hw : WordAt d.dmem (c.E.pl + 72#64) 8 prog) :
    SegWalk.Reads ρ (SegWalk.sitesFoot d.dmem (BitVec.ofNat 64 prog)) ∧ SegWalk.Short ρ (SegWalk.sitesFoot d.dmem (BitVec.ofNat 64 prog)) := by
  obtain ⟨prog0, hw0, hs, hfoot⟩ := he.sites
  have ssafe : ∀ q, (InRange (c.E.pl + 72#64) 8 q ∨ SegWalk.sitesFoot c.m0.dmem (BitVec.ofNat 64 prog0) q) → c.SafeRo q := fun q hq ↦ by
    refine ⟨?_, (hfoot q hq).1, (hfoot q hq).2.2.2.2, fun hw' ↦ (hfoot q hq).2.1 (.inl hw'), fun ⟨tb', h', hT⟩ ↦ (hfoot q hq).2.2.2.1 tb' h' hT⟩
    rcases hq with hq | hq
    · obtain ⟨i, hi, rfl⟩ := inRange_addr hq
      exact hw0.1 i hi
    · exact hs.foot_mapped hq
  obtain rfl : prog = prog0 := hw.2.symm.trans (wordAt_of_same hw0 fun i hi ↦ hmid.same_ro hhi (ssafe _ (.inl (inRange_of_lt _ hi)))).2
  have hsub := fun q ↦ sitesFoot_back (q := q) fun q hq ↦ hmid.same_ro hhi (ssafe q (.inr hq))
  exact ⟨fun d' q hq ↦ hρ.sites prog hw0 d' q (hsub q hq), (hρ.short prog hw0).mono hsub⟩

end

section
variable [GPowTable T] [SharedGPowTable T] [Kraken.Labels] {c : Call T} (he : c.Entry)
include he

/-- **`walk::<Segment>`'s precondition at its call** for segment `cc`: the frame's words at the
call (`FW`), the segment's facts with its blocks `xc ++ sx ++ sb ++ cb`, RSP the frame's base and
the arguments in their registers; the walk's objects own the streams' copy, the counts and the
seeds' table. -/
theorem walkPre_of {cc : Nat} (hlo : c.lo ≤ cc) (hhi : cc < c.hi) {g : Nat → BitVec 64} {E : Env}
    (hv : ∀ j, E.vars j = g j) {d : MachineData} (hF : FW c E d.dmem) (hg : Ghosts c g cc)
    {σ' : RtState} {bl0 : Nat → List Region} {cb sb sx xc : List Region} {t0 : RawTable Nat Cell}
    (hmid : Mid c cc σ' bl0 (xc ++ sx ++ sb ++ cb) (c.x0 cc).1.1.cells d)
    (hO : Own1 c g cc cb sb t0 d) (hSD : StreamsDone c g cc sx d.dmem)
    (hCD : CountsDone c g xc d.dmem) (hR : RunG c g cc) (hdf : d.df = false)
    (hrsp : rspOf d = c.fr.base) (hrdi : reg d .rdi = c.fw 784) (hrsi : reg d .rsi = c.E.pl)
    (hrdx : reg d .rdx = c.fw 224) (hrcx : reg d .rcx = c.fw 496) (hr8 : reg d .r8 = c.fw 96)
    (hr9 : reg d .r9 = c.fw 888)
    (hgb : ∀ d d' ga g, (∀ p, c.K.reads p → d'.get? p = d.get? p) →
      c.K.gBlocks d' ga g = c.K.gBlocks d ga g) (hroom : CountsRoom (c.x0 cc)) :
    SegWalkPre c.K c.rt c.S σ' c.plan (c.x0 cc) (c.p.stop (c.kb cc)) c.pg c.hp.ptr c.E.ga c.n
      (sx ++ xc ++ sb) d := by
  have hbl : ∀ b ∈ sx ++ xc ++ sb, b ∈ xc ++ sx ++ sb ++ cb := fun b hb ↦ by
    simp only [List.mem_append] at hb ⊢; tauto
  have hlive : ∀ b ∈ xc ++ sx ++ sb ++ cb, b ∈ σ'.live := fun b hb ↦
    (hmid.rt.live b).mpr (.inl (List.mem_append_left _ hb))
  have hhand := fun b (hb : b ∈ xc ++ sx ++ sb ++ cb) ↦ hmid.rt.handed b (List.mem_append_left _ hb)
  have nw : ∀ {q}, c.SafeRo q → ¬WalkW d (sx ++ xc ++ sb) (c.x0 cc).2.2.1 c.pg c.n q :=
    fun hq ↦ SafeRo.not_walkW he hlo hhi hmid hrdi hrdx hrcx hr8 hbl hq
  have same : ∀ {q}, c.SafeRo q → d.dmem.get? q = c.m0.dmem.get? q := fun hq ↦ hmid.same_ro hhi hq
  have nown : ∀ {q}, c.SafeRo q → ¬σ'.own q := fun hq ↦ hmid.not_own_ro hq
  have nsc : ∀ {q}, c.SafeRo q → ¬scratchRet d c.S q := fun hq hs ↦
    hq.2.2.1 (he.ok.scratch_sub hrsp hs)
  have nh : ∀ {q}, (c.m0.dmem.get? q).isSome → ¬c.σ.own q → ¬c.fr.Heapish q := fun hm ho ↦ by
    rintro (h | h)
    · exact ho h
    · have h' : (c.m0.dmem.get? _).isNone := h
      rw [Option.isNone_iff_eq_none.mp h'] at hm
      exact absurd hm (by simp)
  have nwT : ∀ {q}, c.SafeRo q →
      ¬WorkerT c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n c.hp.ptr q →
      ¬WalkT d (sx ++ xc ++ sb) (c.x0 cc).2.2.1 c.pg c.hp.ptr c.n q := fun hq hT hw ↦ by
    rcases hw with hw | hpp | hpg
    · exact nw hq hw
    · exact hT (.inr (.inl hpp))
    · exact hT (.inr (.inr hpg))
  have wcm : ∀ {r : Region}, r ∈ HashTable.poolRegions SegWalk.segConsts → r ∈ walkConsts :=
    fun hr ↦ by
      unfold walkConsts SegWalk.segPoolRegions
      exact List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_right _ hr)))
  -- `TABLE`
  obtain ⟨tb0, h0, hst, hbst, -, -, hTW⟩ := he.table
  obtain ⟨tbE, tb, hE, h1, hstp, hnew⟩ := hmid.table
  obtain rfl : tbE = tb0 := Hints.dlog_unique hE h0 fun _ _ ↦ rfl
  have ntab : ∀ {q}, c.SafeRo q → ∀ tb', Hints.DlogTableAt σ' d.dmem tb' →
      ¬Hints.TableMem tb' q := fun hq _ htb ↦ SafeRo.not_tableMem hmid hq htb
  have roT : ∀ {r : Region}, r ∈ walkConsts → ∀ tb', Hints.DlogTableAt σ' d.dmem tb' →
      Hints.OffTable tb' [r] := fun hr ↦
    hmid.offTable (ro_off he hr) (walkConsts_pos _ hr) (ro_area he hr).1.1
      fun i hi ↦ ro_safe he hr (inRange_of_lt _ hi)
  have hcl : ∀ {o n : Nat}, o + n ≤ frameSize + 8 → 0 < n → c.fr.Clean (c.fw o) n :=
    fun h hn ↦ he.ok.frame_clean.sub (by simp only [workerFrame, frameSize] at h ⊢; omega) hn
  refine
    { rt := he.ok.rtPre_call hmid.rt hrsp hmid.kept.toRel
      df := hdf
      align := ?_
      stop := by rw [hr9]; exact stopAt_of he hhi hv hF hg hR
      shared := by
        rw [hrsi, x0_g]
        exact c.K.shared_frame _ _ _ _ _ _ he.shared fun p hp ↦ hmid.read he hhi (.inr (.inl hp))
      objs := by
        rw [hrcx, hrdx, hr8]
        exact objsAt_of he hhi hv hF hg hmid hO hSD hCD hR fun b hb ↦ (hhand b (hbl b hb)).1
      caps := ?_
      fresh := ⟨rfl, rfl, rfl⟩
      rowsNew := by rw [hrcx]; exact fun t ht ↦ ((freshAt_of hF).rows t ht).2.1
      live := fun b hb ↦ ⟨hlive b (hbl b hb), (hhand b (hbl b hb)).1, (hhand b (hbl b hb)).2.1⟩
      disj := ?_
      res := ?_
      pageCount := by rw [x0_pages]; exact he.pageCount
      page := fun i hi ↦ hmid.word he hhi (R := (c.hp.ptr, 8 * c.n))
        (by simp [Call.reads, workerReads]) (by simp only; omega) (he.page i hi)
      cells := ?_
      wOk := ?_
      wGot := ?_
      roOff := ⟨he.roOff.1, fun tb' htb r hr ↦
        roT (walkRo_sub hr) tb' htb r (List.mem_singleton_self _)⟩
      segConsts := ?_
      errConsts := by
        have ecm : ∀ {r : Region}, r ∈ errConstRegions → r ∈ walkConsts :=
          fun hr ↦ List.mem_append_right _ hr
        refine ⟨⟨fun p hp ↦ Hints.BytesAt.of_agree (he.errConsts.1.1 p hp) fun i hi ↦
            same (ro_safe he (ecm (List.mem_map.mpr ⟨p, hp, rfl⟩)) (inRange_of_lt _ hi)),
          fun r hr ↦ area_call he hrsp (he.errConsts.1.2 r hr) fun i hi ↦
            nown (ro_safe he (ecm hr) (inRange_of_lt _ hi))⟩,
          fun tb' htb r hr ↦ roT (ecm hr) tb' htb r (List.mem_singleton_self _)⟩
      keccakConsts := by
        have kcm : ∀ {r : Region}, r ∈ keccakRoRegions → r ∈ walkConsts :=
          fun hr ↦ List.mem_append_left _ (List.mem_append_right _ (List.mem_cons_of_mem _ hr))
        refine ⟨WalkMem.keccakConsts_of_agree he.keccakConsts.1 fun o ho i hi ↦
            same (ro_safe he (kcm (List.mem_map.mpr ⟨o, ho, rfl⟩)) (inRange_of_lt _ hi)),
          fun r hr ↦ area_call he hrsp (he.keccakConsts.2.1 r hr) fun i hi ↦
            nown (ro_safe he (kcm hr) (inRange_of_lt _ hi)),
          fun tb' htb r hr ↦ roT (kcm hr) tb' htb r (List.mem_singleton_self _)⟩
      ownPaged := fun k hk ↦ he.owned cc hlo hhi k (by
        have hk' : segOwn (seg0 c.s c.p c.bs cc) k = true := hk
        simp only [SegRun.segOwn, seg0, ProverAsm.Model.Segments.segInit,
          ProverAsm.Model.Segments.inRange, Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq,
          Nat.blt_eq] at hk'
        exact hk')
      table := ?_
      hints := ?_
      pools := ?_
      roApart := ?_
      jt := ?_
      sites := ?_
      countsLe := fun _ ↦ show 0 ≤ _ from Nat.zero_le _
      countsRoom := hroom
      stopOk := ?_
      pos := fun b hb ↦ hmid.xbDisj.2 b (hbl b hb)
      objsMapped := ?_
      countsLen := ?_
      planWF := he.planWF
      names := by rw [hrcx]; exact names_of he hhi hv hF hO hSD hCD hR
      emptyCtrl := ?_
      readsOk := fun p hp ↦ by
        have hq := reads_safe he hp
        exact ⟨by rw [same hq]; exact hq.1, nown hq, nsc hq, (he.readsOk p hp).1,
          fun tb' htb ↦ ntab hq tb' htb⟩
      gLive := ?_
      pages := ?_ }
  · -- align
    rw [hrsp]
    obtain ⟨r1, -, -, r4, -⟩ := stack_nums he
    have := he.align
    have hF : workerFrame = 2096 := rfl
    omega
  · -- caps: the fresh segment's `Vec`s have capacity `0`
    intro xt hxt
    rw [hrdx] at hxt
    have e : ∀ o : Nat, c.fw 224 + BitVec.ofNat 64 o = c.fw (224 + o) := fun o ↦ fb_add c 224 o
    have z : ∀ {o : Nat}, (⟨0, o, 8, .lit 0⟩ : Write) ∈ atW.words → 8 ≤ o →
        WordAt d.dmem (c.fw o) 8 0 := fun hm h8 ↦ hF.lit hm h8 (by decide) (by decide)
    have c0 : xt.events.cap.toNat = 0 :=
      hxt.events.1.2.symm.trans (z (o := 224) (mem_segW (by simp [segInitWords])) (by decide)).2
    have c1 : xt.fixups.cap.toNat = 0 := by
      have h := hxt.fixups.1
      rw [show (24#64 : BitVec 64) = BitVec.ofNat 64 24 from rfl, e] at h
      exact h.2.symm.trans (z (o := 248) (mem_segW (by simp [segInitWords])) (by decide)).2
    have c2 : xt.pending.cap.toNat = 0 := by
      have h := hxt.pending.1
      rw [show (48#64 : BitVec 64) = BitVec.ofNat 64 48 from rfl, e] at h
      exact h.2.symm.trans (z (o := 272) (mem_segW (by simp [segInitWords])) (by decide)).2
    unfold SegTables.CapsOk
    rw [c0, c1, c2]
    exact ⟨by decide, by decide, by decide⟩
  · -- disj: the frame's objects and the blocks
    have hxd := hmid.xbDisj
    have A : ∀ {o1 n1 o2 n2 : Nat}, o1 < frameSize + 8 → o2 < frameSize + 8 →
        (o1 + n1 ≤ o2 ∨ o2 + n2 ≤ o1) → Apart (c.fw o1) n1 (c.fw o2) n2 := fun h1 h2 h ↦ by
      unfold Apart; rw [fw_toNat he h1, fw_toNat he h2]; omega
    rw [hrdi, hrdx, hrcx, hr8]
    refine ⟨fun r hr ↦ ?_, List.pairwise_append.mpr ⟨?_, ?_, fun a ha b hb ↦ ?_⟩⟩
    · rcases List.mem_append.mp hr with hr | hr
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
        rcases hr with rfl | rfl | rfl | rfl <;> exact (hcl (by dsimp only; decide) (by dsimp only; decide)).1
      · exact hxd.1.1 r (hbl r hr)
    · refine .cons ?_ (.cons ?_ (.cons ?_ (.cons ?_ .nil))) <;> intro b hb <;>
        simp only [List.mem_cons, List.not_mem_nil, or_false] at hb
      · rcases hb with rfl | rfl | rfl <;>
          exact A (by decide) (by decide) (by dsimp only [walkResBytes, segBytes, runBytes]; decide)
      · rcases hb with rfl | rfl <;>
          exact A (by decide) (by decide) (by dsimp only [walkResBytes, segBytes, runBytes]; decide)
      · rcases hb with rfl
        exact A (by decide) (by decide) (by dsimp only [walkResBytes, segBytes, runBytes]; decide)
    · have e : xc ++ sx ++ sb ++ cb = (xc ++ sx) ++ (sb ++ cb) := by simp only [List.append_assoc]
      have e' : sx ++ xc ++ sb ++ cb = (sx ++ xc) ++ (sb ++ cb) := by simp only [List.append_assoc]
      have hp := hxd.1.2
      rw [e] at hp
      have hp' := hp.perm (List.perm_append_comm.append_right _) (fun h ↦ Apart.symm' h)
      rw [← e'] at hp'
      exact List.Pairwise.sublist (List.sublist_append_left _ _) hp'
    · have hb' := hbl b hb
      have hpos := hxd.2 b hb'
      simp only [List.mem_cons, List.not_mem_nil, or_false] at ha
      have clean : c.fr.Clean a.1 a.2 := by
        rcases ha with rfl | rfl | rfl | rfl <;> exact hcl (by dsimp only; decide) (by dsimp only; decide)
      exact Apart.symm' (Fr.apart_of_heapish hpos (by rcases ha with rfl | rfl | rfl | rfl <;> (dsimp only; decide))
        (fun i hi ↦ hmid.rt.heapish (List.mem_append_left _ hb') i hi) clean)
  · -- res
    rw [hrdi]
    intro i hi
    rw [fb_add]
    exact hmid.kept _ (he.ok.frame_clean.2.1 (784 + i)
      (by simp only [walkResBytes, workerFrame] at hi ⊢; omega))
  · -- cells
    intro k hk hr
    by_cases ho : segOwn (c.x0 cc).2.2.1 k = true
    · exact hmid.cells _ rfl k hk ho
    · have hof : segOwn (seg0 c.s c.p c.bs cc) k = false := Bool.eq_false_iff.mpr ho
      rw [x0_cells_off he (cc_len he hhi) hof]
      exact cellAt_of_same (he.cells cc hlo hhi k hk hr) fun i hi ↦
        hmid.read he hhi (.inr (.inr ⟨cc, hlo, hhi, k, hk, hr, hof, inRange_of_lt _ hi⟩))
  · -- wOk
    intro p hp
    rcases walkW_cases hrdi hrdx hrcx hr8 hp with ⟨o, ho1, ho2, rfl⟩ | ⟨b0, hb0, i, hi, rfl⟩ | hc
    · have hs := fw_scratchRet he (o := o) (by simp only [frameSize]; omega)
      refine ⟨fun hown ↦ he.ok.not_scratchRet_of_heapish (hmid.rt.own _ hown) hs,
        fw_not_scratchRet he hrsp (by omega) (by simp only [frameSize]; omega),
        fun hk ↦ (reads_safe he hk).2.2.1 hs, fun k hk hr hof hin ↦ ?_⟩
      exact (workerR_safe he (.inr (.inr ⟨cc, hlo, hhi, k, hk, hr, hof, hin⟩))).2.2.1 hs
    · have hb0' := hbl b0 hb0
      have hH := hmid.rt.heapish (List.mem_append_left _ hb0') i hi
      refine ⟨hmid.rt.at'.2.1.1 b0 (hlive _ hb0') i hi,
        fun hs ↦ ((hhand b0 hb0').2.2 i hi).2.2 (he.ok.scratch_sub hrsp hs),
        fun hk ↦ (reads_safe he hk).not_heapish hH,
        fun k hk hr hof hin ↦
          (workerR_safe he (.inr (.inr ⟨cc, hlo, hhi, k, hk, hr, hof, hin⟩))).not_heapish hH⟩
    · have hw : c.W p := .inr ⟨cc, hlo, hhi, hc⟩
      obtain ⟨hnR, hno, hns⟩ := he.wOk p hw
      have hnh := nh (he.wMapped p hw) hno
      exact ⟨fun ho ↦ hnh (hmid.rt.own p ho), fun hs ↦ hns (he.ok.scratch_sub hrsp hs),
        fun hk ↦ hnR (.inr (.inl hk)),
        fun k hk hr hof hin ↦ hnR (.inr (.inr ⟨cc, hlo, hhi, k, hk, hr, hof, hin⟩))⟩
  · -- wGot
    intro l hl i hi hw
    rcases walkW_cases hrdi hrdx hrcx hr8 hw with ⟨o, -, ho, he'⟩ | ⟨b0, hb0, j, hj, he'⟩ | hc
    · exact he.ok.2.2.2.2.2 l hl i hi
        (by rw [he']; exact fw_scratchRet he (by simp only [frameSize]; omega))
    · exact hmid.rt.at'.2.2.2.1 b0 (hlive _ (hbl b0 hb0)) l hl i hi
        (by rw [he']; exact inRange_of_lt _ hj)
    · exact he.wGot l hl i hi (.inr ⟨cc, hlo, hhi, hc⟩)
  · -- stopOk: the stop's 24 bytes at frame 888
    have hc888 := hcl (o := 888) (n := 24) (by simp only [frameSize]; omega) (by decide)
    rw [hr9]
    refine ⟨fun i hi ↦ hmid.kept _ (hc888.2.1 i hi), hc888.1, fun p hp ↦ ?_⟩
    obtain ⟨i, hi, rfl⟩ := inRange_addr hp
    rw [fb_add]
    have hs := fw_scratchRet he (o := 888 + i) (by simp only [frameSize]; omega)
    refine ⟨fun hw ↦ ?_, fw_not_scratchRet he hrsp (by omega) (by simp only [frameSize]; omega)⟩
    rcases walkW_cases hrdi hrdx hrcx hr8 hw with ⟨o, -, ho, he'⟩ | ⟨b, hb, j, hj, he'⟩ | hc
    · have := congrArg BitVec.toNat he'
      rw [fw_toNat he (by simp only [frameSize]; omega), fw_toNat he (by simp only [frameSize]; omega)] at this
      omega
    · rw [he'] at hs
      exact ((hhand b (hbl b hb)).2.2 j hj).2.2 hs
    · exact (he.wOk _ (.inr ⟨cc, hlo, hhi, hc⟩)).2.2 hs
  · -- objsMapped: the frame's objects
    have M : ∀ {o n : Nat}, o + n ≤ frameSize + 8 → Mapped d.dmem (c.fw o) n := fun h i hi ↦ by
      rw [fb_add]
      exact hmid.kept _ (he.ok.frame_clean.2.1 _ (by simp only [workerFrame, frameSize] at h ⊢; omega))
    rw [hrdx, hrcx, hr8]
    exact ⟨M (show 224 + 272 ≤ frameSize + 8 by decide), M (show 496 + 288 ≤ frameSize + 8 by decide),
      M (show 96 + 24 ≤ frameSize + 8 by decide)⟩
  · -- countsLen: the run's counts' length, `pcs`
    refine ⟨c.pcs, ?_, he.countsLen⟩
    have h := (runAt_of he hhi hv hF hO hSD hCD hR).counts.2.2.1
    rw [BitVec.add_assoc] at h
    rw [hrcx]
    exact h
  · -- emptyCtrl: the overlay, the links and the cache empty; the seeds' table empty if its mask is
    intro o ho hm
    rw [hrdx] at hm ⊢
    simp only [List.mem_cons, List.not_mem_nil, or_false] at ho
    have G : ∀ {o : Nat}, (⟨0, 224 + o, 8, .label emptyGroup⟩ : Write) ∈ atW.words →
        WordAt d.dmem (c.fw 224 + BitVec.ofNat 64 o) 8 (addrOf emptyGroupLabel).toNat :=
      fun h ↦ by rw [fb_add]; exact hF.group h (by omega)
    rcases ho with rfl | rfl | rfl | rfl
    · have hseg := segAt_of he hhi hv hF hmid hO
      have hmk := hseg.seeds.hdr.mask
      have hpt := hseg.seeds.hdr.ptr
      rw [BitVec.add_assoc] at hmk
      have h0 : (t0.retain keepSeed).mask = 0 := hmk.2.symm.trans hm.2
      rw [retain_mask] at h0
      rcases hO.seeds0.blk with ⟨-, -, hg61, -⟩ | ⟨h3, -⟩
      · rw [← hg61]; exact hpt
      · omega
    · exact G (o := 120) (mem_segW (by simp [segInitWords]))
    · exact G (o := 152) (mem_segW (by simp [segInitWords]))
    · exact G (o := 192) (mem_segW (by simp [segInitWords]))
  · -- gLive: the g-power table's blocks, kept
    have hgb' : c.K.gBlocks d.dmem c.E.ga c.s.1.g = c.K.gBlocks c.m0.dmem c.E.ga c.s.1.g :=
      hgb _ _ _ _ fun p hp ↦ hmid.read he hhi (.inr (.inl hp))
    rw [x0_g, hgb']
    intro b hb
    obtain ⟨hl, hm, hnw⟩ := he.gLive b hb
    exact ⟨(hmid.rt.live b).mpr (.inr hl), fun i hi ↦ hmid.kept _ (hm i hi), hnw⟩
  · -- pages
    obtain ⟨hn, hpa, hbytes⟩ := he.pagesOk
    have hpgnw : NoWrap c.hp.ptr (8 * c.n) :=
      he.rNoWrap (c.hp.ptr, 8 * c.n) (by simp [workerReads])
    rw [hrdi, hrdx, hrcx, hr8]
    refine ⟨hn, hpgnw, he.pageNoWrap, he.pagesApart, hpa, fun p hp ↦ ?_⟩
    obtain ⟨hm, hno, hns, hnk, hgot⟩ := hbytes p hp
    have hnh := nh hm hno
    refine ⟨hmid.kept _ hm, fun ho ↦ hnh (hmid.rt.own p ho),
      fun hs ↦ hns (he.ok.scratch_sub hrsp hs), hnk, ?_, hgot⟩
    rintro ⟨r, hr, hin⟩
    obtain ⟨i, hi, rfl⟩ := inRange_addr hin
    rcases List.mem_append.mp hr with hr | hr
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hr
      rcases hr with rfl | rfl | rfl | rfl <;>
      · rw [fb_add] at hns
        exact hns (fw_scratchRet he
          (by simp only [walkResBytes, segBytes, runBytes, frameSize] at hi ⊢; omega))
    · exact hnh (hmid.rt.heapish (List.mem_append_left _ (hbl r hr)) i hi)

  · -- segConsts
    refine ⟨fun p hp ↦ ⟨Hints.BytesAt.of_agree (he.segConsts.1 p hp).1 fun i hi ↦
        same (ro_safe he (wcm (List.mem_map.mpr ⟨p, hp, rfl⟩)) (inRange_of_lt _ hi)),
        (he.segConsts.1 p hp).2⟩, fun r hr ↦ ⟨area_call he hrsp (he.segConsts.2 r hr)
          fun i hi ↦ nown (ro_safe he (wcm hr) (inRange_of_lt _ hi)),
        fun q hq ↦ ⟨nw (ro_safe he (wcm hr) hq), (he.roApart r (List.mem_append_right _ hr) q hq).2⟩⟩⟩
  · -- table: its state now, from the done segments' walks
    have hpos : ∀ g, tb = some g → ∀ b ∈ g.blocks ProverAsm.Model.Hints.babyTable, 0 < b.2 := by
      rintro g rfl b hb
      obtain ⟨-, -, -, -, -, hbuilt⟩ := h1
      exact (hmid.rt.at'.2.1.2.2 b (hbuilt.2.2.1 b hb).1).2.2.2.2.1
    have hgrp : (addrOf emptyGroupLabel, 16) ∈ walkConsts := by
      unfold walkConsts; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    refine ⟨tb, h1, apart_stack he hrsp hst, fun g hg b hb ↦ apart_stack he hrsp ?_, hpos,
      roT hgrp tb h1, fun p hp hw ↦ ?_⟩
    · cases tbE with
      | some g0 =>
        obtain rfl : g = g0 := Option.some.inj (hg.symm.trans (hstp rfl))
        exact hbst g rfl b hb
      | none =>
        have hbn : b ∈ bl0 tabIdx := by rw [hnew, hg]; exact hb
        have hH := hmid.rt.handed b (List.mem_append_right _ (mem_doneBlocks_tab hbn))
        refine Apart.symm' (ProverAsm.Runtime.apart_of_bytes (by omega) (hpos g hg b hb)
          fun i hi ↦ (hH.2.2 i hi).2.2)
    · rcases hmid.tableMem h1 hp with hT | ⟨b, hb, hin⟩
      · obtain ⟨hm, hno, hns, hnw⟩ := he.tabW hT
        have hWT : ¬WorkerT c.s c.p c.bs c.E.base c.lo c.hi c.pg c.n c.hp.ptr p := by
          obtain ⟨tb', h', hm'⟩ := hT
          rw [← Hints.dlog_unique h0 h' fun _ _ ↦ rfl] at hm'
          exact hTW p hm'
        rcases hw with hw | hpp | hpg
        · exact not_walkW_of he hlo hhi hmid hrdi hrdx hrcx hr8 hbl hns (nh hm hno) hnw hw
        · exact hWT (.inr (.inl hpp))
        · exact hWT (.inr (.inr hpg))
      · have hH := hmid.tab_heapish hb hin
        have hbd : b ∈ xc ++ sx ++ sb ++ cb ++ doneBlocks bl0 c.lo cc :=
          List.mem_append_right _ (mem_doneBlocks_tab hb)
        obtain ⟨i, hi, rfl⟩ := inRange_addr hin
        have hns := ((hmid.rt.handed b hbd).2.2 i hi).2.2
        have offW : ∀ q, (c.m0.dmem.get? q).isSome → ¬c.σ.own q →
            q ≠ b.1 + BitVec.ofNat 64 i := fun q hm ho e ↦ nh hm ho (e ▸ hH)
        rcases hw with hw | hpp | hpg
        · rcases walkW_cases hrdi hrdx hrcx hr8 hw with ⟨o, -, ho, he'⟩ | ⟨b', hb', j, hj, he'⟩ | hc
          · exact hns (he' ▸ fw_scratchRet he (by simp only [frameSize]; omega))
          · exact hmid.xbFoot b' (hbl b' hb') j hj
              (he' ▸ .inr (.inl ⟨b, mem_doneBlocks_tab hb, inRange_of_lt _ hi⟩))
          · have hw' : c.W (b.1 + BitVec.ofNat 64 i) := .inr ⟨cc, hlo, hhi, hc⟩
            exact offW _ (he.wMapped _ hw') (he.wOk _ hw').2.1 rfl
        · obtain ⟨hm, hno, -⟩ := he.pagesOk.2.2 _ (.inl hpp)
          exact offW _ hm hno rfl
        · obtain ⟨hm, hno, -⟩ := he.pagesOk.2.2 _ (.inr hpg)
          exact offW _ hm hno rfl
  · -- hints
    obtain ⟨hhc, hvt, hvo⟩ := he.hints
    have vtm : (addrOf Hints.vtableLabel + 32#64, 8) ∈ walkConsts := by
      unfold walkConsts
      exact List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
    have cb : ∀ q, Hints.ConstByte q → c.SafeRo q := by
      rintro q (⟨l, hl, hin⟩ | hin | hin)
      · refine ro_safe he (r := (addrOf l, 16)) ?_ hin
        unfold walkConsts
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _
          (List.mem_append_left _ (List.mem_map.mpr ⟨l, hl, rfl⟩))))
      · refine ro_safe he (r := (addrOf Field.Inv.frobLabel, 6144)) ?_ hin
        unfold walkConsts
        exact List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
      · refine ro_safe he (r := (Hints.errnoSlot, 8)) ?_ hin
        unfold walkConsts
        exact List.mem_append_left _
          (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ (by simp))))
    obtain ⟨r1, r2, r3, r4, -⟩ := stack_nums he
    have hF : workerFrame = 2096 := rfl
    have h1 := hhc.of_agree (m' := d) (n' := c.S) (fun p hp ↦ same (cb p hp)) r1
      (by rw [hrsp, r4]; omega) (by rw [hrsp, r4]; omega) (by rw [hrsp, r4]; omega)
    obtain ⟨hl, hf, hfa⟩ := h1
    refine ⟨⟨fun l hlm ↦ ⟨(hl l hlm).1, (hl l hlm).2.1, (hl l hlm).2.2.1, (hl l hlm).2.2.2.1,
        fun i hi ↦ nown (cb _ (.inl ⟨l, hlm, inRange_of_lt _ hi⟩))⟩,
        ⟨hf.1, ⟨hf.2.1.1, hf.2.1.2.1, hf.2.1.2.2.1, fun i hi ↦ nown (cb _ (.inr (.inr (inRange_of_lt _ hi))))⟩, hf.2.2⟩, hfa.1, hfa.2.1,
        fun i hi ↦ nown (cb _ (.inr (.inl (inRange_of_lt _ hi))))⟩,
      ⟨wordAt_of_same hvt.1 fun i hi ↦ same (ro_safe he vtm (inRange_of_lt _ hi)), hvt.2⟩,
      area_call he hrsp hvo fun i hi ↦ nown (ro_safe he vtm (inRange_of_lt _ hi))⟩
  · -- pools
    obtain ⟨hpo, hun, hcp, hdj, harea, hga, hgot⟩ := he.pools
    have prm : ∀ {r : Region}, r ∈ SegWalk.poolRegions ++ HashTable.poolRegions SegWalk.cachePools →
        r ∈ walkConsts := fun hr ↦ by
      unfold walkConsts SegWalk.segPoolRegions
      exact List.mem_append_left _
        (List.mem_append_left _ (List.mem_append_right _ (List.mem_append_left _ hr)))
    have grm : (addrOf emptyGroupLabel, 16) ∈ walkConsts := by
      unfold walkConsts; exact List.mem_append_left _ (List.mem_append_right _ (by simp))
    have bs : ∀ {a : BitVec 64} {l : List UInt8}, BytesAt c.m0.dmem a l → (a, l.length) ∈ walkConsts →
        BytesAt d.dmem a l := fun hb hr ↦
      Hints.BytesAt.of_agree hb fun i hi ↦ same (ro_safe he hr (inRange_of_lt _ hi))
    refine ⟨fun l hl ↦ ⟨bs (hpo l hl).1 ?_, (hpo l hl).2⟩, bs hun (prm (List.mem_append_left _
        (by simp [SegWalk.poolRegions]))),
      fun p hp ↦ ⟨bs (hcp p hp).1 (prm (List.mem_append_right _ (List.mem_map.mpr ⟨p, hp, rfl⟩))),
        (hcp p hp).2⟩, hdj,
      fun r hr ↦ area_call he hrsp (harea r hr) fun i hi ↦ nown (ro_safe he (prm hr) (inRange_of_lt _ hi)),
      fun i hi ↦ ?_, area_call he hrsp hga fun i hi ↦ nown (ro_safe he grm (inRange_of_lt _ hi)), hgot⟩
    · simp only [List.mem_cons, List.not_mem_nil, or_false] at hl
      rcases hl with rfl | rfl <;>
        exact prm (List.mem_append_left _ (by simp [SegWalk.poolRegions, SegWalk.poolBytes]))
    · have hi' : i < 16 := by simpa using hi
      rw [same (ro_safe he grm (inRange_of_lt _ hi')), he.emptyGroup hi', List.getElem_replicate]
      rfl
  · -- roApart
    intro r hr p hp
    exact ⟨nwT (ro_safe he hr hp) fun hw ↦ (he.roApart r (List.mem_append_left _ hr) p hp).1 hw,
      (he.roApart r (List.mem_append_left _ hr) p hp).2⟩
  · -- jt
    obtain ⟨hjt, hjr⟩ := he.jt
    refine ⟨fun t ht j hj ↦ ?_, fun r hr ↦ ⟨area_call he hrsp (hjr r hr).1
        fun i hi ↦ nown (jt_safe he hr (inRange_of_lt _ hi)), (hjr r hr).2.1,
      fun p hp ↦ ⟨nwT (jt_safe he hr hp) ((hjr r hr).2.2.1 p hp).1, ((hjr r hr).2.2.1 p hp).2⟩,
      hmid.offTable (hjr r hr).2.2.2 (segJt_pos r hr) (hjr r hr).1.1
        fun i hi ↦ jt_safe he hr (inRange_of_lt _ hi)⟩⟩
    obtain ⟨v, hw, hv'⟩ := hjt t ht j hj
    have hmem : (addrOf (segJtLabel t), 4 * (segJtTargets t).length) ∈ segJtRegions := by
      rcases (by omega : t = 0 ∨ t = 1) with rfl | rfl <;> simp [segJtRegions]
    exact ⟨v, wordAt_of_same hw fun i hi ↦ same (jt_safe he hmem (Hints.inRange_off (by omega))),
      hv'⟩
  · -- sites
    obtain ⟨prog, hw, hs, hfoot⟩ := he.sites
    have ssafe : ∀ q, (InRange (c.E.pl + 72#64) 8 q ∨
        SegWalk.sitesFoot c.m0.dmem (BitVec.ofNat 64 prog) q) → c.SafeRo q := fun q hq ↦ by
      refine ⟨?_, (hfoot q hq).1, (hfoot q hq).2.2.2.2, fun hw' ↦ (hfoot q hq).2.1 (.inl hw'),
        fun ⟨tb', h', hT⟩ ↦ (hfoot q hq).2.2.2.1 tb' h' hT⟩
      rcases hq with hq | hq
      · obtain ⟨i, hi, rfl⟩ := inRange_addr hq
        exact hw.1 i hi
      · exact hs.foot_mapped hq
    have hag : ∀ q, SegWalk.sitesFoot c.m0.dmem (BitVec.ofNat 64 prog) q →
        d.dmem.get? q = c.m0.dmem.get? q := fun q hq ↦ same (ssafe q (.inr hq))
    refine ⟨prog, ?_, hs.of_foot hag, fun p hp ↦ ?_⟩
    · rw [hrsi]
      exact wordAt_of_same hw fun i hi ↦ same (ssafe _ (.inl (inRange_of_lt _ hi)))
    · have hp0 := sitesFoot_back hag hp
      have hq := ssafe p (.inr hp0)
      have hgb' : c.K.gBlocks d.dmem c.E.ga c.s.1.g = c.K.gBlocks c.m0.dmem c.E.ga c.s.1.g :=
        hgb _ _ _ _ fun p hp ↦ hmid.read he hhi (.inr (.inl hp))
      refine ⟨nown hq, nwT hq (hfoot p (.inr hp0)).2.1, ?_, fun tb' htb ↦ ntab hq tb' htb, nsc hq⟩
      rw [x0_g, hgb']
      exact (hfoot p (.inr hp0)).2.2.1
end

end

end ProverX64V3Clmul.Execute.SegRun.Worker
