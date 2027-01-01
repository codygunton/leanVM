module

public import ProverX64V3Clmul.Execute.SegRun.Top.ColdMove
public import ProverX64V3Clmul.Execute.SegRun.Top.SiteAfter
import ProverAsm.Heavy

/-!
# The segments' dispatch in a process with no pool (x86-64)

`cold_next`: at the lock (`2028`), after the setup (`cold_setup`), the call has the pool as with a warm one: `Sofar` and `PoolSite` of the call from the
runtime with the pool (`Ctx.rebase`). So the lock, the window and the release run as in a warm process: `seg_pass` with `segCodeCold`, then
`PoolSite.seg_next` at `2131`.
-/

namespace ProverX64V3Clmul.Execute.SegRun.Top

open NativeRustcX64 ProverAsm.Runtime ProverAsm.Statement.TranscriptTier ProverX64V3Clmul.Runtime
open ProverAsm.Contract.Prove.EntryImage
open ProverX64V3Clmul.Execute.ExecOnce (segRunFrame segRunRoRegions)
open ProverX64V3Clmul.DispKit (ColdStop PoolEndIn PoolInitIn PoolInitEnds)
open ProverX64V3Clmul.Pool.FinishCall (RtReach inRange_first live_mapped)
open ProverX64V3Clmul.Trace.Append (not_own_of_live)
open ProverX64V3Clmul.Hints (GPowHdr TableMem DlogTableAt)

@[expose] public section

/-- **A byte of the call's that is in no object of the setups**: data memory, not the runtime's, off the stack and off the dispatcher's line. -/
def Plain [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : BitVec 64) (line : BitVec 64 × Nat) (d : DataMem) (q : BitVec 64) : Prop :=
  (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q ∧ (∀ o ∈ setupObjs, ¬ InRange (o.at tb).1 (o.at tb).2 q) ∧
    ¬ InRange (lineBlock line).1 (lineBlock line).2 q

/-- **What the call holds where the setup starts**: its objects and `TABLE` at `tbl` are none of the setups' and none of what the threads' code reads, its
read-only objects none of the setups' objects, and its blocks not the dispatcher's line. -/
structure ColdHeld [Kraken.Labels] (c : Ctx) (σ : RtState) (tb : BitVec 64) (line : BitVec 64 × Nat) (tbl : Option GPowHdr) (lv : List Region) (d : DataMem) :
    Prop where
  objs : ∀ q, InRegions (objRegions c) q ∨ TableMem tbl q → Plain c σ tb line d q ∧ ¬ ThreadRo q
  ro : ∀ q, InRegions segRunRoRegions q → Plain c σ tb line d q
  blks : ∀ b ∈ lv, b ≠ lineBlock line

end

public section

variable [Host] {I : Image} {c : Ctx} {σ σ' : RtState} {tb p wp : BitVec 64} {off Sd : Nat} {line : BitVec 64 × Nat} {tbl : Option GPowHdr} {lv : List Region}
  {d d' : DataMem} {W : BitVec 64 → Prop}

/-- **What the call holds, from what it keeps off the cold state** (`ColdOff`, carried from the entry). `hobj`: the call's objects and `TABLE` are data memory of
the program's off the stack; `hro`: so are its read-only regions, off the setups' objects and the dispatcher's line. -/
theorem ColdHeld.of_off (h : ColdSite I c σ tb off line d) (hoff : ColdOff I c tb line tbl lv)
    (hobj : ∀ q, InRegions (objRegions c) q ∨ TableMem tbl q → (d.get? q).isSome ∧ ¬ σ.own q ∧ GotApart q 1 ∧ ¬ scratchRet c.m0 (c.S + segRunFrame) q)
    (hro : ∀ q, InRegions segRunRoRegions q → Plain c σ tb line d q) (hpos : ∀ b ∈ lv, 0 < b.2) : ColdHeld c σ tb line tbl lv d := by
  refine ⟨fun q hq ↦ ?_, hro, fun b hb e ↦ ?_⟩
  · have hn : ¬ ColdByte I tb line q := fun hx ↦ hq.elim (fun ⟨r, hr, hin⟩ ↦ (hoff q hx).1 ⟨r, List.mem_append_left _ hr, hin⟩) (hoff q hx).2
    obtain ⟨h1, h2, h3, h4⟩ := hobj q hq
    refine ⟨⟨h1, h2, h3, h4, fun o ho hin ↦ hn (.inl ⟨_, Obj.region (setupObj_in h.sub ho), hin⟩), fun hin ↦ hn (.inr hin)⟩, fun ht ↦ ?_⟩
    obtain ⟨r, hr, hin⟩ := threadRo_sub h.sub ht
    exact hn (.inl ⟨r, fixed_region hr, hin⟩)
  · have hin : InRange b.1 b.2 b.1 := inRange_first (hpos b hb)
    exact (hoff b.1 (.inr (e ▸ hin))).1 ⟨b, List.mem_append_right _ hb, hin⟩

/-- **After the setup the call has the pool**, seen from the runtime with the pool. `src`: where the pool's bytes come from (`cold_setup`). `hW`, `hWoff`:
the statics that the setup writes are among what the pool's environment writes, and none of what the environment and the call read. A byte of the call's in no
object of the setups (`Plain`) is then none of the pool's. -/
theorem cold_next (so : Sofar c σ lv tbl d) (hs : (site c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d').CtxStack)
    (H : SetupStep c W σ d σ' d') (home : PoolHome c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d') (main : σ'.tls 0 = tb)
    (fresh : ∀ q, PoolMem p wp c.threads d' q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone)
    (src : ∀ q, PoolBytes σ' c.threads p wp (tb + addrOf workerIdDtpoffLabel) σ'.tls d' q ∨
      ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ColdSrc σ d tb line q)
    (held : ColdHeld c σ tb line tbl lv d) (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0) (hW : ∀ q, W q → c.E.writes c.m0 q)
    (hWoff : ∀ q, W q → ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q) (hO : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2)
    (hok : c.E.Ok σ' (c.virt d') c.threads) :
    ∃ pn, (∀ b ∈ pn, b ∈ σ'.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ' pn) σ' lv tbl d' ∧
      PoolSite (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) tbl lv d' ∧
      ∀ q, Plain c σ tb line d q → QuietRo (site (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d') q := by
  obtain ⟨pn, h1, so'⟩ := so.setup H hT hW hWoff (fun q hq ↦ (held.objs q (.inr hq)).1.2.2.2.1) hO hok
  have away : ∀ {q}, Plain c σ tb line d q → Away c (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d' q := fun {q} ⟨k1, k2, k3, k4, k5, k6⟩ ↦ by
    have nf : ¬ (σ.own q ∨ (d.get? q).isNone) := fun h ↦ h.elim k2 (not_none k1)
    have ns : ¬ ColdSrc σ d tb line q := fun h ↦ h.elim nf fun h ↦ h.elim (fun ⟨o, ho, hin⟩ ↦ k5 o ho hin) k6
    refine ⟨H.kept q k2 k1, fun ho ↦ nf (H.own q ho), k3, k4, fun hr ↦ ns (src q (.inr hr)), fun hp ↦ ns (src q (.inl hp)), fun hi ↦ ?_⟩
    refine k5 _ inTask_obj ?_
    show InRange (tb + addrOf inTaskDtpoffLabel) 1 q
    rw [← main]
    exact hi
  have home' : PoolHome (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d' :=
    ⟨home.ready, home.start, home.tlt, home.nw, home.bytes, home.scr, home.image, home.itOff⟩
  refine ⟨pn, h1, so', home'.site so' ⟨hs.frame, hs.align, hs.sd, hs.low⟩ (fun q hq ↦ away (held.ro q hq)) (fun q hq ↦ ⟨away (held.objs q hq).1, fun _ ↦ (held.objs q hq).2⟩)
    fun b hb hn ↦ ?_, fun q hq ↦ (away hq : Away (c.rebase σ' pn) _ _ _ _ q).quietRo⟩
  have hl := so.live_of_lv hb
  have hp : 0 < b.2 := (so.apart.2.2 b hl).2.2.2.2.1
  -- a byte of the block is none that the setup could take
  have nf : ∀ {q}, InRange b.1 b.2 q → ¬ (σ.own q ∨ (d.get? q).isNone) := fun hq h ↦
    h.elim (not_own_of_live so.apart hl hq) (not_none (live_mapped so.apart hl hq))
  have first := inRange_first hp
  rcases hn with ⟨i, hi, e⟩ | ⟨hT, e | e | ⟨i, hi, ho, e⟩ | ⟨i, h0, hi, e⟩⟩
  · have e : b = lineBlock (if i = 0 then line else scratchEmpty) := e
    rcases Nat.eq_zero_or_pos i with rfl | h0
    · exact held.blks b hb e
    · rw [ite_eq_right (by omega)] at e
      exact scratchEmpty_byte (e ▸ first)
  · have e : b = (p, poolBytes) := e
    exact nf first (fresh _ (.inl ⟨hT, .inl (e ▸ first)⟩))
  · have e : b = (wp, workerBytes * c.threads) := e
    exact nf first (fresh _ (.inl ⟨hT, .inr (.inl (e ▸ first))⟩))
  · have e : b = (threadOf d' wp i, threadBytes) := e
    have hin : InRange b.1 b.2 (threadOf d' wp i + BitVec.ofNat 64 threadParker) := by
      rw [e]
      exact inRange_ofLt (show threadParker < threadBytes by decide)
    exact nf hin (fresh _ (.inl ⟨hT, .inr (.inr ⟨i, hi, ho, inRange_first (b := (threadOf d' wp i + BitVec.ofNat 64 threadParker, 4)) (show 0 < 4 by decide)⟩)⟩))
  · have e : b = (σ'.thr i, threadBytes) := e
    exact nf first (fresh _ (.inr (.inl ⟨i, h0, hi, .inl (e ▸ first)⟩)))

/-- **What the first dispatch may change of the pool set up in the call, the call may write.** `hEi`, `hEl`: the environment writes `IN_TASK`, the statics of a thread's
start, the dispatcher's `SCRATCH` and its line; the rest was the runtime's or unmapped. `fresh`, `scr`: where the pool's bytes come from (`cold_setup`). -/
theorem cold_wr (so : Sofar c σ lv tbl d) (main : σ'.tls 0 = tb)
    (fresh : ∀ q, PoolMem p wp c.threads d' q ∨ LateOwn σ' c.threads σ'.tls q → σ.own q ∨ (d.get? q).isNone)
    (scr : ∀ q, ProverAsm.Statement.Commit.X64.InRegions ((setUpScratches σ' off line).regions c.threads) q → ScrSrc σ d tb line q)
    (hEi : ∀ q, InRange (tb + addrOf inTaskDtpoffLabel) 1 q → c.E.writes c.m0 q)
    (hEl : ∀ q, StartStatic q ∨ InRange (tb + addrOf scratchDtpoffLabel) scratchCellBytes q ∨ InRange (lineBlock line).1 (lineBlock line).2 q → c.E.writes c.m0 q)
    (pn : List Region) {q : BitVec 64} (hq : SiteW (site (c.rebase σ' pn) (coldPlace σ' tb p wp off Sd) σ' (coldLines line) d') q) : EnvW (c.rebase σ' pn) q := by
  have free : ∀ q, σ.own q ∨ (d.get? q).isNone → EnvW (c.rebase σ' pn) q := fun q hq ↦ by
    rcases so.free_src hq with h | h | h
    · exact .inr (.inl (.inl h))
    · exact .inr (.inr (.inl h))
    · exact .inr ((rebase_bl h).imp_right .inr)
  rcases hq with hq | ⟨hT, hq | hq⟩ | ⟨i, hi, hq⟩
  · exact .inl (hEi q (by rw [← main]; exact hq))
  · exact free q (fresh q (.inl hq))
  · rcases lateMem_iff.1 hq with hq | hq
    · exact free q (fresh q (.inr hq))
    · exact .inl (hEl q (.inl hq))
  · rcases scr q (Pool.FinishCall.inScratch_regions (sc := setUpScratches σ' off line) hi hq) with hq | hq
    · exact free q hq
    · exact .inl (hEl q (.inr hq))

/-- **The segments' dispatch in a process with no pool**: from the site's start (`2006`), with two threads or more, through the pool's setup and the
dispatch, to a named end of the setup that this run called (`PoolEndIn`), a stop of a claim (`stop`), or the site's end (`2131`) with `AtSite` of the rebased call, for each list of
the call's blocks and each `TABLE` that are none of the pool's there. `job`: the segments' job at each pool that the setup can make, as in a warm
process, with the stops `stop` of its claims. -/
theorem seg_cold_named {I : Image} {k n Si : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k)
    (hpool : PoolInitEnds c.rt Si tb off) (hbud : c.rt.budget ≤ Sd) (h : ColdSite I c σ tb off line d)
    (hF : Pool.FinishCall.FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) (so : Sofar c σ lv tbl d) (held : ColdHeld c σ tb line tbl lv d)
    (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hW : ∀ q, PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q)
    (hO : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2) (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    (hn : WordAt d (c.R + BitVec.ofNat 64 72) 8 n) {J Rd Wr : BitVec 64 → Prop} {Wc : Claim → BitVec 64 → Prop}
    {stop : MachineState → Prop} (hstop : StopsOk stop)
    {End : Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (job : ∀ pn P σ' l' d', Sofar (c.rebase σ' pn) σ' lv tbl d' → PoolSite (c.rebase σ' pn) P σ' l' tbl lv d' →
      (site (c.rebase σ' pn) P σ' l' d').JobPreWide (Pool.SegRun.segJob n J Rd Wr Wc) ∧
        ∀ e, Kept d' e → SameOutside d' e (InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1) →
          (site (c.rebase σ' pn) P σ' l' d').JobRunsIn c.rt (Pool.SegRun.segJob n J Rd Wr Wc) 16 e (End (c.rebase σ' pn) P σ' d') stop)
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ PoolEndIn tb off st st' ∨ stop st' ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ ∃ pn P σ1 l1 d1, (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ1 pn) σ1 lv tbl d1 ∧
        PoolSite (c.rebase σ1 pn) P σ1 l1 tbl lv d1 ∧
        (∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        Pool.SegRun.SegOut (site (c.rebase σ1 pn) P σ1 l1 d1) c.rt (Pool.SegRun.segJob n J Rd Wr Wc) (End (c.rebase σ1 pn) P σ1 d1) (reg st.data .rbx) st'.data ∧
        ∃ σ' l' d2, RtReach c.threads P.p P.wp σ1 l1 d1 σ' l' st'.data.dmem ∧
          SameOutside d2 st'.data.dmem (InRange (site (c.rebase σ1 pn) P σ1 l1 d1).it 1) ∧
          (∃ m e, (site (c.rebase σ1 pn) P σ1 l1 d1).Near m.dmem ∧ rspOf m = c.R - 8#64 ∧ End (c.rebase σ1 pn) P σ1 d1 m e σ' l' ∧ Kept e d2 ∧
            SameOutside e d2 (InRange P.p poolBytes)) ∧
          ∀ {lv' tb'}, (∀ b ∈ lv', ¬ SiteNeeds (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) b) →
            (∀ q, TableMem tb' q → Quiet (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) q) → AtSite (c.rebase σ1 pn) P σ' l' tb' lv' st'.data.dmem)) st := by
  refine (cold_setup_named (Sd := Sd) hp hpool h hF hal hSi (by omega) hit hwit hpc hrsp hdf hmem).bind fun st1 h1 ↦ ?_
  rcases h1 with h1 | ⟨hpc1, hrsp1, hdf1, hbx1, hfr1, σ1, p, wp, home, main, fresh, src, H⟩
  · exact .done _ (.inl h1)
  have word : ∀ {o v : Nat}, o + 8 ≤ 2448 → WordAt d (c.R + BitVec.ofNat 64 o) 8 v → WordAt st1.data.dmem (c.R + BitVec.ofNat 64 o) 8 v :=
    fun ho hw ↦ hw.of_agree fun i hi ↦ by
      rw [ProverAsm.Runtime.add_ofNat_add_ofNat]
      exact hfr1 _ (by omega)
  have hs : (site c (coldPlace σ1 tb p wp off Sd) σ1 (coldLines line) st1.data.dmem).CtxStack := ⟨hF, hal, hsd, fun q hq ↦ (stk_iff c _ q).1 hq⟩
  obtain ⟨pn, hpn, so1, S1, -⟩ := cold_next so hs H home main fresh src held hT (fun q hq ↦ (hW q hq).1) (fun q hq ↦ (hW q hq).2) hO (hok _ _ _ _ home)
  obtain ⟨hj, hrun⟩ := job pn _ _ _ _ so1 S1
  have hwit1 : WordAt st1.data.dmem (c.R + BitVec.ofNat 64 64) 8
      (site (c.rebase σ1 pn) (coldPlace σ1 tb p wp off Sd) σ1 (coldLines line) st1.data.dmem).it.toNat := by
    show WordAt _ _ 8 (σ1.tls 0 + addrOf inTaskDtpoffLabel).toNat
    rw [main]
    exact word (by decide) hwit
  refine (Pool.SegRun.seg_pass (stop := stop) (hst := hstop) (F := site (c.rebase σ1 pn) (coldPlace σ1 tb p wp off Sd) σ1 (coldLines line) st1.data.dmem) Pool.SegRun.segCodeCold
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ hp hbud S1.ctx h.two hwit1 (word (by decide) hn) hj hrun hpc1 hrsp1 hdf1 (fun _ hq ↦ hq) fun _ _ ↦ rfl).mono fun st2 h2 ↦ ?_
  rcases h2 with h2 | ⟨hpc2, ho⟩
  · exact .inr (.inl h2)
  · rw [hbx1] at ho
    exact .inr (.inr ⟨hpc2, pn, _, σ1, _, st1.data.dmem, hpn, so1, S1, hfr1, ho, S1.seg_next hwit1 so1 hj ho⟩)

/-- **The segments' dispatch in a process with no pool**: `seg_cold_named` with the setup's stops as `ColdStop` and every stop entry a stop of a claim. -/
theorem seg_cold_df {I : Image} {k n Si : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k)
    (hpool : PoolInitEnds c.rt Si tb off) (hbud : c.rt.budget ≤ Sd) (h : ColdSite I c σ tb off line d)
    (hF : Pool.FinishCall.FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) (so : Sofar c σ lv tbl d) (held : ColdHeld c σ tb line tbl lv d)
    (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hW : ∀ q, PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q)
    (hO : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2) (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    (hn : WordAt d (c.R + BitVec.ofNat 64 72) 8 n) {J Rd Wr : BitVec 64 → Prop} {Wc : Claim → BitVec 64 → Prop}
    {End : Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (job : ∀ pn P σ' l' d', Sofar (c.rebase σ' pn) σ' lv tbl d' → PoolSite (c.rebase σ' pn) P σ' l' tbl lv d' →
      (site (c.rebase σ' pn) P σ' l' d').JobPre (Pool.SegRun.segJob n J Rd Wr Wc) ∧
        ∀ e, Kept d' e → SameOutside d' e (InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1) →
          (site (c.rebase σ' pn) P σ' l' d').JobRuns c.rt (Pool.SegRun.segJob n J Rd Wr Wc) 16 e (End (c.rebase σ' pn) P σ' d'))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ ColdStop st' ∨ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ ∃ pn P σ1 l1 d1, (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ1 pn) σ1 lv tbl d1 ∧
        PoolSite (c.rebase σ1 pn) P σ1 l1 tbl lv d1 ∧
        (∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        Pool.SegRun.SegOut (site (c.rebase σ1 pn) P σ1 l1 d1) c.rt (Pool.SegRun.segJob n J Rd Wr Wc) (End (c.rebase σ1 pn) P σ1 d1) (reg st.data .rbx) st'.data ∧
        ∃ σ' l' d2, RtReach c.threads P.p P.wp σ1 l1 d1 σ' l' st'.data.dmem ∧
          SameOutside d2 st'.data.dmem (InRange (site (c.rebase σ1 pn) P σ1 l1 d1).it 1) ∧
          (∃ m e, (site (c.rebase σ1 pn) P σ1 l1 d1).Near m.dmem ∧ rspOf m = c.R - 8#64 ∧ End (c.rebase σ1 pn) P σ1 d1 m e σ' l' ∧ Kept e d2 ∧
            SameOutside e d2 (InRange P.p poolBytes)) ∧
          ∀ {lv' tb'}, (∀ b ∈ lv', ¬ SiteNeeds (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) b) →
            (∀ q, TableMem tb' q → Quiet (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) q) → AtSite (c.rebase σ1 pn) P σ' l' tb' lv' st'.data.dmem)) st :=
  (seg_cold_named hp hpool hbud h hF hal hSi hsd so held hT hW hO hok hit hwit hn Pool.FinishCall.atStop_ok (fun pn P σ' l' d' a b ↦ (job pn P σ' l' d' a b).imp_left Pool.FinishCall.SiteG.JobPre.wide) hpc hrsp hdf hmem).mono
    fun _ h ↦ h.imp_left PoolEndIn.coldStop

/-- **`seg_cold_df`, on a host where each step keeps the direction flag.** -/
theorem seg_cold {I : Image} {k n Si : Nat} (hp : NativeRustcX64.Placed ProverX64V3Clmul.Execute.SegmentsRun.code k) (hdk : DfKept)
    (hpool : PoolInitSpec c.rt Si tb off) (hbud : c.rt.budget ≤ Sd) (h : ColdSite I c σ tb off line d)
    (hF : Pool.FinishCall.FrameFit (c.S + WalkMem.walkFrame) c.R) (hal : c.R.toNat % 16 = 0) (hSi : Si ≤ c.S + WalkMem.walkFrame)
    (hsd : Sd + drainFrame + 232 ≤ c.S + WalkMem.walkFrame) (so : Sofar c σ lv tbl d) (held : ColdHeld c σ tb line tbl lv d)
    (hT : DlogTableAt c.σ0 c.m0.dmem c.tb0)
    (hW : ∀ q, PoolWrites tb c.threads q ∨ InRange (tb + addrOf inTaskDtpoffLabel) 1 q →
      c.E.writes c.m0 q ∧ ¬ TableMem tbl q ∧ ¬ c.E.reads (c.virt d) q ∧ ¬ RoByte c q)
    (hO : ∀ r ∈ objRegions c, 0 < r.2 ∧ NoWrap r.1 r.2) (hok : ∀ P σ' l' d', PoolHome c P σ' l' d' → c.E.Ok σ' (c.virt d') c.threads)
    (hit : WordAt d (tb + addrOf inTaskDtpoffLabel) 1 0) (hwit : WordAt d (c.R + BitVec.ofNat 64 64) 8 (tb + addrOf inTaskDtpoffLabel).toNat)
    (hn : WordAt d (c.R + BitVec.ofNat 64 72) 8 n) {J Rd Wr : BitVec 64 → Prop} {Wc : Claim → BitVec 64 → Prop}
    {End : Ctx → PoolPlace → RtState → DataMem → MachineData → DataMem → RtState → (Nat → BitVec 64 × Nat) → Prop}
    (job : ∀ pn P σ' l' d', Sofar (c.rebase σ' pn) σ' lv tbl d' → PoolSite (c.rebase σ' pn) P σ' l' tbl lv d' →
      (site (c.rebase σ' pn) P σ' l' d').JobPre (Pool.SegRun.segJob n J Rd Wr Wc) ∧
        ∀ e, Kept d' e → SameOutside d' e (InRange (P.tbs 0 + addrOf inTaskDtpoffLabel) 1) →
          (site (c.rebase σ' pn) P σ' l' d').JobRuns c.rt (Pool.SegRun.segJob n J Rd Wr Wc) 16 e (End (c.rebase σ' pn) P σ' d'))
    {st : MachineState} (hpc : st.pc = Host.addrOf (k + 2006)) (hrsp : reg st.data .rsp = c.R) (hdf : st.data.df = false) (hmem : st.data.dmem = d) :
    Eventually (step1 Host.exe) (fun st' ↦ ColdStop st' ∨ AtStop st' ∨
      (st'.pc = Host.addrOf (k + 2131) ∧ ∃ pn P σ1 l1 d1, (∀ b ∈ pn, b ∈ σ1.live ∧ b ∉ σ.live) ∧ Sofar (c.rebase σ1 pn) σ1 lv tbl d1 ∧
        PoolSite (c.rebase σ1 pn) P σ1 l1 tbl lv d1 ∧
        (∀ o < 2448, d1.get? (c.R + BitVec.ofNat 64 o) = d.get? (c.R + BitVec.ofNat 64 o)) ∧
        Pool.SegRun.SegOut (site (c.rebase σ1 pn) P σ1 l1 d1) c.rt (Pool.SegRun.segJob n J Rd Wr Wc) (End (c.rebase σ1 pn) P σ1 d1) (reg st.data .rbx) st'.data ∧
        ∃ σ' l' d2, RtReach c.threads P.p P.wp σ1 l1 d1 σ' l' st'.data.dmem ∧
          SameOutside d2 st'.data.dmem (InRange (site (c.rebase σ1 pn) P σ1 l1 d1).it 1) ∧
          (∃ m e, (site (c.rebase σ1 pn) P σ1 l1 d1).Near m.dmem ∧ rspOf m = c.R - 8#64 ∧ End (c.rebase σ1 pn) P σ1 d1 m e σ' l' ∧ Kept e d2 ∧
            SameOutside e d2 (InRange P.p poolBytes)) ∧
          ∀ {lv' tb'}, (∀ b ∈ lv', ¬ SiteNeeds (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) b) →
            (∀ q, TableMem tb' q → Quiet (site (c.rebase σ1 pn) P σ' l' st'.data.dmem) q) → AtSite (c.rebase σ1 pn) P σ' l' tb' lv' st'.data.dmem)) st :=
  seg_cold_df hp (.of_spec hdk hpool) hbud h hF hal hSi hsd so held hT hW hO hok hit hwit hn job hpc hrsp hdf hmem

end

end ProverX64V3Clmul.Execute.SegRun.Top

#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.cold_next
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.seg_cold_df
#guard_axioms ProverX64V3Clmul.Execute.SegRun.Top.seg_cold
